import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s26627 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457383) (lf 90117) (lf 90117)) (node (lf 7046832169) (lf 136353804124246) (lf 7046832169) (lf 7046832169)) (node (lf 1679563) (lf 120960238510160) (lf 1679563) (lf 1679563)) (node (lf 909411) (lf 8560226106682844512324) (lf 909411) (lf 909411))) (node (node (lf 7379454317793767374980) (lf 15435874311) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 105015105904783) (lf 8043591159733843034158) (lf 105015105904783) (lf 105015105904783)) (node (lf 15101206729) (lf 6789077440436839301140) (lf 15101206729) (lf 15101206729)) (lf 974931)) (node (node (lf 14161207443) (lf 1144016568860000314) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544570687526) (lf 9150548933142830039098) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 66526963769417) (lf 8191183115727181119514) (lf 66526963769417) (lf 66526963769417)) (lf 25502253116)) (node (node (lf 10805747853) (lf 1144046255808168048) (lf 10805747853) (lf 10805747853)) (node (lf 1564857) (lf 1130517865746268182) (lf 1564857) (lf 1564857)) (node (lf 15101321437) (lf 8191201136722760400934) (lf 15101321437) (lf 15101321437)) (lf 3309861))) (node (node (node (lf 1335435) (lf 3391859) (lf 1335435) (lf 1335435)) (node (lf 3959808043) (lf 139654620758136) (lf 3959808043) (lf 3959808043)) (node (lf 112713566560397) (lf 8191093036038052151308) (lf 112713566560397) (lf 112713566560397)) (node (lf 1126030764565676202) (lf 1044957174105440350) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 9887797105876965343236) (lf 918828887084204039) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 132503030849709) (lf 8265105211006091182126) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698602707) (lf 990896381558767636) (lf 14698602707) (lf 14698602707)) (lf 1126035163149123762)) (node (node (lf 963853893275631750) (lf 1144026463994478599) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16711622809) (lf 9371909871923351961676) (lf 16711622809) (lf 16711622809)) (node (lf 50033349713947) (lf 8191147090228696973344) (lf 50033349713947) (lf 50033349713947)) (lf 1974497)) (node (node (lf 158336117121048) (lf 102266258800686) (lf 158336117121048) (lf 158336117121048)) (node (lf 14161600707) (lf 1130506871300915232) (lf 14161600707) (lf 14161600707)) (node (lf 811075) (lf 7010609521500759752752) (lf 811075) (lf 811075)) (lf 3277113))) (node (node (node (lf 188423) (lf 3359103) (lf 188423) (lf 188423)) (node (lf 90673421238059478307651620) (lf 9371783753541599313964) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027415695) (lf 990910674673270796) (lf 14027415695) (lf 14027415695)) (lf 7584210991)) (node (node (lf 1140973581) (lf 837765197128482862) (lf 1140973581) (lf 1140973581)) (node (lf 12148170915) (lf 8265060178308352278580) (lf 12148170915) (lf 12148170915)) (node (lf 65427317923927) (lf 7305658333195195957270) (lf 65427317923927) (lf 65427317923927)) (lf 16712130775)) (node (node (lf 12416393367) (lf 981902375437156438) (lf 12416393367) (lf 12416393367)) (node (lf 9224218816401005428890) (lf 8486484176279750525014) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224362949183415074970) (lf 990906277968871456) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3195149)) (node (node (lf 801734203301724323) (lf 126455917625396) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 13490512067) (lf 972868785621631014) (lf 13490512067) (lf 13490512067)) (node (lf 108203214782563297027211302) (lf 7674701319752812838968) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3162439))) (node (node (node (lf 79791760605869320014184452) (lf 12482723847) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8707709974640019669132) (lf 8855401020266358947884) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1071978771065159822) (lf 6936723447322287325198) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 13577312605488510992432)) (node (node (lf 14026940557) (lf 963869282075574279) (lf 14026940557) (lf 14026940557)) (node (lf 6936804533563976614036) (lf 8265123228703135580212) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 118211661586583) (lf 7674701301061115166742) (lf 118211661586583) (lf 118211661586583)) (lf 16712114393)) (node (node (lf 12550627475) (lf 1117012563415990362) (lf 12550627475) (lf 12550627475)) (node (lf 1548461) (lf 720652912837263372) (lf 1548461) (lf 1548461)) (node (lf 14967070935) (lf 8191291207615796346916) (lf 14967070935) (lf 14967070935)) (lf 3227927)) (node (node (lf 6912598055) (lf 123158993305676) (lf 6912598055) (lf 6912598055)) (node (lf 5973352521) (lf 936852083230507068) (lf 5973352521) (lf 5973352521)) (node (lf 16712016103) (lf 8191246184813662093372) (lf 16712016103) (lf 16712016103)) (lf 3277145)))) (node (node (node (node (lf 155659) (lf 3309929) (lf 155659) (lf 155659)) (node (lf 12416524455) (lf 131956025983066) (lf 12416524455) (lf 12416524455)) (node (lf 1663171) (lf 138003475005528) (lf 1663171) (lf 1663171)) (node (lf 811051) (lf 7969930297422576746566) (lf 811051) (lf 811051))) (node (node (lf 1812062219) (lf 16107044871) (lf 1812062219) (lf 1812062219)) (node (lf 8781442908838841073806) (lf 9371756733043346669614) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16174948497) (lf 6789122476433113088020) (lf 16174948497) (lf 16174948497)) (lf 679987)) (node (node (lf 1220629) (lf 963882479503720524) (lf 1220629) (lf 1220629)) (node (lf 3825639465) (lf 8486511182484352008250) (lf 3825639465) (lf 3825639465)) (node (lf 123709622509721) (lf 999920073890840602) (lf 123709622509721) (lf 123709622509721)) (lf 1720444884563509310)) (node (node (lf 14832279693) (lf 98967589650476) (lf 14832279693) (lf 14832279693)) (node (lf 1548473) (lf 1130491477735243802) (lf 1548473) (lf 1548473)) (node (lf 15101321425) (lf 8191210143922015158310) (lf 15101321425) (lf 15101321425)) (lf 3457325))) (node (node (node (lf 1597603) (lf 3408249) (lf 1597603) (lf 1597603)) (node (lf 11611234443) (lf 8486285994806401679404) (lf 11611234443) (lf 11611234443)) (node (lf 114912724033677) (lf 7674638245168773726220) (lf 114912724033677) (lf 114912724033677)) (lf 7584194605)) (node (node (lf 13758472331) (lf 1008900883591462956) (lf 13758472331) (lf 13758472331)) (node (lf 11879686313) (lf 8486484154289517969454) (lf 11879686313) (lf 11879686313)) (node (lf 14698569875) (lf 990910675210141716) (lf 14698569875) (lf 14698569875)) (lf 8523817079)) (node (node (lf 1677910037) (lf 119855827861588) (lf 1677910037) (lf 1677910037)) (node (lf 34638576115739) (lf 8855446073854818779212) (lf 34638576115739) (lf 34638576115739)) (node (lf 1558295504352788506) (lf 8191183119025716002848) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3227907)) (node (node (lf 1319065) (lf 119858445107246) (lf 1319065) (lf 1319065)) (node (lf 11953832472922519257092) (lf 1130511269347491872) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15637979301) (lf 990896383437815856) (lf 15637979301) (lf 15637979301)) (lf 3440955))) (node (node (node (lf 1237127) (lf 3473791) (lf 1237127) (lf 1237127)) (node (lf 103915728511147) (lf 8265060173910305767468) (lf 103915728511147) (lf 103915728511147)) (node (lf 16040845521) (lf 6124994650483552600078) (lf 16040845521) (lf 16040845521)) (lf 16175194343)) (node (node (lf 2214731789) (lf 963865986829303854) (lf 2214731789) (lf 2214731789)) (node (lf 837768498751226002) (lf 963869282075836468) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 103367511432038939215151174) (lf 6789194535126662774806) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1144050661371723990)) (node (node (lf 14563877013) (lf 1080981567239487574) (lf 14563877013) (lf 14563877013)) (node (lf 4094124085) (lf 8855446079352376918102) (lf 4094124085) (lf 4094124085)) (node (lf 15101305037) (lf 999920074293493792) (lf 15101305037) (lf 15101305037)) (lf 3211535)) (node (node (lf 10773132748219717271556) (lf 112162668904506) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 15503777987) (lf 1130517867491098672) (lf 15503777987) (lf 15503777987)) (node (lf 1108016365787996358) (lf 8191246182614638837816) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3342663))) (node (node (node (lf 1384583) (lf 1089620) (lf 1384583) (lf 1384583)) (node (lf 26941189316623) (lf 8486484153190006341676) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750395977) (lf 8191102044336818536462) (lf 53331750395977) (lf 53331750395977)) (lf 16175194289)) (node (node (lf 7674638256168252850316) (lf 1080962875541815348) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9002857884217955877012) (lf 8486511179185817124916) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8191327264458147414166) (lf 990900779739562006) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16712016089)) (node (node (lf 14698373275) (lf 1035951068523839584) (lf 14698373275) (lf 14698373275)) (node (lf 8523341883) (lf 1130525561656688652) (lf 8523341883) (lf 8523341883)) (node (lf 1144037465621479638) (lf 6936768496512700645414) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3244315)) (node (node (lf 1035920284480454790) (lf 139651667968076) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14027399367) (lf 120958896332860) (lf 14027399367) (lf 14027399367)) (node (lf 16712081641) (lf 990910677894496316) (lf 16712081641) (lf 16712081641)) (lf 3440987)))) (node (node (node (node (lf 1138821) (lf 3457387) (lf 1138821) (lf 1138821)) (node (lf 15637749925) (lf 131956428636256) (lf 15637749925) (lf 15637749925)) (node (lf 14698504331) (lf 5903597691702104670220) (lf 14698504331) (lf 14698504331)) (node (lf 1941707) (lf 990910679236673616) (lf 1941707) (lf 1941707))) (node (node (lf 13624254603) (lf 16644104312) (lf 13624254603) (lf 13624254603)) (node (lf 1450033) (lf 8855355985369596788782) (lf 1450033) (lf 1450033)) (node (lf 132505178579089) (lf 7231862348601457147924) (lf 132505178579089) (lf 132505178579089)) (lf 2007251)) (node (node (lf 10268876947) (lf 1035940073407561804) (lf 10268876947) (lf 10268876947)) (node (lf 66524279119897) (lf 9372026955618059157562) (lf 66524279119897) (lf 66524279119897)) (node (lf 1008925627905540248) (lf 6789149504627947126816) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 17114718431)) (node (node (lf 990879889287708812) (lf 117659287601196) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1515681) (lf 1130525562596212762) (lf 1515681) (lf 1515681)) (node (lf 123709890961569) (lf 8191291208715307974694) (lf 123709890961569) (lf 123709890961569)) (lf 3211569))) (node (node (node (lf 303109) (lf 3219847) (lf 303109) (lf 303109)) (node (lf 12550758563) (lf 7896017206044386557996) (lf 12550758563) (lf 12550758563)) (node (lf 121509793800333) (lf 8191183108030599725068) (lf 121509793800333) (lf 121509793800333)) (lf 16175177933)) (node (node (lf 7527046280383705464964) (lf 1080958476085460999) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16174686353) (lf 8855446057362144362542) (lf 16174686353) (lf 16174686353)) (node (lf 1531272257522516036) (lf 8191048005539336503318) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 8523800679)) (node (node (lf 2214797333) (lf 126452897726548) (lf 2214797333) (lf 2214797333)) (node (lf 11584825526706189451290) (lf 1008926169741606996) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 121510733439179) (lf 990895282852429856) (lf 121510733439179) (lf 121510733439179)) (lf 3383707)) (node (node (lf 15100813465) (lf 136351119769646) (lf 15100813465) (lf 15100813465)) (node (lf 13758963909) (lf 972865487086747680) (lf 13758963909) (lf 13758963909)) (node (lf 134156258181284) (lf 8191291214212866113584) (lf 134156258181284) (lf 134156258181284)) (lf 3162431))) (node (node (node (lf 139271) (lf 11543814188) (lf 139271) (lf 139271)) (node (lf 130304007577765) (lf 981879282807242796) (lf 130304007577765) (lf 130304007577765)) (node (lf 13624729743) (lf 6493947546356924235790) (lf 13624729743) (lf 13624729743)) (lf 1958119)) (node (node (lf 5436088337) (lf 1080959577006932014) (lf 5436088337) (lf 5436088337)) (node (lf 31339638464533) (lf 1080962874132299828) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441748167) (lf 7674674279463350894614) (lf 119311441748167) (lf 119311441748167)) (lf 1693419988264484920)) (node (node (lf 7969822190145161576596) (lf 1144031961552699399) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12685107381) (lf 8855446081551400173658) (lf 12685107381) (lf 12685107381)) (node (lf 69825498701915) (lf 8191147092427720228900) (lf 69825498701915) (lf 69825498701915)) (lf 3178773)) (node (node (lf 12148056227) (lf 123157785346106) (lf 12148056227) (lf 12148056227)) (node (lf 1646665) (lf 882806688678707256) (lf 1646665) (lf 1646665)) (node (lf 1108016365720617126) (lf 8191327247407931654200) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3342673))) (node (node (node (lf 1384581) (lf 14362402902) (lf 1384581) (lf 1384581)) (node (lf 91277957943849737030778894) (lf 8855446056262632734764) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62128917192721) (lf 8191147080333092323342) (lf 62128917192721) (lf 62128917192721)) (lf 16175177905)) (node (node (lf 1812127763) (lf 963872583764852794) (lf 1812127763) (lf 1812127763)) (node (lf 3825623063) (lf 9372026952319524274228) (lf 3825623063) (lf 3825623063)) (node (lf 9076798001593970114710) (lf 8191327228716233981974) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9187586568371679461560)) (node (node (lf 10805797013) (lf 1144037459110920197) (lf 10805797013) (lf 10805797013)) (node (lf 12819325103) (lf 1130491477332590612) (lf 12819325103) (lf 12819325103)) (node (lf 53332689952801) (lf 8560081975002093977638) (lf 53332689952801) (lf 53332689952801)) (lf 3244321)) (node (node (lf 2751782949) (lf 15435874388) (lf 2751782949) (lf 2751782949)) (node (lf 14564270277) (lf 1130517868430622782) (lf 14564270277) (lf 14564270277)) (node (lf 16712016041) (lf 8191246185913173721150) (lf 16712016041) (lf 16712016041)) (lf 3375457)))) (node (node (node (node (lf 1138823) (lf 3441009) (lf 1138823) (lf 1138823)) (node (lf 8560118009301034123428) (lf 136354877866086) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12249124497688531386436) (lf 6493974566855176880140) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1958059) (lf 8560289163674697580624) (lf 1958059) (lf 1958059))) (node (node (lf 11476885643) (lf 17046757502) (lf 11476885643) (lf 11476885643)) (node (lf 91882494582086001678942224) (lf 1080959575597416494) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6107603027) (lf 990893083023835156) (lf 6107603027) (lf 6107603027)) (lf 2023603)) (node (node (lf 1237015) (lf 1080976069815566412) (lf 1237015) (lf 1237015)) (node (lf 16711622837) (lf 1080976068271833164) (lf 16711622837) (lf 16711622837)) (node (lf 1117015867454455960) (lf 7010555469509138186272) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 2089201)) (node (node (lf 990895282853150860) (lf 131952938975276) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 5033746499) (lf 1130500274231050272) (lf 5033746499) (lf 5033746499)) (node (lf 123709622460577) (lf 8560289140584953397286) (lf 123709622460577) (lf 123709622460577)) (lf 3424565))) (node (node (node (lf 1351813) (lf 3441021) (lf 1351813) (lf 1351813)) (node (lf 33538393350181) (lf 9371756731943835041836) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707854109071898132620) (lf 8560172032700990390284) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 15906480301)) (node (node (lf 11745239183) (lf 1144008872278605868) (lf 11745239183) (lf 11745239183)) (node (lf 3959857203) (lf 9371783757939645825076) (lf 3959857203) (lf 3959857203)) (node (lf 1761367) (lf 7969714098252183502870) (lf 1761367) (lf 1761367)) (lf 974951)) (node (node (lf 5972959257) (lf 136348502523988) (lf 5972959257) (lf 5972959257)) (node (lf 102816351084699) (lf 1117015860944044116) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245001371) (lf 7969849211738563002400) (lf 122610245001371) (lf 122610245001371)) (lf 3260681)) (node (node (lf 12013838499) (lf 12080283700) (lf 12013838499) (lf 12013838499)) (node (lf 12027736542807803314182) (lf 1130525562998865952) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1892455) (lf 7969840217733447778360) (lf 1892455) (lf 1892455)) (lf 3195205))) (node (node (node (lf 204817) (lf 11678048302) (lf 204817) (lf 204817)) (node (lf 6936768500368374268044) (lf 1144008871808499756) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040845455) (lf 7010483402019495477262) (lf 16040845455) (lf 16040845455)) (lf 1958063)) (node (node (lf 11879456911) (lf 1144009971319816199) (lf 11879456911) (lf 11879456911)) (node (lf 101716973740181) (lf 8486466143189543338036) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610110881943) (lf 8560117995003019984918) (lf 122610110881943) (lf 122610110881943)) (lf 16712130745)) (node (node (lf 1270046982567772170) (lf 1035947770123173978) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 12685107381) (lf 9371981940512506298464) (lf 12685107381) (lf 12685107381)) (node (lf 123710025195735) (lf 8191201135623248773156) (lf 123710025195735) (lf 123710025195735)) (lf 3293461)) (node (node (lf 6641602578041397330052) (lf 139650460008506) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7047028807) (lf 855787289937690684) (lf 7047028807) (lf 7047028807)) (node (lf 66528037642281) (lf 7969849227131725791292) (lf 66528037642281) (lf 66528037642281)) (lf 3424599))) (node (node (node (lf 1646737) (lf 15033475168) (lf 1646737) (lf 1646737)) (node (lf 105015240155279) (lf 6862999539014284247086) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027432137) (lf 8191291195521168441358) (lf 14027432137) (lf 14027432137)) (lf 132506789224625)) (node (node (lf 12013707411) (lf 1008908580172857402) (lf 12013707411) (lf 12013707411)) (node (lf 3825524759) (lf 1008908577555513402) (lf 3825524759) (lf 3825524759)) (node (lf 66526963769431) (lf 6494001596149522546714) (lf 66526963769431) (lf 66526963769431)) (lf 3113068)) (node (node (lf 10403094669) (lf 1117019160485757030) (lf 10403094669) (lf 10403094669)) (node (lf 139650796044462) (lf 1130525562193559572) (lf 139650796044462) (lf 139650796044462)) (node (lf 1585320401457250336) (lf 8191183122324250886182) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3178789)) (node (node (lf 3288670245) (lf 119861129461846) (lf 3288670245) (lf 3288670245)) (node (lf 15638143177) (lf 138003474792510) (lf 15638143177) (lf 15638143177)) (node (lf 909421) (lf 990910678028714046) (lf 909421) (lf 909421)) (lf 3514795))))) (node (node (node (node (node (lf 90119) (lf 3178857) (lf 90119) (lf 90119)) (node (lf 7046897705) (lf 139652339056726) (lf 7046897705) (lf 7046897705)) (node (lf 13758980291) (lf 138003474939984) (lf 13758980291) (lf 13758980291)) (node (lf 909387) (lf 8191327254005001420868) (lf 909387) (lf 909387))) (node (node (lf 1138699) (lf 15436144742) (lf 1138699) (lf 1138699)) (node (lf 105015105872015) (lf 8264952088618760306734) (lf 105015105872015) (lf 105015105872015)) (node (lf 16174948553) (lf 7969669061156398088212) (lf 16174948553) (lf 16174948553)) (lf 974899)) (node (node (lf 12013756563) (lf 1144016568389681159) (lf 12013756563) (lf 12013756563)) (node (lf 11437512781245633052694) (lf 9371909862027747311674) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 103971162662587912732344344) (lf 8191210137324945391642) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 2089087)) (node (node (lf 14832378005) (lf 1144050653720461432) (lf 14832378005) (lf 14832378005)) (node (lf 1564849) (lf 972859989528608790) (lf 1564849) (lf 1564849)) (node (lf 123710025179345) (lf 8560136018197622521894) (lf 123710025179345) (lf 123710025179345)) (lf 3162407))) (node (node (node (lf 1597579) (lf 3424627) (lf 1597579) (lf 1597579)) (node (lf 11745468587) (lf 6862972516317008347180) (lf 11745468587) (lf 11745468587)) (node (lf 121509793849485) (lf 7969741114352389636108) (lf 121509793849485) (lf 121509793849485)) (lf 1941613)) (node (node (lf 81000834017446539126980612) (lf 94566926155820) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702697) (lf 9150548926545760272430) (lf 11879702697) (lf 11879702697)) (node (lf 14430134467) (lf 8191210134026410508308) (lf 14430134467) (lf 14430134467)) (lf 2040053)) (node (node (lf 117657945956486) (lf 1144026464598868044) (lf 117657945956486) (lf 117657945956486)) (node (lf 1116994424494424216) (lf 8265123241897275113548) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1558297154224275530) (lf 7010591498306157215776) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 139654621692128)) (node (node (lf 158336117121040) (lf 112161863598126) (lf 158336117121040) (lf 158336117121040)) (node (lf 945866985711370435) (lf 855771896774901792) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 811043) (lf 990895283926171696) (lf 811043) (lf 811043)) (lf 3309881))) (node (node (node (lf 319495) (lf 3383707) (lf 319495) (lf 319495)) (node (lf 90673421238059478307651596) (lf 918828887621337132) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14966988999) (lf 8191327223218675843084) (lf 14966988999) (lf 14966988999)) (lf 8523735143)) (node (node (lf 2214731791) (lf 837765192095219719) (lf 2214731791) (lf 2214731791)) (node (lf 12148170899) (lf 8486421107193269551156) (lf 12148170899) (lf 12148170899)) (node (lf 52232775720983) (lf 7674593214670058078230) (lf 52232775720983) (lf 52232775720983)) (lf 17114783975)) (node (node (lf 14563877015) (lf 981902372551442439) (lf 14563877015) (lf 14563877015)) (node (lf 9224227823600260169882) (lf 8855419057754612645974) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956382669815962) (lf 8191291205416773091360) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3244301)) (node (node (lf 1351717) (lf 131953475846196) (lf 1351717) (lf 1351717)) (node (lf 14430052551) (lf 120957419937830) (lf 14430052551) (lf 14430052551)) (node (lf 128108608413863) (lf 990896383974686776) (lf 128108608413863) (lf 128108608413863)) (lf 3211591))) (node (node (node (lf 1106053) (lf 12483354682) (lf 1106053) (lf 1106053)) (node (lf 8707709976289488437388) (lf 9150548925446248644652) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1071978771065127054) (lf 7674593210272011567118) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 13577312605488510795824)) (node (node (lf 11879587985) (lf 981883683739484212) (lf 11879587985) (lf 11879587985)) (node (lf 9002857885867424759972) (lf 8486484157588052852788) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609976533143) (lf 990896381692985366) (lf 122609976533143) (lf 122609976533143)) (lf 16712114361)) (node (node (lf 14698111123) (lf 1144034161046044762) (lf 14698111123) (lf 14698111123)) (node (lf 12685058221) (lf 1130491476795719692) (lf 12685058221) (lf 12685058221)) (node (lf 140202699612375) (lf 8191327236412815376420) (lf 140202699612375) (lf 140202699612375)) (lf 3326231)) (node (node (lf 88859811084653856798556166) (lf 126457528238156) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047094345) (lf 1130517868296405052) (lf 7047094345) (lf 7047094345)) (node (lf 136905372803303) (lf 7969930291925018607676) (lf 136905372803303) (lf 136905372803303)) (lf 3293529)))) (node (node (node (node (lf 548875) (lf 3342697) (lf 548875) (lf 548875)) (node (lf 15637749927) (lf 136354072559706) (lf 15637749927) (lf 15637749927)) (node (lf 1794251) (lf 1130525566756962392) (lf 1794251) (lf 1794251)) (node (lf 13355938164704931299370) (lf 8560226107782356140102) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 9597722763) (lf 16107233392) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959783715651726) (lf 918829987132964910) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 123709085556937) (lf 7010483405318030360596) (lf 123709085556937) (lf 123709085556937)) (lf 1666396739890462770)) (node (node (lf 10182836929063844724740) (lf 981896877879017548) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8120639541) (lf 8855446063959214129210) (lf 8120639541) (lf 8120639541)) (node (lf 136903762043081) (lf 6125057710773940551712) (lf 136903762043081) (lf 136903762043081)) (lf 1720444884026638398)) (node (node (lf 14832607381) (lf 102266124582956) (lf 14832607381) (lf 14832607381)) (node (lf 1548465) (lf 846761398985261082) (lf 1548465) (lf 1548465)) (node (lf 15101321377) (lf 8560145025396877279270) (lf 15101321377) (lf 15101321377)) (lf 3408175))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452195) (lf 9371729710346070769708) (lf 11745452195) (lf 11745452195)) (node (lf 121510062301325) (lf 8191147079233580695564) (lf 121510062301325) (lf 121510062301325)) (lf 893005)) (node (node (lf 11611021453) (lf 1035922481221517356) (lf 11611021453) (lf 11611021453)) (node (lf 11879686289) (lf 8855419035764380090414) (lf 11879686289) (lf 11879686289)) (node (lf 981902380672499858) (lf 8191327227616722354196) (lf 981902380672499858) (lf 981902380672499858)) (lf 8121147495)) (node (node (lf 2214797335) (lf 123154228576340) (lf 2214797335) (lf 2214797335)) (node (lf 11584834534455804051498) (lf 9371954907919625748556) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 122610379350227) (lf 7010609512704666730528) (lf 122610379350227) (lf 122610379350227)) (lf 3260675)) (node (node (lf 15100813465) (lf 123156980039726) (lf 15100813465) (lf 15100813465)) (node (lf 11953868501719538221060) (lf 891800693793931296) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15906414757) (lf 8191210149419573297200) (lf 15906414757) (lf 15906414757)) (lf 3473723))) (node (node (node (lf 1368199) (lf 3506559) (lf 1368199) (lf 1368199)) (node (lf 97318390292621) (lf 8486421102795223040044) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966988943) (lf 7305586271203111387150) (lf 14966988943) (lf 14966988943)) (lf 1974511)) (node (node (lf 3288473613) (lf 981880385204600878) (lf 3288473613) (lf 3288473613)) (node (lf 1482805) (lf 981883680853753908) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 6936768487716607623190) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2039929)) (node (node (lf 12416458905) (lf 1080981567373705302) (lf 12416458905) (lf 12416458905)) (node (lf 4094124077) (lf 9371954913417183887446) (lf 4094124077) (lf 4094124077)) (node (lf 123160135155916) (lf 1044956070567280672) (lf 123160135155916) (lf 123160135155916)) (lf 3244303)) (node (node (lf 11342749859) (lf 12482936890) (lf 11342749859) (lf 11342749859)) (node (lf 127008023044291) (lf 972874283179769904) (lf 127008023044291) (lf 127008023044291)) (node (lf 1108016365787996326) (lf 7969930289725995352120) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3457357))) (node (node (node (lf 1646727) (lf 1106004) (lf 1646727) (lf 1646727)) (node (lf 34637904994319) (lf 8855419034664868462636) (lf 34637904994319) (lf 34637904994319)) (node (lf 62127843418185) (lf 6936768483318561112078) (lf 62127843418185) (lf 62127843418185)) (lf 132507191877809)) (node (node (lf 1204243) (lf 1144013270325116980) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424645268) (lf 8855446060660679245876) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571222) (lf 8191246163922941165590) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16712016057)) (node (node (lf 120409073868947) (lf 1035951068658057312) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823216705583) (lf 720654012348891150) (lf 69823216705583) (lf 69823216705583)) (node (lf 1843297) (lf 7969786164642314584102) (lf 1843297) (lf 1843297)) (lf 3277083)) (node (node (lf 1035923583082487942) (lf 14362001492) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14564270279) (lf 999902478013808700) (lf 14564270279) (lf 14564270279)) (node (lf 16175145161) (lf 8191327249606954909756) (lf 16175145161) (lf 16175145161)) (lf 3490139)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 12416589993) (lf 136354475212896) (lf 12416589993) (lf 12416589993)) (node (lf 1679437) (lf 6493893502061884063756) (lf 1679437) (lf 1679437)) (node (lf 1941675) (lf 8560262142076933308496) (lf 1941675) (lf 1941675))) (node (node (lf 10403045515) (lf 17046683653) (lf 10403045515) (lf 10403045515)) (node (lf 62125695688749) (lf 9371864819434403758126) (lf 62125695688749) (lf 62125695688749)) (node (lf 8855446076609772716176) (lf 990882087907393556) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 2007219)) (node (node (lf 12147925139) (lf 1035940073541779532) (lf 12147925139) (lf 12147925139)) (node (lf 11511308765289616048152) (lf 981896874993287244) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1117015867454570648) (lf 7010510433512864399392) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 17114718399)) (node (node (lf 990895282853200020) (lf 119858310889516) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 1450145) (lf 1130493677161185312) (lf 1450145) (lf 1450145)) (node (lf 15101305041) (lf 990910676418101286) (lf 15101305041) (lf 15101305041)) (lf 3244337))) (node (node (node (lf 565253) (lf 3375485) (lf 565253) (lf 565253)) (node (lf 12550758539) (lf 8043591158634331406380) (lf 12550758539) (lf 12550758539)) (node (lf 130306960629901) (lf 8191201122429109239820) (lf 130306960629901) (lf 130306960629901)) (lf 16175177901)) (node (node (lf 1215980696489771014) (lf 1080958477629521964) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 8855234388183685070992) (lf 9371954891426951331886) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1531272257522515988) (lf 6125039690877872898070) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 8523800663)) (node (node (lf 3825410069) (lf 131950321729620) (lf 3825410069) (lf 3825410069)) (node (lf 11584834533905444192282) (lf 1080983764853276756) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 121510733439131) (lf 8191201133424225517600) (lf 121510733439131) (lf 121510733439131)) (lf 3178761)) (node (node (lf 2617548835) (lf 139649654702126) (lf 2617548835) (lf 2617548835)) (node (lf 918844288368394372) (lf 1130522264463933472) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 129757942939812) (lf 990910677089189936) (lf 129757942939812) (lf 129757942939812)) (lf 3350935))) (node (node (node (lf 204807) (lf 11543085063) (lf 204807) (lf 204807)) (node (lf 130304812916909) (lf 1008900880974118956) (lf 130304812916909) (lf 130304812916909)) (node (lf 14966939791) (lf 7010456380421731205134) (lf 14966939791) (lf 14966939791)) (lf 16040911023)) (node (node (lf 5436219409) (lf 1116988374025961518) (lf 5436219409) (lf 5436219409)) (node (lf 33538661720085) (lf 1116991671688134708) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441748119) (lf 7969822184643240591382) (lf 119311441748119) (lf 119311441748119)) (lf 1693419988264353848)) (node (node (lf 1269787) (lf 1144031962157006934) (lf 1269787) (lf 1269787)) (node (lf 12685107373) (lf 9371954915616207143002) (lf 12685107373) (lf 12685107373)) (node (lf 69825498701911) (lf 7969822192339821985828) (lf 69825498701911) (lf 69825498701911)) (lf 3195157)) (node (node (lf 11611218085) (lf 126456320278586) (lf 11611218085) (lf 11611218085)) (node (lf 4899528773) (lf 1130517868027969592) (lf 4899528773) (lf 4899528773)) (node (lf 1908841) (lf 999920075904106552) (lf 1908841) (lf 1908841)) (lf 3375445))) (node (node (node (lf 1646725) (lf 14630821978) (lf 1646725) (lf 1646725)) (node (lf 97318524510375) (lf 9371954890327439704108) (lf 97318524510375) (lf 97318524510375)) (node (lf 12396644407632368042000) (lf 7010609502809062080526) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 132507057660081)) (node (node (lf 5570256915) (lf 981886982274367546) (lf 5570256915) (lf 5570256915)) (node (lf 4228325415) (lf 918836584202731578) (lf 4228325415) (lf 4228325415)) (node (lf 1777753) (lf 999920073622405142) (lf 1777753) (lf 1777753)) (lf 2089211)) (node (node (lf 10805797005) (lf 1144037459580928096) (lf 10805797005) (lf 10805797005)) (node (lf 17114325179) (lf 846758100450377748) (lf 17114325179) (lf 17114325179)) (node (lf 53332287299617) (lf 6936804525309719674918) (lf 53332287299617) (lf 53332287299617)) (lf 3277089)) (node (node (lf 3288670247) (lf 16107044948) (lf 3288670247) (lf 3288670247)) (node (lf 15638012101) (lf 972881979761164350) (lf 15638012101) (lf 15638012101)) (node (lf 136905372803273) (lf 7969930293024530235454) (lf 136905372803273) (lf 136905372803273)) (lf 3408225)))) (node (node (node (node (lf 1204359) (lf 3457393) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 139653412798566) (lf 1400875) (lf 1400875)) (node (lf 12249124497688531386380) (lf 7674566187574735667212) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2056395) (lf 999920078051590232) (lf 2056395) (lf 2056395))) (node (node (lf 13624369291) (lf 783720902088310828) (lf 13624369291) (lf 13624369291)) (node (lf 11216124826914795094032) (lf 1116988373153251374) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6107619411) (lf 990895282047123476) (lf 6107619411) (lf 6107619411)) (lf 2056403)) (node (node (lf 5838659603) (lf 1117004866700378188) (lf 5838659603) (lf 5838659603)) (node (lf 136901614280873) (lf 8265105227498765598796) (lf 136901614280873) (lf 136901614280873)) (node (lf 1794139) (lf 7674638256163890004000) (lf 1794139) (lf 1794139)) (lf 2089185)) (node (node (lf 1318945) (lf 136350985551916) (lf 1318945) (lf 1318945)) (node (lf 13356277955) (lf 828750299010629664) (lf 13356277955) (lf 13356277955)) (node (lf 15101272225) (lf 6936804530807277813808) (lf 15101272225) (lf 15101272225)) (lf 3408183))) (node (node (node (lf 1613957) (lf 3473789) (lf 1613957) (lf 1613957)) (node (lf 26941055082509) (lf 7527109346167288709164) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854107422429315212) (lf 990900779068473356) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1957999)) (node (node (lf 11745222795) (lf 1144008871808172039) (lf 11745222795) (lf 11745222795)) (node (lf 483379) (lf 918833285667848244) (lf 483379) (lf 483379)) (node (lf 52232775721043) (lf 990879889018322966) (lf 52232775721043) (lf 52232775721043)) (lf 974935)) (node (node (lf 5973155865) (lf 139646903238740) (lf 5973155865) (lf 5973155865)) (node (lf 9224227824150620029098) (lf 1144037459110920276) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956933029675210) (lf 990896382364074016) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3293449)) (node (node (lf 11476983971) (lf 117659824472116) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821732469624815622) (lf 1130531060557086752) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731273252903) (lf 990895284463042616) (lf 57731273252903) (lf 57731273252903)) (lf 3227973))) (node (node (node (lf 335889) (lf 12080685108) (lf 335889) (lf 335889)) (node (lf 8707709976289488486564) (lf 8043744281021662281772) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1071978771065159878) (lf 7674566188674247294990) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 1974385)) (node (node (lf 14026940559) (lf 837768495663366196) (lf 14026940559) (lf 14026940559)) (node (lf 99517816152213) (lf 8855401024664405458996) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804250415303) (lf 7305757412386998288406) (lf 135804250415303) (lf 135804250415303)) (lf 136905775456473)) (node (node (lf 1270064574753816586) (lf 1080983766262743130) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 12685107373) (lf 9372026976508780085344) (lf 12685107373) (lf 12685107373)) (node (lf 15101321435) (lf 990896382632509476) (lf 15101321435) (lf 15101321435)) (lf 3326229)) (node (node (lf 1368103) (lf 13690896460) (lf 1368103) (lf 1368103)) (node (lf 5436416069) (lf 1130507972691607612) (lf 5436416069) (lf 5436416069)) (node (lf 13282160193960348811304) (lf 990896384243122236) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3178841))) (node (node (node (lf 1384601) (lf 15033491552) (lf 1384601) (lf 1384601)) (node (lf 131403519221903) (lf 7527082325669036064814) (lf 131403519221903) (lf 131403519221903)) (node (lf 15101206733) (lf 990910674807488526) (lf 15101206733) (lf 15101206733)) (lf 16174948529)) (node (node (lf 14161191059) (lf 1080966174076698682) (lf 14161191059) (lf 14161191059)) (node (lf 4228276247) (lf 8043744288718243676218) (lf 4228276247) (lf 4228276247)) (node (lf 66526963769429) (lf 7010510430214329516058) (lf 66526963769429) (lf 66526963769429)) (lf 25502253116)) (node (node (lf 14832328853) (lf 1144040758115811430) (lf 14832328853) (lf 14832328853)) (node (lf 12819341489) (lf 1130491477466808342) (lf 12819341489) (lf 12819341489)) (node (lf 12986944728738332016672) (lf 8560118003799113007142) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3195173)) (node (node (lf 3825541157) (lf 123159664394326) (lf 3825541157) (lf 3825541157)) (node (lf 8560262142083443769540) (lf 1130525565012131902) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 893027) (lf 8191327250706466537534) (lf 893027) (lf 893027)) (lf 3359079))))) (node (node (node (node (node (lf 155655) (lf 3211625) (lf 155655) (lf 155655)) (node (lf 11342766245) (lf 123159932829786) (lf 11342766245) (lf 11342766245)) (node (lf 14698520779) (lf 1130525566220091472) (lf 14698520779) (lf 14698520779)) (node (lf 909355) (lf 8560262135479863541828) (lf 909355) (lf 909355))) (node (node (lf 1006739467) (lf 16107044869) (lf 1006739467) (lf 1006739467)) (node (lf 7010555477762724118670) (lf 8486313017503677579310) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16175079633) (lf 8191029990041315360788) (lf 16175079633) (lf 16175079633)) (lf 811091)) (node (node (lf 14161240211) (lf 112159112200268) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544167936022) (lf 8265123232001670463546) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 103972048137830297584074776) (lf 8191246166121964421146) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 1720444884563640414)) (node (node (lf 14832377997) (lf 1144050653854679160) (lf 14832377997) (lf 14832377997)) (node (lf 1564833) (lf 120956346195990) (lf 1564833) (lf 1564833)) (node (lf 15101321433) (lf 7674701309857208188966) (lf 15101321433) (lf 15101321433)) (lf 3309863))) (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (node (lf 11611234467) (lf 7895990184446622285868) (lf 11611234467) (lf 11611234467)) (node (lf 121510062301381) (lf 990883186882166796) (lf 121510062301381) (lf 121510062301381)) (lf 925805)) (node (node (lf 9887797121270329483268) (lf 981879285692973100) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11879702673) (lf 9371909855430677545006) (lf 11879702673) (lf 11879702673)) (node (lf 14430134419) (lf 8191246162823429537812) (lf 14430134419) (lf 14430134419)) (lf 16712114357)) (node (node (lf 117657878806662) (lf 117656670355540) (lf 117657878806662) (lf 117657878806662)) (node (lf 1531963) (lf 8855419052257054507084) (lf 1531963) (lf 1531963)) (node (lf 1558297154224275482) (lf 7674674284960909033504) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3162371)) (node (node (lf 1297089471455625232) (lf 11677630510) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1613893) (lf 1130507970812559392) (lf 1613893) (lf 1613893)) (node (lf 15906709701) (lf 8191201142220318539824) (lf 15906709701) (lf 15906709701)) (lf 3359035))) (node (node (node (lf 581639) (lf 3408255) (lf 581639) (lf 581639)) (node (lf 90673421238057828838834188) (lf 7896125292435443646508) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16040730823) (lf 999920072951316492) (lf 16040730823) (lf 16040730823)) (lf 7449927727)) (node (node (lf 3288473615) (lf 95666437783598) (lf 3288473615) (lf 3288473615)) (node (lf 12550824099) (lf 8855355988668131672116) (lf 12550824099) (lf 12550824099)) (node (lf 48934106488855) (lf 990883187553255446) (lf 48934106488855) (lf 48934106488855)) (lf 17114783959)) (node (node (lf 10805780629) (lf 1008923973335646294) (lf 10805780629) (lf 10805780629)) (node (lf 1548349) (lf 9371927891819419615318) (lf 1548349) (lf 1548349)) (node (lf 15101305051) (lf 990910676015448096) (lf 15101305051) (lf 15101305051)) (lf 3260685)) (node (node (lf 88253503491431971867082756) (lf 136351522422836) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15503794375) (lf 1130525563401519142) (lf 15503794375) (lf 15503794375)) (node (lf 131407143297191) (lf 8191210153817619808312) (lf 131407143297191) (lf 131407143297191)) (lf 3260743))) (node (node (node (lf 1187975) (lf 13691314252) (lf 1187975) (lf 1187975)) (node (lf 1433647) (lf 9371909854331165917228) (lf 1433647) (lf 1433647)) (node (lf 1071978770662473870) (lf 7969741115451901263886) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 13577312604388730732592)) (node (node (lf 14027071633) (lf 1008905279020367879) (lf 14027071633) (lf 14027071633)) (node (lf 9002857885867424759956) (lf 8855419039062914973748) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116066455) (lf 8191210135125922136086) (lf 135804116066455) (lf 135804116066455)) (lf 136905641238745)) (node (node (lf 12550627467) (lf 1144034160575987719) (lf 12550627467) (lf 12550627467)) (node (lf 1564735) (lf 846753702403866636) (lf 1564735) (lf 1564735)) (node (lf 17114587355) (lf 999920074561929252) (lf 17114587355) (lf 17114587355)) (lf 3162395)) (node (node (lf 127005338427555) (lf 131955086458956) (lf 127005338427555) (lf 127005338427555)) (node (lf 7047159881) (lf 972880880249536572) (lf 7047159881) (lf 7047159881)) (node (lf 132506789404873) (lf 990906279847919676) (lf 132506789404873) (lf 132506789404873)) (lf 3359067)))) (node (node (node (node (lf 286739) (lf 3359083) (lf 286739) (lf 286739)) (node (lf 11879653541) (lf 139652607492186) (lf 11879653541) (lf 11879653541)) (node (lf 1663115) (lf 138003609256030) (lf 1663115) (lf 1663115)) (node (lf 1958125) (lf 8191327255104513048646) (lf 1958125) (lf 1958125))) (node (node (lf 10403029131) (lf 16643981317) (lf 10403029131) (lf 10403029131)) (node (lf 8781505959783715618958) (lf 8043699246124900122670) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 132505178579145) (lf 7969714097152671875092) (lf 132505178579145) (lf 132505178579145)) (lf 2023669)) (node (node (lf 10182981044251920580612) (lf 1008918475643289676) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 8120639529) (lf 9371954898024021098554) (lf 8120639529) (lf 8120639529)) (node (lf 136903762043033) (lf 8191093047033168429088) (lf 136903762043033) (lf 136903762043033)) (lf 14093884494345342271550)) (node (node (lf 14832607373) (lf 112161729380396) (lf 14832607373) (lf 14832607373)) (node (lf 1548449) (lf 1130517866014703642) (lf 1548449) (lf 1548449)) (node (lf 123709890961617) (lf 8191237165519779430438) (lf 123709890961617) (lf 123709890961617)) (lf 3457327))) (node (node (node (lf 106501) (lf 3449251) (lf 106501) (lf 106501)) (node (lf 12550791339) (lf 7527082324569524437036) (lf 12550791339) (lf 12550791339)) (node (lf 130306155323533) (lf 7231952416195958210572) (lf 130306155323533) (lf 130306155323533)) (lf 892973)) (node (node (lf 13758505101) (lf 1035922479140667399) (lf 13758505101) (lf 13758505101)) (node (lf 16174686381) (lf 9371927869829187059758) (lf 16174686381) (lf 16174686381)) (node (lf 48933972369429) (lf 999920073488187412) (lf 48933972369429) (lf 48933972369429)) (lf 8121147479)) (node (node (lf 3825410071) (lf 123154362794068) (lf 3825410071) (lf 3825410071)) (node (lf 11584834534455804051482) (lf 9372026965513663807564) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 122610379350219) (lf 7674692299359418548256) (lf 122610379350219) (lf 122610379350219)) (lf 3416479)) (node (node (lf 1319057) (lf 126455514972206) (lf 1319057) (lf 1319057)) (node (lf 13490495683) (lf 936836690067718176) (lf 13490495683) (lf 13490495683)) (node (lf 16443285669) (lf 7969930285327948841008) (lf 16443285669) (lf 16443285669)) (lf 3522875))) (node (node (node (lf 1630343) (lf 3539327) (lf 1630343) (lf 1630343)) (node (lf 95119232770189) (lf 8855355984270085161004) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040730767) (lf 8191029986742780477454) (lf 16040730767) (lf 16040730767)) (lf 16175194287)) (node (node (lf 5435957261) (lf 1008901982968873006) (lf 5435957261) (lf 5435957261)) (node (lf 33538930286629) (lf 1008905279020630068) (lf 33538930286629) (lf 33538930286629)) (node (lf 103367511405016791359471638) (lf 7969786155846221561878) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 66527500640313)) (node (node (lf 14563942553) (lf 1117010364392734806) (lf 14563942553) (lf 14563942553)) (node (lf 4094074925) (lf 9372062999808240975958) (lf 4094074925) (lf 4094074925)) (node (lf 1826911) (lf 8560289137286418513952) (lf 1826911) (lf 1826911)) (lf 3293455)) (node (node (lf 99517413499043) (lf 117660227125306) (lf 99517413499043) (lf 99517413499043)) (node (lf 15503909063) (lf 1130525564072607792) (lf 15503909063) (lf 15503909063)) (node (lf 1071984270166769830) (lf 8191291218610912624696) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3244369))) (node (node (node (lf 1187973) (lf 14362386518) (lf 1187973) (lf 1187973)) (node (lf 34637770711055) (lf 9371927868729675431980) (lf 34637770711055) (lf 34637770711055)) (node (lf 62128917192781) (lf 7674638246268285353998) (lf 62128917192781) (lf 62128917192781)) (lf 16175177961)) (node (node (lf 1543675923) (lf 1144013269854748679) (lf 1543675923) (lf 1543675923)) (node (lf 4228325427) (lf 9371954894725486215220) (lf 4228325427) (lf 4228325427)) (node (lf 9076770979996205891734) (lf 8191291199919214952470) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 16711884985)) (node (node (lf 120409073868939) (lf 1080987064797626464) (lf 120409073868939) (lf 120409073868939)) (node (lf 8523341871) (lf 846754801915494414) (lf 8523341871) (lf 8523341871)) (node (lf 53332690018385) (lf 990888686185218086) (lf 53332690018385) (lf 53332690018385)) (lf 3178785)) (node (node (lf 1035923583015338118) (lf 14630469716) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638012103) (lf 1130525564877914172) (lf 15638012103) (lf 15638012103)) (node (lf 16175145129) (lf 999920076172542012) (lf 16175145129) (lf 16175145129)) (lf 3162463)))) (node (node (node (node (lf 1335429) (lf 3375473) (lf 1335429) (lf 1335429)) (node (lf 15637815465) (lf 139653010145376) (lf 15637815465) (lf 15637815465)) (node (lf 44535388921869) (lf 7969669056758351577100) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056431) (lf 999920077514719312) (lf 2056431) (lf 2056431))) (node (node (lf 11476787339) (lf 17046741118) (lf 11476787339) (lf 11476787339)) (node (lf 62125695688721) (lf 963865983540953134) (lf 62125695688721) (lf 62125695688721)) (node (lf 1728595) (lf 8191102047635353419796) (lf 1728595) (lf 1728595)) (lf 2056439)) (node (node (lf 12147957909) (lf 1080976069681348684) (lf 12147957909) (lf 12147957909)) (node (lf 12416622761) (lf 1008918473160163404) (lf 12416622761) (lf 12416622761)) (node (lf 1117012018962432152) (lf 8191102054232423186464) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 9408965512754617893054)) (node (node (lf 990895282853200012) (lf 123156845821996) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 855787295642878112) (lf 1130494776672829472) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 15101304993) (lf 8191327237512327004198) (lf 15101304993) (lf 15101304993)) (lf 3260721))) (node (node (node (lf 1155205) (lf 3391869) (lf 1155205) (lf 1155205)) (node (lf 6862972516324592599178) (lf 8486313016404165951532) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854109071898132676) (lf 8191210129628363997196) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1941709)) (node (node (lf 9961448974183116652550) (lf 1116987274514333740) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1466419) (lf 8855473078959908634670) (lf 1466419) (lf 1466419)) (node (lf 1531270608053633044) (lf 6789122477532624715798) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 1040503)) (node (node (lf 5972893717) (lf 131950455947348) (lf 5972893717) (lf 5972893717)) (node (lf 103916399648923) (lf 1035951066443415636) (lf 103916399648923) (lf 103916399648923)) (node (lf 121510733373595) (lf 7231979448788838760480) (lf 121510733373595) (lf 121510733373595)) (lf 3211529)) (node (node (lf 11208532131) (lf 102266661453876) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 120957017284640) (lf 1630279) (lf 1630279)) (node (lf 134155989450916) (lf 8191327243009885143088) (lf 134155989450916) (lf 134155989450916)) (lf 3547567))) (node (node (node (lf 335879) (lf 11678031918) (lf 335879) (lf 335879)) (node (lf 130304007577741) (lf 1080958476085788716) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966907023) (lf 6125039686479826386958) (lf 14966907023) (lf 14966907023)) (lf 2089199)) (node (node (lf 9731956877) (lf 1116988374160179246) (lf 9731956877) (lf 9731956877)) (node (lf 11363464596172608782372) (lf 8043744285419708792884) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 122610110881991) (lf 990893083158052886) (lf 122610110881991) (lf 122610110881991)) (lf 1693419987324829752)) (node (node (lf 50031738707987) (lf 1008926172224684122) (lf 50031738707987) (lf 50031738707987)) (node (lf 1548475) (lf 9372026973210245202010) (lf 1548475) (lf 1548475)) (node (lf 69825364451415) (lf 990893084097576996) (lf 69825364451415) (lf 69825364451415)) (lf 3227925)) (node (node (lf 12148088997) (lf 131953878499386) (lf 12148088997) (lf 12148088997)) (node (lf 5436416071) (lf 120958627897400) (lf 5436416071) (lf 5436416071)) (node (lf 66528037642343) (lf 8560289150480558047288) (lf 66528037642343) (lf 66528037642343)) (lf 3424597))) (node (node (node (lf 1253521) (lf 14630469639) (lf 1253521) (lf 1253521)) (node (lf 97318524510351) (lf 9372026947921477763116) (lf 97318524510351) (lf 97318524510351)) (node (lf 12396716465226405969936) (lf 990896381156114446) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 16175145169)) (node (node (lf 10134659219) (lf 1008908580038639674) (lf 10134659219) (lf 10134659219)) (node (lf 4228325399) (lf 8265060181606887161914) (lf 4228325399) (lf 4228325399)) (node (lf 53332287348821) (lf 8560289131788860375062) (lf 53332287348821) (lf 53332287348821)) (lf 2056411)) (node (node (lf 12684894363) (lf 1144037459110920199) (lf 12684894363) (lf 12684894363)) (node (lf 17114325167) (lf 1130507970007253012) (lf 17114325167) (lf 17114325167)) (node (lf 1585320401457315920) (lf 7674674288259443916838) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3293473)) (node (node (lf 3825541159) (lf 16643981396) (lf 3825541159) (lf 3825541159)) (node (lf 14564335817) (lf 1130522266477199422) (lf 14564335817) (lf 14564335817)) (node (lf 136905372803241) (lf 990906279982137406) (lf 136905372803241) (lf 136905372803241)) (lf 3440993)))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (node (lf 3154485291) (lf 136355548954736) (lf 3154485291) (lf 3154485291)) (node (lf 114912724082885) (lf 990879888347234316) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056363) (lf 1044956074325377112) (lf 2056363) (lf 2056363))) (node (node (lf 1155085) (lf 810742499852582956) (lf 1155085) (lf 1155085)) (node (lf 11216124826914660876304) (lf 1144009971320127534) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 6107586627) (lf 8191201126827155750932) (lf 6107586627) (lf 6107586627)) (lf 2056371)) (node (node (lf 10256777027746147745798) (lf 1117004866834595916) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 136901614280857) (lf 8486466156383682871372) (lf 136901614280857) (lf 136901614280857)) (node (lf 52232909905947) (lf 7969786161343779700768) (lf 52232909905947) (lf 52232909905947)) (lf 2040049)) (node (node (lf 158331889188880) (lf 139649520484396) (lf 158331889188880) (lf 158331889188880)) (node (lf 13624713411) (lf 1130504672277626912) (lf 13624713411) (lf 13624713411)) (node (lf 8302034753247350751392) (lf 7969822198936891752496) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3424567))) (node (node (node (lf 1105927) (lf 3506557) (lf 1105927) (lf 1105927)) (node (lf 33538393350157) (lf 837764094328520748) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027415751) (lf 990906276626694156) (lf 14027415751) (lf 14027415751)) (lf 7584211047)) (node (node (lf 783705509597364358) (lf 810743599364210734) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 417827) (lf 7896125296833490157620) (lf 417827) (lf 417827)) (node (lf 48934106587207) (lf 8191075027137100775446) (lf 48934106587207) (lf 48934106587207)) (lf 17114800375)) (node (node (lf 10268893333) (lf 139647037456468) (lf 10268893333) (lf 10268893333)) (node (lf 9224227824150620029082) (lf 1144050653250650196) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675162) (lf 8191210140623480274976) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326217)) (node (node (lf 12013854883) (lf 119858847760436) (lf 12013854883) (lf 12013854883)) (node (lf 12027736550504451858438) (lf 846766896543399972) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 108203214782563847118798918) (lf 8191201146618365050936) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3293509))) (node (node (node (lf 598033) (lf 12080701492) (lf 598033) (lf 598033)) (node (lf 8707655931444491223180) (lf 8265105209906579554348) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 999913480043151502) (lf 8191075022739054264334) (lf 999913480043151502) (lf 999913480043151502)) (lf 62129454063665)) (node (node (lf 10805715085) (lf 918833288956182580) (lf 10805715085) (lf 10805715085)) (node (lf 101716973625493) (lf 9150548929844295155764) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441649815) (lf 7969840199041750106134) (lf 119311441649815) (lf 119311441649815)) (lf 136905775456441)) (node (node (lf 1270064576834265106) (lf 1080983766396960858) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 12685058221) (lf 9372063005305799114848) (lf 12685058221) (lf 12685058221)) (node (lf 15101321431) (lf 8191210142822503530532) (lf 15101321431) (lf 15101321431)) (lf 3162391)) (node (node (lf 6912548903) (lf 117661435084876) (lf 6912548903) (lf 6912548903)) (node (lf 5973286981) (lf 882808887701962812) (lf 5973286981) (lf 5973286981)) (node (lf 13282196222757367775272) (lf 8191210156016643063868) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3211609))) (node (node (node (lf 1646745) (lf 15435874309) (lf 1646745) (lf 1646745)) (node (lf 105015105904807) (lf 810743596075876398) (lf 105015105904807) (lf 105015105904807)) (node (lf 16174948557) (lf 999920073085534222) (lf 16174948557) (lf 16174948557)) (lf 8892402629997261095088)) (node (node (lf 10403111059) (lf 1116994971095728186) (lf 10403111059) (lf 10403111059)) (node (lf 3422871575) (lf 8265105217603160948794) (lf 3422871575) (lf 3422871575)) (node (lf 66526426865737) (lf 8191102050933888303130) (lf 66526426865737) (lf 66526426865737)) (lf 3113020)) (node (node (lf 14832328845) (lf 1144040758250029158) (lf 14832328845) (lf 14832328845)) (node (lf 1564861) (lf 846759199962005526) (lf 1564861) (lf 1564861)) (node (lf 1585320401054597152) (lf 7010609516003201613862) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3227941)) (node (node (lf 7046766629) (lf 126458199326806) (lf 7046766629) (lf 7046766629)) (node (lf 1663051) (lf 1130525565414785092) (lf 1663051) (lf 1663051)) (node (lf 893003) (lf 999920076306759742) (lf 893003) (lf 893003)) (lf 3408231))))) (node (node (node (node (node (lf 286727) (lf 3260777) (lf 286727) (lf 286727)) (node (lf 11879653543) (lf 126458467762266) (lf 11879653543) (lf 11879653543)) (node (lf 13758980235) (lf 120960775381080) (lf 13758980235) (lf 13758980235)) (node (lf 811083) (lf 999920076709412932) (lf 811083) (lf 811083))) (node (node (lf 1812045835) (lf 16107217008) (lf 1812045835) (lf 1812045835)) (node (lf 8781505959783715651750) (lf 8855247898978539700270) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101206673) (lf 8191048004439824875540) (lf 15101206673) (lf 15101206673)) (lf 811059)) (node (node (lf 7748434236364146507923) (lf 963882479369502796) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 9371927876426256826426) (lf 1515577) (lf 1515577)) (node (lf 136904298930391) (lf 8191291202118238208026) (lf 136904298930391) (lf 136904298930391)) (lf 1720444884563640382)) (node (node (lf 14832607393) (lf 95669054717996) (lf 14832607393) (lf 14832607393)) (node (lf 12685090993) (lf 1130525562327777302) (lf 12685090993) (lf 12685090993)) (node (lf 123710025179297) (lf 990896382766727206) (lf 123710025179297) (lf 123710025179297)) (lf 3326247))) (node (node (node (lf 1597587) (lf 3375481) (lf 1597587) (lf 1597587)) (node (lf 12550774955) (lf 8264925065921484406828) (lf 12550774955) (lf 12550774955)) (node (lf 130306155323589) (lf 8191102043237306908684) (lf 130306155323589) (lf 130306155323589)) (lf 7584194637)) (node (node (lf 11610988683) (lf 981879285827190828) (lf 11610988683) (lf 11610988683)) (node (lf 16174686383) (lf 8265123225404600696878) (lf 16174686383) (lf 16174686383)) (node (lf 14698569923) (lf 8191291198819703324692) (lf 14698569923) (lf 14698569923)) (lf 2007221)) (node (node (lf 1253401) (lf 117656804573268) (lf 1253401) (lf 1253401)) (node (lf 34638710399003) (lf 8486511192379956658252) (lf 34638710399003) (lf 34638710399003)) (node (lf 1558297154224209946) (lf 7969822190140798730272) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3195139)) (node (node (lf 1297089471455625232) (lf 117659421818926) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 46734412161093) (lf 882793494539173920) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906709669) (lf 7969849220534656024624) (lf 15906709669) (lf 15906709669)) (lf 3391803))) (node (node (node (lf 1171591) (lf 3441023) (lf 1171591) (lf 1171591)) (node (lf 97318390292645) (lf 8043699245025388494892) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027382927) (lf 1044956069225103372) (lf 14027382927) (lf 14027382927)) (lf 8523735087)) (node (node (lf 5435957263) (lf 95666572001326) (lf 5435957263) (lf 5435957263)) (node (lf 12550824083) (lf 9371864822732938641460) (lf 12550824083) (lf 12550824083)) (node (lf 52232641372183) (lf 8191102048734865047574) (lf 52232641372183) (lf 52232641372183)) (lf 16577781975)) (node (node (lf 12416393365) (lf 1035945571099918422) (lf 12416393365) (lf 12416393365)) (node (lf 33539064504365) (lf 8486511197877514797142) (lf 33539064504365) (lf 33539064504365)) (node (lf 14832853197) (lf 8191327234213792120864) (lf 14832853197) (lf 14832853197)) (lf 3162383)) (node (node (lf 10773096719422698307588) (lf 139650057355316) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14430036163) (lf 846773493613166640) (lf 14430036163) (lf 14430036163)) (node (lf 135805189808295) (lf 990899682509619256) (lf 135805189808295) (lf 135805189808295)) (lf 3293511))) (node (node (node (lf 1253511) (lf 688133) (lf 1253511) (lf 1253511)) (node (lf 34637904994343) (lf 8265123224305089069100) (lf 34637904994343) (lf 34637904994343)) (node (lf 1712209) (lf 990883187016384526) (lf 1712209) (lf 1712209)) (lf 16175194321)) (node (node (lf 14027202705) (lf 1008905281637974068) (lf 14027202705) (lf 14027202705)) (node (lf 9002839869819446395028) (lf 9371927873127721943092) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571270) (lf 8191237156723686408214) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 136905641238713)) (node (node (lf 14698111115) (lf 1144034161180262490) (lf 14698111115) (lf 14698111115)) (node (lf 4228341807) (lf 1130517865075179532) (lf 4228341807) (lf 4228341807)) (node (lf 17114587351) (lf 6789194543922755797030) (lf 17114587351) (lf 17114587351)) (lf 3195163)) (node (node (lf 783718705347707014) (lf 136353133035596) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13490512069) (lf 1130522266342981692) (lf 13490512069) (lf 13490512069)) (node (lf 136904835915977) (lf 8191291220809935880252) (lf 136904835915977) (lf 136904835915977)) (lf 3391835)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391851) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416524453) (lf 126458870415456) (lf 12416524453) (lf 12416524453)) (node (lf 14698504387) (lf 1130531064717836382) (lf 14698504387) (lf 14698504387)) (node (lf 2056429) (lf 8560262136579375169606) (lf 2056429) (lf 2056429))) (node (node (lf 11476770955) (lf 16644087928) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 8265060175009817395246) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123709085556881) (lf 8191075026037589147668) (lf 123709085556881) (lf 123709085556881)) (lf 2056437)) (node (node (lf 10182981059645284720644) (lf 1008918475777507404) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 8120639513) (lf 9371981919621785370682) (lf 8120639513) (lf 8120639513)) (node (lf 1117015867454570696) (lf 8560027928508030550048) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 17114783967)) (node (node (lf 846764701211852940) (lf 11543412780) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1515697) (lf 1130522264061280282) (lf 1515697) (lf 1515697)) (node (lf 15101305049) (lf 8191246172719034187814) (lf 15101305049) (lf 15101305049)) (lf 3178801))) (node (node (node (lf 172037) (lf 3187075) (lf 172037) (lf 172037)) (node (lf 11745452171) (lf 810742496564248620) (lf 11745452171) (lf 11745452171)) (node (lf 130306960629957) (lf 7969822179145682452492) (lf 130306960629957) (lf 130306960629957)) (lf 1974509)) (node (node (lf 13758734477) (lf 1080958477495304236) (lf 13758734477) (lf 13758734477)) (node (lf 16174686377) (lf 8486511175887282241582) (lf 16174686377) (lf 16174686377)) (node (lf 48933972254741) (lf 7010456384819777716246) (lf 48933972254741) (lf 48933972254741)) (lf 991351)) (node (node (lf 5972893719) (lf 126452763508820) (lf 5972893719) (lf 5972893719)) (node (lf 11584834534455803985946) (lf 1144031961552699476) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 122610379350171) (lf 7969840204539308245024) (lf 122610379350171) (lf 122610379350171)) (lf 3514795)) (node (node (lf 1843361) (lf 131953073193006) (lf 1843361) (lf 1843361)) (node (lf 13758931139) (lf 1130517866417356832) (lf 13758931139) (lf 13758931139)) (node (lf 134156258181316) (lf 990906279042613296) (lf 134156258181316) (lf 134156258181316)) (lf 3309885))) (node (node (node (lf 57349) (lf 117656804573189) (lf 57349) (lf 57349)) (node (lf 97318390243469) (lf 963864884029325356) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966939847) (lf 6125012664882062114830) (lf 14966939847) (lf 14966939847)) (lf 17114718439)) (node (node (lf 3288604689) (lf 1008901983103090734) (lf 3288604689) (lf 3288604689)) (node (lf 33538930286613) (lf 1035926877187506228) (lf 33538930286613) (lf 33538930286613)) (node (lf 122610110882003) (lf 8191147084731138834454) (lf 122610110882003) (lf 122610110882003)) (lf 1693419988264484952)) (node (node (lf 14564139161) (lf 1144031962022789206) (lf 14564139161) (lf 14564139161)) (node (lf 1423171021246464044) (lf 8486511200076538052698) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 53332690034775) (lf 8191102056431446442020) (lf 53332690034775) (lf 53332690034775)) (lf 3326223)) (node (node (lf 11611185315) (lf 119859250413626) (lf 11611185315) (lf 11611185315)) (node (lf 8486466154191170060422) (lf 846777891659677752) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1108013067185733798) (lf 990910677626060856) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3260753))) (node (node (node (lf 1253509) (lf 14362001415) (lf 1253509) (lf 1253509)) (node (lf 91277957943850287122169894) (lf 8486511174787770613804) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62127843418129) (lf 990888684574605326) (lf 62127843418129) (lf 62127843418129)) (lf 16175177937)) (node (node (lf 1812111379) (lf 102263507550266) (lf 1812111379) (lf 1812111379)) (node (lf 3825623079) (lf 9150620987438333214772) (lf 3825623079) (lf 3825623079)) (node (lf 9076798002144061472918) (lf 990910675344359446) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 136904835801273)) (node (node (lf 981886983751221386) (lf 1080987064931844192) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1432213954964701230) (lf 972855591482097678) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 53332690018337) (lf 8191147093527231856678) (lf 53332690018337) (lf 53332690018337)) (lf 3211553)) (node (node (lf 1384489) (lf 15033172052) (lf 1384489) (lf 1384489)) (node (lf 14027399365) (lf 1044938474623098940) (lf 14027399365) (lf 14027399365)) (node (lf 16712016073) (lf 1044956072446328892) (lf 16712016073) (lf 16712016073)) (lf 3318163)))) (node (node (node (node (lf 1597573) (lf 3408241) (lf 1597573) (lf 1597573)) (node (lf 15637881001) (lf 131956831289446) (lf 15637881001) (lf 15637881001)) (node (lf 44535388872717) (lf 8191029985643268849676) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958091) (lf 1044956073788506192) (lf 1958091) (lf 1958091))) (node (node (lf 13624270987) (lf 17046683655) (lf 13624270987) (lf 13624270987)) (node (lf 11215841098488869093392) (lf 1008901980485746734) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5839167571) (lf 7969822183543728963604) (lf 5839167571) (lf 5839167571)) (lf 2023635)) (node (node (lf 810731505810817156) (lf 1080976068271767559) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416622745) (lf 1035940071327039564) (lf 12416622745) (lf 12416622745)) (node (lf 9150593986187843141784) (lf 8560036935707285307424) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 2089209)) (node (node (lf 990895282450497676) (lf 126455380754476) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 4765294659) (lf 792721501991600160) (lf 4765294659) (lf 4765294659)) (node (lf 15101272273) (lf 999920074696146982) (lf 15101272273) (lf 15101272273)) (lf 3309873))) (node (node (node (lf 1220741) (lf 3416479) (lf 1220741) (lf 1220741)) (node (lf 1417261) (lf 8855247897879028072492) (lf 1417261) (lf 1417261)) (node (lf 8707800064226900869260) (lf 7969876222341210996748) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1941677)) (node (node (lf 1215997189164187654) (lf 1116987273641295879) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 434227) (lf 8264979113515059462196) (lf 434227) (lf 434227)) (node (lf 1531272257522401300) (lf 7010483406417541988374) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 7986798679)) (node (node (lf 3825475609) (lf 136348368306260) (lf 3825475609) (lf 3825475609)) (node (lf 105015911211163) (lf 1080987063388209236) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066907) (lf 7674701306558673305632) (lf 122610245066907) (lf 122610245066907)) (lf 3227913)) (node (node (lf 11476967587) (lf 112162266251316) (lf 11476967587) (lf 11476967587)) (node (lf 12027664485213765386246) (lf 138003474546720) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 134156257886372) (lf 999920075367235632) (lf 134156257886372) (lf 134156257886372)) (lf 3178821))) (node (node (node (lf 598023) (lf 11677319175) (lf 598023) (lf 598023)) (node (lf 130303739076749) (lf 1116987273641623596) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040648847) (lf 6493974567954688507918) (lf 16040648847) (lf 16040648847)) (lf 17114718383)) (node (node (lf 10805715087) (lf 1144009971790233646) (lf 10805715087) (lf 10805715087)) (node (lf 11363464596172608782356) (lf 8265105214304626065460) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 135804653084887) (lf 8191183113528157863958) (lf 135804653084887) (lf 135804653084887)) (lf 16712130777)) (node (node (lf 50031738707979) (lf 1008926172358901850) (lf 50031738707979) (lf 50031738707979)) (node (lf 103916399665325) (lf 8855473106447699329120) (lf 103916399665325) (lf 103916399665325)) (node (lf 1576329145255452758) (lf 990895283120865316) (lf 1576329145255452758) (lf 1576329145255452758)) (lf 3277077)) (node (node (lf 12148121765) (lf 136351925076026) (lf 12148121765) (lf 12148121765)) (node (lf 5973286983) (lf 1130525564609478712) (lf 5973286983) (lf 5973286983)) (node (lf 66528037642313) (lf 7674701321951836094524) (lf 66528037642313) (lf 66528037642313)) (lf 3490133))) (node (node (node (lf 1384593) (lf 14630838362) (lf 1384593) (lf 1384593)) (node (lf 97318524477583) (lf 9372062976718496792620) (lf 97318524477583) (lf 97318524477583)) (node (lf 12396716473473078722576) (lf 8191210130727875624974) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 16175145137)) (node (node (lf 10403094675) (lf 1008908577555300359) (lf 10403094675) (lf 10403094675)) (node (lf 7986470969) (lf 9371864826031473524794) (lf 7986470969) (lf 7986470969)) (node (lf 66526426882133) (lf 8191093043734633545754) (lf 66526426882133) (lf 66526426882133)) (lf 2056379)) (node (node (lf 14832378011) (lf 1144037459715145824) (lf 14832378011) (lf 14832378011)) (node (lf 140200551866543) (lf 1130517865612050452) (lf 140200551866543) (lf 140200551866543)) (node (lf 1585320401457315872) (lf 990893084231794726) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3326241)) (node (node (lf 7046766631) (lf 17046683732) (lf 7046766631) (lf 7046766631)) (node (lf 15638077641) (lf 120959030550590) (lf 15638077641) (lf 15638077641)) (node (lf 9150666052579047833768) (lf 8191291221909447508030) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3490145)))) (node (node (node (node (lf 1204363) (lf 3359091) (lf 1204363) (lf 1204363)) (node (lf 3959791659) (lf 139654083887216) (lf 3959791659) (lf 3959791659)) (node (lf 114912724082829) (lf 8191075021639542636556) (lf 114912724082829) (lf 114912724082829)) (node (lf 1663147) (lf 8560289168072744091736) (lf 1663147) (lf 1663147))) (node (node (lf 9887652990688889487364) (lf 837764097616855084) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879702701) (lf 8043744282121173909550) (lf 11879702701) (lf 11879702701)) (node (lf 6107586579) (lf 7969849205141493235732) (lf 6107586579) (lf 6107586579)) (lf 1728691)) (node (node (lf 83573018345606) (lf 1144026464464650316) (lf 83573018345606) (lf 83573018345606)) (node (lf 16711622825) (lf 8855401037858544992332) (lf 16711622825) (lf 16711622825)) (node (lf 52232909840411) (lf 990888685782564896) (lf 52232909840411) (lf 52232909840411)) (lf 2040033)) (node (node (lf 1297089471455625232) (lf 98967723868206) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14161584323) (lf 846764697520144416) (lf 14161584323) (lf 14161584323)) (node (lf 843875) (lf 8560118009296671146032) (lf 843875) (lf 843875)) (lf 3227961))) (node (node (node (lf 122887) (lf 3539325) (lf 122887) (lf 122887)) (node (lf 33538124849165) (lf 8264979109117012951084) (lf 33538124849165) (lf 33538124849165)) (node (lf 14966989003) (lf 8191291194421656813580) (lf 14966989003) (lf 14966989003)) (lf 8523751535)) (node (node (lf 1187857) (lf 810743599498428462) (lf 1187857) (lf 1187857)) (node (lf 12550840499) (lf 8043699249423435006004) (lf 12550840499) (lf 12550840499)) (node (lf 52232775721031) (lf 8191093041535610290198) (lf 52232775721031) (lf 52232775721031)) (lf 16712130791)) (node (node (lf 10805780631) (lf 981902372551442437) (lf 10805780631) (lf 10805780631)) (node (lf 9224227824150619963546) (lf 8265123247394833252438) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956933029609626) (lf 8191246169420499304480) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3178765)) (node (node (lf 12013887651) (lf 123157382692916) (lf 12013887651) (lf 12013887651)) (node (lf 12027736550504384708614) (lf 846767996055027750) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 108203214782563847118798886) (lf 8560136028093227171896) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3342661))) (node (node (node (lf 598057) (lf 12483338298) (lf 598057) (lf 598057)) (node (lf 8707709976289488486540) (lf 8486466138791496826924) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1071971074081079438) (lf 8560009904213916385294) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 13577312605488510992464)) (node (node (lf 11879456909) (lf 98964972666932) (lf 11879456909) (lf 11879456909)) (node (lf 134702591025301) (lf 9371909858729212428340) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415255) (lf 8191201127926667378710) (lf 135804250415255) (lf 135804250415255)) (lf 16712114409)) (node (node (lf 1270064576834265098) (lf 1117012563281772634) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 1548469) (lf 138001326563388) (lf 1548469) (lf 1548469)) (node (lf 17114603743) (lf 8191246171619522560036) (lf 17114603743) (lf 17114603743)) (lf 3211543)) (node (node (lf 6912532515) (lf 119860458373196) (lf 6912532515) (lf 6912532515)) (node (lf 7047028805) (lf 891816086956720188) (lf 7047028805) (lf 7047028805)) (node (lf 16175145191) (lf 7969885255928744820796) (lf 16175145191) (lf 16175145191)) (lf 3227993))) (node (node (node (lf 1646761) (lf 15436128358) (lf 1646761) (lf 1646761)) (node (lf 96218744414351) (lf 7896017207143898185774) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027432081) (lf 5903633724897170210836) (lf 14027432081) (lf 14027432081)) (lf 974947)) (node (node (lf 12013723795) (lf 1144016568389681157) (lf 12013723795) (lf 12013723795)) (node (lf 4228177943) (lf 8855401027962940342330) (lf 4228177943) (lf 4228177943)) (node (lf 66526426865689) (lf 7010555466210603302938) (lf 66526426865689) (lf 66526426865689)) (lf 25502253116)) (node (node (lf 14832607387) (lf 1144046255673950320) (lf 14832607387) (lf 14832607387)) (node (lf 12819308721) (lf 1130507970141470742) (lf 12819308721) (lf 12819308721)) (node (lf 123710025212121) (lf 7969840207837843128358) (lf 123710025212121) (lf 123710025212121)) (lf 3260709)) (node (node (lf 3825606697) (lf 131955757547606) (lf 3825606697) (lf 3825606697)) (node (lf 6107537483) (lf 1130522267685158992) (lf 6107537483) (lf 6107537483)) (node (lf 892971) (lf 7969930296323065118788) (lf 892971) (lf 892971)) (lf 3424615))))))
set_option maxRecDepth 524288 in
private def p26627 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8cc11886a11edf128c252802a9edb06640c9808d01613dae32185be9ed3011c02582888bc71b0432585e310813d9e02684e89ecb0fac1f883a29ec7192c20084609ec3343464782d11a513d7e18c82e09ebb226c1b3889e9157167c32286b91eb91eae455889b113e167c32286b903c208843d5468386d61a0a7aec1e10b7d3d6e15682628d07191c3414e91855a089c12e4789903a1e2271dc2211c751a0e37d8e910d051e962aa87048e631cc43d24f5985921a827abc22106ce0caa7a9c03700723d4a7aac03700720afc1ac82e89ea70c641af82e08f5716fc3d5832a9e8f3d1c0304f5180c23d1c0524f4f8c92172a2f4c6a30bd216ba769c5511da53d363b981a49e97190c2de47d18eee11da39bc8250e6e01823bbc7d1033e1ecc3bb47cd8f9a018241bc14101011f6e3ed875d905e1d72410c83710421a2a39cc73900c13cee0cf8f3b0ec11d4e41887529e9328e41a48a409e8f3cdc39a4f458ee2069a7a1c0ed02393d060a1811e9d0b06743a0ce850e813cfe423879d905a1e72411c82d10461a2a3efc8250fbd1d1e41787469e7b067c3ef8f3b904a1dc279cc6b10c86118422f854d076a1c3475a85bc8f5720043d54f3790621d0279ac14d01c6020244ec34b06922272799c0e501013cc61d284b09e5f1f4c25947398e720434409875685d7018417587e08f9b1cdc41287cc8efb20943be4f2d829e0202795c2b1055e0202197c21f06960cba794c2a10c9a0a2a793cedf1c593c962a086210952129c1148f23844a00aa790c2c7058a3ada3fbc3690fed1f6641687d88f6b039c04047ad8f6a1eb278fc29f0515200640e88009d2f0da474b4f1d8c7e3c6e35a870690830f342e4468390821e94383868306553c663f985769e2f395c4194f1585761844307860d1c620cac0a983650a861a5c38a4f138936153c2914f1186aa05a47774f0f82d23942786c3551ddd3c2e35886430e093c2620586208a4f1f9c2934f078cb21882782c47d08bd3c0e20084349e030fcc0404eff8dee38941a08e27058a0b1c75d4efd82b23bee3b68765905e1d9277cc7731def0bac0304e258dee187c11882331c491e7e412879e8f471fbc3d14ef58936132a408c63f0e09182e408860a9de718cc75cc40b1d9920d637b869f058a0b1c75c85428e5b1cb441a4ef18c563a7a398c73110661bea777c6f7045a0dc419f4eed845a1882775c2c5058e3adc3104ee98fce1f942934ee788f61672772c6f7045a0ddc32b833b0d321c5274ec6391d393b8e113835b1d3b02bc12f47e59d3a1f92759c8430fc9149e29385250c063aca770c64b1ce91fde35a87088fcf210442287310e5a20cc3f38ee08e5f1cbc3fb4ee18a4e3b7e2fe86f89dbb03f40924edb8c7e1ad4382480f8c5a203a76cc4f509953b5e1838ed585220e52769c62d0a273b04382450f8a1e01f428946ff8c5a1bfa768c6f706e61c52277c62b1d9113a6277869709d13b3e32386b506da1c1a766c64b0c413b2e206840900553b2637c8ea31d8f1ac432187068b83167c2e04ec58ca20f3436385d09d8710047554ec19d461bfa75fc20b040a16c2406c731101a182a717c6931c5e398410585b08fd71cbc3f54ebd906e1f9a75dc4111d73103c0154eb7880e100c0154eb58ffe211a759c6810e091f2e40e87ca9d631984757c835106e205a756ce2b10293aae31c8e749d5318fc3834ea7845a0a2a752c6371ce93a8e74888409d431c1c74fc8411d3b1cc441986f88fff20b43ff4e9b843a0a4c1374e99815e098274bc2bb06553a5611082bb06653a4e3f28e91908620ca3c6c81d0f193a3e0f3865303d13a3607a81169d17012c0f386531cc10bae409873885c30b8434982ea9d1304c4077810b03423a1e3a98e8590621dba0afc4a10a7905760af800902b93a0e064819c81f303ec07c86a09d03000c00281589cff0afc19d4e7d8d321a7c2734e7b806e051c04043ed8b860fb47334e799cea188437a816e84fb09f419b81bb0469113e2278e77079e110c1cd84349cef0f9c1f484349ceb1bdc11386209ce7053c1fc8e6e9ce31944687c4010c41342e6858d1703e2343a685c1f703fa342a733c04b1ccd39be0258209010139b629c86209cd710143104e6980f201dc0328e6783d200a41e74e65809a0fb40404e638de61b0c350417582e205d41744d1987020e3c68c477b90621dea005c04b00153986102804b036a07a2005c1e9002a0202000c00b0006000403083b70e661f0641787c08917122c0404e5f863e0c840404e5d87ee020272dce5b0e0220cc39887a5103e0cac304868a9cb717ec2ff868b0656208c41687a89cb319642324e5790861e9272ac2bb0d6a0ccc71f87069ca739142ba4e239c46150a728c6f7044e0d4c19f4e4f857e0ba2726c4f50ae9392e37a84050a81392630185229c8f0c641724e459c561fc2721c3af0055390637a84a10ac2102c29d4e398dea12842b0840b0a851e9e316834d0df50cb61968731106638e43d3872d108a1c2c2fc86fa9c7f211471ec8370f4d0cb63d28841065a1a0c3844e3b85720caa71cc32f0bfe1bea71bc3f30bed38d63f287e70e621cb441988451c671be42fc8704901f191c10e87070c16211441b880e9c630aec1984e2f858a07a2716c4990a4538ae42188409c5318b437c4e278a821a7c1a04e258a82388e25384a90055) (q (ReplayFast.packedGroup 6 0xcaa758ceb10df11f9e2a887e68e9704ac83080f10e961d8408e4f0180763c02839c08b016141c620085491f7941be25084ea9f9f15547e7506d8aa22a7a6f1c6ad09f2153c2644d2f9bd6378c2b88d2ea0d717e438350698d16209a833c2bb1cb541965f6856d17c5418e06280c31a35418604480b2a0bf03440638c56992300bc01980311921417668f8daf9b6615cc6d7505b9f3e1bf282cc6b11d8e3ad44124e9587ce3a5282bc1b30389415635a9028a0a7125c2595051827e048a827c7530ebd413632886208e8b1d143ab504b874212aa824c6a90e113dc67b8833aa08f03f40904e498d023922822c84b107a410e38585f90df141063549028908319443638840a07f0adc4114fb789321aa47db503d869238ea36fc6df0b913f5e1a98fd6a0771aac411503984460a2a81bc2230c41029606480a4949b18ac526503589321492819c65706ee1c52818c1d705d140be1ac900aa05b0afc7b88724a0573b2c3104f8b8d4e3e2a814c6f91d461c22813cf7106813f1e3288fc6a04b1a9c2d74fad8d463eb2811c6070a4540862e988aa9fcf195c7f3501f815e075c131501d8d7e174255ac6471569406e1b89004a03313dc265501789ee3bd271ace350a4d405609e811ea027075c2d84a4d8c5a2932808ceb51155403e35a8fc8a01b167c35c8822a0170afc19e47e78fce1c22804c233067d401e2e985caa00b08b47e150038faa1b4a800c0af0c72088c14f825e9fff17ec37c4ffd824a39fc07f833c9df31a2c4194ed99df20672723c4971db11a963528e469ff7187c12f4ff98286048a7fbc20903d53fd60f08d7c866f0cdc3104ff38c021c127f8c6550e293fbe03a84929fdb0afc1724feb881614ea7cbc35b1f2d3fa609f811e9fcf0dd438a4fe583ae3f8e31b85b69fc30dcc7e54fdf9efa3a4c7174fdd82d23bfa7edc4051f793f660b48fd49faf089c19d4fd5880a151c2a04fd3857e1a823e6c3e3040611d63e684749fa30d540a98eee9f9f1aa47dd4fcd8e5a1be27e5c2271f853f2624c8fb69f5b1afc7d64fc7879a116a7e2c6b309ea3ee42bb4fc386a21c927e0c39f07653efe1b88f8e9f7b18e405784389f7738d429185fd0c061be475187049f6f3c9c71a8523108a3eda7dcc7f30fe21cb47158e329f6f180c3824fb58ba60ed42e44fad8bc2173e2e485cf0c1a194c75f8fad03cd3ece32985c89f6306e40ec4faf82d20d5477f47d78fae20f27d6c1b50b613eae08f84ec9f53082c0f34fa79d7a148a7d2c09508bd3e8e3fd8826876318d41d885ae9f43024c05e4f9f8e5a20a27cec0fd1f37050408f4f99829e14627cbc22706813e5610b85f69e3313d47938f189f270d641a04f9185160a3411581e88f2f1e5c39a4f8f845a0cea7c6c60d0b5d0a6e39a879705353dae7b58e2e9f17075c1714f899d261c02793cebd0e5a3c9a7c3c49709613e1639387489f0711ec200845a9f030a9415180809eff0ffc7894f7d8c561be27bac40b1ee93de631587e51ef13dee27d85749ef3126c7bbc3ff0a453dd62a2853a9ee70aac15480809ed712c43df87e89ec703f408f4f5d8c5a3b227adc4fb0d9d3d4639a879705393d2e27484e7094a047a7a1c4a10a753c9627c86ce9d3716bc2d9868f0d4e0834310824703b13a6610a85f688bb185c22e4e9587360f3a748c0970e55395627b86ce9c5f0ffc71647ab9eba1eaa713c02d1ea1388e37a8f24812b011c04a4d198dea388a421c6251d3d113e026844e90631bdc713482f86d23952416c59f1ed520ae0208f42904b167c7a5481f8c663d6a40ec6331d21206e0258e2e9027190474d480b8c723a62404c3671d29201e1c88d18821700bc08545bd8b3e16f20e3c031038d072601881c8838b00c40e243a980660ea21d5c0330755028e01680a2813f00b404f40a1805a0282052c02d01490476020811c816b00fc05a40b3807e02ca05bc03f016d078e02181e2821f00bc087410d805e04321dcc04507710eee02283ba876f01141db43bf808a0efa1dec045077916fe2cf85be8d17210c34547fb90861fea007c813001d1dfe409877e8e8b204c3a247f99026201a3cac8130f291f3e40987ce8f8b204c3e24729904a1ca23ddc8250f751d8641287608eab20943aa47d78ff21f5a305c81d0c151fbe40e881a8fab20b44154799905a1e623dfc82d0fa91ece3d987be8fdb1ecc40547c98f661f223dcc7ef10111ebe3f787ae8f2f1fbc3cb47858fde1e123c0c7ef0f011c9e41887268f6320c43dc476790621d9a04bc82f012d1e0e41787ec8e7b20bc3d8473b905e1e0a345c81f0d15018639e80608e6b1cec03047338e6a0182395c73300c1003e395800e8e531ca400747278e4e003a7a0c0491e813ca623e8f629dc718e47714edd84463ca2745c2051d153a3e0258e8e9d1b00dc7464e7f80923b720afc6f502bd1c9637b8e7e84fb026413e43ed84160fb20f3c04b03cd07a602581e883db012c0f643cf809a0f3a38ac6f30e2907ae02581ea8a7f1bd429f453d8dea14f21a1c6f70685150e37a85428a771bd429d45418dea1502090c0490241049602481248247012409140bd808e02f2058c0350161045e01b8116823f012408f41d9807207621d9c03b07650cee37b833a867b1bdc19e433f8dee0cfa1a0c6f7068117a631785e8812f1c940074095817a025404b86209ee3) (ReplayFast.packedGroup 6 0x7620e3c1b3038d473635185b0a397196422f51c9840604ec39b51c78c6619f28e2c0d91f41470e30c861f08c91d063a08e82a383183430c825a8eeb1e043ba51bf8f2a1dca8dec6c109e1464e0709192a37710a48bd4e5d842a397204dc09b0132188233cc0e7042a19e415951b981ca124a8dbc59b0a3146d6160802aa11706d484551b3873642128d8c64b080218c431051af82d600aa8d6c62b07fe1062799c13f1e653f4e37b8fd2a3570b041618ecaa35309ec850c0d901293abe7578662851b01e48504285851a1864142480d8b3e18f440651a78cae0dd41168393051546961c28ff0a3470afc1a886a4a34318d421c519f8d460e6c35082c5005515ee4088e450af5467631290b8a3370884417519982b61d943a8508f8252423a8cbc7e10a0946561d9917b073a116a8c9c4290161464621483b28f0f02f41328786a25b44b42ee4105a1060f3a081c1050205463e31a85b0849b0934310518d80660f6c77b518b87d6020216fc12b05bd46262099174a30f1f240304d9b9b420bd46cd4f4781fa063a36bc6e10dae42ca131c087019a3d1c8bb425984b2184c13143a7810a017479b875301420e9c086518588c60eea8c1c573034946062e181e8a2ff446c0ec517d829e1bbc1fc8514a2d345a4085517b87360f9c1d9517987e214428bbc0cd082e02828bac087014145ce36285671fe10ede1ea83b69e7704ac79d811ca2e3085c0405077818241da8b7c61108c945b604280c1016545ae08691698ea6459e3b7819ca2cb131c1db4e658422399244ac899112a02028b1c3f50b32145a8b0c013003602023d1c1b90591002679b8008821f1e8c08742df80823b6216cc11705b20b7c35051119d2a420e32885ca812304c4841408f811e02443104205840a44428afc07700fe02c401183b28e7300bc39c40a3810a105c051515d88821134310515b8cb244fa8acc5672065455e22884570c4109ee13a827b0c414556262811c883f038420f80910161454e07782d10215454607e8f40a29f102c2a0514d804202f28a5c1f1036607228a4c217041e16c28a3c0cf21b545160cf8e87021939760738e5ca10b0fbc842474b81861d2a8a1c2cf0266042a82bc2d320ad450606a913f811602f23d0cef70d9a1e84189513d8192021c04f513b8292146289cc593213d00263a98008a26f44ac3b75135823a1f6c28151338192021c04f8741033d44c6095811ca25f153c24d8524a25b1ee439a512b9e6e027a894c3ef01c210a4249509f81c2427a3cbc797052d449e4238ec6a24b059c0b1802aa24718fc3548706a0271a9c80951218aaa154457e4afb95f6154c58242eb85d6140a88fc60d0c260a2a88ec1bd0591446e31b85aea233102c23044e189c2139435041a5834a1dbc88bc7530215445610481e8a22703d409e81209d1b04f47465111836a07626b4c26d1ad1378e24d8de2a21f0b14118833a9f5317447d485c8a21b16dc10885aea21718d41d785b684c318e41304da582da402236fc6bf0dbe1a82619cc331ab208ec6d251098db21b8c35051078cf60e52882c1690a8e3bfa335c6730cd61882881c7b90eb120d634f8834a203187c11882331a3143fe200847d1f8d42ee85d8826a1fb101429d50fb8d8e40b287cc6b309363eea712c69f0a5614dc7128342a1ef3a4c29450f58d5a13e4879c6f91f3e1b3a878c2b70d761a2a877c3cd1082437c27885d11e82082c876c02503cd43ae2b18714a1d30ed4233845aa1cf050409150e58ff620ca871c83b0fde197a870c075023d20d62a184111069139e25084e6a1bf0f3436384e68f4b1acc3d250dd8a6e3bfa86dc7371e89436631b825e8f231754367455988ce174c32f415f8ab2057a14cc09f0f220a6286bc0cb052e027c3c8cf370f2143563838605065512b63cc87d510460b5c25686d290331b443ea8818a1a71b1c2e44fc19f820ecc1cd84e6a1a30adc34550cf8bc21bc2866c63f0c4e11b432f50cb843e0caa864c5d305221982863c69905c543160eb863704b5430e161811305c9430631a8435087616bc07085f10bde020285fc1151ee542f634b86f0a17738ac38250b986921bea85bc4a11fa9404e31b9012a05b1bdc816508d8926036c23246db81fe040436d46e5a11a0eca36dc6e50db61a8285ac2d1038939c673883cea167040407f86a0a1630edc3a7c7c90e9d42be0128fe8a15b050c26e8120886710cc21186208eef03443bb8472a1570b1411883408f471e8c3ac47878b76078c1de87c90f0d42a601680cd0e55429e16e8116a1231a9c2db4d0f8c6a343a231c7c90ec5117622e846299d701140208cea91b3193c38a48c391b20da44614779a1221de2852c07b0a2d428e0738492a14301d428b509f8856124a84dd09b021942762a38fda94af183430b8438949f295c27d84f9149d295e52b84f514c540de31c9036a1371ecc3ad4eb18c4a3ac284cc6110c3e096a84bc3150729425620f842d0c41424e2008438a1231cec0f1507381aa41ca081c1030d41423e076810ca11b11ec288508b840a079a004c10b0012027a844c5970a31421e3be8743013d421621283b2a10703bc086508187360eca83fc7810eb141f62f08e94a0ef021483b504f8216413c08e507b810a02d283bc0b320ee1d2283cc0f102b604743b08768a0ef3cdc050467f8cfe1a1c83ac7071c7e))) (q (q (ReplayFast.packedGroup 6 0x12b441c4ef589ee1ab477a5245a48a3ca2959c4051faa497e25384a924be1882958c63108fa424a957c56713f51dae007876aa55b11f4955c401086d4aa623e84011f794a9e0a981929dbf126475e872d1dbe14a217ec2fd10454a961bb8f8ea1a31abc86852a38c9e1722834c6ad20d23952950c54d11b148f601d80390b6d487e90f923c9e63174c42046d58f7e1f5436a86d30ba61a0479885aea53f09640c482e0a53b12a47ea524f892e493a94dc40508714a660a38116a077167c81d529789ee138672a92810961041e0268f6f09c2041a94acebb0d4149e615d92789d770b0475d52618a8a4982949d1b50d414a4609c9132a51f125c35b528d8c121a1c195528b881614fa93cc49724f14a26360906e8983130441150c983ca43220c8c035006e0642943c3e321b54a163519200a17b1a4485e4f93857e3e4a941c3e30e6d4a062e983a50b5d11ce1f18472a4ff1afc2e4527d8d261a64378525d8b3a064c279925ca4f7174c31a91cca4f31aec72d45d1809601342e852338c7a48ca3bac7750391419e3579066a4ef49c441c86fca4e31abc93852758c5649ce1ff841aa4e30adc256526f83c2204a936c63d0baa1aac2df526b845607020afc54502d2057a5eac2b717a949a6077810a834b03bc09881a4896b00bc01984b4a4cf175435586d0a4cb18d42d952638d4e16d235bc59f0d6d4986205855b0a7d3d6601380291eb1497e117822b0055497608484b297ab2f54256514989421a82818c3630d4e3f9480981d720623e2c8a483f304b202ac73d525b80520ebc90052598cb2102c2ad91fb04561882784c6591e11495e32c845a9cab1ab472a46b78d6e208a924cfe52492044c112917b1f51401e0ed9006a4ab167c3559202a4a7174c80951f3858247ca928c64f0d86172a927c4f70965493607b8116a4970fc41d9524982260e728f9c22523e51086111839d0c72088c7f281d708410e7631b8fe5073a48fa902d20502dd491e01c803504b1491605680a90179490e0ed85ca882b1054331523da12248f42d85241873e48f280cc6ad203148fe7f29013247b0fcc1d9523b804e05ba818c6a7206139ae3188e6aa07f1abc81f5239a2f616ca91bc6c71e9d48d606f80b09f4707847d152338baa1982918c22d067d48be8808835068148b62e98e438d4e390a915c49907fe14a21cec39d0c4148a630686170869489e3208660a44b1784911c6bf0b9548860cc80df1ed9390e31a85af1c8616c290fc1d10055487690092070765486e1ce83b2a4331a8c2f08fad242f16c42da83e7073618d41d952158d5a13dc36952138ba6070c2d8512d87c644b2908c149022d205602683cb00551fee3fd8814a41f19641434fa58c32187c7d24dc79b9e32642578dc6a41b1264294520b9cfa3d0427852098bee16c2886d10d0bee16ba903d20100fe0fcc0ec85b09f471aac31e85d50b7e3e8c3685205804612aa901c499104138de2d88e370b6d0d0e88088350685390e0e88e42a40316dc88681d89f1b3e342e44fa78f4a126c2aa8fa71089431e34690c6a193194c14390c90b9547fe30287069d771a7c1618ebb0a8547f62a291fba3f2449429e853f0952104401551f9894e103c29d51f7880a02bc31c843aa3eb00a41d091dea3e707340e0448f857e3e5a245c48f091547be8f7869f0a7547c6170909904b205e42a051ef8a7e14ec34884a705c6073489251ed9c7a0cca8f5c633044e096a8f4c2230c661882838c47b20e13f762a28fdc9dc318cc2058ee09033206433051e79d821c1a865d0b91e2e40f21a3c2b9068e432a8f2c30b0d5e1b42860c6a32181409e37b90269ee31bdc7b843378dee0cda79cc59f1e713c6e3128f1aa06f189481b43a782620e9a16cc14705b1451609891448dcb0fa4372411386c6044a8e4c3e523913cee0788f3aa2431aa42894afba2422bea86ec52b21b919fe300867e9e33153c78c4f6b89323daa744c02f1d11477e32791de9e67012479951538266454a8f1c0c70165455609791548147031c051505783e2415a8f0c131021942d60fd90b4a3a7050c8e95163829a458a8c0c20b230145663629158a14f051c853507b818241ea831c0c720c5417e069905e949b1894526500186c24002416c6b1105920ae094882a904b1ac4412515b81aa456a46cc6c311b13f963538fe49d1706d474551df8d863ea278dce9f1e3546d616191b4a3bb3adc7908161068140de7608f1a884340dc210825c9e4702bc2028e23087618840b18167075e3c8a8edc1531c45442e3d6883f0df90ec62f583b082271a9c0eb880b221608a4112802b0586044c174501f880a151c29f4eeba2f6172259ad1db0c4a2cdc7758625166e0ab43158b15166a188c8ee8af9203e0aec8ef86b51671477e1b2836b152e19341118286a03f0d141a4901f159947763128b37055a18ac7718b14966b189459b8b351dd71c6459d4b398bf217fc83a4b358c4a2cdc7758b350e3a2ce2775c623125a24ac1b68369152e2be48ee86f7045a18943158b37162a19347754b358d6a17e438381db1092211c400879d166a2b3415b830b06012cd60ed85f90c4a18b459b8a532026174c2ef85bf166947761b2836915f23f5c8edc62d14a547661fc85189e5b084c79651d78ca617328eac20d03b1474e26f8120a3a3463c1d951cf87c2034c3955025a04a) (ReplayFast.packedGroup 6 0x1be4582c83b107220043ea8b0496af0da450a4b0ba1660492584c6250baa1be487288aa960b499c179926c95fb08ac86446b78d6e274257ace5512d73f3441448e78d961c8c586896d16123b1c422872d1efa2bd42a392a8909b18fc78d46b78d96239c4b587230d5e0aec37a92af0d6e2bf42878b050c6621347be8839106638ac9968b4b0e0e191c9738aa0909b1b2c287884d1616151c58d849709ee2fcc9914b0b8d96143c6fc92a909ee2c6a582c6cb0a1e29749678b0495fb1b2c4b5872305761adc4b6c4a10ac24cac71c484d9656151c4bb8b2b06c20ab492386330c921bd479146b78d5e213447c86b716b22bf45a346b78d5e4abc42688f9160a0ab41b086b70a8e25b43158f7d1d9220e49478b4a8d6f1abc957884d11f22c14365850f1bf21adc27b862b1d922d2a582ca7314ba2bf624b9322909b1abc4268b591c82151c5938f7d106638ac72b87070c0a4c42426d2af0942213415683610d5e1bd4720854712da18ac7be8ec91076200457e8ab31c7622ac9298aec95fb19348f4822321322bae730828692db2cac7638ec910922ce440083491582431480982230ba622ac547484d94e629bc277896c8d6f21345958b1b1d8e125c35b484d855a0d8474e884d0452089424a84a9094e40ec89392e28d6f1adc423484da48e18cc37a8fdb21fa3f5474e86670a9a054c10d83330f5a21343fb89771e4525b637a8a7314de29243218ec71faa21140a98e3d105e202410d8a270c9a39aa4b5c2bb0e324be4957899506c21abc8b988f912d6151c4b68b27168e3df424b8ef892db25b431285d50c7a1be48348eb1107620e414888010faa22ac8f28aa112d22b5a4b6cb291692405c7be496b8d96143c6ed8df9069213dc5a48b4715ae18942ea863d0df23ac441d8291100243144558223154123e6365850f0b3e2fcc27b8b4691cf1b2c35788e70e4623d447c849912da3edc58692bf0a9a49549918b0912d62fda4b6c6cb0e461abc4b684991cb60d245768fc924aa4c8c2a6855515d22fdc4b58ad692db1b2c39186af12d92ade3fb92c5108e1804411496d86be1264957896d055a491c51f8bf70a9629c605781d7103d28fe991882312ee20e47be8113165525b624c8a731f924954991854d0aaa29bc5fb8a5d12d743fc2a548f991ea1abc5828b53255e299c1b088f915c20c2c1a487a917b249c247cc2ad06c223e437c88331c561c1c3238aa712d3088c86248f992aa255c3158113164523d615d82b7161a4afc55b88f51d924b2458448f591ea23e4315862d15ea044c51f48e78d5e1c644738afd12d625a424c8e5b06922bac31286f9107240ec7da8ae892d7126458586250df220e4419882320763acc3038b092542148a4b4c6af09324abc4b686250df220e4411903b17ee3ed42a58a6f12d225ac089496d893229c44b6883920763ed45ab496d92da25bc7be811316514b3e27b8bf295fb239c3578b0516a218949578a6715fa0d84570830b069242e45ec92ce95fb2d44312835f0df220e457e8823092e45cc59f4afd97ee2bf42a552af843e0d2c97a8f1706552bf64aa895717b20d2c0898a6691cf0aec58586250df220e43ea88e7242a45cc57e48e785762c2c31286f91076200417782f124da2c24361917311cd3ed646c864f0d8615347da92aea65b125c27b8bf3104538fe71f8332a6571b1c1e690df2653454427853278c0a0cca992c1e124d94c8e4108823108a20e483553218faa4a3c1769214a63f1e9c868d0d110654c762ea85bca6371aa440847a58c7e1e92962c705108e4b144225319879a13a2834c49720d14a5e24b9296a5031f543df84b725021b3a270c68b0fa6209c270521d804e009490e507586d6191c11090749e5f125c27b868b1e5d4c5e41187e90a454c5632686f50c624aca197c34b065e1bfa989c2a705094c4696a8332a61f39040bb8e38a61b151c720530b834e003c3b953098c32097a87ec54721f944863239120a60f18bc2d7506ba0d61be2982c3af07450c4627f83110da54c0e0b384110a854c06319825ea5ff3c8c15692fd8c323a72976c6430b814afe95f8b0c8d070d2c10f862d0d053bd62aa89fa91cf20e4473864f11b215347da89fa91cf20e43ec883b1002239c9768ef49f6b1ab427b84970fb21f542648fb51ca94bee2ea92671dae198297cc56511b14bde2a391f6a5eb0d2c37f4e3b869238ea979cb491ef22ca2978c2b91df242e2977ce9320694bb62a68ff0a41348549338b46a02f4a3c41c4ef5a02e49b477a8b46a02f2d5c5a486ab202d481e0ec92072411239e5a8926d169d20d64738ac115da20d4975c62b25bd4ba60b48f96a5cf088c78452e58d8a1a82197cf17065d41065248a730c564102971c97712e600aa90fd23d243d4b8629d817f0a854b7e2a69028a5bb05a471c52db807200dc17452d98cae43aa96bc5651fe143ae36290eaa5ab054c71c52d3879a1b1c3288fa8a5a3191c8f352cfa4e220e2966c6491dd54b2e3639026a593177c4204eeb8bbe3bac2d752c783c21702962c8231d7a408a961c64b08fa19f2960c5551f914afe57d8fb6a4bf191c38350d5a4be15023d4c7a9108e435292acec724aa211233fc6090cfd38ee8858e3a9ddb19347764fb7960a3edc58651e98c9a47a295ec3f10a314aee0578194a57318c401d803525594ade0b4902ea56b)) (q (ReplayFast.packedGroup 6 0x2cfc365850f0d5e0bf41b28f2112ee27844b98b4b09ee49e41a48aed022628fc2a58c069e430aec59f86af05fa0d945a84f1f91ea239c95f4ea183ae4a7a731c30d239d23d636588f50e452d6e24c8b51a64617ec3008ea091eb0bf41b288e711ea285417e8365140a49549648a0e96531b2c3914ab196b62ac45378b2891cf239c17e83650d962d441b08e6306ea274478f8a110c4a3c847dbd01303ae48fc7f283f30052129c1cd91df1f2a3a647dad29f23e13c864d590cb137d3bb62509013247e3f941f98017003a00a42078eed1a313c7e17e837506ca151c8fb803b1422189443d89ab2196044c4df4e89a5fa3c8a731cb510dea0bf41bc82230c6e3c225fbc63f206d2f5632786c324852cae0928e7f2539239e17e837d11cd29be7be8ea3169d239e53788e70e320bf41b28b2b16962bb4586834924f12cae5ea89d091cf1c645a882ad0c6629bc17e83790446096c0e188e705762f545958aed10720c2c1a4879905a92f564df867f869219fa473c2fd06ca239a5a8c2fd06ca1ade4e886b713292d1e5d88e89249d2ba635384e0955f151c95d4a6f85fa0d944e882bb255e265437a8719055a0de4326842093c32c3453986b785764aba17ec6b706aa0bf240dc6af06162f52392c6571e3d0bf640d86b705fa3f5c34c8ff10d6e206c17e8fd70e321c942a682b50d5e45cc32a8b3f1d86281497988a9969238ea3fec067022d0bf635b82fd0ffa0cfc30c881b067a1a6438a854d056a22a45fb86af149a1be44f0849916910bf635b881b0e4a22a42a58bf705fa3b94777854d02a6293437c883910663acc81a8ae114ce0c2c537834d0d0a49c2454cbf705fa1adc36588a90ffa18d4887833f067a186411986930d320b1c55747fd82a62fdc17e881b13c2126476f87fd168e284431286f9107220cc7599035241a153430388d9207e4c945744b4789322a0c51387a7263e20cc3038eb3241927863928a0491532fdc17e86b7221e206c36592a51dde1a4c34c82c702ca3c82392c6b7103605a419e869925ad0bf635b902f02a62fdc17e8725149a1be44198eb313c11c9635b92b714090bf635b92b7205e054c3538bf7057e4b6c0b087250466187c309881b2036443c3578b5109323ed476f87fd10523edc73f82fd02f63fb418392150da2251491642fd8d6e0afc80d881b0d5e1b2c7e08e6303da22a47148839168e0bf27e0c4ab003a0ebc8fa8e43086a0fdc8864fb7857e4b6c362887b20593ed635b901b119e3b7c72188290ba639548b98aa096a34b6c4ab8a6716a22a9c72182930c823da62e98eb09ebb084c73d4b4790722d1c9908a0e97ef1c6440d42fd97ee338c17e8d869e9f01347d24f1b80ea0aca557d23d24b62aba776d17b26523f02294cebd093214a430392029d270ab47714a6f869a1e9c5f490d092ab1b1c4aa481b9036285241acf7d1d2648aa40dc83510363bb436587230c5e1abc35b8f4f0d260ad434c92cd14de49545074eed8d963c6c3914aaf9dda2aba78dc631106a4ae440d8f1b0d5e1adc1aa910f1e9e3cfc34982c71ca20cfc92d823310f600aa7a7c355067a3cfe0a98e5a90371b2c40d872293c348ac4f04f21a00218d492d8aaf247a194c776c5d10055206e35b83551f7e1a64349822d0c5e0a9c3268eed050e4b3440d4eed8d6e0d54887822d054e19347b4822d0dee18c495c91dd1dd93c6e41a86b706a20afc19e815320361abc72d4eeb878e0e8a72dcedf135621145a74b59858e05ac19e4aaf8c6a48f4903925b00d200aa537c36d135525562ef86490c5e3ea47a7908b247123e628c84ec915322a453790211c8520d64aa8a050d961c8c31786b706aa4adc0b48e51067e0cf477786190c3e1a4c15a86990d3e150c7ec854d1dd620d45768a7316962d6480b87a6906b1a4c91e82b50d6e3944357883506162abc1b68b4f11f2396a557caa1155e125c2cf84e0906b2a0c1b688349cb74104423834d24e1255635b83550d961c8c357862f1cb62d4c4aa8b231efa20cc7158b4f154e08b47df82a70c9a0a1c34986991dd6206a5a7c36d24bd2556317835525922d3c4aa8ae120363f2c5538a6706da3d724aacb4f12aa255c35786f706160adc78d8f211dda2a9c1b681e11d8e3cfc1804f1b969e443c7eb8f8f14ce2a9c0f6834d06da3fd272dd2dd0d6d2b067be8ac089c313dc2704969853e25a271fd2d510111ea604e841a8cff0c2c1b482bb0d521ea433f927097b30da415d853b0a8215340a98b579c7e1c2259fc499092e2cfa4b8c5d50d5e1ffc3ea926d05e61b420d0c4972636211c3ec87d50345003e00781a08d6f1adc4e88bd916ae25c415d8a051422126431286f9107240347da8a0e97b31c645ab4b49907220cc4118eb32045068e35784f7242a0bd426541a18ee601660d08059034525c64b88bd91cb52d1e41c87d5107620045a38b4924da0bcc9044e5b8e3227ec24b8e5b10721f643ea9321242a283c17a88d90a9a406272dca111c77189437c4bcb83aa40924b8c6cb17b2143c1b48b4b0e460da41b38ab3054e25c4595d2f51efa29cc8008b2a92e3196c27b849706d225d44b8836705761abc41d88390f121f643ea8823242a395430485fb17960bd4187830d0616174c2668aed202618bc1ec86a714e60a6c2d8834b0196070c1224bd996ae4b6487587190c9e0d9c5588aaf0c4a) (ReplayFast.packedGroup 6 0xe7c2078bd90436088486282ad152122fe0a281cd16460d241b486af05762aec5a884971c822af20a2c1cd12922c8c1a481a10ad62c9c38186af0d9602bc0a281d7103e1c8a0a2c405015e22fc110866517b2054c2548197155e051408b48bfa3ee00ec80086f50c6e2a1c45f92fe839b2524591834903422c9c3578a8b15322c4c55f84fb202625a42e981cd0d9d2a6631b80af15321a9c0eb923d103e25740894a8b92922c8c1a481a1164e0da435787e70aa23a4c0a987f7109220045b08abb1632404c4b485df0ba62a2c4558b1696c302bc0cb803710d6044c4dc4b4b862e2d2a59bc70702a64c9a59ac47d238d2cce325902a966320cc2a68e2b1cae1c1c30289bd06662c560a98acd8816150a54cd2a915c929be2a89028925b04bc89a47498086010418240b78b46168439387290f861dbc3a48743077e016405b8bab16d6164c8bd9073175a2e9c8bb8b6083430da442681a08cff1bd478441a186d21abc15d81a10cfe24b4499893516463b5c54c834914aa29bc58c492d8cfe06841b486af05763b5c3908b35125a24ac5298b230a3a0d2458a811315992a66315851c952f1c840c84a6f82262b4228ed0291efa2d4428e88331c56395c537467f83420da435782bb16b5068676b8b27064a068477f867f166e2cc4496892b14a62c541568633200210142a38e9d152e18648ed86648cff2c9c19281a1035e1c845998a5516324004557867f15313bfe593832503423b5c3578eff166e2cc452986331de21bd45a792e7152d3bfe593832503421c844f94ed786962c8a74bd01303ae3f942e983f30da20c1c17090bf1d41185e30b843a9d271abc55b4e5b861e0c3476c4ab78576154424c8ab69787033c76c4b5388da15d25a5c081064602ac0eb8258966f064459b4b4789f215d259fc3e50e6d2ce630f8288964f0d14591c6af0d6d1de62a88f76836706cc3bc81c896372b5491b8ae2961f0f3427846b785760da4343cb390df61a1c35b4b0780de04549104ac188a61882558c07700ea0c8a546c24704a21882537d1ff0665292673d8198947f03dc90849e18c9217320e6c829104e1cb47158f7d169e2a320d0c703032206840e689e0941f13dc0c8858f168d27864a48721141119fe0a98664839b1c0c0d081910e42233c0e6867f12930da4426467f86d20aec357867f12922b6a0e6c1910e06068446783690322213415d83690e421abc0e68949892e2d420e6c54505760da49578949129629844f091f923fa0734112880b247d278615d8369255e29842a2854d0b121fdc7ed8845163e23363968f7c8ccb191c8cd4439a5a626b20d8c841135906860d081b113b21abc4e78fc90aaa27320d8c1a103221c8433281b108722c1a0d8c3650e421abc4ea863f0c4a273c7e486f90a9a20e44b886250df220e43ea86af13a625dc1e686c70ba61b3c46684f303623d2a4bbc84113a5233631286f910721f543688ed71d611e460a988348ccb06840c888cd160e064439084399622189437c88331d6620e43ea883b0fde1f2c0d7843915ee0ffc717890311fe12e435785570f221e0c36786d109fa13fc186872b08de106c06586648f5349740ca84670f510af62d182bd0d151e462e985d510822c3a21cc6250df220e43ea86af0a921574200847b0b3a3f1c2798791161d101e0548407087120c631a8eb7106200aa0d0c191104a06824aac22721b120960b4926085db18f497d41a38baa20920d0c1910e4215140d7897706ca27840d0890115ee3df441c87bf0fb21f544678b03092e493c90a81a302120c1c185854d072a2ae48fc923f244106864ea836d119e1514357895510c6217c4d089cd107220cc24b84f703421f544b886d30a9a274c17982ed23fa07945e1868a93c327642a286f506da218c42f89a10c6a49624bbc191119a27624aacf7d1391233e2a28e40919b1c8442689d490630ebc21a480f8c5e1a9c90f47fda2f6477a35bcb3923cd1a1e41986051cae3a5a28fc2210e250bf632990d283231adc17e8373142a064435b82fd06e21abc1b28f3f09322d4428f82b51f2d147e24c8e5b1f922d4428f89950d0e203c4d54191832225dc17e86b706e6285435b82fd06e20dcc3578365109a2ac20c8c6b706aa0bf41b883730d5e0e041c18385106206445918b5314de2a9a0c8ca15032205a485586af05fa0d9446787fd06162d4424b88cd169e211c422879d0e5a0c047be81e11636255459348cd9c722a823fec6af05fa0d943fe8b4f108a1cb45608e291efa3a8452447fd82d22a0c4668f92832305a40c88eff0ffa065400c8065091e02c2467c1690d5e0bf41b282b525d20d044668b4f108a1cb47148f7d1491233646788cd151e4bac880483186aa3a4c4188b53154e299c5a7862d1d3d20c631886f702d210142a392b91062065477f847d015a3d3a3fec1690322064c77f801b0ff925de35b8355140a21e443d9104801f16842d1800f176923d60548e4291cf03fc09247138e620caa35bc6cb0e26143c4f0849912ee274415d82fd11ce1abc1b286b720ce0d2447a854b1422189437c88391046301c27b89fa91eb0d8451f471391ea1b144f0849912ee274415d82fd06ea1bcc1b2906706921adc50886250df220e4806871310f221ec4df9249141d28fe1c180af04b2075c4df49e191ce28124bbc71911eb3c7c15d88e711ea)))) (q (q (ReplayFast.packedGroup 6 0xc142b186c51fce0ccc459c367135d0cce15d92af060a00742b184a121fa13ec47688b3158a28dc7be88331cae18dc32a833291670aec9578305003a158c25090fd26061b147f386f50d960d7c7db86a7116622bc3508a39078e46d200eca870e42064427d801d01e62aa2538d2470dea151c744401d950e18bc353923d0e42064427d8305094203cc35786cb06be29c400e8abf043e0d2c97a8839106620f444b889911261f5494086d51cae1cbc08483071c62147417281530a9a3aea00ed23f003a2aaa538ca87060a12847ea815314e22a6455fc0f3133929c61af8a7095570d7c31786a7247a0ab491f8fe52026075c1d685ed16963ed2554c8ed138d2a6610f834b25ea3c5c7184a918bbe16ca545c0f311da2b1a543cb2914d7233c1824a698fe615d252acf17145d1d2631e865e8b370d9c54443058b361c642cd87490d8a12e435782bb14aa064427d88ed14d6189437c883b107220cc3c6879d0faa395c7ad86d30ba617541878a7d14d2193c2e581db13520d9c1108641101209c4182808920f129a615d8aa915c60d9c80992af14d129ae52a819109f623b42cd87490d5e0aec5728a7d15560d9c9578a6b12b625740899013164a174c7be8f9f1eb529f61ba917294ab1c6c2cd4a398de61b1435084f11cfa050c859811e8e931c6424c86c50d5e0aec38d819109f623b4519859f0bf6181c2d085a30df220e44198b490f7e1e743ea8eb30a9a12d42598f5b0da648347f385d3061e055c0aa81b102160d9c3a88749012d28ce411868b10721f4c37c8e29096218941d289c31fca26623c1c71b0321166e079859b0f062832476c6af06160d2482d86d28f07196c25c86af09321c840c884fb0f06167c2fd86070df220e441987bf0faa3acc25984b11eb61b4c90683df061e0c3418581550bb6440c08547838d5e126415d84fb0cb603cc90188230d161e6c41487e910721f4c7ad86d30df23df437e8e29096612c42e9830f061a0c2c31185fd11ea0e941ef920d02aa0c9c08583050eae1fe42ed81e10b5e1a3c3538ac7151228e420091e88b3703cc50686cb0e46126425c80f30d5e0aec2cd854914f620e44198b490f7e1e74411900d1d66395c15e84b50c0e48340ab815509fe28bc2ab818706be0d8405b87298d5e010c02088ed06160c0a05bc56b016d155e2b58595173e01643b687830aad13fe2d080f30a9229ec41c879d0ad61abc15d83270e921ca404b877100b206bc5d1858f0b260e0c1c08bb1175a2e5c5cd84ff1cc528be15d8f568b37166c40dc3450ad6126407986af05761bf441c88330f7e208c75984b50c0e48341c4815702aa0d7c0d7881b11da003a2cdc59b09321abc15d8a328b3728bc24c80f30d5e0aec52a859b14f52956517849901e61abc15d83490696291c31286f90b3720e441987bf10463acc2598607180e4834084859b254d28be2b5849901e61abc15d8a2f14aa29ee37c8f7d0c4a2cb252ac83910661efc3ce88231d6612d4303920d064e055c0aa81af14a31d240074a47930225fc578811314e928ce37e8be91df128be27981af126b15747734333881612842b08e392606054c0b18333043639e247ac0ed209d22fe110832a905f054c3d448278d8e2c3a332c64b08bd14f623686270cc5073631f865e8343032476c4145810e08f486b40f3828a3b5c1b486af057607345a880f30a8e19942ff85f90c5620bc5218153092e38e452240f3839a06842b5854b0d5e0da429e82bb16a2051459183491dae068459388270bfe188c2fc8707105e211c07988bf0d4e48f447a84fb156e1b5494086cf114e0c1c187810b0ba6430c3a88e430eca020c0ad48f59dae05144c7451d8d5e1b3c28e86d2839b23d4357840b03991996205866491eb23d40a28ed703420da4357884d145e24d43158a471d26290a49aca6f20523b242a98a692592296a47ac6af11ea10140e6c3690576073247ac1451dae068459383690d5e18d449a86a7247a14f441385ff0bf220bc3838153108e28cc4538a5109f61b5494086cf060e04242e990c311ea065a519c1a1028a3b5c749898e945f295455b8a6a904f0da44268a6f0df229ac4198e2b104d24d659183491dae22fe5198e93145d209e1b487f71d8e15342a98a6921fe296a332cb51092a40a437c854d1066150c7158e57166d147636685770aea03441f18e5a839b2d4424a8bd90a7617fc96f414592922c8c1a481a1164e0da435782bb028a2d4424a853d0cca0734315851d1efa2cc481446658c6e404c35385d3247a1b3c3688e9709f60c1c75082ad126907363578369028a0aec5a8863716460d240e685471576125c55e882714f64b5433248278dea4b9a302cfb90ae914f641488270e5a38ac83541cd85760da4357814516a225245918349034215ac593854b200202bc0e6864704422d3c3328849108e212c3c6879d0faa1cbc29e8ae515960ab440f84fb092e3a7484586cf0c32174c58d91c703c2119c13883050e9615f229ec6af169e2124400894916460d240d08b271d262b441568e9d0c3214f42e985df11562b3a29ecb2306922cd456841cd94fa2adc540414592922c8c1a48b2706d21abc15d81450c5614747be84ef16a240a441984950a9a38ac72b8707169e181419981530a7a26f4504901312d2177c554414592922c9c35781cd028a22fc7f28969247e) (q (ReplayFast.packedGroup 6 0xcc258fc5711be52c7631b90309027190431286f910761e341498813200e3ac20aac6ad0da61b3c178815496370df48b94793801e273a3bec1f9052e1e4c3be8737000e071258cc44307452c5e3568f24962706dc11a4b0f89ee3e1a57ac61f08692bc63578f5a82ab13342e983b502a92ba639089e495cb20cc7158ece95c703cc57c4adb93da15544f54ad189f606423e8c13901a21f42565c3c708b506c60d889a6958f3b3c4d84ac589ea414a35bc34b0d6d2afe3818722956f1ad455b4aab8d664b02554c36d10992a5e31f870a95174bbc37c4a87826245a2542c6b50d6d29ee2b28acc89ff193427f4a6b8ca243ba528c02f006612da523c373256d28e67cf8f7c946f156c7ba4a338c9a0a9c33e4a0f8d5618942ea90f292d3189493690e50df11c1e756870692cb0ab498047e58c561a043f28f7692a33bc482287090fd61a043bc494381fa24fe049816e92430fdc8b848ed8aa61acc40848e18c4a3a7c408481b845619fa3fac6b50fd315447e447a98aa21c2c793884484e7081c0dd827303cd1e6e3128af48f0f1af438a4729882645ea36ac123023e1b0485945fb845a3c1a2abc2ef2075127624e8726836707c40d9451d8c6a496a27fc6f51cd513862a890f889930d744b444b58d624bb2259c63125591086026919e883707dc3c3430f82621ce2150c64d05421082186c15b1df63a0a15ec49916921c042fd85fd10461fa471641558d864a8a00ec38105c5003e15e8155092e007400789ba857b0554342830b069249da007c00f0e360644365801d0a1e1c64186830f0aca0af2199c72f16a50af6186835f09f6055424b800f003a1abc35383331efa20e441987d51cae3d6c36985d320260af453085d514be193c36185cb0b9e3f9c8459216857b0aec10f834b255e3c5417982bd0b6239846bf43338d4e0c342a3835f02aa125c007801d0d5e2c7c48489070c4a1be441c88330faa395c7ad8e970ba617545228b1d043e0d2c78a82bc861f003c38c871b03220c340aa84950aca3faa186c4fb02aa125c24c800f003a1abc15d8943127e2d0c31286f9107220f43ea872f1eb6174c2ea90131682296c957851d06ca4a82182c3c91f510af6361864f0b9616c4845837525ad055635782bd099217ec37c88390fb21efc25a84b30962055419987d50d9e174c369830f07be042441e872f10761fbc30085a10b3e23b4007801d0d961c6c38c81910a1e301c182830d0752270c236857d0cc6033c72d430d8f6e1ecc3e0875b0da90c16183859f06be0b845f283051cc20d2c5e082f317e60e0c750899682ab1abc2fd86f910721f5436786d3061a0c3c1ef83a5021220f439788331d6620ec3e585a10c0e23b4007801d0d961c6c38c81910a1e301c2708adb11c20554236857d0342106a0aac3a9157a1ecc2a3875b15aa042c0aa920c89c3174c183859f06be0b845f2834b0d4e404c2d782e514c2297c30686350d32172c522908b08da3f9c2a6857489930af447686af0576003c38c8a32860b193c36192a30b960ed484584c90a9a3f9a15ec00f09f61e0a007c0f3003a0af4182800f0cb6007407986af09c223b427f85570b3e17ec2d086f910721efc3ec87d5096612c436986cf07be0c342ed87b9061e1f1c3ac86d5821603b41dc84cc8aaf1abc079801d001e0c1415d84e111da13fc41188391efa1be4545862315d113fe5908adf1efa18bc1af86a710721b5494087bf0faa0c1c08484b10d9e0b841d285d303a2075c5e544e189fe003a182c00f0c62007407986af0d960aec27f8305152e15ac28788ed0aae151c60384e10d4e271a2abc8ed01e6155c2fd86070df220e441987bf0faa3acc94b8f131471155e07986af0576208c4108f2f09c21fd43cd8829005e1a9c3948ae70a9e147227fc4fb152d055e75e8f12801f2ca4007801d01e6055c53d8839057a1f543ec87bf035e15142b586af0576208c25a8bb5060a13dc92792151caa12c46038131061a0f7c2cb8c0101a2436c199c04500821332182c01d01e6280a0abc1af001e15142b5801d01e62cac0ab82bd892e280a0abc01d01e61abc15d833310721efc4118bb5170a04ac501805909ee493c08d876f11da445a05bc7bf0faa4a5a007c0f3003a0c142b586af057606bc51b8a7b107620e43c487bf0faa208c25a86090bf6003c4b28b4516aa13dc92792151caa175c4768109060e0c3c18685d315ce404c1af82e114da070c1a58241228e2e7a007c2bb0d5e03cc53d88391046181c3df84b510660af4759900d035e15ac5a4920d02ae055400784ff0aae03cc53d88331cae28bc05b455789ee23b450740b781e629ec4198eb30c0e48340aa8157035e00744a8855706c202da007c0f314f620cc75982bb0d5e20e44118607241a05540ab8153169215342fd87bf096a20ec3e581af0ad6206c00787a9124128de079801d060a0ccc41c87bf0faa28dc5a284f70c6a23b494b8a398d4e2b9a51bc2bb0d5e03cc19988391046181c3df84b510663acc3ce8549035e15ac40d920d17d2055c0aa832714a10cce37c86fd1c5218941a48a46860b126424b8b44803b007438c830512da29ac0c884fb11da007418286af0666189437c88390faa3d6c2ea85630d8a3f9c250930321fa28dc1b389ac946f189437c88331cae158c36282bb255e38fc5148eed15090cce5358191003a) (ReplayFast.packedGroup 6 0x20e43ea800b111e1aa401c803b00e201cc353901b212216d431785d30bee1b44367830709e62c9c34c869f01e623bc27b852911e11c06714806c84bb01b43168e9f00da18b437c800b111e01b4354883904ba167c01c803b0ba617542d985b50c5e1a9c49988e9069a2fca12ec8390faa20ec400800b111e3b1c35486d105e620b2036c25d00da214212ec03500721c0444f8223053e18dc12e4701801603cc44745c58c7e189428945a787fe3e9a16ac30b056e0b52294c06f00260f347d54299847a35420e2c4f90d5a1b4a036c3530389002e005871700da002c47582990c5a0d3411b8015007200ec2f486a3250a16d44bf86350ba6178448f897b0c7a1c0441d87ef0c5a197c236871f12e50a6645c829786c20712036cf530017002c129888f0e32002c434806d001e23ea036c8690f06002c03688391c7501b643484fb0faa2bc42e986af0da600e401d800f0616498c46d400b852e01bc039901b00161534786835502d2054c7df86930e36146414c854b200221a4038806f064614a454588e312be22940368ad1069a36e2294c0390076188c2db429980de01cc1aa871b0a323efc34f86991e1a054c0b4800b0a9a406c32b8377045a1bdc01b80350026005403881990726469c143845508a607a447c85c90c42174c3118299126e24ac87a8924853301c40378323006e00ec6e38a8b00db238c185895e8017195c1bb822d00de01b4038807311b22d740058286852f260c49d806f006e00e4038807320360c8c475830b052e253c28a84f71aa6325c16983551b710a5e4c1893b203623ac185807100de0c8c01b8035007601cc1aa82971b8e46dc0cc429792763c340b4896302a6260c80d88eb06160a6415b86af052e14a441485811c7d0a660378013023d0a5e037807306aa3efc34c869f09d609ce2c7851884a724ec4c1800f1201094648685511215092651c8e54848f2b4450741c5853e491a06ac6251d91013e06a863501aa18bc01f8c4d19d6091c1288c1719d6013c67a81c5122e0924139404f84a6094460b804f01aa00fc6268043198e082c2d285a719ce32fc20b88a10476333c06c82b284e7094460b8ceb122e105c8408ce684a718dc06a425181aa18dc01f8c4d01aa184c3068b8720e610cc679424987d20f9c676841719cd013e01f8c4d0086331c1418ce504ee333c132804f000a000c028805300ae01541248e61197e094411b825319be096414b877d0f1e0b4c3b28c8502f232c4193815884a70d84128c043198e09247308cbf007e313413b8ccf04a208ec11c8c1719be0634679425184a2092401f8c4d0086331c14180d50c1a33ac45688b104a622ec38a87870d8a22dc1f685d519e9094e0218045096909460218cc70492398465f803f189a09dc667826501aa1844001805100aa2e1c32d91e90c6241cc60b823b0531092606a862f19d6010c66385c319ea00fc6268277199e222432e8247888e33b206ac03f189a091c05c803f189a091c06d8ced01aa305c06c8ccf00ee010c6638ceb03ce07ac84581bb0b8a170c65f825d19ea19f411d88b1038b071432e8cce848f33ac5c3803f189a091c22b8094848f00fc6268043198e33ac5c3827f22ad07160218cc7007e31345c38ceb038a09cc8ab41c58cb6010c663803f189a09dc10380d9056607141c78cd6838b095460b803f189a08dc001805100aa421c6758007170e08dc12891570492091c0e24251846e094c12881c599be32fc16681c49e3f42d478ed07f22a50a6e32e83e305353c5e3ae811c9e2b46144154f0980ba016c3c087b922960c2c2ee4f07819e069a782c3d51ded3ad606c8eb49dff085c7804efb834e46fc14b4ef9842e39ea47ac12911e91e163c2874c9ddb19ec8514ee787ea44ea772c3f50a2d3b5e2818ad10a09027e04380cb013d00363b7877b0ea604cc0fd82d1021600340e44eb584f23e82750c0ef1d413ab625c882a9d4304c40854e9d86ce276255cc08721ad1c4e15d821f0e2502d605a8a778e8e1db40ce459b8b362ae252cca771482003c52c4e979e920d341a58ab89aaf0b3c1688d5696772cec5094e938d4e4b6c8164e899442287c73ec5d5143539e60648e6b8262067259dc191167512d67858eb5096939960c88a129cc718dc2f091cc9cb70fcc8ca4e3f95a21b4a718c49b1f9d17d631585d521c63df22f9c5f30bea0202716c60d22dd37ce36284a109e129a632a840108c923364668a689aff192c026804708023c1269bc64f0d861742603c64b08161bd433e90a108bd300601c8e6489e3012402684f097e70adc18584ac97b31a649054bcb9f0a02ca5e0c56d1a6d2ec634b8ff0975b03d480a4bab809a462a5d3c6af0d76280247cc11f11f12e8e20084290736117a558c0d715620e525cdc36d13612e5e1aa9104970b0aec4114b6b9d461bf25b0c34d0a252d761c58ee496ab02f47d0900888231a9c37a841125252d3e35386f50942158c3629294969b1ac43864b4b8932208a5a2c3691e3920fe31286fa8f5b0d1c3d6883f0f4d2d0e10b832296831a9c84581e704120b8a59bd0ab067a0cfc3498699058e184c30c823324023ea41cd802a966b104c2a5401d8d4e0072598c49b0aaa1acc7dd4b2d8dea4522590cb210e012ca65688b5d09ea2d32593c6a7007200dc1734b258d4e0afc96d90fa9647003c4e64b219e2e))) (q (q (ReplayFast.packedGroup 6 0x38f415c90b90bfe0caa443cae51ef921fe00581691c4a0d0a439c047009a117444c88730ad221ec438804d008e102c22f864b10a2222a439c899008e013422e854d1c8221cc43288770fca3bc47858705110618ec36385d090e70134023840108be19447208873113121e6785888290e721ec43b888310d61ac43f4486d8c1a184422f432d86920cb242fc139026e1b4a42dc04d009212848de485588f63e0c22e915b14ad214671d8ea311d920de0058231235d207607e90e11f41116622c8ac085cf1a9c17344d989b23fe2407cf3d1dad1eae3d58ad1142613d450047ab93de27ac27c89f4813f08f404f47918016397a3c3c00b124109ee06c8fa1080209ea3c1c133001a3a0a398c02d019a1cd2389c07900ee17da330c6d90dc6040a2f4c3f51dd912b6064917489171f543ce86af0616479418085d317a90d7613582691b0d0c0e6378c6704ce31d216bc29f20720a1474591c0848318a410e829304810a5e097812d1b9d098650a836913a1097609a80d1230501c635382c305d101be5688e6509ea2c02031c13f1ec500ee097811c807308b4143403787023f5a01ac00b09163ef200bc653244a081490c40118016012441b400b802e002c01a88c1007600447f2889f0072424431788fb052619043538f690b6900d6008803b1fca00d401b88b5001e228a01bc011057600e401d86a70b6a174c00b800b05ae17843d54035806a0d2c01b8731145d00de0058854806b004401c803b0c46424200bc3030021005662f82691a2d004642d806f002200544bf801712024674008800b002a235c00b890110b620cc72b83672079005e008806f002a25fc312885b0016235c3208037006a25cc03188b9002e247c7be846d1d5d018e00886250016235c32087a710761fbc331866108da174c031891e806f004400588d705220a4c38988b8806b004400a8035007600dc48f847b08021e1a01bc015002200dc01a8355035e1e0c0c7893b0f22258a00ac00b10aa01c412e801505220a4c389885084bb01c442d800b10aa189442f807386ce432a038c06f110d005603788870e2e1894039885b0016097400a83731182003c46240158c4a0d94865864100160054038837303ce0c2c3578fa31032274c2e9925084bb0d9400588d321960dcc47e4073807200ec12e868d0d7a01cc03780710d8617dc2da425d9fe2153496b91730e2e216c037888710da21cc5d382b7093622a2129cf9f23c901be38e806f06aa004438c825280df1c74008806f0e32260a037c01100de1c64475406f8e3200d401c881f002222e4008834d0016235c037801500e2079c191830b1ae6078412e897a84a31a9c7274063807200ec9324017806a00e4113835304c10046008884300163b3c42a40138d660d72008c81d095a18ac128800b007621e400885e911be24dc46288a3069a1aa414b4011895a104c03180130022005c4074879806a00e41b0881e90d31acc2a98512895b0944256881d84a224ca256c035007612cc482435d8aa61c1212ec62f06b90946005803b04ba094446884ad143a03cc76788fb108a0c0c39688e91efa1e9c48a92f7115d1e0e01b8035035e15140cc44ad801609444688ecf108a1cb47be84ac85af00dc01c83451ebe2272128c00b0d6a094438e88d301e6230400588d300de00d401c803b00e2207444d8303064622f43d3834d061620e416b900286bb00e401d8a9084a31c7412e835d1d9e21143968f7d006a00ec12884b311b90946714825086bb3b3c422872d1efa1ad4037803b00e20b2c3d3871d06460d7448d92f711690d7642387d5006e00ec18586d309e62b442a28dc684bb002c01a803904ba0d7438e87831196238c4af8ecf01e62114479872d103a1e9c45247838d6a1fa43908e6486bb097435a800b11a2256c474836d06b91c4e1ad924686bb0adc5ad43038d4e3d5212ecf5304a218b418186b5001609741a2835111820a5e1b692d084bb1a9c35a800b006e00e496d8e4f056a2304479836d16b509463538037006a00e412880f304ba393c44f881f11f509761ae8351113d094601a8039143a22d41ae881e8017002c12e887880db18ac7c48e2e8017002c03685510e2501b6128800b052e21a401a803b00da12cc3fa895a80db0944005886900da1c4c55587e91fbe21fc35889150bc62442389c251052e01b438e895a84a3002c71d88331c5620ec3f786250c7e15ac14b87830e26174c32f846d04a23b6a389c00b1c7620cc71588ed0e2521fe14b886912823f7c483478f9c7620cc7158eda8f07100401a803b0f061e1e31a84368f07002c71d88331c5623b441d87ef0c4a119c0e685d30e270a5c434800b10e621b43f488410d6221fa256c9150d4612b214bcf11052e214442f852900151c066478ca70ae632aa35bc4dd0a2114a635a86b6895b00e401d86350b6d0c0e1b4834b0e25097638f806c82331e9c1a6830b056e4ad2036c5290e0220cc71588390faa1e7412e800b111e00e401d87830b6a16cc34686910c1a18bc08c885b0e0220e43ea800b111e1aa4036830b0da501b6036834d00e201bc29483230e0220e4005888f0d5200ec16bc79906160adc25682d7095e2f4208cc6a9125e237c49985cb06160adc98d81db0da6153418184f30232130c27589248f071c0441c87d5111e002c35485d30da20c2c42d85298e02) (ReplayFast.packedGroup 6 0x13c40a2856b16ea2dfc2b68bc9171e13ac0a68081179a1a945e486f30c3a1854307868f06ce31341518ebf050d1a96379869d0c3a183c37b8bf9071a0e4c3918183030a2f6c352825f1d2d2f3606b86f30d3a187430a860f0dee0abc33e8c0115c20a1c1c8838d05c6096c74b8bdb0de61bdc6234bc98de61bdc4ec4b7f96ea186c30a846101ae116c1e181450de6183c2b58bfb16fe0e445eb839317921c8c33e82f505e62e1c5e2813f15c12f261c98bcd0de61bdc34d86950e3a2c4432e8c0f0dd213ac09f8ae105e62f125bfcbfb181a0e345f6832702ee2e425bac61b0c2a116c1da8fc7028a2dd45fd836917f61bdc4e984b507220bcc5eb4b7589721bd437b856d0aa2281c4e78b8f17922dfc7638bf9108a060c2ff88f516e92f2637a86f706d2273a5c7c4dd17ea30240318187171e0c9c5f34145828a2e041c2839117e20bd45e941458d361a5460286f50de631bc278861b0c2a04fc08f801f01fa2e3468c80d7017a099422d84dd07862ffc8b088ef03de2f24601838d030a41940a28b669a33186c30a846084c70f6c1314d178de61bd42b44bb3977215b45d94d018c2a186c22d42db8d4e0b6c3504cf7849e48d262ac043007e3152675cceb19ee08040f98d7a99ef33ac6b381f71b3d33ae0fa820303fe35c2231c20325050ef6262915508c60ef23d7c2770eb3081c0f3434fa4d20c9c3ac87af069d339e16388b899af0db44d14ccf8616078461d400b867a0cfc00586990c321742005ceef1ca2002a538c3711f7e17ec8878a708c07180c9624a4587de124a2f8c5ef0be20202521ca4309ea2912663c8d71d55052e0a580e50f0d32fe1118cb18c6e188258ed0111d9d23a61b18fe520263e2c58e83f3062e23a2657c3ef214532ae1ea9164993b06dc0ec4c978c2a186c22f4c8f8ae64a42643c0ed226132160a685109867422c105860a984b01ec78d4a23984a288a536c1bd03d1299e6808c8705a233da243c7031482121c5334a5b954215545534a41948215442a98a5a948329b42a78a649447288c5204c2181b20202576c7170ad10a66637829914292b9e200865108bd2b86025820b0101297610a82b2890f155452e4481890e12040404ad78c221834023804d08c92b5656b85510aa62b5256bcae10aaa2b5a56fcaed15ce153c56f42999dea281211fcc33053208e411f8c2a85330a646104a3d86d228f263ac07900fe0aca637cc6f141a153c5014c6f8aa615444fc4c6786da267a511c36d144530961b48c24988f317c1b38c4698bf2684626c3691365311e1b689d898771ad41804c3992da274a61bc0ef01da32ba616c28108821882612c36714552fce32591188fff0d2454246ad8a9e2c5c32e8b468b7b1284462441183fe436a207c40f082112f635687ff0faa40ec2de84bd0d9d191632292c697b332741688d5897ab379c65382d31ac12f4618586af0da52eae26a850e974f0d840c7474980fa3fba313c62708da1d2255ac62b1f123dfa352c35f0d4929e6321863f15691f6e078812b064e3bf40ce40fb8a8203ec08b459b8b360da41b68a788c170b8c16081e6882b189c3f784150c15141609785050fb600ea42fc0cd22e917fe1a485fe8f9b034436986cf10be1f32301c6030c024c5a0adc0f102b52e5e0b48342969b1a8c35048bb86a222ea3f5c551169a1c2438587eb1c912d7631b91cc96b700bc09880cf0e550a6e100829a969f03c4261811c851708b41b8828a969b212c41e855120852ce63218b4c966f3ca48a092b096670ffc87b8f7c964f39944f74b0b82120c1c1724b01811e02c251cc3f709250d5e1ab8a3895e30a4c9134ae3805a00cc61c8c2d0d9a30da560c6350dee188475582330a3a00aa558c6251d8223b2548cc3b184a16ec6234a71858e236a535c0df0565295e59c91ca94730afc01b8f8a930720ec71d497fa0ae0b4c3bf87570215002e0058b368be7002c2f9497b80162d3a208c00b082125ce0058baa92c7002c5cb434380160d0a4afc00b166520c6005883092b7002c917495180164b2a4a7c00b21a925060059314820f002c083493b80164aca40ac00b102924de0058e429267002c910492f801647ea495c00b1d7524960058fdc9243002c8f7491f80163cca48dc00b23b9245e00591aa8227002c0894915801646d2488c00b1e5924360058f228843002c210490b80163eba483c00b2209241600591249203002c72e48fd8016430247dc00b21b923e6005902691e7002c7b848f180163dba477c00b1f0123ae0058f6c91d3002c7b948e380163cd246fc00b1c4523760058f2a91b7002c76548d780163ada469c00b1a3123460058e6e9197002c739402b801600aa040c00b0101231637992e491831a5c34d869116151ed600583f50f6922f606c8ab08fa30f843e84899808a226245dc2bf1d2522e634f8bd88323064457148a18aa2254241bc61d1141026604c88368bf71bdc2fd48b78aa63f120bac6a702e9042e094810a916b03bc8a144a389463baa392c3750e4922c63538fec915f1a9c7e948ad8d4e430a171c6a705c50ba635382e885cb1a9c172404f8082013a454c5631be522961a991ea88370f6420d48a38c6a29c2450c6131f49227e3638a6a8dcb0e6c372489d8aa23eea392c2230e49226e00583f9042a3cd2085c0ed021522660688f04911f105c25645ff8e5a)) (q (ReplayFast.packedGroup 6 0x22a44bd44098812128a0aac68902a9041e01281068efb00c43be436386c62482486c63712190a6e069829a8beb18f42fa494f8dea253a49dc6f51275108637b84209237187c48d4c0b90ee21ac44186b11f9100360068e6a96770114605471586fa1c520c8ca1303222cea0ddce71037604120adc08902b529ce17a82f31989121e2438a4114e518363068613050d32066a68d210cba350a636cc6d01a2033c6d84c6d9a42034c6a14c5b81a2030c63c4c57819e030c6384c4b826e04ac66a4c498f460b240df825a859b326c64c82cd19252e36026908307922e32341c9c7131226d4341899e8af71ad42bd4c2d81b63e8251ac1cf0b6d1c3661680948d6f1adc3864a2993a628d48658a289853053c2884c218a6e4812255d1f509550e7e1cf84aa983306ec0f34b818c7a19044d646b7819e1ada30bc60d0c2d2b5656a8b8098270c641714c0983ea360a447c0df111d0d760ff8ed886070d741818c091b51304620584010a95023604680b0981f14bc2a54c0d9cc229b41734c0b808233a2604c26d1ad9300e11288d2980324541724bff8e2e1c6c287475580821d525fec2c105cd2fe60a1904697eb079c0824bf1829e0c8a5f3c07f21492f8e10a8b6286bb0d741814bdb840e29b2125c24b04aa18825ebc6111ff52b7e306930882532b7c0944aeb91b2195c5754bd391b6117a5e6c65d1bdd2f266cd8cca849b095c1264bbb8692262a5dcc1311db12ede7358e8701212e560108b9497670d841ca4baf841229b259acb35175d1d560228754825304a463f812d19112e4e5c9812b026e332432e8cd8966b033c59a4baf966a034c0658c1a9753008c91d4ba5974a370467082f91b092e965d28cd105e6330a5d2c2f505fe35d25d0c2f505fe35da5cec2f505fe34425ccd23519ee3f8a5cac02502dd2bd63098af4972704ac09b8cd0972302240594b8f81a20104095918d1e992dd60208b74971b06f40154b8981a24a1a5bbc04116ed2b560678ad4970f0bcc6594b8191ea2b525bfc0cf1df52b7e0988ade91eb034c47a488f842a223a5bdc0851d0602d43b782932255026e04d802a96f305940154b77808a010c6604b75808600fc6244b718096081c0404b698ae215cc6da4475840611d25b3c08523c504a60998131025232d25b1c04718412cd659a80c901a230a259acc19019a346a386c70d18ae030460c4adf826e04ac6404ad5a0c6417c636470d8192030c60947078d6a1c320e6c63f039a1ad43834a77817203a2087c1ff021d18560988614821f04cc087831291eb031462d488f8bee34dc040485f87aa383a3d0c04d07ce02023b0ce170ae638723aac03f18951ade06280cb18211a7630e86ed0a2e0e048b9461d86321c8a30ac135025232e2059ca77016513c60958139190512b606d8a4488eb0f943d044638dae0482151c0e10925098e2718124821b18dc35185ae81431bd42b58d0101420434131856f0ae218745ff8b77031205ec1f581490a9614445b38b8d082612e426e84ad17021d0c07887612261098e08680a11a021bd42b58c0516f203442b98c0b181a0fac0a4817b0546062489d8b910a9614445b486e90dda104c26e8c0f17ae12b4027813708c61d0a086c0a11a0215ac0868475180a15cc1318c0a88eb15ac2b7857117fe098e1f5811d8dda3e62086c0a1021a2f5c2b88bd2821b02842b5810d023a15c430e8475031a05fc131447582121bd4379869d17c60b94167847484c715c45b380c90dea15ac30e8b8d028b051459a9174828b04c4742411d821a0284098802f1a0215ac60280d10ae6302c60683eb023a06340bf8b69172205143a1850f0a221ba40a18c0f009e118a0a2c88f10be1ca45fe411d81a204c40178bed059e06748b48771000a03b42318b87181e1ba43aa410d814204c468084b9028a301406885731816303426e8b8701da04345f682cf22d104360768131031a05fc5b48b91010e047483c875f1e6e1d4c447885f1ed604320a2c4b90dea15ac2b785710c3a2ffc26e8b81190e23d43af82cf1e6e2f8c0c6817f16ce2e342a580c92311028668080a10dea1bcc34e856b175e2ee45d98bb704c6051406680d316c62e640be8189031a0e3c5c48b7117420b945ce88b5059e1d443ae8475097213744158b7a88eb2b5456f426387d6049c13186b716f5098e0968129173a13c45b8414587d605145bd84dd028614420a2c14507d62ebc131847507c62eec275c6e923b111d6020847516e206240bd851116c62e2425c90a901e23c5a23ac041005e1cac3ae8ead0a21098e0208145175e1bd40a78149173a2dc401782630dd2152c5dd841307c611d432e84eb1731098e0208baf0de61854307872309d619f413188f505f212e41f68b9484c700bc16882cf17262e840c6817f16c62e242d48263175113ae1c182f5174905161f586f309d614640a78b9d03fe080c5cc814517751d561f584dd0d4b050c28b461d8ae2300a278c6ed227513ae37486ed1776080c5ce42a3805e00b45bc818916d1051633b86e90e45028615186f50de615ac14c82a3028a15ac30e84f109d6302c2098c0d02ee060c0c2818717222de45b4906501de033404380a10e861d548a1839117ad187660686f50c36183c2a58185086d13c60a6917889d71bd42b5854b181a15b460442a3870a186c30a846101ae116c1e1869b0d2a) (ReplayFast.packedGroup 6 0x196411582e3036a0a3a305c40b0dea0a7c1128aa3036a182c08b819904aa188432881ea9547089420586f523e6045c0cc824f04aa0704310869f089214ea23ac32f00de058c1ca84750c3a23aa548c40b125e241429b8b1888eb0cbc1ca806f02c6102c302912905460fdc23a853b0d22446a4bfcdf90ade34ea36fcdfd19e60bfc6cb447580de058c19783950c0a44a420586f50a6e1124221903908ea0e8c48281bd0e461b7c7fb46058332429c12c4475865e01bc2249039046e1d240b181210816242c37a8179049a11d41818c5e88eb356c6ed8ce31b0e25fc650432f80de1d240b181210816242c30288eb05960de451e832f0896036c2238eb5050614ec51c8381217a475c23a8a659aa2154c35bc9eb1646280223acb770d6e35246158e211ba6292423a46b79ba233c417c8d94865f242c1bc865908160cbc8fc892f08ca0e0c11583e9159e0f3a197c383070201bc2a68605147a242c0b183650e9204840a98a5914ea0a5c35b89f709ea2c0c1978a648d6f1adc6208c7b1a8a2dec6d94a598d6a1c244228a4f8e5a293437c4a49805a2a4443e4475827611d251ec0e1011925060968cb891ff23fc27d84f5154523fe54d84f9152923ae3a48b29022e0a8c0cc470ba17a1c8a302c5df0bcb1964111840b0dea32c22efc90b06f113fe53c870a889f31d4851406f921601ba21acb13046a06fc171431d8f56386a14dc6a909f618120ddc3ef07d20e8a037c06f0c620a6c94d8407213a124405684350c624a6c056909d080e101437a816303760c744184435928218c494d84050dea06ea196cd9305fe33ba0ddd1b10c9618c421a9141011e08d441b8ba3089e39dc2ef81bb0d1a474214dc47d00df1c740378195065a0a6a207c2e3218e1a7c2078540811f18840478b1285371bd4205864b053641cc2f284ff0702312c161911f129d13fe37a864b05361794205907308be45ec27f45e58562358227fc5410d220e54983866d129e0de2196c06f032a1bd4586829b8c96102c31988de80df1c740b1832d00de12446a08c210a72192c55e829b071e0e0418a8c4b058623fc2f286230cda447c475907308aa06641fd8109074a354451e86f910721efc27f84b6947b28f41a589ca8bcb192c33f867d045624142f283c91492117a47fcf910d9241cc6b842c39242354214dc32d00de124455e86a70a7215346a081670dea0b0c13282a7072a0d9473f8ac30cfe188c3369055149e29647088cef1b66387414b834b008223fc14d4acf83ca0a22561c3650922192c29c8163184215340a986f504360a04115845f120a0f2436486a1056a354459e86b516ae274a161c64b04fa19c431082c316260b8a55ec06f1a820cb465d4abb869a2eea524d07301722922475d11f0c1a41cc05c8209149109f61bc839480df0cb40b1806f090612244758219828e39ec18a811680df0cb4037848911d6120c20586750dea045446e8081172a075410c406f881619d4883836508ce0cb40a986f515760de45ca827d045624bc2a6844323ae01ba55dca4f1d2e37a2196c1630dea18cc1568d75060e2af42488d410a9a308429c8d4d23d2192c112867d120a174c55d917b08aa0f247f2832d1aa23ce43218b2f173503a605580e8957b35d423381530dea102c6b3864b1aee47a4112917b125e153433a90131586173455e8d509587082460c4abd924201ba55dc2ad0c66192c33e845f074645042d4881e865b274c1a48acf15862bbc1248ad880df2aec1968af313a601bc358860495772aec8248f0b15dd2aee422884b0e5a1cbc7be8abd1c9a2aea6bbc1630816359c112892f120a308458c4d75855a0e5437a840b23d20de265dccbb136a0d344c54cbb86920d2c4c44c4b9bf237d42b98d3a945b0d241a58a2c967b192c22f8f39076a174c25a867d03b6184c1444219872a09f410c4b2f8d5242ec3684b2980f201f408b88ea949f2ca459784f909ea2cf227fca4f069601ba18ec22b09fd0a5e625829719750c6e18e831a9adb49f41714d319bd234c42b78dec9a8337a469885731bc912462488d6d0ade15c470844919a8a35242b68d40891b12442468080961b199c5864d73836e08348124c3d8ae630f26b8c6f502c60b640cc4d6d9c2a15cc70d4d678dea3bca5c8c0c3172135863388b00961b19bc0708b0095f72bec5864d59994637141688d5c972b199c5ca4d5381e627526a8ca2113b2003c4fb4d4d8c663b3267dc9a5001e2682629c5711bf9313e629826704d6313a629cc5304d233ea549ca9306ce2bda301c5510932180a5cac66f0c41026e5ca8ba901fa026a590c62d043e2c824cac9bf13a21eb44ca4d118c961192615c0cf019230aa680c149257933a6023804d08b922fe45f832b043e261a161c2c1058608d44af4ce193aa0dac4d74cd99de23c2a668c63125850c6e18d8080962317840864af395e613bc4e94a7596220cbc53a4ccb878e00aa664c4a125c133163128ee899871894757883e998318fc31e8a1a99670d9c4e9492192420db44d04c9b87aa3c5264cc39707a60eea649c571033d322646d9256990f38e42a54c838f820eea626c1eb03812d3e3b78e7895e303c4898497b8186067a3e8c5730fa124861b38c4c91eb04e45a748a98c522bc2344c0cf11e913c609884f083e30fbc8c841c783e2071a201c403260917a62cb85e88947))))) (q (q (q (ReplayFast.packedGroup 6 0x374a151c0ad09210a5e152838107060a5c170823d148202946a4410f8922066420f8429021e124423e80ad0e460e3c0a888fc821f12440cc8d3107060e0423e810f0e4503de6128116815b11f41ca80ad0e4502d607d806f02c634c42488a3d033203dc15282a302ca31bc05a80db088202f41b88f8f14e2443c34f866f005606ec24940b59a92386c09c80c9092231f41598085047a02d417082650cf6113a151c16301f6124451e819901ee01bc49f82a285c336dc6d9856f1a3d0a8e0b180fb092228f40cc80f700de0a8a159ca411a92386c63e80c90272021489b819c854b3114620856f18390a8e637816f1a92386c6228c7d01060324059c13901650966095819c81f701bc152806f01f602bc0cc816301ee02bc209823718de044c08b81271a923114052c741014903ee07d874904b232bc480810d0e450a2634786950de1096607d874900de15a412c82b3051205e489482a3208e0f441f48b3b18de36dc6a48e1b1c4232b47038cf3019e12bc10080ed061d09663a483f70546066412c80f703ae045a159c7231a621d2493e810f033203dc4748116821f1b2c0bc912918de36dc70d8dd3195a381c16784af021d0a962b484908513066407b860482c701bc2b440fb80de15a438e8c6f063902b623f84790f21029e4bf8dfc811b073450f406f814e01bc391808d0326453c20580ad028e187407d40ad832a242c85e8163213a02b414486590c6a24ea144c37914ba0e520b1d0bd094e06546a0890b02c60de41ca8c4b01be085413e82b3049e103a0b1c40b0dea19644a785ef0bc232fc1e7907310d90236053808d0702312c248853702c635040378381071e242c37a87230c3a1b6437186a1059206fc0de827d0c1a19fa13ec59b124208661a489d8811b029c0b381631a82242c046909d0c6a20c494d802902f2300465d41cd86d227520dbc27d1339023605384910a9a3504485806f011a1c8c0db829f054a24cc08481cd1d2e1e3c10c41cd960e073210cca4d13e61be441c87bf158a29841a58afe836f0e0c62584910a72350437a81b712420a241c18c4b12420aa473f82190ca22a347314289944609f61a589d8843307ac549846d1749070610c8a1e836f338450f408d814e124429c81670a9a3504485806f0dea0e5439181b70cb232fc2a0808d0382066453b8115039b17c46b681d103aa241404083ad07820fea0e0c6250cb20d940a9817920e6300417082e523960f2473082b524fa0ed414485d3043607040e68fcd102e0d2c57b862713a5073654b9059108a47b44e941c18c4a0d944ce9059039a11b4525408d8dea124429c8659197e39fc35181631a823a5c0468199002e2ca408b807b024e09f4248854d06ca2a5c42487ef0382174c8668a2d14750706248854d06ca2a5c42487ef04ca15ec22a8283038233ac5bb8b350c7e10b452183e508da14f427f8797005a306a2bdc6592396399c90b8c9d0511150637a84910a7206dc32c8cbf072a0d940a9854d1216296453a427da0ba09f411e8c3d1839023632c86a320e602348e58079002e3a541e78e6900520a24309920089ff36bc09c8a490f2d10b659a84910a9a3104016842d0af6197468e442d9b5e2e4c32e8797084f0f64704427d988208f46d78d1c83831d846a541b78bbe0e52053c06f014e06dc7258193032a12a405681c1028e045c18a84790101070680f81951c9610b434b8691155e242c39186f1089224ec33c827c836f029c37a81b70896036c4978fa1045618d48ae41b783820e3c0e08163014e101403781b70332109c49790fd0e461a7c85e8901042a045431a85410bc210ec30c86590b523132213c1b7033207040738163014e01bc2248479084e13fc2a0c4050dea18d44868621022e08ac61244ff85820454171820d0101109e05384430a6e182a197ce9d136508666a98a1c836f0704053806f0dea44a4057842d152206dc87e8723217a206c33c41b7885a02bc8948449212a08ac0db86790b65070619780a711461014485806f0dea11e423f82191a6224bc87e87230d221a7c34b87910de20e541b281c10876185c3098d0e8383174c2d4907d0bc20b8c8e18e591d2e07040ed8541047e13fc4248801105a285c3128a288433029c1978405043218d421d42198886112429b80a708fe11e419784050dea109c310819902c60864485839506f208ac305c403120914fe6178c1505f2308a197c0a700de02b40bc842d065e24bc391853f036e242c23c867f0f2209f229fc479121643f434f8723125e1e4485e853f165605422a0c5530d060d344c8453f95c249ac13e432f814e01bc89486f5089211e45489095045602b4485827d0f221c8a053c06f08161d24233832f0326065429f854101f60a8c07084490896110c34b807f07ee1724053838f0e15029e2a0853f0a9a0654485806f0dea029c580870b06320e0488f87ab1aa229e435a84759ca61c12053c541094e12a434f853f0a9a065448586f5014e237c126802b0c26188c20781c106323fdc7c8836520aa3542197c32f00de1d240b181210816242c23a844b089a036c223892f0a76291451c84931f421a441e8860b071e09dc14f90bd16ee28f453287ab1ba2351c70f8e031886080c09b80330341182e1158287036a16d223ac32f00de1d240b18475214632bc1c7807f1522182c475844f0582) (q (ReplayFast.packedGroup 6 0x70601b8545141900de2a485810b2600dc175860b08de1c7c0e08aab0c7e3df44198e2b10761fbc31589ef0f3e1adc7548365132a14e436390df1f8e2bf412445399efa20cc71582fd107111be38f89cb01e627d2175c0370b2616042a285490ad61c7c1aa82eb155611bc4f289e713ba189471d883b107220cc3f787d51c56448c1b2910f05da278c86f82491f8d11be5558355106a3df40a988331e1a38ac3cf846f0a6f3b3c4d7446fa1563aa41b2833f067a08cc163802b08de0f1c67342eb93b627cc43389f50fca38c456d82eb1c7627c441c86c710821f5429c85d323ca26e201bc0370e3e3542124c4a511b500de2a4871f13d20d547be883b107220043ea89f7106a054c78690ab143e28844d9932514364b4c5108537140615041248109242a0e942e9803713a1182e4f2884d06d227222f5c6410c15179e36088f1115d14e635382bf115e23e424a85e6870f14e42f5862686ff0dfc1c3833a8f271e4c5054a3b8faa120a1cbc397077515064f48a2113ee280c2a08f7c947303cc4e64a358ff2465a516c40b24ad28a61a888b08e0f1c1c59c86471359127e1b689a888df0db44d342eb9c7620e43ea883b0fde189450789690bea48cc933804303e611bc175449d893e12722dfc6ab14090bae09d82ea83bb07742df4a23a4de2672502c63d263914de4f48a21140627dc29b8f7c902b39f451042fd968a25c44e942518d8e2bf440a82fc806f0d4415f825105ca083c1c080371f86443c309902493f7256c1be834293df0b0c3cf8ea893a3271c1858a20937f3e5474c8394932b0da44eb4249944227a4501824913ed085e35486d0820b085c082497f99d232224a0c2b712810eb607383ac883b163477342b3883a0aca3f2cef10fca204234ec14f0d3925061b68cce806b152401a493b8d322e321dec3d7077924be641872a9257039c1fa8910844b021c11249218b1a321a486c3f50b1a428a47ec4e3024523ae32c8a5691d301ac0328492811f093404748df8a1e016245ac23b0ef922ce021803f18aa318c2b98c648fa3345c3e8486d943a13e44ff485f91662752418cb1317fa08d23fdc1370ff520b637a8e6c9037115427647fb825a04ec65c47d19d7215a23cfc6af0d6a28823cbcd2305f2344a114c0210032007c114895e8dbb1b746d140ad87c60f8442f408b815a022c4a08d268ec319d422189e08e8b2b8c44647418dea102c826470b97ce2fc2373c98b133a03cc4cd46dd979a379235fccbf040913064f489e701e62722135c26b09811a0e1018c088c532e845398cd48c3b15cc695426b84ce09aa28ecd7d1b4209a463944f19a5e18a430e412f89e204ba0e5c51d0056072c8c74615997a34a417c8d1487f715b468e412f8c2a0fec0978c7e8cff1a0c33f8e1307be37fa341c3e10d0502b609c80ac8d1f08d48ab468387b60f8c702467f87ba0f94700450b8a1a142c040467d970e32d2135c26b18c119e61048e8e85d70f8417546298ade15b469646279bd6131466f44c19ad231aa25dc4bb098118766f385731a65055e58b90f5105217f40ab460b8526330a302c49b0a9e2d222f8c4f9141d17be27c8bd08bdb1aa447045eb897e131c66e44bd8baa12f22f3c1531665177e0e1927a8af7194c93f42438c520a4c10e82428aaf19441e285e724fd15063eb8b0e8a7337846ef84c319b514de3eb924e89ff1fec919448b856e122a241c48312d112f699287fb1151121e17784bc8907155c933447f8ca2488a23cc5d31639113e35f86a3219d10b635d8b84883f2f646de440f84d609b46b743fb89e2185464642a5805a07fc11e82a4879f273c1a489bc878307fc1008dbe820b01fc03d810483b3083c0ec43ad8cf6291218ec31d09f613d456e431d959213e45694313a4622d52187ccfb13610a9606982a508da3d42170c5ed0bd60202159c3ef2435027e45a8745013d04164688104854b034c0ff8e2685470a9c8e242978dce1b74350424b8c26186433e422581de466493441d199ee093c01091d482c71bd42058c031a99043e06f824b160101be0dd909e80b30164485806f052d02d649582e480b301bc087805925160a5a02cc1d102a601bc112805915f62a642434059821e37b40378225016a0b2c08781630d960c646a48e1b1ba6016409c87710f3e0c4c0fa820303f6365c7108d6507da3eb4730429793de28544fd8aab140908960e880b502262ea491f40b583a20a64087806f016a37b20e8c10f00de08945938319081614ec34f82e303a224ba112c06f054601bc0878b27081614ec348892f044a073c14b8b5d10164902087c569021e242c0378261142a213450842a384c22652087c90b021d0a5e31b8a3483d319c41ca41919a5637643e88dd6821f01bc08741639cca2be41a58a52821f1c740c840b593a20d244df40b38e3a2c9a056c12f027632d2045c1370256334a037c06f016a444c0c9406f80de058c0458383071e0a94053408b816a06540b1849101c2064c059808b088e11340878395015a02f40a3878720e6088c143820911a2120c391861d0db23ecc0f48025022d043e0b18381016a0654059806f0922022c0708c6f017a0a0c07dccf31ba60be46cb40b3816a058c0378c6f1a12352470d8c7d0112315c05940b580de03ec05a81631cfe34c4209810f02f20a5c05382a3071e0a966378cf305ea) (ReplayFast.packedGroup 6 0xf43598019102221143968f7d10c9006600c8069008e1554438404790ee153400d8069002a01340238485104a102c56b91c31116218c72c874110b2220c1b580d4803702cc034803d0aa6005400d848708ce220c785884b0e5e3934435401b80322c9c034801508ce006c2a68049124e0a6c4a6404980d21acc00d854d00322c9c308801508ce0124474857508ea1fc43238e2b0e120d940d188d50536231a024c0690e06005423e872280372c9c034803d0aa6006a01ec01910e1006e034870300322c9c3088067002a3b94233804d0096365470687230cea0e7470f85bb12620a6c4bc4019802a12b40268049003213a4033806b0c8a02cc0268049003213a42798069002a119c032804b008e01ac01e801b0926100476284650c76220c3588474803701a401e804d0092006427484f3002a119c0258ec51afe15d4722801a807b154443b401b80d200542338f0b119a244a00cc0150aba1624224843f0ab6157c00c930d003605bc755804b1d8a054c2a680690e06119c02680490e461b0443c884510963af4396872f0b1613b424a8525007a24a22c5c54d09e615d471d896e8b13005423e855a8abf15742a680690e06012c2ad90b70ba2302a2adc54d00d2012c4328ec519b2220a256c5970b1212b2243c651009a012c80e439d809a012c33a89e080d301a469b871b0e321c5c50a85670166220c44588710be2224201ec72d1e4e38a44534015802a00f438b8890807b00f4034c06700ca01a40358894807b00f4674888b0a9a1e3a00ac01519d200f436587230e22153402680470aca159c22f8401073a38ec41e872f090e243c4ab8f791289121e69b8487122617c44ee448788da17d45a38946873b24644ae8f791295068e0258047262500f600a8719009a011c4398c110cc90056674839d0abe1c7c2a68f0b108e1f5442487ef10021ac42dc858b0b0a15ac026804b007a011c024806900d6169c32d86250bee156c2ae85cd034649b493385d524661fec36782910d1223ac24383d71192213c2088014890f1f542ea92670c86121a2e6cf0b108a258479389388b4f33a41ce855f0a9a3c2c2d3855d129635fc77889088b4f33a41ce855f0c8617342d3855b0e4225722e6c88b1afe21922afc71f0e3633a42af855d12a5157e1ce89850e42260449e85d50f350e76390871f19d2153402680470abe34dc1ce855b0aba2b9c4b389531ef2248a1cecce9073a15340268047143a156c57389610fca24721cecce90a9a013402385cd192e2b9c328845f104e187c422839d149d17362a6804d009619442e685d3104e211c3ea91e510b9209e98d888a8abf15344bc855f0ab625f44ac86a91f9224c2322c85b0a311846308893909f2249a308cad109ea25322e8cec50ad114ee1838a28852f0a5c5a1416d881614ec0bb8acc82d71ae432240999c7205b40b5840b0ac21bd4325862f0c4217ec04c8231078e189c6168d108b6f128437a86c1169912060ca8a3f0331079624081e5104e050c42091d90dd221020f2c84109d6129434d8ec50d8e19442e880750b6e116c46d81e508b6184404a845c8b6f210433a85098d361a4476286510e92100431a84650c4209fc52e448190820fe4762820b0d8e19442e88f830a121204040845b08ba396c30880b9113e422c34885b6906322c441843fb8ae20fea48aca550df91a8635389150d412856023804d19d229a44744a11879a3eb22acc55910811c9635d8604845342e47cf8bd082c718cc37a822902c5096e37983750e4a088c14f845915d6096a4d5c7191439167601b859c90f70d4415f8c1281672c9c38b80b304c22854426871d142102ce5218a15016628443818a150d6a21ec4268e3b06da20cc4d58e2b1e2220442a682510531241e514817120150b6607a82d90241202e32591288cd70b741024639a162418230bc76722cd16be3b78e6a887704e459f440395be2f5c65f42d989be134c16c437f87ee2b82175c5731ba109ee2b8856f1b9500d61ad80351dc60e0c88740359dc60d6c48380af0c7206ac11386f71236331c01a82eb053e059413d875900560ebc21b843b0c2e05ec0bb8fd706fe0dcc2d78691080516be1d78639087610dc2098227046e1bdc2d789010812112409382991cfe05443358c27182e0be4618466b8cd6029462e46178d3e100e222840285d73b8c1c18e5083570b1c0b08f96806b0d6c48d8ea5044e202c771820d015e00d42a481ab0c2e06541d782ea94bb194476286211d7e306252cc1e11361295e02e819e921b39840da8e8f24fd19ae335841320ed19ae335890c94a7286400789f089ff13fc9924a4d87ea4222525c5410b3929262c786ed257912b60248f668833104c1d2917b08320ff423284ad08b5290e38b8b2694831b045964a3d8cb62afa4f7c36d0d6a4b423c2c78520f525fe4d68a0f1361219e3198e748c4f236c565802a8c1712940f2897e8a831c8401b4539a3d2110476e446f9e624792176c3cd1f8e3d2c22e861100ea025201bc71b006d07064f9800f13a900de01b854503822822128c35506e23c347df910f02c205946658ce68383070401b825085d705845bc42518c4a151438f8e3b107620e441987ef0faa38ac4f68a0b22461e4c1b2835505da281c1aa83650c7e127c80d8fbf1e1a26f416381650616479490a85d304a227e2124c79313d9))) (q (q (ReplayFast.packedGroup 6 0x41c09c813d02822f3c0ff8b9f019e049c01f8b6d03f62f7c02281f5097e112c5f541fb875a00fe5b28031178e0fbc27981b3020e04e409e8141179e07fc5cf8bad019e049c01f83e7024a12e40fa8bdf08862fac2b780b30a8206620fac5a10b3e0f5c497413d975a01ac7b180e1031d04e6017802d16e62d9409e80e100d5041e0f7807b00ee06cc5cf83ef00622f1c2d185a11ec6047c0918bad1716007c07580ff09722dcc083802f179e19f44688bef177e0f94021813916b62db4044809683670fbc0188bc7024e168c2d0813f123e018c07281ef171641447f48bad0972007c07580ff16e600bc0838bcf0cfa23445f78bbf07ca010c09c8b6d018a022474841398b46111c20d8bde820f2dcc00f81ef0b3e041c5f7821106fe2ef45df82d10366099413480bd16d9041e5b9801f09722d7c2d0859f07ca227c40188050f821dec1dd81c917be2ef42d68106806300c41f781fb179e07d45cf813f123e11f40f7820d17de2ef409c8be5113e20143bd81c904272eb45b94139827e2d7c09c81210dae458a0fac03103f62f3c0fa911316e6084c5f2859317f207bc1068b8b04f62ef2109c0310336084c5f443ad888e2db2109c4f3084a15041d641f5806207ec5e783ef02722f940fa856b17d210941d6413981ce050c2c9847d16e207bc1068bef177e04e45de41fb8426229a0fac03107de07d425c819b03f611241f2844517dd112627981271dae15045f4444596e600c40938b5f00be0f5c5ef84450b4a16a45de81c90ef61dbc4bd82b323522db20fdc4f300620fbc0fa84b9024e1f8c3ef87810f721dc444f8bef14ae2dcc0cd81fb00b6081e0e483f283eb12e40738127027a1d0423e806b16e22f3c5f781ef041a2efc5de813917ca1b341f28a35113d00c6103803103ea12e45cf8be117ca15cc1f080d103f72f945cf812717d2150440741f583ea2db401f911316e600bc1038b9f17c200c45f2857307c203441c78bcf024e3d1409391c90e6e2fbc0fd83f38b522ef20fad11316e6081c5cf8be100622f941f080d1071e2f3c092802f004a1ebc5df804303ea2ee21f3c09d1e8d08562d185a1024203ac9854031840e2e7c1c78bcf17c22d7c0a183f100622fbc10a8be308922db406f8b6507ce048436d851487cf168425c84dd17be2d9c3a783b68063050c06881270b46168410183e300622ef4106806b16c6037c5b68b65007e00b485480851122025c07581208063080c018889117f2444c5c58b7304f73c740e44207871e2f3c1f38be507e2184413d820717de1a0c1068bbf177a3fe409cc0310b3e04e44488f090f8d0f9e071813f071e2f3c5f081270b46167c1f083e716e201ac5df81ef042a08340218bef177a227c01888030fda1ee4030873b0e62031c0f18b6516da099489f43e787c204fc2d0859f07e60f9c5f78bdf113e200c3e083bb0972048a453c3ef01ce0042451c3dd075507262d182d10391227e2cf86cd04060f942ee489b87722f7a1d5c5a1095e0eaa44ac0d11925081e103827a912313745ef8045024e04e41ec918690ef03440678be1178e081c31d41398b42167c25c84dd17be0f641dd412d83e607dc5e3861117dd049e0968b9f02562df40988b73026e2f3c09c8be5024e2d7c16c412d87222f3c099812d16e62eb45be42dd8b460b2c16e88769117021c441c18116c921fe044887982e22e2a43bc1c9177921ce13b91c490e312bc69c44a9895200aa435c55d0ff6437a2fdc4010bf521961198165067d14262a880b284b718dc12d4333866620f2176c64f0de61b1c2b383cd03ca227c7a5850905d9141e283879a90c703cc4da43058ca20c1242ecbad031d1d263a484908d031a04291485b8ad2138c33240498092349c692856d1a5121660688a8681f303e408b484f878e121a386c0db0e19212e3908580904f0e441c289068ff715740f2c3cd03c91f966158d210196307a2cec3e107ca382a2c9c1430c75118e0a184628b0316042c985950b1e16723dad1471712198a04cc0f92531005600a80988d4300543504163802a058a2cec0150b391e6e00a8a4a806b005401a4627802a189a2f3c0150bcd00de00a80368a8300542a04251802a094205ac01501691e5e00a89fa8f230054495414b802a052a3c7c01517a51e1e00a88de839700540e5450b802a142a170c01505c11d0600a8f5c8637005418d4059802a0162246c0150919026e00a809a8d6700545384689802a2e5a33ec0151dfd191600a8ac08c7b005443f463b802a1ed2308c015113517de00a87868beb005477c45f3802a17ca2f8c01512c50d0e00a83428ba3005459245cd802a257a2ddc0151145169e00a895a8b2f00544a8458b802a253a2c4c015126d157e00a892486c700541b1455b802a246a292c015122d044e00a8112895b00544884493802a242a243c015120911f600a890088eb005447d4449802a3c021fdc01511f10e7600a88f285d70054478429b802a23ba13dc01511c5068e00a88dc82df005446d40d5802a235a040c01511a500ae00a802a80d700540404069802a1e42033c015117501965b48dac809b01345ce8796809b19f465b404b96d236c2024c27b05d63732023c0471bf615cc6fb40478ade2c7a01ecdf518a634ea00dc63d0baa2814874865e803334841fd8d1a802b006c00a8485111601a400d801508f6) (ReplayFast.packedGroup 6 0x110408740df80622df4020812706ba17a45e3406180b600cc0188b7d0082049c2d0859f07b60ea420b8be916ca01845e78185173e034406f86cb0dd22fbc101912c81bf016c2d083db07522fa420b8b6501be05f45c540df80b616841ed83a9007e2dcc5f4841716ca06145cf80d100c22f3c0188b7d00e2143c2b581a506122e3a038c03116fa03442d0859f09723c5479d8bdf0ae213545f540618b42016c1ed83a9082e2d945f48061030a2e7a030c14f17d201845f783f90dde09ca030c0d1029e168402d83db0752105c5b2803f16e62fa4019803116fa0104093859f0ba60184365912d03de07dc10081fd177e2f1c5de80df12e62432030c0d1029e00c45be8041024e05f45c585af0ea63a841658e6b0ee21cdc0f78322807f016c01985a1029201c45f783df075200fc5cf8107179e05040188b7d0082049c2cf8791178e080406780610fda04fe2ee86cb1499041e01f8b9f0b42016c0388bef07be0ea42098033036a2f1c09f85e917c101c60a4805b006616841fc80710752104c0a58be108fa2f1c0c08bcf036a2e7c0728599020e46e20dac1ff00622df406782de836705ec5c5418182962f84377841d17d1052e2d0805b00e204fc1d4414197c204fe20b812d96ca06245f441078be61462038c05f07b60f4c5f08bdf075a052423e8bc707f200c45be80710b46167c0708b65020e2efc134878503c5041e2e184890dd21c4a06ec03116fa0524038c5f5027d016e0388b9f00622df406e8be500b62dcc0a4812d019e034443b8bc717c22efc3c88106825b01c45cf87b10ede00c412c8b7c81eb16842cf83b880b701c45cf80dd17ca1ec43b78e6b00e22e7c3d9875b0f7a1e040188b7d00b6033c06480d1178e2d945f0879102162f3c1658be9039210ac0e88bbc81bb01c45cf87b30eb600c45be80dd16e603b425791e081bb00cc3db8071173e03745c580e382f62fa206ec75d00622df402085a30b422bc407888f5098a025c5f58bdf0112028e22a8b6c80e31edc01980f501462f94257807116e5028e09e87bb0e861ecc3db803300622df402081270b4616840a08be1029602fc07180d701ba01845e38b6d16ca04b40ff81f9014602145df8bcf177a08dc04b866b01da2dca0a5c14117c2053409e87b70f8200cc2d0859f11361ecc3de803116fa0104093859f07d625cc0f78061018e034c5b68bc717c62dc4256820d17de2efc5e78f09177905060a687bd027a1ee40188b7d0b3e03941fa859900d614640f786cb0bba2fbc0a5813f95c204e209ec03116fa0f741ed83df17ca2f845f7814d01ca0dfc0a58139977e041e17c8bce81eb1ecc3ad803116fa03d48478b7281eb1edc019807180622df402085a30b4206040b88b651716021c0788096806300c4109403f83062fa2018c03f00c62e2c077803117ba049c2cf9051097201c43e18c9917be13745f284af2136228a038c03f00c62e2c077803117ba00cc2d185a10f62228c5f284dd17be01145f48727010e06145b2403f973e00c45ee81270b3e2eb401f807117ca45447fc84d909ba12e45f58bdf07a60e5c05987c103261db42c6889517c101c601f8bad16e600c45ee812707ba12bc1d587b10f661f743ad8503012212e473f8b8a807f2eb45b9803117ba167c01f8be507ba15bc25783ab17d61edc3d987c10eb602448f08b8b01d639fc13184b9072e2f7a01fc07117c215ac5af814307ea3d0436b8518806300fc5f0810700622e7c038c5730ae22f9426c8bea806303d45c58bad16e600c45e38b5f027e41447f480ff02722fbc0388141179e1dfc2d48757027904e682884b9027e041c5d68b73005e00c45e3803f17c2034c2d0859f04020f8c32e88910bb62f94401856d0f822fac1dd88fd17bd041e5d6803f17c200c45e3859f020e04fc8288fe901fe04e43fc877f02822fbc10083e30cba176a0a0cb7316be01c45e781ff040d04e60838fe901fe414409f80f517162eb45b98b5f0eae04e45f78071179e16a409ed153177901c625282970b5201c209cc7e1020e414425c8bad16e600bc0188bc7007e2f84069812704020f8c4488be51dae04862ca8be8820f00c45e38127173e041c3b98f06820f00fc5f085a10f8a041c7fc84b909ba0edc5ef41078f8a2eb45b98b9f005e00fc5f08031178e049c2d0859f17ca0f840838bdf03ea0eec5e784b921cd041e07a8bad17d245ec218818e81eb2eb45b9802f00622f1c01f8be101a6049c0318f9d22a239fc5cf8bcf17ca12e42b981ff07c211243f187e10f021ee444c8ef70392227c5ef8043177a2fbc5df81b5230100fe01f8be501ea2e7c03183ef1e822eb401381f1076610940cb40f5807e2f940a183ef16be03d42b5810702421b5c35241078ad6041c0188bc7019e00fc5f281430b3e137c5f48a49257a13ac3708bef0782173c43e889081eb00c45e380cf007e2f940a1812716be168c09c8b7301ea444c8e984d305b23a345e782cb05b607fc0cf8775177904e60838bdf008a00c45e380cf007e2f940a18127005e067c3b687c1027204848238215004e2e2c0f8808716c904e62d0859f09720efa083c03f17ca050c26e86e4807f0fbc0188bc7024e06cc5cf810702722eb45b9813d02822f3c01f81f523762f7a0fac1ff019e01141eb81f51dee104425c875709ea049407591e0807f00c45e383ef0366)) (q (ReplayFast.packedGroup 6 0x36ea087c1690b4d042e6ea8cf505f23662083c1690a9504160a3924c81eb0cfc8178c9c81db18c421b40eb81d61c840a481a307e20abc31d82b112e60ab438e83930a1e0e2c334867108ba3c0c64b86650812135c2678b01081a1a8424040eb81d605240c481a307e212ca075c71d0e42143c0bd8c8681cf294c4e940e58c624aaa023c0471a722f0469e40e3955a153c55240c5818a3162070c6c9115d037e41c87d50bdd0256325809481bb36246d5826918ed002e805800a81ab00a418240d18d720772067c077020903361eb859c8197079486f40c790823b1410583cd03ca1944232828303ce1b1c7a580752299030e2c481ca8183035432240a38d5e046204bc18f181e0662048c219138d0176031805c810b0b3c4da407195120d345154061936a0da44e3403f8c5200fa02ec33d058e3fa202dc6a906d62dac92f404194661c8a01fcd870c52338c17c8dc2807745040c740378cb600da019c14f0636145a018c0410b4616840ad80890ed5008e0188b7d00b62dcc076802317ca00cc5ee803b0b3e0ef403040238076008c5b6807117be00c45be805b16e616842cf844b17d6131c1df87c90ec620aa011c02316ca00c45be805b16e603b401f804100b901c60118b6500622df402d8b7301da00fc01d8041088e2db402ec0c1010a037a011c05b16e600c45be80710f921d8c415803b00662f740f8802300ba464c31b91bb17be0acc0188b7d16be12e42638beb0b06202c287824d239901c60198bdd007646ec5ef81f1004601745f783d901e9017601d803317ba464c11b80e100b62dcc0188b7d0b522ef402e877f0eae042c1688bcf029e17da02ec05b16e6168c0e390b5177e232c5e7405b80662f7401d83ef00b6052402e8b65085203840f8806b004e457c90880dd2025017602e8091178d0176038803317ba00ec02e8bef07b201865ef91b317d1017602d803317ba00ec1f7805d0e9a025c06e405d80e201740198bdd00b600ec1f7803116fa03740728b9f00c21db412c4097818600ea030c03b00662f741f7806100b6037406d8b6d010a1e0401f803116fa01042d185a10e8e025c83d80eb04ca09a49088bbf05ba30ca038c06100b600fc0198bdd00760fbc0188b7d0082049c038874701222f1c06587350f72028c5f780dd0187036c8b68b6c8147018402d81490076167c09f409180b605240198bdd00760fbc0188b7d0f22039c5b8813880e3018402d803f007600cc5ee803116fa0104093859f10061cac06480cb173e2f1c2cc86111a022fbc36585dc80c300cc5ee805b029200ec0f7863b178e08040fc83f317dd016e01d803317ba00c45be8be500c22fa48d98bdf07ae016c0c187c9173e1d8c57881b280c300ec0188b7d098613145f5844317bd00ee01d803f805e00b40968b7280772f840518b9f01a200ec5f2803317ba00c45be81270b4201845f5857100e22dcc076819f0eda1dbc3b987c10eba1dec3e78cab22622f7c25c803e80e3038c038406180762f942c2807100762f945f4817b0a5e2dcc0308aed0a1d018601d8be517c200c45be84b909aa01845ef403fa2f6104c3bb847300be2fbc2d4917d007d01c65c580c7010e2d9406187530ece028c5cf803116fa2f840198bdd00762f941f886070d0a2fa4218818922f62dcc5ef809107aa01842588071098e1f4c5f58eb31cae15fc2918c2902ba2f3c17a928c818f00c45be80f10082168c2d0872701871dbc0518b9f00622df45f080d104b1028e0198bdd00762f941f88be100622df402081270b4616840a680a3171603c40618b65005a03340438727012e1cfc0638b6d01ae01ac0f7873307aa45d43948bde818f00c45be80f1018d030e0c28be8814700cc5ee803b17ca0fc40188b7d018612e464285910b0e2fac26380a2818700c45be803317ba05c45b98be102ee0184051cbdf22f618d40b9909280c316842cf8c9a807701845cf8be101462dcc0188b7d007603c443c403b97c201845cf80a316e6033c5b680c3007605c44458b8a818700c45be84c301862faa01dc03116fa01042d185a100761d7c0838726819f2f840308b9f01462dcc06780c7020f00b444140c7818e00c45be804101bd033e051887f16e5028e0188b7d008200bc07680cf17d6028c0618b6d018e037c042808916ca05cc5c540df8b4616845e540a3819e2fac0188b7d01da00bc1f080410b4616842cf882b1e2a1d7c5ef872717d206145b280850145033e0188b7d01da0f84261856d125a14140908ad0818700c45be84c508aa2f7a030cbe10ae603441f0803317ba00c45be8127033e1db43e0805b17be45ec209877680b716842cf84c5077500ce2d0805b00662f941ee88a307522dcc0a0805b00662f944518b7317d2060c5cf803116fa05ec5c580f10b3e0ef45ef844708862db45f584c30e9500ce02d85a100c22f841fa8033173e05342cc80c30752104c2888be902ee2482061c033027a2e7a01fcbcf03922ef2019c06117c200cc2c68be8806701845f083f5006604745e7403397d2168402d80c316ca00cc20983a907a62f7c0308be1007e2dcc0188b7d01da033a019c0c900c22f840188b7d007e2dcc076803301be0f4c5ef80cf888e2db41d38b4e818701845f083f50066049c0be909f08562e2c06180df07a62f7c2238b9116d9030e3258b5f019e030c5e38b6d0ce6) (ReplayFast.packedGroup 6 0x34d2034c3910dda1c7c38b86d90dea0c8437186d5063e0e3c1c0871d0dd6442403480e900f241bc02c86890a8e4c0c05e81b9027a02cc0dec4f104fa011a09ec6f508160fa409e8e2d189106e67d880b3037a29142da40e98d1207d42ab8acd175e121c0df920e80d31bd488486d90dc60c7c1c7838100d203a405c81b8837b32ec27841b98dea0a140de811d081604f416440e980d21bd488483910dda1c7c38b86d906421b8c36a906f00b20c7c1c7871d0dd607dc0dc8fb1211645fc88881fb01d2102c89c842515be42320fcc38703f107ee8a080db15be2f5c22d41f78db21b8c1c086eb03ed07e606e89a683ef1a240fa91d10b6907d637a84a71eb107c61f183e5084d07be6a0852f09e1078e6eb861d1bb1034e1fb89be80bf034c3e7879508ee017c14e413182621ce20eac9b109ee38ec41c87bf0faa493c90a8bd1021207520eec65b0e45075629d899e83a30dd418741cb806226aa0b5c16b1369072673f88c11599046608c82cc838f271c1a6899c83770d5c4ce41b590d63b141e6855d0c1506ce50681a5950a273a032c7cd1ef5012e3558e3e80330064025856f00c9067e1838e3e826b07844e94131826204d469c41858ac24a220a3c40b0cb2162a096c1470259060e10e8789082a090a0c0ce2b1fe61a2a0b5c9c5001e26e20adc7d50f32479490982d4827b009400f8103010103ce0798a0d027a27a401889f71aa2189437c883d0e5e124c0b483550a8a169c0598ad10a9a2d4a09ec5f11aa103ce01886250df220cc715883902b605ac018931b22461f543ec87bf0f3e03cc17e896d0d6e272c2a98e5509ee125c25892151cca174c1d2813d146d05ae5a289ce82b720cc715912306ca4c6c2a688390faa0d54344849f200a48c47df8971137a05940b08699140e479432985d301df24ec2e440318c4a00c451086f9106638ac07789d702b6282c7888ac682b700c4510815b142615443cf88e081df189437c88331c5600c45a28a20806300c425c865b0c4a1be44198e57107620043c6818113ae056c53e917313620bb45c08365044228644068a5902d622ac404826f04e20f641cc82950c7100c631286f9107206044eb8a01030606140ad8a1314022ffc31286f910663acc41c818113ae00c4505849b1e26181c216403182a628043df8a13111a146c205856525ae27d43d58fe70a8646941be8ac5092e230408480ef085a00ec5c1803116dd06160ad8a131402189437c88331cae3acc0c089d7225e282c0c292d706ea20244d841859402189437c88390302275c0c1c6c314320aec94789f4830318940ad8a1306aa0dcc37c883303063acc34c86c5067a0604500418386e6060c8b98a00830720cc759837306aa056c5098181067a0ad435d92d70c0a282a0c0c15302d244bc505415b8e3628840ad88251292275a0bac54d04a1056e505871b1442056c41f88331c561e94500855d150a21340ba89d682b71c6c510815b13360d341a589c513ae406c5cd884c82b70d1432d871b035e18942c08a2102b627d20bac2511735056e24c8aab14021be441d88390aba41c43e587bf13ce053e1ff882f106905161278a6a826f41c44cc40dd84d6147205ac14f01b9022632b8ea6810b22b42c440839bee020c0428bad19da0e2417a8dcc810b020c6a18df71a0e379c0428c3f0192021c3ed8bad19d9021604181891c29020e04281930106163c3cd40839a0e37dc0428de7064e350c653818f032603bc0988c05026e1d9405a81591b9a0e540418089059e31e41a7803b22b608dc13a8433246904de6838d43194e063c6f381310eda1d447359269017e31b462d82cb17aa0c4c1278cba816b02cc6838de7064e350c65380ef0eca1cf40ae8159011231e401d826506de1ad43f48bb7071e31b2042c389010a04dc3cd40859c2a021405a41378b1e385205acd071a86329c70a818d187e03240a240859a0e350c65380ef1bee373409b851b068602140c68c3f010e0c32042cca71b9a341c6f380b5064e02120a5c5730ae2197470f404b809634820a3cc4f19f209b4628410b883e0c9c533407f8aba01ae1e687fb25a613a4857879a803b209c390866f0cea19ec333901b0e32007438e8147057e1bdc02c814b11620b8c883870d2226422c5ba808b19d6056c035854b0532109421587e5021618543a2807e82b7052c8838719028e1c8400e80590cde199c0ad87970a6a0cda0add01b057e052c171908b0e32007438e84750ec203820a5c719028e1c8400e8059062e0e0418a848d256e152a0a4c99d06da261a035c4850ad1007615f801d0682052c0a386f71ec62e5421e843f09d1007633d82bf0296184c113823102b600740a482bf0296056c30982270462007403b831500d60b8a03fc19d0ee210ec76c83df1c05007603f83f707de409400e415b8296402c118823305d6187c0ad8161005606ec0a4415ba0160afc84b817102ea083c172414f881e31a41338c7080d70754035414b862e052a0a6c6f70b9a08cc015414b822a22c2071c0e30aa641b20a3c3f5057e051c172814f05d2083c0a4c48900d5051e0a4871d149905062a48b36827f20e44238e32827b1a4434b8f8d076a0bd426641398fa61efc71588391c6504ce09d8133195104b66278cfe824f0a148ad82868243088c12f860f080504760f38e8f051504666ab8d5505a6)))) (q (q (q (ReplayFast.packedGroup 6 0x1440298d3f10ea45ac44b82f71f9101ee022804f175a3294002805100a6414469f80d710de21d48b583270652010635d82bc800f018c006804f08ae111c228800721ce048c460905107da04947fc807d00f61e6c0138025003e079c73387af11b2171c041860f05120102041c2650d421afc041400788a2111c0278bad00c6003400391731f8e1374730818d004a03fc3d781ed222a0b9c1328083018e0e340858d031bba328c6d58dc51aba08e478f410b809e2eb40858060818f010c02289d3096a240a041c04f175a020c3cd80c6831b11442238fc71cc2013c26e9173175a018c0068fe91f36047c041879b00f607ac606826504ee031e0c680c7072906360278bad04c2356447240c789221c04024818d03f615cc62187831ac500860d380bd0042007c20681ed018e04920d3c07700ea079c012811e8007010c6c88d15009e450461380451b1e000c0288053017a007c8568d950ae60dec6b781a722661dbc11d8f371a9e45dc2d58d8c80c70d5403140d780a2014c30b8e8080c700340278eef00c6035c7f4801f0179018e0068eef009e450442e400d82fe013c4a1800d06e22072006c00d009e05fc4a1806308ae07d404980fd221e189c73f4063809e05fc07e894300c605bc0fa910e80c7013c006845b0cb22072006c04f02fe018c4a186f700a2010c0228447089a11046168d8f1a7e09fc5d682831f3a3f0c6528dc90d7e00346af417f839238e40278f9d081607247a18e39009e05ec9878cc902fe00140218045072a21cc6c78c951a2a35e422384dd03c2364412e8d948393072402741fd91860db41b3890283f701440298057183e34847b088b51a1905fe02781c9009e102c37a8043008a128471c8f4301263e745d6881d22a2233c03182831b2a34546bc8d8f088e13941e38d910d4215cc472817f03c107e691a818e83ef27640ba899c83eb0d544a141f183d600fa0f0cc95059e3602087c54d021e0a620eac02f0cc224fa0dac385072206d4817417586962c820a7c355221d04de2b580cb079a079406384a509d2047c60884011fd21d22037c22b045e01ba096c12d1c52403c09b8508825b04b42a6900e825b20cc759814f1c5612641288537025a05d43bc8721016504b624c8703025a02cc38e879f1139053e4198e2b06aa053c0ba81e10aba07520f0c5091db5075612888331c5620e43ea81af08f6152438f81d50d6a1e6c42a80311d5213cc26d86d3115e0c2c63341758d6a3b3c7e481751345053e4198eb310721efc41d87cb09321de47ef80b30a9a06bc425814e826f3df471d8ae9025a04da0eac85509a224d20a7c62b0932053a0c1c641030507064cc92af13a9006e355801a837f493c5859214837b15940dcc65500663b420dac171145106768b98a0103aa2a6a0c2c565176229ea0aec033206504be39686fc819b27742f789b6816b070450e40ad86b62552053c0ad03e2033470940338e361af4593870f0d320dcc1aa833d067608cc30f8613221e1b0c7df81ed0d8a3ff409e812f0d7a1a5c3468719006605ec0bb80a711620e5463a8e9923aa16c2053c37306aa0e3c34b86c50d7a443c34c833b04660cf40b0802b0c3e04bc7df8ffd0d8607b438c803302fa05a42a580a7141628245038b091351029e1b981530c3e184c09786bd0d8a153c8978eb30fe2029c1d78436814f119c6168575016a23fa019c355221e05840158169007e00cc1c880a702ba27b42a786de82bb13d4196414189f200c44364033851a1c2c7b28032827b0dcc7eb412f8d861af4362869906e63f5c38c812f14c6297c53086250baa2c2451292a520360d1451882530df504be35e8719025e04c60188a1c825f1b0c36289fd0e3204bc36289ff0d8a12f44d3412f8d320d54952412d8c6215742fd8140815702ac4b2407f836a01fa093ce3b160a2132074c4c9202611e44d040dd805e1bc2062c7ff139d02361ac85a680df1bd425486a0805f0c641c4802e80d30b1c015402f8dea146c36c86e30dda1bac38e838107220e3c38b871f06420c7c01786d50816061402c852f0a564424046812f00d20c948878b591b4a3bbc728833f03ce00ac7d886190166063c037914115aa117c45991110cfe324404c812d02ba1da43b387370ede06746854099934e26cc42889ae80d30c8404686f506421b540c280590a5e102c2a68547031e031401282b50a9a0c7c183806914da43b433c857b0d7e485a034c47f00d245048398223024d01a605982850132037403480910e0e211c3ce8c3b03c2285c42889fc818b0b2488e81bf08fe049c8a0809901ba01a465d8c490c46024474f8706813326844d987ff133d023637a80f880d332ec16b827c805f0c8438f871707220e0438e86f50db21b8c37686d520de0164034869f0a660cf404c818f016600bc04680c509e244e41f4838714062a144e640c580c208641b48851139900be38e86f506421b8c36a86ed0db241bc03483910e3e1c5c02c853307021a7c19e8099005e02cc0c78531008e44e421583e90cb2396465f9072805f1c7c1c0839101661bb4097818f0e2e01641c786eb228206f489c83ef07d20f442ab87551fee07e413e813d005e06e409880e9178603120dcc38f0702201c6d3856f1b5503a609880e8827b327c651856f191503a661b80e8826308040f98d8a81d300bc5e1813110e2) (ReplayFast.packedGroup 6 0x2f22028c02100621abc5ff89bd140e27e418580d523be05046ce8819019e0f142e98bf4809f1a6407740498c9e1c52023c721026101160b4808c80870ddc044403d8aa21bf40978833108a3acc3408704804300844f9403b8e5a3ffc410402d8fa61efc34588391ffd00a609f8181104620cc7ff40218052287c0108325039a1ad415d8b51092a125c4ff802d106638ac3fb8ec70a9a032c50b402d804200a450f87ff13860c940e682bb03823df408989e4804300a40108a1f13aa1ad43f48a09005a21143968f7d0be22792016c029143e008435a87e9141227547888536805300842b58889110a1c5c50e80b515a21abc1b98007037a45cc2a68a0913fe3de478c8f270fe620a40324025892e43c2010c0b300421c6c1aa8a1f0abe282438f8a1d1c6204b44ff40218e3e02d2008c567026d0016002802100221a9c08a83b1034500460128011000a151c38e8721164e19ec1c7871907060e4c014850f0ad20a6402380490f560bd46784029804a004401081890e3a1c8459386690cf6001431882a70052428407286950d360284680881a8053004401080050e3a1c8459386690cf60e2c38c82ad054e0abc1588383072603ac014910f031218c4608845f25560f1c3d08111029900a61618cbb03c500965d68021800a004433b8669071618c41c183930042443c2ad8025031e10c474d402580421bdc33480050c620e0c1c5910f0ab618841198011054e0ac45aa867b02fa0584076802b07361992010c0050022151c38e8721164e19dc334867b07160e3c38c8631055a0a9c1c18393058600848e280250136186c42d80a0804b0a9c00280110a8e0e4c1c182af0e3a0ab438c838f071619ec33486770e420b0c01091c50c620ac47948c1108be00345d581510f41008632d818f228202a42118085248a117c5d58cbb03210046002838b0c6219ec203838f054e0ac405e871d0e422c9c1c98011092203ac0c98383007a1c648a882c3221e1d6401f4011854e0ac400286310cf6101c05e87190e3a0e4c1c587210f0e19dc1c782af07060044200884110b607c2008c0050c6219ec20387190e3a0e4c1c587210f0e19a41c782ad054e1bd485b8493080a4a6c416808f02f220c408c816a800b00141c1838b0022443c37b867b055a0a9c158839316aa00843348671160206540b0814d078e1e3a010c01107060014390854b0ac21a22008c71d00220a9c381801f861e221c26040118022007c37a854d054e0ac4325867b0ce2025488c401f80221534390838b055a0a9c38e82b107262c9c2a589330cf619c40508491012a03aa008c0050e420e3c33d86690cee19c4010839307160ab42a5893307061c6438e8b27054e0abc158801f01d621046a08025002207c2012c19516021bdc0db40219c7219c437a86690e320e2c1568169004218844168535036e37b2010c16702d219c415686770cf60e3c38e8b270e320e2c1538393086a08d45898e97005207bc92585b2803f0e2c156839320e6007a002c7210c960e2c153871d07261c643c3854b18221bd433d86770ce2301c310917b000a16ca008c02d01fa192c01280110ac2138c88381e90f1e325c010402d80fa3d8a012c64b01fa004488381e908c22fcc68c816f0043443c04d401f8546065200cc20d028900360be92ab0a95002614c81e5263100165468d728007000c37b86f3188e2fea001c00522822d5406c895500ee000c004833d01ea1a6411f8ff1029100260018b5501b245041ca895501b6443c0498007029208fc0ec8fc30632186430f845b02c200ac31383c907420382003c0331fe1000e5aa80d922820e5406d80bf00ee443c61a8d3d1bba36ac6fb823d000e00b4001881d03ce33946c4812b04b207cc05287731db211a4235805e800f03646d58ddd047a036c6fb900b1a0622f464786ed1bf500160029141001a30b48e28fa1072a01e403b807503aa0c8c16583950012311c38d871911b202cc42f81311f2a1a7400c8c81000e052c2ea8e1880131f946728c351a7a37746d5812b04b208f43b78009194605ec6fe400da28200346728c351a0634f46ee80c9010e03c412c876d0ede1d9479b8159069644f2006cc470e361c6446c87170166217c098818522e6001c58485d51352055c4d34007996626b2002cbad103a00ea001c05100a6015c02a8043008a05fc0068063000e2f146c78cfd088e36440018265017200146c48279050235bc8ab80211a2a218400f8d8106920d2c55c877d004a214a010c265008636440228d8f009e014c02a819b00420dd4036879b11ee25d42948b7e80db13747fc4025984e095c6a7400590c2010c1938d8110ea007c68a8021000a32540c58d96804301140218d8f178a013c2b585731b2a050c4b984dd08c62f9a002c00500a2014c02b914500da1dda00fc043030e365a001c043000e018c0018d8910c20d9c42b4003800e010c0279141184e01146c78447001a33f45e28063175a0de464a802120a2048c0928ba7031e01d4012801f00061a3a010c3831ade2c6c1c08d81013e35e2003c04f000e0a0c0104007801a05fc0278045000e34146f8807b01063e6c012810101964452041c063008a001c6f8817f001a341403d917303fa02ec0278bad194a372404190af1fd20bac07f80cb1cc20b9c6af82d100c1020e0228dc9009e2eb46528df1000a)) (q (ReplayFast.packedGroup 6 0x26ec2a685090faa26f4205930f12da33241ca89b913820c1c02540ab8d9628f2054ca1b14064a3c4fb40a785722aec19840878ba6021a052c54d02be128456681071c8100e632d80388023196c00840218cb604da002c0050041028632d8140813f02ac01040998cb6026200ec01d0041026e4528020812f219c010409582c6008200ac0150041024e32d8418811f14e4010408d8fa20082045ca33004102261708020810f092c0104083972a008203ecd67004101ee6a6802080f333440104077a60e008203ad2c9004101c6150802080db1734010406b89660082034d1e900410196770802080c7471c010405f8bc6008202ec81f0041016676e802080af1c7401040558cda0082029c64d0041014632580208087192401040418c66008201fc62f004100ce38c802080571c84010400782d2196c0038a0d0c4a00fc01589f702a620d437c89e9106615247599035241a15341fe803308f646840b98506807f05a432d8007141a27dc0a98e3b00563b7c41a88331366205c4f48eb30a9200d481a899d0a9a22a4019847b00d63a22015c1690cb6001c506815313ee20d44f486350bf5006638c80068007000c01580190e3a00e4010871706aa01040a9817702e2015c08c805d211600fa020c02b003206a40d6871f0e3a008438b835510ca443c37b8e51067a0cfc02e8693056a1a6434f82c7009a184c02080f900861ba428592850186457c2a5819680570d544328019035a1c7c38e910f0be205a431e8f0f16b20cf419f86990c264a145228421106d006638e835510ca0e5400c85f102d23c3c5ac80f700a900661aa83950e3e1c7401c80210e2e219488780191fae0cf48ea8c2502a6058408b80570056046200cc71f0e3a008438b82b5003201044d98051135100661aa8865009a1a7c34c83950e3e1c7401c80210e2e394401a82ab0552054c029850b00862eb42a581990032046402bca89198a2a02029c0990165000e38f871d00721c5c1aa88650dee1b6437686e3005e0e3c19083910daa000c15a869f009a010c02c805f00820082021c3c709d9000e01786e30db21bdc19e833b22120e7433086190c3e15a4825800308c901060208ab31506289c31f8a5b0c4a1ad45b0404181c6010c0298071154a010454e40538fea138454a4043955a214454f40398072010c02892dd1351014609689a48087001c4d94039800e26cc0038039136615544d340399352269c2a98825016500ce200847b10aa46848a084610ca23a54914400d8aa226a2003c03306e63fc42a680510ba600e438b83730e36001c019802125ae45cc0ce8043001a2c9c2e98053004100361b9803322e64b5c1aa805100721c5c38d86f70d4e22bc7e1902f036a040c1cf84ab0c26034c0068af480870dcc38b871b00661bdc02b80530d4e22bc81781030956010a02bcaa715423de454740539c7620e43ea8b1723ca29fa028c37306aa015c38d803900a245cc0108717000e014a02bc37322e60d5443280210caa00e438b871b000e0cf4163804f00a72c9c021c8ff12fd00e638b83730e361bdc010865702ba406c116835524624a9434f82c710ca01340218393234e0e440b881771fd205cc22a80390896114c090820522b211641d18bff0b4a029c5938b3b0dba046418e8dcf1b66384462081330549010e1aa92a506e62194026869f246208b480d815d0cae1c5c38d86f70086114c22a915908b20e8c47385a510ca0b1c02788bd02d21a4c8878637018202c4029854b020a0e545ed803e80870d541b98865254a195c1168373051e010c5ed804d058e1a7c887816f0d660f2402785a5074501361628068800f001c1c7871706e60e2c1328033009a1a9c4578a471fc2019c7e188ad095631d41cf86132219013602b804d000e0e2c1b98865221e0e4c38b871b04ca00ac728833d031e01546128c7514d61a4c163888f018500ae0b0810702fa00ac01a855b0c6a0ebc61291d5086e11f42d94057809a001c1c5837310ca443c13283930e2e066400c8057126604f415482550d262e643fe8e3680af001c1c58373221e0e4c026819302c209941c78759006a309408f803e80ab0e4c72881f8809b001c1c5838f06e6443c132875907261c5c148871b00662eb4010803122e618945ff87ab09fe1abc026808b21e600fc2e985d70bb20624841853f110221f40d0400786e600cc7f88373000e0e34132910f0066015419e833f058e08cc015805701aa07b202bc021000e0dcc1c68265035a2d5438b8057006101561b9838d04ca06b45aa910f02ee01440f6830280a305848878165005600cc06a400786e6053c01980071fe2099401080510e2e00c48a0829306aa0e5422a8307015a477c7d18996800f008438b803100aa001c02bc02100a20a4c38d80b322e615941818e3b107220f43ea872f00ae1ab44c8805f86a639440be895480af27e44c985ef1fc226f202ac355023a08241ca405388a611540b081650dee1a7c1628335067200ac0cc809708b210bc1d1405186e601441ac82bf0d4e1c6c1328033205e0e748878e7f17fe2d0438b87ab1b4e333417f8d6a80a31c6c05980210c4a1904132803306e61c5c1aa8031221e06e438891731ffa4b5c27f80511d621be42e9883b10721fbc3ec87d50a7a0334761805313fa037c4e04053a3be172c1da81e71bc608244dd8991069a) (ReplayFast.packedGroup 6 0x275a01ec2cb004e273461c8f0b108a1cb4014ce2901d2262a013c6b5027e1f6409c8fb91c8e22dc7268ac502362162009c6b5001a02cc00989cb0dfa20e441987d91c56009c785870913a625b44e68e47092e0bec01440278026272c01e80b30dfa20cc7158ecf134220e43ea883b10021ad4006800b0d4e15342a989cd12da39044e986431d8e015c4eb8ad11c7e3d6c18382f30ba600fc03b85c101164a0484283b50212009c45c835f05c900f605986fd106638ac76789a11076200435a800d0a36002c3818ab101e617145fb89cd0d8215341b2896d1c72274c02983c700de016a009c6b5001a002c059901b0dfa20e441987bf0faa38ac767805520363b3c4d28351057e1ad4002805713623d6c0df85d3134e010c03c80a51e1500360058013007a00344e7901b0dfa2b944d4400d816600f4009800b0a1204bc37e884510661fac75983650a4e054c817800c807b2a14009c00b0166004c192834b007a01043c98369109a015a020cab7016500f64f6898f06d2228408989da802702cc01e8013001b1ad40064013807a002c059901b00261ad43f489a48027002c80d801310f6422c8d18bad057e00f428480b306320d14381864700ae33144c181530fde40bc24790ab06820d9411987a90bce15a407d800b00ae0c641a2854b131e22a42e98084807b002c00989cf203626a4767884300ad004e0058013139e406c4d48ecf108a1cb41ab8e291325004e00580b30e061e7c009803d091e3f2c0a983650fcd00f680d87030f3e1fa44d2898f06da18b453740138e061e7c006c7e91395002e381800b001a004c1e781b2802702cc025800b007a004c37e883300820adc35a896d139a154c0c08497139501063ff804a802700f4005804b01660d1455d8349002627240208851261a2732020c0050b75004e37a8f7d106638ac205896d139a23b400980690c8e268201ec00b008232ec01e87030dfa20cc7158ec7188e02cc01e804b0016010465d86fd106638ac785804f08161bd42a6864300261ac42cf865900b21884311805d139a264415c92f102ea125458a405d8166012c005803d008232ec32186fd106638ac0098f0b009e016420586f51d8e0d942a6883b100200343818e3900b628b402986c101e6020a02dc6590d62190c38183b5078617040ed8287051e00141c583930536111c0ee850d09e1016620586fd106638ac785854d1cae086c115822f0102054c05389cd109e1bf44198e2b1e161534205822b045e0204309883900a61a34360815b13ad014e250932909cd013e0058041197600340d24041801a002c02580c5007a1ac4005804b00823c2c4708845000a1cb47be86fd068a0d242dd89c8808300f4358859f0016012c059854d0aa6102c02080951c72150c31289cd092a4bc2020c0b30816153437a803d0d62190c2cf804b0e06054c0208349057241d434386fd06ca20ec41c88330fde208c72b8495066205b487e821b00f607740178bb305220a7c29e89a280830d84059840b0aa61bd401e800b0e062734720930d02fa27247be84ef10761f2c3f780410c56272c059854d0c86091c236853d219a00c414885d3021a2b7c049404180d2311a01ec00b0082012a006c00b009602cc28484e1001a32ec09788451e1600f4020c7ff13a500f63ff804113990036059804b0016142400686f9106638ac3f58053132a013c2e980b30a12012c0058053007a001400686f9106638ac3f5836510721f5410b8307176606a40d68088809f02cc025800b0a12014c01e8051000a013c00686f9106638ac3f583651e1613840318995224206c402c808f08960d845f640538ffe003437c88331c563c2c27089cd00a6274a027c00d0df220cc7158f0b09c20d244e689d3008325dc03a85e1007b17b4018400d8bf217f43158625007a00141a28349139202bc03c805d0b5201aa005c00d0016012c1aa80b30d6a010428484e11c6a054c78690ab00b6013c4d3405b8d6a38d444e8521056e180c323803d069a263a027c98708720d343218ed280831c0c4c9862d069a1e9c4f78833135238ac020854d04a231ba020c3551e163b6c0278a06801b1ad400682270dee06ac47080050082026c0e7806c801b002c05987030a9a14246378251001a3b3c422872d1efa00d44ef405580721712021c9ad12da269a005c04b06aa3c440b485f10b4e1534021800b19ae26343169054801718ac7be88331c563c2c7679055135a0d94005404386aa05a42d3854d1e1e0d94021862b20a9010e787838306ca4ba434c8693044e124c1aa81690b4e14b42f88f110e06268c767884d1092211c020809b013e023404b88010f3a010c4f181d3128222ac4f385d30a160372025c04b133e015476788450e5a016c01a8887136d016e714898880ab012c381859b10c6213402b89c48097012c38180b300aa32ec1119001136e018445089bd109a01f202ac04b068a3bbc0a98f110d6a26f42848e3480a73b6c02f404b8166012c4e28053150a26d2029c6b500a6015c31f805513123b4c78889bc80ab0d4c31b86b280a7267c5b58ece809702ac0028053133e191c025862b0c5a26dc4c48ee300b626d2029c0ab015a012c32189c110c60d54027c0531e1a0dc43598fbf10ca058402a804e815b18ac31689b720022622025c0ab000a1aa405986fb23ce21a4289883906ca))) (q (q (ReplayFast.packedGroup 6 0x2cc0018019000a29f4008800f001a1e9c4c7400d800629f436588390faa1eac5e8400b8032002c53e800d0023262c4e680df0f4d00362ff88290bde1eb44c8400b856e002c88588be80170c2c15b86af003226844c587a710721e7424581350601002600c8cbb00660dd41b28019107e20e441987d51cae479415b848b0baa22fc4e9400586c200040028003003202cc0b5800b0c4a00c4004883f10721f540068ad117a100363128019139601cc12d89a480130d2400484fb1395002e0198002801325ac5e840058e2e000e006800b0002271c00481c7133a1e9c41c87990022070c16a8a21040a20cc72b8003056e1a8c002838b06aa27641a38365065e005c30680a9243a1e8c2db400d801600044e38009133a1e9c4198e5700060adc2f889d903ee0d1c0a9800d065d0046000800b138e002400182b7000a0d540fb81531c72002c00089c7001226743d38839000a0d5415b8d51243202a2006c5470c6a051a002c0010016271c004899d0f4e20e43ea88331076071c00182b70046001400681f702a600444f490b713ee009450140118016000c004899d0002071c4e387a71076008c41c87d5000a00344198e5713b20d1c1978365056e07dc0a9851b01e600bc41e872f0fde18b4059846d00220a441ca819b0af215f425d8e391405004633180171981003678885f1136627a414981828013002c000800306c217944d9800b0012276404889148013002c4fb80b325ba01942f88a03021e38ec4f484f50665000e0018361001602cc00089c7056e28344ce87a70e4a280c0058a0d0002271c4ce87a710721f5400281dd1422286c2cf800c800b002c000805714421e7c4e880048007002c00089c70006015c510879f13a200244ce81c70046028c4fb4009801600244f480511d8627640488915200226ca004c00b0011000e059800b141a000471d81dd107620cc3e58e57000627640488a2f004626cc008829f200227a42369275013a0482008c00b0002271c71d88331cae28bc4d98839056e003400b80a8801b0adc50889f714361ae45a54003801602cc5068e3b10761f2c001899d038e00344f48ab508da280c8d685eb074a26cc2048eef1f7e0594026400d801638ec41d87ef0f1200344d986350d65003612085df1151000e0058003016500267be88390faa001671f89f68007189471d883b0fde00d44f4846d000a0a441c1829f0cc619040014005801628340598e3b10761f2c312803513d211b4939809d12a900060048001001600344ec805714421e7c00988390faa00140058009001a276400080571442004c41c87d50f7e1e7c3538a29021200444fb40139c5206ea008c0b315a212dc7ad83a50ba601da002c351003a001418383810da2021c7e1400d80160024000832500ae3542004c03300030034004803100221abc00080b30026028471d8019006220e43ea86cf0baa039a009c0190d6d004600080130022002400c8e3b001a02cc35b80310d5e20e43ea87d901420554302401380024be41c183650d86193c0068019001200c43128565081601241c086b703a2004c15d800f0a3e0d2c4c781d7253e0d8a009c6a7139638ec4098839131618dc05b4011800200640048248801b000400c8009001a004412486c50d4e128c2de856300a60b041e5848680230064018917301ce2c240e8400d800200640048031016638ec41c87d5001a45cc008848301cd003600080b3001a00448b9400d8d4e000424a88c50932002471d883b0fde200401886250caa159c292801b13e100060048031016618940058897112603cc3cf8e3b107620e440087ef0faa003425c801314362054660896924ce283c2df80d10cbe077c09d82ef0a0211c4000903b093a1cca009c009001603cc3cf8e3b002600545a4849913ed0056004800b01e61e7c00686c70166153401080671aa1004e004800b01e61e7c00680b30c4a1a9c15a82bb13b20d442e885970042054c4fb854d1515003601880b31c7620e43ea87d90a36002c50182990142126c30281c505e2132a004c0b30c4a0b2c005831900121c5c50186bb0026276415d89f71c7613d424b800d0c0a00b441d8839201a10b425881090f12286c30483a51622113c90c8557133a06dc6428ff9038605d409482250489004e00491a302121c5c0058a03016627dc006ce3b0fae2b12004c717001a1b0431286a70016276415f901b06a2468c03383fb165a26cc0bc8bad06ca0e0c0a989f7141a2a2c76f854d00121e2c4aa8a2314350036005800d002638ec41c8717141a0aec24c900d1422286a009c717001627da006c6a714820ad438b800b1c7620cc72b8e3902a605d44ce84c9101226ca005c0131292004c15d8369064a003437a800b0e06015c95786e7022601c400f40138016004c014901b002a269476788450e5a0d5c714898e802b02cc005901b0e0600540138aa90131009e02b801501660034005901b068a1ad416587030f5600f42dc80450a9a04fc7dc8139004e15d42bb80430faa2944500886f110e1f3201ec0e108ea011200ac00d00160afc28d86a70e06290407980148053004c1a286b5001a002c05989cb007a15342a989cd12da274c014883b107220cc3f787d51c563b1c1b2800d12da274c32184a10a36002c0598703261e43f44e4803f01e614f418c8ed4807f001402b8395033e) (ReplayFast.packedGroup 3 0x4b4002903f0c0e3f4490640078002000c0238007001203cc71d8b31107620cc3f78e2b024e1aa400488110016406c7678038801718fc31280011472039c2ac807e801300ac00040078002000c003851b01e600aa003c9f7141a12640008003008e00ac71d88391476286c3ea87bf0d4e354415f8351037e280c0038596800b271c4dc89bb155626f2001c71f0003000c00087170395000600180190002001465d80b3001226d44c482bb0dfe087c0ba883302a6395c1958a2f06ca267c53e818513761c944de40098002000c00280b30012006465d800d001645cc008400b80160d9c4c3862d045213e48b989a6801b)) (q (ReplayFast.packedGroup 2 0x3cc15b84991c7600ec41c88171052208c5e883110da2180427984fd0bb206bc3da80371769001600180f30002000c02380050012049c4f84009800a001c4dc80010006011c71d8b31107227ac3ea846e800b146c0008003008e1aa40038aab09323f2471d883b107220cc3f78eb31c56049c0058ecf0072) (ReplayFast.packedGroup 1 0x21c6c000802b000e000400180470ad618940028897112627dc4e3879f13a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26627 : (runProg 6 (evenMask 217) (s26627,get4 s26627 0) p26627).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 43] [48] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 45] [48] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h27 h46 h58 h62 h64 h78 h79 h91 h96 h103 h106 h114 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s26627 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3789,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z989 4),(R (R Z5026 u15 15) u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z6657 u46 46),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2726 53),Z7806,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4103 u15 15) u79 79),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1169,Z5200,Z1169,Z1169⟩,⟨(R u103 Z2061 103),Z7042,(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u57 Z2921 57)⟩,⟨⟨(R u65 Z428 65),Z4418,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u27 Z1363 27),Z5556,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2259,Z7350,Z2259,Z2259⟩,(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62)⟩,⟨⟨(R u78 Z689 78),Z4720,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z6212,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u128 Z2483 128),Z7594,(R u128 Z2483 128),(R u128 Z2483 128)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3835,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1038 53),(R (R Z5055 u15 15) u79 79),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1957,Z6803,Z1957,Z1957⟩,⟨(R u117 (R Z2752 u113 113) 117),(R Z7849 u46 46),(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R Z250 u14 14),Z4143,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1212,Z5278,Z1212,Z1212⟩,⟨(R u121 Z2121 121),(R Z7141 u46 46),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 (R Z2945 u113 113) 121)⟩,⟨⟨(R Z543 u91 91),Z4511,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u96 Z1439 96),Z5679,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2313,Z7431,Z2313,Z2313⟩,(R u128 (R u96 Z3310 96) 128)⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R (R Z4923 u15 15) u79 79),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u65 Z1700 65),Z6312,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7643,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3585⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3880,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1098,Z5114,Z1098,Z1098⟩,⟨(R u103 Z2007 103),(R Z6874 u46 46),(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u53 Z2810 53)⟩,⟨⟨(R u4 Z335 4),Z4198,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1270 121),Z5356,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2195,Z7220,Z2195,Z2195⟩,(R u121 Z3028 121)⟩,⟨⟨(R u68 Z580 68),Z4590,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1498,Z5791,Z1498,Z1498⟩,⟨Z2346,(R Z7475 u46 46),Z2346,Z2346⟩,Z3373⟩,⟨⟨(R Z859 u113 113),(R (R Z4947 u15 15) u79 79),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u103 Z1792 103),Z6429,(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨Z2639,Z7699,Z2639,Z2639⟩,Z3642⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4067 u15 15) u79 79),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1127,Z5161,Z1127,Z1127⟩,⟨(R u103 Z2027 103),Z6961,(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R Z2881 u64 64)⟩,⟨⟨(R u68 Z373 68),Z4279,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1335,Z5390,Z1335,Z1335⟩,⟨Z2230,Z7259,Z2230,Z2230⟩,(R u128 Z3090 128)⟩,⟨⟨(R u78 Z631 78),Z4640,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u96 (R u78 Z1540 78) 96),Z5969,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨(R u103 Z2438 103),Z7554,(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3425⟩,⟨⟨(R u27 Z935 27),(R (R Z4995 u15 15) u79 79),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u4 Z1836 4),Z6545,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u114 Z2694 114),Z7751,(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3799,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1004 68),(R (R Z5032 u15 15) u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z6676 u46 46),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2732 53),Z7818,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4107 u15 15) u79 79),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1178,Z5207,Z1178,Z1178⟩,⟨(R u103 Z2066 103),Z7071,(R u103 Z2066 103),(R u103 Z2066 103)⟩,(R u57 Z2928 57)⟩,⟨⟨Z440,Z4480,Z440,Z440⟩,⟨(R u27 Z1396 27),Z5567,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2275,(R Z7392 u46 46),Z2275,Z2275⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u78 Z696 78),(R (R Z4905 u15 15) u79 79),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z6236,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u128 Z2488 128),Z7602,(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3859,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1059 117),Z5068,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1963,Z6823,Z1963,Z1963⟩,(R u53 Z2757 53)⟩,⟨⟨(R u78 Z263 78),Z4164,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u96 Z1219 96),Z5287,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u121 Z2128 121),(R Z7163 u46 46),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u4 Z548 4),(R Z4560 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1459,Z5689,Z1459,Z1459⟩,⟨(R (R Z2320 u46 46) u61 61),Z7441,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3321⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R (R Z4929 u15 15) u79 79),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R Z1735 u50 50),Z6320,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u114 Z2602 114),(R Z7656 u46 46),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3593⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3884,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1104,Z5131,Z1104,Z1104⟩,⟨(R u103 Z2011 103),Z6904,(R u103 Z2011 103),(R u103 Z2011 103)⟩,(R u117 Z2833 117)⟩,⟨⟨(R u4 Z345 4),Z4220,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1282 u91 91),(R Z5373 u106 106),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2210,Z7227,Z2210,Z2210⟩,(R Z3050 u91 91)⟩,⟨⟨(R u68 Z587 68),Z4606,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u62 Z1507 62),Z5798,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u78 Z2389 78),(R Z7483 u46 46),(R u78 Z2389 78),(R u78 Z2389 78)⟩,Z3384⟩,⟨⟨(R Z888 u50 50),(R (R Z4967 u15 15) u79 79),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u103 Z1803 103),Z6472,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R Z2660 u113 113),Z7715,(R Z2660 u113 113),(R Z2660 u113 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z4082 u15 15) u79 79) u106 106),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1135,Z5167,Z1135,Z1135⟩,⟨Z2041,Z6968,Z2041,Z2041⟩,(R u128 Z2894 128)⟩,⟨⟨Z384,Z4298,Z384,Z384⟩,⟨Z1339,Z5398,Z1339,Z1339⟩,⟨Z2237,(R Z7274 u46 46),Z2237,Z2237⟩,(R u128 Z3095 128)⟩,⟨⟨(R u78 Z635 78),Z4654,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u27 Z1566 27),Z6020,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2450 u79 79),Z7568,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3445⟩,⟨⟨(R Z967 u91 91),(R (R Z5001 u15 15) u79 79),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1851 68),(R Z6553 u46 46),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u114 Z2703 114),(R Z7759 u46 46),(R u114 Z2703 114),(R u114 Z2703 114)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3806,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1012 68),(R (R Z5038 u15 15) u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1917 117),Z6716,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2740 117),(R Z7833 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4112 u15 15) u79 79),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1182,Z5254,Z1182,Z1182⟩,⟨Z2072,Z7087,Z2072,Z2072⟩,(R u121 Z2933 121)⟩,⟨⟨(R u78 Z467 78),Z4494,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1410,Z5583,Z1410,Z1410⟩,⟨(R Z2290 u106 106),Z7412,(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u128 Z3245 128)⟩,⟨⟨(R u78 Z700 78),(R (R Z4912 u15 15) u79 79),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z6284,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2493,Z7620,Z2493,Z2493⟩,Z3546⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3868,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1067 117),Z5079,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1968,Z6836,Z1968,Z1968⟩,(R u117 Z2782 117)⟩,⟨⟨Z277,Z4175,Z277,Z277⟩,⟨(R u96 Z1228 96),Z5294,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7185,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u4 Z557 4),(R Z4572 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1472 u61 61),(R Z5761 u106 106),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2326,(R Z7449 u46 46),Z2326,Z2326⟩,Z3341⟩,⟨⟨(R u96 Z803 96),(R (R Z4934 u15 15) u79 79),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u114 Z1750 114),Z6329,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u114 (R Z2608 u113 113) 114),Z7675,(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩,Z3606⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4050 u15 15) u79 79),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1115,(R Z5149 u106 106),Z1115,Z1115⟩,⟨(R u103 Z2016 103),Z6920,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u117 (R u103 Z2844 103) 117)⟩,⟨⟨(R u4 Z352 4),Z4238,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1302,(R Z5378 u106 106),Z1302,Z1302⟩,⟨Z2217,Z7242,Z2217,Z2217⟩,(R (R Z3074 u58 58) u64 64)⟩,⟨⟨Z595,Z4619,Z595,Z595⟩,⟨(R u96 Z1527 96),Z5819,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2404,Z7509,Z2404,Z2404⟩,Z3412⟩,⟨⟨(R u114 Z899 114),(R (R Z4972 u15 15) u79 79),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1818,Z6501,Z1818,Z1818⟩,⟨(R Z2665 u113 113),Z7724,(R Z2665 u113 113),(R Z2665 u113 113)⟩,Z3696⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4088 u15 15) u79 79),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1155,Z5174,Z1155,Z1155⟩,⟨Z2050,Z6979,Z2050,Z2050⟩,(R u128 Z2900 128)⟩,⟨⟨(R u1 Z398 1),Z4386,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u27 Z1344 27),Z5414,(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨Z2241,Z7284,Z2241,Z2241⟩,Z3102⟩,⟨⟨(R u78 Z679 78),Z4669,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u96 Z1581 96),Z6112,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2463,Z7576,Z2463,Z2463⟩,Z3471⟩,⟨⟨(R u4 Z973 4),(R (R (R Z5016 u15 15) u79 79) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1859 68),Z6580,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u114 Z2707 114),Z7779,(R u114 Z2707 114),(R u114 Z2707 114)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3828,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1018,(R (R Z5048 u15 15) u79 79),Z1018,Z1018⟩,⟨(R Z1945 u46 46),Z6781,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2745 117),Z7840,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4120 u15 15) u79 79),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1205,(R Z5273 u106 106),Z1205,Z1205⟩,⟨(R u57 Z2089 57),(R Z7124 u46 46),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2938 121)⟩,⟨⟨Z493,Z4500,Z493,Z493⟩,⟨(R u96 Z1433 96),(R Z5668 u106 106),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2294 u106 106),Z7425,(R Z2294 u106 106),(R Z2294 u106 106)⟩,(R u128 (R u96 Z3299 96) 128)⟩,⟨⟨(R u78 Z704 78),(R (R Z4917 u15 15) u79 79),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u1 Z1672 1),Z6304,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2498,Z7630,Z2498,Z2498⟩,Z3566⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3876,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1087,Z5087,Z1087,Z1087⟩,⟨Z1974,Z6861,Z1974,Z1974⟩,(R u117 Z2789 117)⟩,⟨⟨(R u103 Z317 103),Z4186,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R u57 Z1242 57),Z5339,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2189,Z7197,Z2189,Z2189⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u4 Z564 4),(R Z4580 u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1490,(R Z5771 u106 106),Z1490,Z1490⟩,⟨Z2336,Z7456,Z2336,Z2336⟩,Z3355⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4942 u15 15) u79 79) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1788 u39 39),Z6340,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2613,Z7692,Z2613,Z2613⟩,Z3633⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4056 u15 15) u79 79),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1123,(R Z5156 u106 106),Z1123,Z1123⟩,⟨(R u103 Z2023 103),Z6937,(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u117 (R u103 Z2848 103) 117)⟩,⟨⟨(R u68 Z366 68),Z4251,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1317,Z5385,Z1317,Z1317⟩,⟨Z2222,Z7246,Z2222,Z2222⟩,(R u128 Z3085 128)⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4632,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u78 Z1532 78),Z5846,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2428,Z7528,Z2428,Z2428⟩,Z3418⟩,⟨⟨Z911,(R (R Z4978 u15 15) u79 79),Z911,Z911⟩,⟨(R u4 Z1828 4),Z6533,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2684,Z7736,Z2684,Z2684⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4094 u15 15) u79 79),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1163,Z5194,Z1163,Z1163⟩,⟨(R u103 Z2057 103),Z7024,(R u103 Z2057 103),(R u103 Z2057 103)⟩,Z2904⟩,⟨⟨(R u65 Z421 65),Z4396,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u27 Z1349 27),(R Z5544 u106 106),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2248,Z7320,Z2248,Z2248⟩,(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u78 Z683 78),Z4700,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R Z1605 u79 79) u91 91),Z6160,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7585,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3488⟩,⟨⟨(R u4 Z982 4),(R (R Z5021 u15 15) u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1864 68),(R Z6588 u46 46),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2721 53),(R Z7787 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3793,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z990 4),(R (R Z5028 u15 15) u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1903 117),(R Z6660 u46 46),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2728 53),Z7809,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z175,(R (R Z4104 u15 15) u79 79),Z175,Z175⟩,⟨Z1172,Z5201,Z1172,Z1172⟩,⟨(R u103 Z2062 103),Z7048,(R u103 Z2062 103),(R u103 Z2062 103)⟩,(R u57 Z2922 57)⟩,⟨⟨(R u65 Z430 65),Z4419,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u27 Z1365 27),Z5558,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2264,Z7367,Z2264,Z2264⟩,Z3211⟩,⟨⟨(R u78 Z691 78),Z4726,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z6213,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2485,Z7595,Z2485,Z2485⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3837,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1053 117),Z5059,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1959,Z6813,Z1959,Z1959⟩,Z2753⟩,⟨⟨Z251,(R Z4150 u106 106),Z251,Z251⟩,⟨(R u96 Z1213 96),Z5282,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u121 Z2123 121),Z7142,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4512,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R Z1444 u91 91),Z5680,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7435,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,(R u128 (R Z3311 u126 126) 128)⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R (R Z4925 u15 15) u79 79),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R Z1706 u113 113),Z6313,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7648 u46 46),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3586⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3881,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1100,(R Z5128 u106 106),Z1100,Z1100⟩,⟨(R u103 Z2008 103),Z6875,(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R u53 Z2817 53)⟩,⟨⟨(R u4 Z339 4),Z4199,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1271 121),Z5358,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2196,Z7221,Z2196,Z2196⟩,(R u121 Z3036 121)⟩,⟨⟨(R u68 Z581 68),Z4591,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1499,Z5792,Z1499,Z1499⟩,⟨Z2347,Z7476,Z2347,Z2347⟩,Z3375⟩,⟨⟨Z864,(R (R Z4948 u15 15) u79 79),Z864,Z864⟩,⟨(R u103 Z1796 103),(R Z6433 u46 46),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2649,(R Z7701 u46 46),Z2649,Z2649⟩,Z3644⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z4068 u15 15) u79 79),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1128,Z5162,Z1128,Z1128⟩,⟨(R u103 Z2028 103),Z6965,(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R Z2883 u64 64)⟩,⟨⟨(R u68 Z377 68),Z4282,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1336,Z5392,Z1336,Z1336⟩,⟨Z2233,(R Z7261 u46 46),Z2233,Z2233⟩,(R u128 Z3091 128)⟩,⟨⟨(R u78 Z632 78),Z4646,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u78 Z1543 78),Z5972,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2439,Z7558,Z2439,Z2439⟩,Z3430⟩,⟨⟨Z940,(R (R Z4997 u15 15) u79 79),Z940,Z940⟩,⟨(R u4 Z1837 4),Z6548,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2697,Z7754,Z2697,Z2697⟩,Z3730⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3800,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1006 68),(R (R Z5033 u15 15) u79 79),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6680,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R (R u53 Z2736 53) u61 61),Z7821,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4108 u15 15) u79 79),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1179,(R Z5248 u106 106),Z1179,Z1179⟩,⟨Z2067,Z7073,Z2067,Z2067⟩,(R (R (R u57 Z2929 57) u58 58) u61 61)⟩,⟨⟨(R Z461 u14 14),Z4482,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u27 Z1398 27),Z5568,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2276,Z7398,Z2276,Z2276⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u78 Z697 78),(R (R Z4907 u15 15) u79 79),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u128 (R u96 Z1647 96) 128),Z6253,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u128 Z2490 128),Z7603,(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1062 117),Z5072,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1965,Z6826,Z1965,Z1965⟩,(R u62 (R u53 Z2761 53) 62)⟩,⟨⟨(R u78 Z268 78),Z4170,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u96 Z1222 96),Z5288,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2131 u106 106),Z7164,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u4 Z551 4),(R Z4562 u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1469 u61 61),Z5692,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2322,Z7444,Z2322,Z2322⟩,Z3323⟩,⟨⟨(R u78 Z797 78),(R (R Z4930 u15 15) u79 79),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R Z1736 u50 50),Z6321,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u114 Z2605 114),Z7657,(R u114 Z2605 114),(R u114 Z2605 114)⟩,Z3594⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3885,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1105,Z5133,Z1105,Z1105⟩,⟨(R u103 Z2012 103),Z6910,(R u103 Z2012 103),(R u103 Z2012 103)⟩,(R u117 (R u103 Z2835 103) 117)⟩,⟨⟨(R u4 Z346 4),Z4222,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1288,(R Z5374 u106 106),Z1288,Z1288⟩,⟨Z2212,Z7228,Z2212,Z2212⟩,Z3052⟩,⟨⟨(R u68 Z589 68),Z4608,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u62 Z1509 62),Z5801,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2395 u106 106) u126 126),(R Z7484 u46 46),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,Z3385⟩,⟨⟨(R u114 Z894 114),(R (R (R Z4969 u15 15) u79 79) u106 106),(R u114 Z894 114),(R u114 Z894 114)⟩,⟨Z1805,Z6473,Z1805,Z1805⟩,⟨(R Z2661 u113 113),Z7718,(R Z2661 u113 113),(R Z2661 u113 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z4084 u15 15) u79 79) u106 106),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1137,Z5168,Z1137,Z1137⟩,⟨Z2042,Z6972,Z2042,Z2042⟩,Z2895⟩,⟨⟨Z387,Z4310,Z387,Z387⟩,⟨Z1340,Z5399,Z1340,Z1340⟩,⟨Z2238,Z7275,Z2238,Z2238⟩,(R u128 Z3096 128)⟩,⟨⟨Z644,Z4656,Z644,Z644⟩,⟨Z1568,Z6041,Z1568,Z1568⟩,⟨Z2454,Z7573,Z2454,Z2454⟩,Z3446⟩,⟨⟨(R Z968 u91 91),(R (R (R Z5012 u15 15) u79 79) u106 106),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1853 68),Z6557,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u114 Z2704 114),Z7760,(R u114 Z2704 114),(R u114 Z2704 114)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1013 68),(R (R Z5039 u15 15) u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1924,Z6719,Z1924,Z1924⟩,⟨(R u117 Z2741 117),Z7835,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4117 u15 15) u79 79),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1186,Z5257,Z1186,Z1186⟩,⟨Z2082,(R Z7091 u46 46),Z2082,Z2082⟩,(R u121 Z2934 121)⟩,⟨⟨(R u78 Z472 78),Z4496,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1420 u32 32),(R Z5664 u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2291 u106 106),Z7414,(R Z2291 u106 106),(R Z2291 u106 106)⟩,(R u128 Z3246 128)⟩,⟨⟨(R u78 Z701 78),(R (R Z4913 u15 15) u79 79),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z6296,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u128 Z2494 128),(R Z7623 u46 46),(R u128 Z2494 128),(R u128 Z2494 128)⟩,Z3547⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3873,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1069 117),Z5080,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1970,Z6845,Z1970,Z1970⟩,(R u117 Z2783 117)⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z4176,(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨Z1231,Z5297,Z1231,Z1231⟩,⟨(R (R Z2159 u46 46) u58 58),Z7189,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u4 Z560 4),(R Z4574 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1473 u61 61),(R Z5764 u106 106),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2328,Z7450,Z2328,Z2328⟩,Z3351⟩,⟨⟨(R u1 Z814 1),(R (R Z4936 u15 15) u79 79),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1760 u106 106),Z6332,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u114 (R Z2609 u113 113) 114),(R Z7678 u46 46),(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩,Z3613⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4051 u15 15) u79 79),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1117,(R Z5150 u106 106),Z1117,Z1117⟩,⟨(R u103 Z2018 103),Z6923,(R u103 Z2018 103),(R u103 Z2018 103)⟩,(R u117 Z2845 117)⟩,⟨⟨(R u4 Z353 4),Z4242,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1305,(R Z5379 u106 106),Z1305,Z1305⟩,⟨Z2219,Z7243,Z2219,Z2219⟩,(R (R Z3075 u58 58) u64 64)⟩,⟨⟨Z599,Z4620,Z599,Z599⟩,⟨(R u96 Z1528 96),Z5822,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2407,Z7517,Z2407,Z2407⟩,Z3413⟩,⟨⟨(R u114 Z903 114),(R (R Z4974 u15 15) u79 79),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u4 Z1822 4),Z6512,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2666,(R Z7727 u46 46),Z2666,Z2666⟩,Z3707⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4090 u15 15) u79 79),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1156,Z5177,Z1156,Z1156⟩,⟨(R Z2052 u39 39),Z6992,(R Z2052 u39 39),(R Z2052 u39 39)⟩,Z2901⟩,⟨⟨(R u1 Z405 1),Z4390,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u27 Z1346 27),(R Z5522 u106 106),(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨Z2242,(R Z7287 u46 46),Z2242,Z2242⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u78 Z680 78),Z4670,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u96 Z1583 96),Z6129,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2472,Z7578,Z2472,Z2472⟩,Z3472⟩,⟨⟨(R u4 Z976 4),(R (R (R Z5017 u15 15) u79 79) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1860 68),Z6581,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2709,Z7782,Z2709,Z2709⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3829,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,(R (R Z5050 u15 15) u79 79),Z1023,Z1023⟩,⟨(R Z1948 u46 46),Z6787,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2749 117),(R Z7843 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4122,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1207 u32 32),(R Z5274 u106 106),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 Z2095 57),(R Z7133 u46 46),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u27 Z509 27),Z4502,(R u27 Z509 27),(R u27 Z509 27)⟩,⟨Z1435,Z5673,Z1435,Z1435⟩,⟨Z2295,Z7428,Z2295,Z2295⟩,(R u128 (R u96 Z3300 96) 128)⟩,⟨⟨Z758,(R (R Z4918 u15 15) u79 79),Z758,Z758⟩,⟨(R u65 Z1689 65),Z6305,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u128 Z2499 128),Z7633,(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3574⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3877,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1088,Z5103,Z1088,Z1088⟩,⟨Z1975,(R Z6865 u46 46),Z1975,Z1975⟩,Z2806⟩,⟨⟨(R u103 Z323 103),Z4187,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5353 u106 106),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2190,(R Z7198 u46 46),Z2190,Z2190⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u4 Z566 4),(R Z4586 u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1495,(R Z5773 u106 106),Z1495,Z1495⟩,⟨Z2342,(R Z7457 u46 46),Z2342,Z2342⟩,Z3357⟩,⟨⟨(R u65 Z849 65),(R (R Z4943 u15 15) u79 79),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1789,Z6344,Z1789,Z1789⟩,⟨Z2623,(R Z7693 u46 46),Z2623,Z2623⟩,Z3635⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4058 u15 15) u79 79),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1124,Z5157,Z1124,Z1124⟩,⟨(R u103 Z2024 103),Z6940,(R u103 Z2024 103),(R u103 Z2024 103)⟩,Z2859⟩,⟨⟨(R u68 Z367 68),Z4258,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1322,Z5386,Z1322,Z1322⟩,⟨Z2223,Z7250,Z2223,Z2223⟩,Z3086⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4634,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u78 Z1534 78),Z5849,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u103 Z2429 103),(R Z7535 u46 46),(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3420⟩,⟨⟨Z917,(R (R (R Z4992 u15 15) u79 79) u106 106),Z917,Z917⟩,⟨(R u4 Z1831 4),Z6536,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2689 u50 50),(R Z7737 u46 46),(R Z2689 u50 50),(R Z2689 u50 50)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4096 u15 15) u79 79),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1165,Z5196,Z1165,Z1165⟩,⟨(R u103 Z2058 103),(R Z7027 u46 46),(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u128 Z2905 128)⟩,⟨⟨(R u65 Z422 65),Z4406,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u27 Z1353 27),Z5551,(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨Z2254,Z7323,Z2254,Z2254⟩,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u78 Z685 78),Z4706,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u96 Z1634 96),Z6176,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R Z2479 u64 64),Z7586,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3489⟩,⟨⟨(R u4 Z984 4),(R (R Z5022 u15 15) u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1865,Z6592,Z1865,Z1865⟩,⟨(R u53 Z2722 53),Z7788,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3794,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z999 68),(R (R Z5029 u15 15) u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1905 117),Z6664,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2729 53),Z7810,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4105 u15 15) u79 79),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1176,Z5203,Z1176,Z1176⟩,⟨(R u103 Z2064 103),Z7050,(R u103 Z2064 103),(R u103 Z2064 103)⟩,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z431 65),(R Z4474 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u27 Z1367 27),Z5559,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2267,Z7380,Z2267,Z2267⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u78 Z693 78),Z4728,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z6217 u46 46),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u128 Z2486 128),Z7599,(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1056 117),Z5064,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1961,(R Z6814 u46 46),Z1961,Z1961⟩,(R u62 (R u53 Z2755 53) 62)⟩,⟨⟨(R Z254 u14 14),Z4158,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u96 Z1216 96),Z5284,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u121 Z2125 121),Z7155,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2976 121)⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4554 u106 106),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1447,Z5683,Z1447,Z1447⟩,⟨(R (R Z2318 u46 46) u61 61),Z7438,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3317⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R (R Z4927 u15 15) u79 79) u106 106),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1712,Z6316,Z1712,Z1712⟩,⟨(R u114 Z2598 114),Z7649,(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3589⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3882,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1101,Z5129,Z1101,Z1101⟩,⟨(R u103 Z2009 103),(R Z6878 u46 46),(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u53 Z2819 53)⟩,⟨⟨(R u4 Z340 4),(R Z4214 u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1279 121),Z5359,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2198,(R Z7223 u46 46),Z2198,Z2198⟩,(R u121 Z3037 121)⟩,⟨⟨(R u68 Z583 68),Z4596,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1500,Z5795,Z1500,Z1500⟩,⟨(R u78 Z2378 78),(R Z7479 u46 46),(R u78 Z2378 78),(R u78 Z2378 78)⟩,Z3376⟩,⟨⟨Z885,(R (R Z4949 u15 15) u79 79),Z885,Z885⟩,⟨(R u103 Z1797 103),Z6440,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2658,Z7702,Z2658,Z2658⟩,Z3647⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4076 u15 15) u79 79),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1129,Z5164,Z1129,Z1129⟩,⟨(R u103 Z2029 103),Z6966,(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R Z2885 u64 64)⟩,⟨⟨(R u68 Z378 68),Z4287,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1337,Z5393,Z1337,Z1337⟩,⟨Z2235,Z7262,Z2235,Z2235⟩,Z3092⟩,⟨⟨(R u78 Z633 78),Z4647,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1553,Z5989,Z1553,Z1553⟩,⟨(R u103 Z2441 103),(R Z7561 u46 46),(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3441⟩,⟨⟨Z956,(R (R Z4998 u15 15) u79 79),Z956,Z956⟩,⟨(R u4 Z1838 4),Z6549,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2698,(R Z7755 u46 46),Z2698,Z2698⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3801,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1008 68),(R (R Z5035 u15 15) u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z6692 u46 46),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2737 117),Z7824,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4109 u15 15) u79 79),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1180,Z5250,Z1180,Z1180⟩,⟨Z2068,Z7077,Z2068,Z2068⟩,(R u121 Z2930 121)⟩,⟨⟨(R Z462 u14 14),Z4486,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u27 Z1403 27),Z5571,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2278,Z7408,Z2278,Z2278⟩,(R Z3237 u61 61)⟩,⟨⟨(R u78 Z698 78),(R (R Z4909 u15 15) u79 79),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u128 (R u96 Z1648 96) 128),Z6272,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2491,Z7609,Z2491,Z2491⟩,Z3540⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3861,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1064 117),Z5076,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1966,Z6831,Z1966,Z1966⟩,(R u62 (R u53 Z2762 53) 62)⟩,⟨⟨(R u78 Z269 78),Z4171,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u96 Z1223 96),Z5291,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2140,(R Z7167 u46 46),Z2140,Z2140⟩,(R u57 Z3002 57)⟩,⟨⟨(R u4 Z554 4),(R Z4564 u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1470 u61 61),Z5704,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2323,Z7447,Z2323,Z2323⟩,Z3331⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R Z4932 u15 15) u79 79),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u114 Z1741 114),Z6325,(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R u114 Z2606 114),Z7673,(R u114 Z2606 114),(R u114 Z2606 114)⟩,Z3596⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3886,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1108,Z5134,Z1108,Z1108⟩,⟨(R u103 Z2013 103),Z6914,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u117 Z2836 117)⟩,⟨⟨(R u4 Z347 4),Z4226,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1299,(R Z5375 u106 106),Z1299,Z1299⟩,⟨Z2213,Z7233,Z2213,Z2213⟩,Z3072⟩,⟨⟨(R u68 Z590 68),Z4612,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u62 Z1518 62),Z5815,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2401,Z7486,Z2401,Z2401⟩,Z3388⟩,⟨⟨Z895,(R (R Z4970 u15 15) u79 79),Z895,Z895⟩,⟨(R u103 Z1808 103),Z6484,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2662 u113 113),Z7720,(R Z2662 u113 113),(R Z2662 u113 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4086 u15 15) u79 79),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1146,Z5171,Z1146,Z1146⟩,⟨Z2044,Z6976,Z2044,Z2044⟩,(R u128 Z2896 128)⟩,⟨⟨(R u1 Z389 1),Z4311,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u27 Z1342 27),Z5402,(R u27 Z1342 27),(R u27 Z1342 27)⟩,⟨Z2239,Z7280,Z2239,Z2239⟩,(R u128 Z3097 128)⟩,⟨⟨Z645,Z4658,Z645,Z645⟩,⟨(R u27 Z1571 27),Z6061,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2459,(R Z7574 u46 46),Z2459,Z2459⟩,Z3469⟩,⟨⟨(R Z969 u91 91),(R (R (R Z5013 u15 15) u79 79) u106 106),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1854 68),Z6560,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u114 Z2705 114),(R Z7763 u46 46),(R u114 Z2705 114),(R u114 Z2705 114)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3826,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1015 68),(R (R Z5041 u15 15) u79 79),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1928,Z6759,Z1928,Z1928⟩,⟨(R u117 Z2743 117),(R Z7837 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4118 u15 15) u79 79),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1192,(R Z5268 u106 106),Z1192,Z1192⟩,⟨Z2083,Z7104,Z2083,Z2083⟩,(R u121 Z2935 121)⟩,⟨⟨(R u78 Z478 78),Z4498,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u96 Z1431 96),(R Z5665 u106 106),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2292 u106 106),Z7420,(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3263⟩,⟨⟨(R u78 Z702 78),(R (R Z4914 u15 15) u79 79),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u96 Z1653 96),Z6300,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u128 Z2496 128),Z7624,(R u128 Z2496 128),(R u128 Z2496 128)⟩,Z3548⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3874,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1070,Z5083,Z1070,Z1070⟩,⟨Z1971,Z6853,Z1971,Z1971⟩,(R u117 (R u114 Z2785 114) 117)⟩,⟨⟨(R Z304 u39 39),Z4178,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1235,Z5303,Z1235,Z1235⟩,⟨(R (R Z2161 u46 46) u58 58),Z7191,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u4 Z561 4),(R Z4576 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1479,(R Z5769 u106 106),Z1479,Z1479⟩,⟨Z2330,Z7453,Z2330,Z2330⟩,Z3352⟩,⟨⟨(R u65 Z840 65),(R (R Z4938 u15 15) u79 79),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,(R Z6333 u46 46),Z1765,Z1765⟩,⟨(R u114 (R Z2610 u113 113) 114),Z7679,(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩,Z3620⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4054 u15 15) u79 79),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1118,(R Z5153 u106 106),Z1118,Z1118⟩,⟨(R u103 Z2021 103),Z6933,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u117 (R u103 Z2846 103) 117)⟩,⟨⟨(R u68 Z361 68),Z4244,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1310 u58 58),Z5382,(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2220,(R Z7244 u46 46),Z2220,Z2220⟩,(R (R Z3078 u58 58) u64 64)⟩,⟨⟨Z618,Z4622,Z618,Z618⟩,⟨(R u96 (R u78 Z1529 78) 96),Z5834,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨Z2413,(R Z7518 u46 46),Z2413,Z2413⟩,Z3415⟩,⟨⟨(R u114 Z905 114),(R (R Z4975 u15 15) u79 79),(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R u4 Z1825 4),(R Z6517 u46 46),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2671,Z7730,Z2671,Z2671⟩,Z3710⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4091 u15 15) u79 79),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1158,Z5189,Z1158,Z1158⟩,⟨(R Z2053 u39 39),(R Z7005 u46 46),(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R u128 Z2902 128)⟩,⟨⟨(R u65 Z415 65),Z4394,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u27 Z1347 27),Z5525,(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨Z2243,Z7290,Z2243,Z2243⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u78 Z681 78),Z4671,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u96 Z1588 96),Z6136,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7582,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3473⟩,⟨⟨(R u4 Z978 4),(R (R (R Z5018 u15 15) u79 79) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1862 68),Z6584,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2710,(R Z7783 u46 46),Z2710,Z2710⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3830,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u53 Z1027 53),(R (R Z5051 u15 15) u79 79),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1951,(R Z6789 u46 46),Z1951,Z1951⟩,⟨(R u117 Z2750 117),(R Z7844 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z228,Z4126,Z228,Z228⟩,⟨(R Z1208 u32 32),(R Z5276 u106 106),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u57 Z2100 57),Z7134,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u121 Z2941 121)⟩,⟨⟨(R Z515 u15 15),Z4504,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1436,Z5675,Z1436,Z1436⟩,⟨Z2308,Z7429,Z2308,Z2308⟩,(R u128 (R u96 Z3308 96) 128)⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R Z4920 u15 15) u79 79),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u65 Z1692 65),Z6308,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2502,Z7638,Z2502,Z2502⟩,Z3575⟩⟩,⟨⟨⟨Z88,Z3878,Z88,Z88⟩,⟨Z1090,(R Z5105 u106 106),Z1090,Z1090⟩,⟨(R u103 Z2004 103),(R Z6870 u46 46),(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R u53 Z2807 53)⟩,⟨⟨(R Z328 u79 79),Z4190,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u57 (R u27 Z1250 27) 57),Z5354,(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨Z2191,Z7199,Z2191,Z2191⟩,(R u121 Z3026 121)⟩,⟨⟨(R u68 Z574 68),(R Z4588 u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1496,(R Z5787 u106 106),Z1496,Z1496⟩,⟨Z2344,Z7458,Z2344,Z2344⟩,Z3359⟩,⟨⟨(R u65 Z851 65),(R (R Z4944 u15 15) u79 79),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1790 u39 39),Z6361,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2634,Z7694,Z2634,Z2634⟩,Z3639⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4060 u15 15) u79 79),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1125,Z5158,Z1125,Z1125⟩,⟨(R u103 Z2025 103),Z6943,(R u103 Z2025 103),(R u103 Z2025 103)⟩,Z2878⟩,⟨⟨(R u68 Z371 68),Z4266,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1328,Z5387,Z1328,Z1328⟩,⟨Z2224,Z7252,Z2224,Z2224⟩,Z3087⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4636,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u96 Z1537 96),Z5851,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u103 Z2432 103),Z7536,(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3422⟩,⟨⟨(R u27 Z926 27),(R (R Z4993 u15 15) u79 79),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R u4 Z1833 4),Z6537,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2690 u50 50),Z7738,(R Z2690 u50 50),(R Z2690 u50 50)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4101 u15 15) u79 79),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1166,(R Z5198 u106 106),Z1166,Z1166⟩,⟨(R u103 Z2059 103),(R Z7031 u46 46),(R u103 Z2059 103),(R u103 Z2059 103)⟩,Z2908⟩,⟨⟨(R u65 Z424 65),Z4410,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u27 Z1355 27),Z5552,(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨Z2256,Z7329,Z2256,Z2256⟩,(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u78 Z687 78),Z4708,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u128 (R u96 Z1636 96) 128),Z6193,(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7588,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3491⟩,⟨⟨(R u4 Z986 4),(R (R Z5024 u15 15) u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1871,Z6620,Z1871,Z1871⟩,⟨(R u53 Z2724 53),(R Z7791 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3797,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u68 Z1002 68),(R (R Z5031 u15 15) u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1907 117),(R Z6673 u46 46),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2731 53),(R Z7812 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4106 u15 15) u79 79),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1177,Z5204,Z1177,Z1177⟩,⟨(R u103 Z2065 103),Z7065,(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R u57 Z2927 57)⟩,⟨⟨Z436,Z4478,Z436,Z436⟩,⟨Z1394,Z5565,Z1394,Z1394⟩,⟨Z2274,Z7385,Z2274,Z2274⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u78 Z694 78),(R (R Z4904 u15 15) u79 79),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u96 Z1643 96),Z6224,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2487,(R Z7601 u46 46),Z2487,Z2487⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3858,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1058 117),Z5066,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1962,Z6815,Z1962,Z1962⟩,(R u53 Z2756 53)⟩,⟨⟨(R u78 Z262 78),Z4160,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u96 Z1217 96),Z5285,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u121 Z2126 121),Z7160,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨Z546,(R Z4556 u106 106),Z546,Z546⟩,⟨Z1450,Z5688,Z1450,Z1450⟩,⟨(R (R Z2319 u46 46) u61 61),Z7439,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3319⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4928 u15 15) u79 79),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1723,Z6317,Z1723,Z1723⟩,⟨(R u114 Z2599 114),Z7655,(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3591⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3883,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1103,Z5130,Z1103,Z1103⟩,⟨(R u103 Z2010 103),(R Z6879 u46 46),(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u53 Z2821 53)⟩,⟨⟨(R u4 Z341 4),(R Z4216 u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1280 121),Z5362,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2207,Z7224,Z2207,Z2207⟩,(R u121 Z3039 121)⟩,⟨⟨(R u68 Z586 68),Z4604,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1505,Z5797,Z1505,Z1505⟩,⟨(R u78 Z2383 78),Z7480,(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3382⟩,⟨⟨(R Z887 u50 50),(R (R Z4951 u15 15) u79 79),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u103 Z1802 103),Z6453,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2659,(R Z7708 u46 46),Z2659,Z2659⟩,Z3649⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z4081 u15 15) u79 79) u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1134,Z5165,Z1134,Z1134⟩,⟨Z2030,(R Z6967 u46 46),Z2030,Z2030⟩,(R u128 Z2893 128)⟩,⟨⟨(R u68 Z379 68),Z4288,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1338,Z5396,Z1338,Z1338⟩,⟨Z2236,Z7269,Z2236,Z2236⟩,Z3093⟩,⟨⟨(R u78 Z634 78),Z4648,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u27 Z1564 27),Z6008,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u103 Z2444 103),Z7567,(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3443⟩,⟨⟨(R Z964 u91 91),(R (R Z4999 u15 15) u79 79),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1848 68),Z6552,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2700,Z7756,Z2700,Z2700⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3803,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1010 68),(R (R Z5037 u15 15) u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1914 117),Z6704,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2739 117),Z7825,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4110 u15 15) u79 79),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1181,Z5251,Z1181,Z1181⟩,⟨Z2071,Z7079,Z2071,Z2071⟩,(R u121 Z2931 121)⟩,⟨⟨(R Z466 u14 14),Z4488,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u27 Z1404 27),Z5580,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2289 u106 106),Z7409,(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R u128 Z3243 128)⟩,⟨⟨(R u78 Z699 78),(R (R (R Z4911 u15 15) u79 79) u106 106),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z6276,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u128 Z2492 128),Z7615,(R u128 Z2492 128),(R u128 Z2492 128)⟩,Z3545⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3866,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1065 117),(R Z5078 u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1967,Z6834,Z1967,Z1967⟩,(R u117 (R u114 Z2780 114) 117)⟩,⟨⟨(R u78 Z274 78),Z4174,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u96 Z1226 96),Z5293,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2151,Z7179,Z2151,Z2151⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u4 Z555 4),(R Z4570 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1471 u61 61),(R Z5760 u106 106),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2325,Z7448,Z2325,Z2325⟩,Z3337⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R (R Z4933 u15 15) u79 79),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u114 Z1744 114),Z6328,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u114 (R Z2607 u113 113) 114),(R Z7674 u46 46),(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩,Z3603⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3938,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z1114,(R Z5148 u106 106),Z1114,Z1114⟩,⟨(R u103 Z2014 103),Z6919,(R u103 Z2014 103),(R u103 Z2014 103)⟩,(R u117 Z2843 117)⟩,⟨⟨(R u4 Z351 4),Z4228,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1300,(R Z5377 u106 106),Z1300,Z1300⟩,⟨Z2216,Z7235,Z2216,Z2216⟩,(R (R Z3073 u58 58) u64 64)⟩,⟨⟨(R u68 Z592 68),Z4618,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5818,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2402,Z7498,Z2402,Z2402⟩,Z3390⟩,⟨⟨(R u114 Z897 114),(R (R Z4971 u15 15) u79 79),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1815,Z6493,Z1815,Z1815⟩,⟨(R Z2663 u113 113),(R Z7723 u46 46),(R Z2663 u113 113),(R Z2663 u113 113)⟩,Z3692⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4087 u15 15) u79 79),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1151,Z5173,Z1151,Z1151⟩,⟨Z2046,(R Z6978 u46 46),Z2046,Z2046⟩,(R u128 Z2899 128)⟩,⟨⟨(R u1 Z392 1),(R Z4382 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u27 Z1343 27),Z5409,(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨Z2240,(R Z7283 u46 46),Z2240,Z2240⟩,Z3098⟩,⟨⟨(R Z651 u79 79),Z4660,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R Z1577 u15 15) u32 32),Z6081,(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2461,Z7575,Z2461,Z2461⟩,Z3470⟩,⟨⟨Z970,(R (R (R Z5014 u15 15) u79 79) u106 106),Z970,Z970⟩,⟨(R u68 Z1857 68),Z6561,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u114 Z2706 114),(R Z7764 u46 46),(R u114 Z2706 114),(R u114 Z2706 114)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3827,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1016 68),(R (R Z5047 u15 15) u79 79),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1937,Z6761,Z1937,Z1937⟩,⟨(R u117 Z2744 117),(R Z7838 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4119 u15 15) u79 79),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1203 u32 32),(R Z5270 u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 Z2086 57),Z7123,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2937 121)⟩,⟨⟨(R Z490 u106 106),Z4499,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u96 Z1432 96),(R Z5667 u106 106),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2293,Z7421,Z2293,Z2293⟩,(R u128 (R u96 Z3297 96) 128)⟩,⟨⟨(R u78 Z703 78),(R (R Z4916 u15 15) u79 79),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u1 Z1663 1),Z6301,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u128 Z2497 128),(R Z7627 u46 46),(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3550⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3875,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1076,Z5084,Z1076,Z1076⟩,⟨Z1973,Z6858,Z1973,Z1973⟩,(R u117 (R u114 Z2786 114) 117)⟩,⟨⟨(R (R Z307 u15 15) u39 39),Z4179,(R (R Z307 u15 15) u39 39),(R (R Z307 u15 15) u39 39)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5333,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7193,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u4 Z563 4),(R Z4578 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1487,(R Z5770 u106 106),Z1487,Z1487⟩,⟨Z2334,Z7455,Z2334,Z2334⟩,Z3353⟩,⟨⟨(R u65 Z843 65),(R (R Z4940 u15 15) u79 79),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1787 u39 39),(R Z6336 u46 46),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u114 (R Z2611 u113 113) 114),(R Z7682 u46 46),(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩,Z3632⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4055 u15 15) u79 79),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1121,(R Z5154 u106 106),Z1121,Z1121⟩,⟨(R u103 Z2022 103),Z6934,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u117 Z2847 117)⟩,⟨⟨(R u68 Z365 68),Z4250,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1311 u58 58),Z5383,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2221,Z7245,Z2221,Z2221⟩,(R u128 Z3084 128)⟩,⟨⟨Z619,Z4624,Z619,Z619⟩,⟨Z1531,Z5843,Z1531,Z1531⟩,⟨(R (R Z2426 u15 15) u39 39),(R Z7527 u46 46),(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,Z3417⟩,⟨⟨(R u114 Z908 114),(R (R Z4976 u15 15) u79 79),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u4 Z1827 4),Z6524,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2683,Z7735,Z2683,Z2683⟩,Z3713⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4092 u15 15) u79 79),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1161,Z5191,Z1161,Z1161⟩,⟨(R Z2055 u39 39),Z7006,(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R u128 Z2903 128)⟩,⟨⟨(R u65 Z418 65),Z4395,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u27 Z1348 27),Z5531,(R u27 Z1348 27),(R u27 Z1348 27)⟩,⟨Z2245,Z7317,Z2245,Z2245⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u78 Z682 78),Z4672,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1594,Z6148,Z1594,Z1594⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7584 u46 46),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3475⟩,⟨⟨(R u4 Z980 4),(R (R (R Z5020 u15 15) u79 79) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1863 68),(R Z6585 u46 46),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2717,Z7784,Z2717,Z2717⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3833,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 Z1032 53),(R (R Z5053 u15 15) u79 79),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1954,Z6790,Z1954,Z1954⟩,⟨(R u117 Z2751 117),Z7846,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z249 u14 14),Z4134,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u96 Z1210 96),Z5277,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u57 Z2102 57),Z7140,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u121 Z2944 121)⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4510,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u96 Z1438 96),Z5676,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2310,(R Z7430 u46 46),Z2310,Z2310⟩,(R u128 (R u96 Z3309 96) 128)⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z4921 u15 15) u79 79),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u65 Z1694 65),Z6309,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7641,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3583⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3879,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1093,Z5108,Z1093,Z1093⟩,⟨(R u103 Z2005 103),Z6871,(R u103 Z2005 103),(R u103 Z2005 103)⟩,(R u53 Z2808 53)⟩,⟨⟨Z334,Z4192,Z334,Z334⟩,⟨(R u121 Z1268 121),Z5355,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2194,Z7212,Z2194,Z2194⟩,(R u121 Z3027 121)⟩,⟨⟨(R u68 Z577 68),Z4589,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1497,Z5789,Z1497,Z1497⟩,⟨Z2345,Z7471,Z2345,Z2345⟩,Z3372⟩,⟨⟨(R u65 Z854 65),(R (R Z4945 u15 15) u79 79),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1791 u39 39),Z6409,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2635,Z7695,Z2635,Z2635⟩,Z3641⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4066 u15 15) u79 79),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1126,Z5160,Z1126,Z1126⟩,⟨(R u103 Z2026 103),Z6944,(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R Z2880 u64 64)⟩,⟨⟨(R u68 Z372 68),(R Z4274 u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1330,Z5389,Z1330,Z1330⟩,⟨Z2225,Z7254,Z2225,Z2225⟩,(R u128 Z3089 128)⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4638,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u96 (R u78 Z1538 78) 96),Z5914,(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨(R u103 Z2435 103),Z7549,(R u103 Z2435 103),(R u103 Z2435 103)⟩,Z3424⟩,⟨⟨(R u27 Z932 27),(R (R Z4994 u15 15) u79 79),(R u27 Z932 27),(R u27 Z932 27)⟩,⟨(R u4 Z1834 4),Z6541,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u114 Z2693 114),Z7749,(R u114 Z2693 114),(R u114 Z2693 114)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4102 u15 15) u79 79),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1167,Z5199,Z1167,Z1167⟩,⟨(R u103 Z2060 103),Z7038,(R u103 Z2060 103),(R u103 Z2060 103)⟩,(R u57 Z2920 57)⟩,⟨⟨(R u65 Z427 65),Z4417,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u27 Z1358 27),Z5555,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2258,Z7334,Z2258,Z2258⟩,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩,⟨⟨(R u78 Z688 78),Z4718,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u96 Z1637 96),Z6200,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2481,Z7592,Z2481,Z2481⟩,Z3493⟩,⟨⟨(R u4 Z987 4),(R (R Z5025 u15 15) u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1879 53),Z6656,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2725 53),Z7803,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3787⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26627 ok26627)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s36791 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3350935) (lf 828744800177422358) (lf 90117)) (node (lf 127005338443943) (lf 1144046255808168048) (lf 127005338443943) (lf 127005338443943)) (node (lf 127007083520195) (lf 9372080992216517935150) (lf 127007083520195) (lf 127007083520195)) (node (lf 136904835899593) (lf 9371981942711529554020) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1646725) (lf 3391859) (lf 6789194543922755797030) (lf 1646725)) (node (lf 26941189316623) (lf 1008918473160097820) (lf 26941189316623) (lf 26941189316623)) (node (lf 1695823) (lf 927843783054671926) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 1022418281489170468) (lf 16040911055) (lf 16040911055))) (node (node (lf 1543675923) (lf 136350046150776) (lf 990895278423507004) (lf 1543675923)) (node (lf 103915996995749) (lf 1135006072748081204) (lf 103915996995749) (lf 103915996995749)) (node (lf 9076770979996205891734) (lf 131953878499386) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986798647) (lf 78074720927756) (lf 7986798647) (lf 7986798647))) (node (node (lf 33537319477269) (lf 1135009369000722437) (lf 33537319477269) (lf 33537319477269)) (node (lf 1548469) (lf 1144050655398183032) (lf 1548469) (lf 1548469)) (node (lf 123709823844512) (lf 8412724217184495861838) (lf 123709823844512) (lf 123709823844512)) (node (lf 3195149) (lf 8560136005003482988558) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597573) (lf 3178833) (lf 10067099670) (lf 1597573)) (node (lf 7046832169) (lf 136350046027804) (lf 7046832169) (lf 7046832169)) (node (lf 7047028807) (lf 8412553066105004310580) (lf 7047028807) (lf 7047028807)) (node (lf 909355) (lf 1022407284762116108) (lf 909355) (lf 909355))) (node (node (lf 1400971) (lf 3506557) (lf 11140841510) (lf 1400971)) (node (lf 7010555477762724118670) (lf 16107044892) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 113813011087502) (lf 1008919572671742006) (lf 113813011087502) (lf 113813011087502)) (node (lf 132507124990128) (lf 15235072038) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 83572884127876) (lf 1116988374025961518) (lf 12751454270) (lf 83572884127876)) (node (lf 31339772796967) (lf 12483543098) (lf 31339772796967) (lf 31339772796967)) (node (lf 136904298930391) (lf 9298239979323086733370) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905641238745) (lf 720652911562194956) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12819095703) (lf 1144027563506122757) (lf 12819095703) (lf 12819095703)) (node (lf 1144019321196232862) (lf 1080959575597170734) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 134705812644037) (lf 131955757547606) (lf 134705812644037) (lf 134705812644037)) (node (lf 3227927) (lf 6789077440436839301140) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1155205) (lf 3318163) (lf 8117414157129253093408) (lf 1155205)) (node (lf 1433771) (lf 963869282075574300) (lf 1433771) (lf 1433771)) (node (lf 5302214667) (lf 117659824472116) (lf 5302214667) (lf 5302214667)) (node (lf 7584194661) (lf 1022407285298987028) (lf 7584194661) (lf 7584194661))) (node (node (lf 9961593105863866925062) (lf 229381) (lf 118759067680816) (lf 9961593105863866925062)) (node (lf 11879702673) (lf 1135032458745249820) (lf 11879702673) (lf 11879702673)) (node (lf 101553310987325458780586000) (lf 1117010363385823286) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007251) (lf 1022435875286089788) (lf 2007251) (lf 2007251))) (node (node (lf 963857191810515078) (lf 1135006071070359604) (lf 120959567364166) (lf 963857191810515078)) (node (lf 11511308765289750265880) (lf 1026933975342153806) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 68725987057741) (lf 131955086458956) (lf 68725987057741) (lf 68725987057741)) (node (lf 14020088513050675216444) (lf 104463000387596) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1008894837821472912) (lf 16643981319) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 103366442483872) (lf 9150503890549486485550) (lf 103366442483872) (lf 103366442483872)) (node (lf 135805324288167) (lf 136354877866086) (lf 135805324288167) (lf 135805324288167)) (node (lf 3260709) (lf 91269397528596) (lf 3260709) (lf 3260709)))) (node (node (node (lf 204805) (lf 3457383) (lf 91270471270436) (lf 204805)) (node (lf 12685025421) (lf 136347495350300) (lf 12685025421) (lf 12685025421)) (node (lf 100344827939109294114947140) (lf 9371954894725486215220) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1957999) (lf 1022425977131155478) (lf 1957999) (lf 1957999))) (node (node (lf 3288473615) (lf 10603642885) (lf 7305766440476973973564) (lf 3288473615)) (node (lf 12148170915) (lf 11678236718) (lf 12148170915) (lf 12148170915)) (node (lf 52232775720983) (lf 1144052852273938486) (lf 52232775720983) (lf 52232775720983)) (node (lf 16980582645) (lf 124809334456400) (lf 16980582645) (lf 16980582645))) (node (node (lf 10805780629) (lf 138546787041285) (lf 10805780629) (lf 10805780629)) (node (lf 11585104751532957909034) (lf 1035945572643422294) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332690051153) (lf 9372062994310682837068) (lf 53332690051153) (lf 53332690051153)) (node (lf 17114775790) (lf 6493974567954688507918) (lf 17114775790) (lf 17114775790))) (node (node (lf 11342749859) (lf 1080989262411497477) (lf 11342749859) (lf 11342749859)) (node (lf 125907840311491) (lf 8855401021365870575662) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454227497) (lf 9298239994716249522262) (lf 62129454227497) (lf 62129454227497)) (node (lf 3522869) (lf 108861583835156) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 155655) (lf 3227973) (lf 846759198686937110) (lf 155655)) (node (lf 1035920284480454790) (lf 1144052852877934716) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 118211393151171) (lf 963869282075590708) (lf 118211393151171) (lf 118211393151171)) (node (lf 9150666052579048063176) (lf 9372063007504822370404) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1384601) (lf 3375481) (lf 828753596270444582) (lf 1384601)) (node (lf 91277957943850287122169894) (lf 1144026463994478620) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535523106831) (lf 1026922976333217846) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040714415) (lf 1022425978070679588) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161191059) (lf 810743593928343557) (lf 127555966140476) (lf 14161191059)) (node (lf 134702859493557) (lf 113260301500470) (lf 134702859493557) (lf 134702859493557)) (node (lf 53332287348809) (lf 8265105217603160948794) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712130775) (lf 6936642381429482881036) (lf 16712130775) (lf 16712130775))) (node (node (lf 51131384602653) (lf 1144016568994218042) (lf 51131384602653) (lf 51131384602653)) (node (lf 34638576148527) (lf 98967723868206) (lf 34638576148527) (lf 34638576148527)) (node (lf 123709823844512) (lf 9298185947122674466894) (lf 123709823844512) (lf 123709823844512)) (node (lf 3211535) (lf 104463134605326) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597575) (lf 3342673) (lf 7305658338692754096160) (lf 1597575)) (node (lf 12416524455) (lf 95661135872028) (lf 12416524455) (lf 12416524455)) (node (lf 5973352521) (lf 9371783757939645825076) (lf 5973352521) (lf 5973352521)) (node (lf 1958125) (lf 124803965648908) (lf 1958125) (lf 1958125))) (node (node (lf 9887580933094851559428) (lf 3408255) (lf 846773493277622320) (lf 9887580933094851559428)) (node (lf 8781505959783715618958) (lf 1008923970718318620) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071970524325265550) (lf 1135020364117164086) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 958563) (lf 1044959919931719728) (lf 958563) (lf 958563))) (node (node (lf 1237015) (lf 1144009971924451374) (lf 972885277557784644) (lf 1237015)) (node (lf 34638307680295) (lf 1080966175754420282) (lf 34638307680295) (lf 34638307680295)) (node (lf 136904298930377) (lf 9372080998813587701818) (lf 136904298930377) (lf 136904298930377)) (node (lf 1121531563521933528) (lf 8117315066942334484492) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 53328528777241) (lf 15033475168) (lf 53328528777241) (lf 53328528777241)) (node (lf 12819308721) (lf 7600896323561772761134) (lf 12819308721) (lf 12819308721)) (node (lf 9003074085041039229092) (lf 125359358771296) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3375389) (lf 6936696429023057936404) (lf 3375389) (lf 3375389)))) (node (node (node (lf 122887) (lf 3473761) (lf 855771896439357472) (lf 122887)) (node (lf 11745452195) (lf 1080962874132037660) (lf 11745452195) (lf 11745452195)) (node (lf 13758980235) (lf 136351522422836) (lf 13758980235) (lf 13758980235)) (node (lf 7315693645) (lf 1022421578950361108) (lf 7315693645) (lf 7315693645))) (node (node (lf 113811198713999) (lf 126452897726492) (lf 7010609525898806263864) (lf 113811198713999)) (node (lf 16174686377) (lf 1144040757645852700) (lf 16174686377) (lf 16174686377)) (node (lf 5839151123) (lf 1080987063388209206) (lf 5839151123) (lf 5839151123)) (node (lf 2023603) (lf 1044959920871243838) (lf 2023603) (lf 2023603))) (node (node (lf 3825410071) (lf 102258474139653) (lf 1044953867785797712) (lf 3825410071)) (node (lf 16711622837) (lf 1135020366399242318) (lf 16711622837) (lf 16711622837)) (node (lf 15101305037) (lf 8265105227498765598796) (lf 15101305037) (lf 15101305037)) (node (lf 139104597410012) (lf 118756651761676) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 11208532131) (lf 16912539772) (lf 11208532131) (lf 11208532131)) (node (lf 13356277955) (lf 9150512897748741242926) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266394310) (lf 138554572243056) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3260711) (lf 101165002326036) (lf 3260711) (lf 3260711)))) (node (node (node (lf 335889) (lf 3260777) (lf 96768029491236) (lf 335889)) (node (lf 15906349221) (lf 927843783054671900) (lf 15906349221) (lf 15906349221)) (node (lf 100344827939107644646129676) (lf 9298185932829023305780) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584210991) (lf 124804636852246) (lf 7584210991) (lf 7584210991))) (node (node (lf 5435957261) (lf 112160789856261) (lf 104466221613116) (lf 5435957261)) (node (lf 837768498751226002) (lf 1080959578684653614) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 103367511432038939215151174) (lf 8265060181606887161914) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980549813) (lf 1022438076188426328) (lf 16980549813) (lf 16980549813))) (node (node (lf 14563942553) (lf 139646903238710) (lf 14563942553) (lf 14563942553)) (node (lf 855787295844221098) (lf 1080987066475348064) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332689952801) (lf 126457662455886) (lf 53332689952801) (lf 53332689952801)) (node (lf 140204243271870) (lf 8560027918612425900046) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 12148088997) (lf 1135032459349426276) (lf 12148088997) (lf 12148088997)) (node (lf 1026930679425286276) (lf 8412724199592309817390) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108807751488355205353373736) (lf 8486529217773582450784) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3522871) (lf 120956211920916) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 286731) (lf 3162439) (lf 855766397941694486) (lf 286731)) (node (lf 2751782949) (lf 102265185058844) (lf 2751782949) (lf 2751782949)) (node (lf 7896134315035445444742) (lf 1116991671687888948) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9150666052579047833768) (lf 9298276032309361573990) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1006739467) (lf 3473785) (lf 7305757421183091310630) (lf 1006739467)) (node (lf 105015240155303) (lf 1080977167783411740) (lf 105015240155303) (lf 105015240155303)) (node (lf 100949364644900102929465414) (lf 1144016568389681206) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13577312605488510992464) (lf 1022413883576811558) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1466515) (lf 11677319173) (lf 108864402407486) (lf 1466515)) (node (lf 103915996881045) (lf 125354929586230) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526426882073) (lf 9371909862027747311674) (lf 66526426882073) (lf 66526426882073)) (node (lf 1144050661371723990) (lf 666609716033650700) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 51131384569869) (lf 1117004865827602437) (lf 51131384569869) (lf 51131384569869)) (node (lf 12819325103) (lf 8855247898978539700270) (lf 12819325103) (lf 12819325103)) (node (lf 1892579) (lf 9298239990318203011150) (lf 1892579) (lf 1892579)) (node (lf 3326223) (lf 107761669537806) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335443) (lf 3211609) (lf 792721500716531744) (lf 1335443)) (node (lf 15637749925) (lf 1008901980485435420) (lf 15637749925) (lf 15637749925)) (node (lf 14564270279) (lf 9371864822732938641460) (lf 14564270279) (lf 14564270279)) (node (lf 1958115) (lf 15234859020) (lf 1958115) (lf 1958115))) (node (node (lf 13758472331) (lf 3539327) (lf 882802289357127728) (lf 13758472331)) (node (lf 1369121227842846736) (lf 1026943867054456860) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 62127843434569) (lf 15435874358) (lf 62127843434569) (lf 62127843434569)) (node (lf 974931) (lf 1022425979412856888) (lf 974931) (lf 974931))) (node (node (lf 10256777044238889312262) (lf 12080021509) (lf 8560262135479863541828) (lf 10256777044238889312262)) (node (lf 93696104730988573316399126) (lf 927853684028194892) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1117015867454570648) (lf 8412643151291691417676) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1121531562716496056) (lf 96766418878476) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1297089471455625232) (lf 15301640199) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12685090977) (lf 8855274920576303972398) (lf 12685090977) (lf 12685090977)) (node (lf 1892455) (lf 138553498501216) (lf 1892455) (lf 1892455)) (node (lf 3178785) (lf 87970862596116) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1171591) (lf 3375461) (lf 108862389141536) (lf 1171591)) (node (lf 11879669925) (lf 112155286749212) (lf 11879669925) (lf 11879669925)) (node (lf 1663171) (lf 8855401024664405458996) (lf 1663171) (lf 1663171)) (node (lf 16175177933) (lf 124804502634516) (lf 16175177933) (lf 16175177933))) (node (node (lf 6420178585566483398790) (lf 136347495137287) (lf 108863999754296) (lf 6420178585566483398790)) (node (lf 16174686377) (lf 1135043453861691420) (lf 16174686377) (lf 16174686377)) (node (lf 1728707) (lf 1144039658134208566) (lf 1728707) (lf 1728707)) (node (lf 1108019663920054450) (lf 15235317828) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 5972893717) (lf 1089590) (lf 15570108496) (lf 5972893717)) (node (lf 16711622809) (lf 15302115428) (lf 16711622809) (lf 16711622809)) (node (lf 138553499295948) (lf 9150548943038434689100) (lf 138553499295948) (lf 138553499295948)) (node (lf 1139544861982818492) (lf 5903624714399380570126) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 12013854883) (lf 17046757502) (lf 12013854883) (lf 12013854883)) (node (lf 14161600707) (lf 123156980039726) (lf 14161600707) (lf 14161600707)) (node (lf 9076870067985174806694) (lf 139654889193596) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457327) (lf 846758100114833428) (lf 3457327) (lf 3457327)))) (node (node (node (lf 79791760605869320014184452) (lf 3457387) (lf 7010609514903689986084) (lf 79791760605869320014184452)) (node (lf 1062952877965000868) (lf 1026922976333217820) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 121509793800333) (lf 9298194940028278063156) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735119) (lf 1022408385615937568) (lf 8523735119) (lf 8523735119))) (node (node (lf 9731956877) (lf 117658348077061) (lf 7969885255928744820796) (lf 9731956877)) (node (lf 31339638464533) (lf 98966650142772) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415303) (lf 7896134307331279798330) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523817079) (lf 1044959922884509788) (lf 8523817079) (lf 8523817079))) (node (node (lf 1302675) (lf 12483354682) (lf 1302675) (lf 1302675)) (node (lf 68723570860061) (lf 1117018062517633124) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332287299617) (lf 139651802185806) (lf 53332287299617) (lf 53332287299617)) (node (lf 3547567) (lf 792711605111881742) (lf 3547567) (lf 3547567))) (node (node (lf 1368103) (lf 1080990363332509798) (lf 1368103) (lf 1368103)) (node (lf 47834058006599) (lf 9371954891426951331886) (lf 47834058006599) (lf 47834058006599)) (node (lf 136905372803303) (lf 8855473106447699329120) (lf 136905372803303) (lf 136905372803303)) (node (lf 3277113) (lf 8117288050842128351254) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 548899) (lf 3457357) (lf 10066984982) (lf 548899)) (node (lf 3288670245) (lf 123155906297884) (lf 3288670245) (lf 3288670245)) (node (lf 1646665) (lf 7600896326860307644468) (lf 1646665) (lf 1646665)) (node (lf 893003) (lf 9372081028500401651824) (lf 893003) (lf 893003))) (node (node (lf 13624254603) (lf 3391869) (lf 108862791794726) (lf 13624254603)) (node (lf 105015105904807) (lf 14362001436) (lf 105015105904807) (lf 105015105904807)) (node (lf 100949364644899552838074382) (lf 1117004865827602486) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13577312604388730732592) (lf 1022425978204897318) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 83417800140907063963435012) (lf 1035923580733145134) (lf 972881979425620030) (lf 83417800140907063963435012)) (node (lf 9002857885867424759956) (lf 138549069316150) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12691900403601495359512) (lf 9371954898024021098554) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 13872496543863466164280) (lf 82472767504396) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10805829775) (lf 1008919575289135182) (lf 10805829775) (lf 10805829775)) (node (lf 17114325167) (lf 927837185984872494) (lf 17114325167) (lf 17114325167)) (node (lf 57731139018789) (lf 9372081009808703979598) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277077) (lf 120955809267726) (lf 3277077) (lf 3277077)))) (node (node (node (lf 106501) (lf 3342681) (lf 8560118000500578123808) (lf 106501)) (node (lf 8560118009301034123428) (lf 1144009971319816220) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15638143177) (lf 8855364995867386429492) (lf 15638143177) (lf 15638143177)) (node (lf 1859755) (lf 1044959917650018318) (lf 1859755) (lf 1859755))) (node (node (lf 43433863553039) (lf 98965106622492) (lf 108863462883376) (lf 43433863553039)) (node (lf 1450159) (lf 1144037459110920220) (lf 1450159) (lf 1450159)) (node (lf 62128917192781) (lf 17046683702) (lf 62128917192781) (lf 62128917192781)) (node (lf 679987) (lf 15235219512) (lf 679987) (lf 679987))) (node (node (lf 711652314142883974) (lf 1035926879268028468) (lf 127556503011396) (lf 711652314142883974)) (node (lf 66524279136281) (lf 1035940075085283404) (lf 66524279136281) (lf 66524279136281)) (node (lf 1810643) (lf 117661435084876) (lf 1810643) (lf 1810643)) (node (lf 1007675) (lf 846753702068322316) (lf 1007675) (lf 1007675))) (node (node (lf 10805829777) (lf 16107044869) (lf 10805829777) (lf 10805829777)) (node (lf 104466222612656) (lf 7600977388355065577518) (lf 104466222612656) (lf 104466222612656)) (node (lf 108203214782563297027211302) (lf 136354743648356) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3326241) (lf 8117306064141126238228) (lf 3326241) (lf 3326241)))) (node (node (node (lf 139271) (lf 3506533) (lf 118757993938976) (lf 139271)) (node (lf 12684976269) (lf 123151745204252) (lf 12684976269) (lf 12684976269)) (node (lf 51132727140421) (lf 8412724202890844700724) (lf 51132727140421) (lf 51132727140421)) (node (lf 1941733) (lf 1022408384944848918) (lf 1941733) (lf 1941733))) (node (node (lf 7600842271574514024582) (lf 95668115922990) (lf 120958627840056) (lf 7600842271574514024582)) (node (lf 3959857203) (lf 95668115259438) (lf 3959857203) (lf 3959857203)) (node (lf 48934106587207) (lf 1135039055815114806) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121131061) (lf 124807858077766) (lf 8121131061) (lf 8121131061))) (node (node (lf 10268893333) (lf 126452763508790) (lf 127557845188696) (lf 10268893333)) (node (lf 94905178124558541550665770) (lf 16912728188) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825364418639) (lf 9298185946023162839116) (lf 69825364418639) (lf 69825364418639)) (node (lf 14093884496544902529086) (lf 81373390077966) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 55528894308389) (lf 1135024762902249558) (lf 55528894308389) (lf 55528894308389)) (node (lf 11953832472922519257092) (lf 136351119769646) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 57731273498697) (lf 9371954913417183887446) (lf 57731273498697) (lf 57731273498697)) (node (lf 3244337) (lf 104463537258516) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1646727) (lf 3441009) (lf 11006509092) (lf 1646727)) (node (lf 1062952877964951692) (lf 1144016568389681180) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 990904631520952460) (lf 9372026952319524274228) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17114734831) (lf 124805307940896) (lf 17114734831) (lf 17114734831))) (node (node (lf 11879456909) (lf 125354929872996) (lf 103360401899580) (lf 11879456909)) (node (lf 93091568025196665124454420) (lf 963869286907691060) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804116066455) (lf 117660227125306) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523800679) (lf 5903597691702104670220) (lf 8523800679) (lf 8523800679))) (node (node (lf 1532051) (lf 1080966172666970117) (lf 1532051) (lf 1532051)) (node (lf 16980091067) (lf 1117019162029260902) (lf 16980091067) (lf 16980091067)) (node (lf 12986944728738332016672) (lf 8855401038958056620110) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3227913) (lf 101164599672846) (lf 3227913) (lf 3227913))) (node (node (lf 88858040197222780681601030) (lf 1144040758250029158) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98530627489893313900199942) (lf 9298239972726016966702) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835915945) (lf 9372026976508780085344) (lf 136904835915945) (lf 136904835915945)) (node (lf 3440955) (lf 747680006884605974) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 101165136543766) (lf 155653)) (node (lf 127005338427555) (lf 1135043453861691397) (lf 127005338427555) (lf 127005338427555)) (node (lf 118211393167559) (lf 837768490630168628) (lf 118211393167559) (lf 118211393167559)) (node (lf 136904835899561) (lf 9298240002412830916708) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1253521) (lf 3424627) (lf 8560081975002093977638) (lf 1253521)) (node (lf 34637904994319) (lf 1026932871938015260) (lf 34637904994319) (lf 34637904994319)) (node (lf 52232238784587) (lf 12482723894) (lf 52232238784587) (lf 52232238784587)) (node (lf 16040911023) (lf 1022420480512458788) (lf 16040911023) (lf 16040911023))) (node (node (lf 10134659219) (lf 138549069389948) (lf 120958896275516) (lf 10134659219)) (node (lf 103915996995733) (lf 1144013272002838580) (lf 103915996995733) (lf 103915996995733)) (node (lf 1108004270018969750) (lf 136351925076026) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 7986667575) (lf 5903624713299868942348) (lf 7986667575) (lf 7986667575))) (node (node (lf 51129505521685) (lf 1135009369605242938) (lf 51129505521685) (lf 51129505521685)) (node (lf 16980091061) (lf 1144052854421438588) (lf 16980091061) (lf 16980091061)) (node (lf 123709823844512) (lf 8855446074954330406990) (lf 123709823844512) (lf 123709823844512)) (node (lf 3244301) (lf 103363622961166) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1138823) (lf 3211601) (lf 127553416003606) (lf 1138823)) (node (lf 7046897705) (lf 138549069316124) (lf 7046897705) (lf 7046897705)) (node (lf 5436416069) (lf 8855274923874838855732) (lf 5436416069) (lf 5436416069)) (node (lf 811051) (lf 1022408384273760268) (lf 811051) (lf 811051))) (node (node (lf 1663115) (lf 3539325) (lf 127554489745446) (lf 1663115)) (node (lf 8781505959783715651750) (lf 16643981340) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1071970524325265550) (lf 1035941170838618166) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 132507124957360) (lf 1022418282294476848) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 810731505810817156) (lf 1135002772535476270) (lf 127556100358206) (lf 810731505810817156)) (node (lf 34638441930791) (lf 963872585442574394) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709622509721) (lf 9372026955618059157562) (lf 123709622509721) (lf 123709622509721)) (node (lf 136905641238713) (lf 8117288045344570212364) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12819095695) (lf 1144027563506122759) (lf 12819095695) (lf 12819095695)) (node (lf 12819341497) (lf 1116988373153005614) (lf 12819341497) (lf 12819341497)) (node (lf 134705812644005) (lf 136353804124246) (lf 134705812644005) (lf 134705812644005)) (node (lf 3277079) (lf 82473304375316) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1220741) (lf 3342687) (lf 846764697184600096) (lf 1220741)) (node (lf 1400995) (lf 1008905279020367900) (lf 1400995) (lf 1400995)) (node (lf 13893214411) (lf 123157382692916) (lf 13893214411) (lf 13893214411)) (node (lf 8389533805) (lf 1022408384810631188) (lf 8389533805) (lf 8389533805))) (node (node (lf 113809185431691) (lf 1089564) (lf 120958090969136) (lf 113809185431691)) (node (lf 16174686383) (lf 1080990361923141660) (lf 16174686383) (lf 16174686383)) (node (lf 101553901283135817486237712) (lf 1135024762163740726) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007219) (lf 1044959920737026108) (lf 2007219) (lf 2007219))) (node (node (lf 1253401) (lf 1144013269854748677) (lf 13288325190) (lf 1253401)) (node (lf 11511308765289616048152) (lf 1035941174596911182) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332555702301) (lf 136353133035596) (lf 53332555702301) (lf 53332555702301)) (node (lf 14020088513050138345532) (lf 107761535320076) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1335331) (lf 16912449541) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 9298077843139431333934) (lf 1597507) (lf 1597507)) (node (lf 128108608413863) (lf 138553901154406) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309861) (lf 8117360107336654782484) (lf 3309861) (lf 3309861)))) (node (node (node (lf 335877) (lf 3539303) (lf 6789194542823244169252) (lf 335877)) (node (lf 15906349233) (lf 138546787041308) (lf 15906349233) (lf 15906349233)) (node (lf 100344237589254090412032012) (lf 8486529193584326639668) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7584211047) (lf 124804636737558) (lf 7584211047) (lf 7584211047))) (node (node (lf 5435957263) (lf 10604290102) (lf 855787288662622268) (lf 5435957263)) (node (lf 12148170899) (lf 963865988372807726) (lf 12148170899) (lf 12148170899)) (node (lf 48934106488855) (lf 7600977394952135344186) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712114405) (lf 15234482256) (lf 16712114405) (lf 16712114405))) (node (node (lf 12416393365) (lf 138547391594550) (lf 12416393365) (lf 12416393365)) (node (lf 12819341499) (lf 1080981568917209174) (lf 12819341499) (lf 12819341499)) (node (lf 53332690051105) (lf 117661569302606) (lf 53332690051105) (lf 53332690051105)) (node (lf 140204243271870) (lf 720654011073822734) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 12148056227) (lf 1080989263820882020) (lf 12148056227) (lf 12148056227)) (node (lf 125907840344261) (lf 9150548926545760272430) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500738633) (lf 9372026971011221946454) (lf 66527500738633) (lf 66527500738633)) (node (lf 3408183) (lf 81370169344020) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 286727) (lf 3260741) (lf 7969840199041750106134) (lf 286727)) (node (lf 1035923583082487942) (lf 95668115193884) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 127007486173379) (lf 1008905279020384308) (lf 127007486173379) (lf 127007486173379)) (node (lf 9150666052579048063144) (lf 9372081021903331885156) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1646745) (lf 3408249) (lf 8560118003799113007142) (lf 1646745)) (node (lf 91277957943849737030778894) (lf 13825064988) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 52232238784527) (lf 1080966172666970166) (lf 52232238784527) (lf 52232238784527)) (node (lf 9372026984762097385646) (lf 124805576261668) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1237139) (lf 810743599364210734) (lf 8117450202418946539582) (lf 1237139)) (node (lf 101716973625493) (lf 1294390) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526963769431) (lf 8855401027962940342330) (lf 66526963769431) (lf 66526963769431)) (node (lf 17114783975) (lf 7010429357724455305228) (lf 17114783975) (lf 17114783975))) (node (node (lf 33537050976269) (lf 13690830853) (lf 33537050976269) (lf 33537050976269)) (node (lf 69823216705591) (lf 7896017207143898185774) (lf 69823216705591) (lf 69823216705591)) (node (lf 827491) (lf 9150621001731984375886) (lf 827491) (lf 827491)) (node (lf 3244303) (lf 7305793436785970806798) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1204363) (lf 3424599) (lf 8117315077937450762272) (lf 1204363)) (node (lf 15637749927) (lf 837765192095219740) (lf 15637749927) (lf 15637749927)) (node (lf 7047094345) (lf 112162266251316) (lf 7047094345) (lf 7047094345)) (node (lf 1941731) (lf 1022435872064864268) (lf 1941731) (lf 1941731))) (node (node (lf 81000833945388945089052676) (lf 3441023) (lf 103365904662576) (lf 81000833945388945089052676)) (node (lf 8781505959233624260750) (lf 1026938369496236060) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750412365) (lf 14362001462) (lf 53331750412365) (lf 53331750412365)) (node (lf 958547) (lf 15235153968) (lf 958547) (lf 958547))) (node (node (lf 10256632912558071889926) (lf 98959670804485) (lf 107758448410692) (lf 10256632912558071889926)) (node (lf 34638307581975) (lf 1116994972773449786) (lf 34638307581975) (lf 34638307581975)) (node (lf 136904298930329) (lf 113263388508236) (lf 136904298930329) (lf 136904298930329)) (node (lf 1121531563521933496) (lf 91268860657676) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 53328528777233) (lf 15033491552) (lf 53328528777233) (lf 53328528777233)) (node (lf 12819308705) (lf 102266258800686) (lf 12819308705) (lf 12819308705)) (node (lf 8707908163813707907236) (lf 126458870415456) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3473693) (lf 7010483405318030360596) (lf 3473693) (lf 3473693)))) (node (node (node (lf 188423) (lf 3490145) (lf 104464342564896) (lf 188423)) (node (lf 12550791339) (lf 1116991671687872540) (lf 12550791339) (lf 12550791339)) (node (lf 13893198019) (lf 138550545711156) (lf 13893198019) (lf 13893198019)) (node (lf 8389501005) (lf 1022425976996937748) (lf 8389501005) (lf 8389501005))) (node (node (lf 113810124955787) (lf 131948911755269) (lf 103366441533496) (lf 113810124955787)) (node (lf 1450129) (lf 1117024657037197340) (lf 1450129) (lf 1450129)) (node (lf 1761491) (lf 1135030259721961526) (lf 1761491) (lf 1761491)) (node (lf 1859795) (lf 15235268670) (lf 1859795) (lf 1859795))) (node (node (lf 5972893719) (lf 102263507337270) (lf 14496235600) (lf 5972893719)) (node (lf 136901614280873) (lf 1144027565653999694) (lf 136901614280873) (lf 136901614280873)) (node (lf 16980386013) (lf 8412679180088710447180) (lf 16980386013) (lf 16980386013)) (node (lf 139104597409980) (lf 120955675049996) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 11476967587) (lf 17046683653) (lf 11476967587) (lf 11476967587)) (node (lf 13624713411) (lf 9298086850338686091310) (lf 13624713411) (lf 13624713411)) (node (lf 9076870068535266394278) (lf 139654083887216) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3309863) (lf 7010609506107596963860) (lf 3309863) (lf 3309863)))) (node (node (node (lf 335897) (lf 3359083) (lf 7010591500505180471332) (lf 335897)) (node (lf 15906152589) (lf 12482723868) (lf 15906152589) (lf 15906152589)) (node (lf 100344827939109294114897932) (lf 9371972909123995729972) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8523735143) (lf 1044959918186889238) (lf 8523735143) (lf 8523735143))) (node (node (lf 3288604689) (lf 113260301500421) (lf 882808886426894396) (lf 3288604689)) (node (lf 1482805) (lf 1116988375703683118) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215052822) (lf 9298077849736501100602) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16443547829) (lf 124809066037336) (lf 16443547829) (lf 16443547829))) (node (node (lf 14564139161) (lf 139647037456438) (lf 14564139161) (lf 14564139161)) (node (lf 1548349) (lf 1144037461258649696) (lf 1548349) (lf 1548349)) (node (lf 53332555800657) (lf 131955220676686) (lf 53332555800657) (lf 53332555800657)) (node (lf 3416479) (lf 90169483231246) (lf 3416479) (lf 3416479))) (node (node (lf 15369314469) (lf 1144039658134208517) (lf 15369314469) (lf 15369314469)) (node (lf 1026932878448541828) (lf 8486511175887282241582) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 132506789404901) (lf 8855464099248444571744) (lf 132506789404901) (lf 132506789404901)) (node (lf 3178809) (lf 9932881940) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 548875) (lf 3227975) (lf 104463671476246) (lf 548875)) (node (lf 3288670247) (lf 112160789856284) (lf 3288670247) (lf 3288670247)) (node (lf 8486430125394151096454) (lf 1135006070465806388) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9150666052578913616040) (lf 9372063008604333998182) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 9597722763) (lf 3187075) (lf 103365233573926) (lf 9597722763)) (node (lf 97318524477583) (lf 1117005965339246620) (lf 97318524477583) (lf 97318524477583)) (node (lf 100949364581849158054887438) (lf 13690830902) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 13577312605488510992432) (lf 1022418281623388198) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1728659) (lf 11678031918) (lf 104459913527358) (lf 1728659)) (node (lf 134702322458773) (lf 126454441230390) (lf 134702322458773) (lf 134702322458773)) (node (lf 66526963769417) (lf 8412724206189379584058) (lf 66526963769417) (lf 66526963769417)) (node (lf 2039929) (lf 8117234002149041668108) (lf 2039929) (lf 2039929))) (node (node (lf 10478164998020239958028) (lf 1144026463994478597) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12819325087) (lf 9150395804158429397038) (lf 12819325087) (lf 12819325087)) (node (lf 1859779) (lf 9372026966613175435342) (lf 1859779) (lf 1859779)) (node (lf 3178773) (lf 108861181181966) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597587) (lf 3227993) (lf 8117360113933724549152) (lf 1597587)) (node (lf 12416589993) (lf 1080959575597105180) (lf 12416589993) (lf 12416589993)) (node (lf 15638012103) (lf 113261777895476) (lf 15638012103) (lf 15638012103)) (node (lf 1958091) (lf 1022413881966198798) (lf 1958091) (lf 1958091))) (node (node (lf 13758505101) (lf 1105925) (lf 8560172052492199690288) (lf 13758505101)) (node (lf 11216124826914795094032) (lf 1035951066443415580) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62128917192783) (lf 16107044918) (lf 62128917192783) (lf 62128917192783)) (node (lf 974899) (lf 124806918438968) (lf 974899) (lf 974899))) (node (node (lf 118207768879251) (lf 12080685108) (lf 118760409858116) (lf 118207768879251)) (node (lf 1515577) (lf 13691502668) (lf 1515577) (lf 1515577)) (node (lf 1117012018962432152) (lf 8486430127586663841868) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1121530463204868280) (lf 101164465455116) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10625756950164750401552) (lf 15301927012) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12685025441) (lf 9150422825756193669166) (lf 12685025441) (lf 12685025441)) (node (lf 57731273252903) (lf 139653010145376) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211553) (lf 7010501419716539875348) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1237127) (lf 3391845) (lf 87967239110688) (lf 1237127)) (node (lf 12685025451) (lf 113254932594716) (lf 12685025451) (lf 12685025451)) (node (lf 1663115) (lf 9150548929844295155764) (lf 1663115) (lf 1663115)) (node (lf 1974509) (lf 1044959918052671508) (lf 1974509) (lf 1974509))) (node (node (lf 7600770206283894702214) (lf 139646432673797) (lf 12348686392) (lf 7600770206283894702214)) (node (lf 16174686353) (lf 1144050653250650140) (lf 16174686353) (lf 16174686353)) (node (lf 1728659) (lf 1117019159478976566) (lf 1728659) (lf 1728659)) (node (lf 2007157) (lf 124807857963078) (lf 2007157) (lf 2007157))) (node (node (lf 3825475609) (lf 442375) (lf 120960775323736) (lf 3825475609)) (node (lf 1116994424494424216) (lf 15436333158) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 53332690001999) (lf 9298122895628379537484) (lf 53332690001999) (lf 53332690001999)) (node (lf 2089087) (lf 8117234003248553295886) (lf 2089087) (lf 2089087))) (node (node (lf 12013887651) (lf 1008923973335646294) (lf 12013887651) (lf 12013887651)) (node (lf 8338874188302428700867) (lf 125356003328046) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1908841) (lf 8486511197877514797142) (lf 1908841) (lf 1908841)) (node (lf 3522863) (lf 103364025614356) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1187975) (lf 3285391) (lf 103365099356196) (lf 1187975)) (node (lf 1062946280492531852) (lf 1080966172666970140) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 130305886822541) (lf 9371981916323250487348) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735087) (lf 1022418281220735008) (lf 8523735087) (lf 8523735087))) (node (node (lf 10805715087) (lf 117658348077063) (lf 891816086621175868) (lf 10805715087)) (node (lf 33538661720085) (lf 837768497341087796) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441649815) (lf 8265069188806141919290) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147495) (lf 15235514460) (lf 8121147495) (lf 8121147495))) (node (node (lf 12550660235) (lf 1008908580172857402) (lf 12550660235) (lf 12550660235)) (node (lf 68723570810909) (lf 1135032461027147876) (lf 68723570810909) (lf 68723570810909)) (node (lf 12986944728738600517712) (lf 8265105228598277226574) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3383707) (lf 8560081961807954444302) (lf 3383707) (lf 3383707))) (node (node (lf 56628003282983) (lf 1117019160351539302) (lf 56628003282983) (lf 56628003282983)) (node (lf 56630151028807) (lf 9371972905825460846638) (lf 56630151028807) (lf 56630151028807)) (node (lf 132506789404873) (lf 9298194964217533874272) (lf 132506789404873) (lf 132506789404873)) (node (lf 3309881) (lf 87970996813846) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1138821) (lf 3490125) (lf 972859989193064470) (lf 1138821)) (node (lf 3825541157) (lf 125354929586204) (lf 3825541157) (lf 3825541157)) (node (lf 4899528773) (lf 102266661453876) (lf 4899528773) (lf 4899528773)) (node (lf 892971) (lf 9372081032898448162936) (lf 892971) (lf 892971))) (node (node (lf 1171595) (lf 3416479) (lf 11140726822) (lf 1171595)) (node (lf 105015105872015) (lf 15033171996) (lf 105015105872015) (lf 105015105872015)) (node (lf 113813078204559) (lf 1135019264605519926) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507124990184) (lf 124805710479398) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10182728842672787832836) (lf 1080959575597105157) (lf 118760007204926) (lf 10182728842672787832836)) (node (lf 9002839869819446395028) (lf 139648580960310) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103972048137830297584074776) (lf 9150611983537613340730) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 13872496543863466033208) (lf 6493974566855176880140) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12819112095) (lf 1080977167783411717) (lf 12819112095) (lf 12819112095)) (node (lf 17114325151) (lf 11677384750) (lf 17114325151) (lf 17114325151)) (node (lf 107598678076773038304280644) (lf 123159664394326) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326229) (lf 9530228750) (lf 3326229) (lf 3326229)))) (node (node (node (lf 172037) (lf 3162463) (lf 101165807632416) (lf 172037)) (node (lf 1400875) (lf 98959670804508) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 9150512901047276126260) (lf 1663051) (lf 1663051)) (node (lf 1663147) (lf 15234875406) (lf 1663147) (lf 1663147))) (node (node (lf 9961448974183116652550) (lf 3624108037) (lf 1044931877553176624) (lf 9961448974183116652550)) (node (lf 16174686383) (lf 1035953265466703900) (lf 16174686383) (lf 16174686383)) (node (lf 62127843418129) (lf 1008923970718318646) (lf 62127843418129) (lf 62127843418129)) (node (lf 111830139851395718072385586) (lf 1022421581634715708) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7895918115861830975622) (lf 1080962875541815348) (lf 13288210502) (lf 7895918115861830975622)) (node (lf 66524279119913) (lf 13825720398) (lf 66524279119913) (lf 66524279119913)) (node (lf 1810635) (lf 123158993305676) (lf 1810635) (lf 1810635)) (node (lf 2072701) (lf 103363488743436) (lf 2072701) (lf 2072701))) (node (node (lf 15100813471) (lf 16107217008) (lf 15100813471) (lf 15100813471)) (node (lf 104466222612640) (lf 112161863598126) (lf 104466222612640) (lf 104466222612640)) (node (lf 131407277777095) (lf 138553766936676) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178789) (lf 90169885884436) (lf 3178789) (lf 3178789)))) (node (node (node (lf 204807) (lf 3359079) (lf 120957017227296) (lf 204807)) (node (lf 12685025445) (lf 125351036895260) (lf 12685025445) (lf 12685025445)) (node (lf 44535388872717) (lf 8486511179185817124916) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484301) (lf 1022413882503069718) (lf 16980484301) (lf 16980484301))) (node (node (lf 1187857) (lf 98966650126341) (lf 12348801080) (lf 1187857)) (node (lf 3557187603) (lf 837765198806204462) (lf 3557187603) (lf 3557187603)) (node (lf 48934106587159) (lf 1144046255204073526) (lf 48934106587159) (lf 48934106587159)) (node (lf 8389566565) (lf 1044959921408114758) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805780631) (lf 131950321729590) (lf 14764720220) (lf 10805780631)) (node (lf 11585104751533025091634) (lf 17046945918) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1576312652513853518) (lf 9150621000632472748108) (lf 1576312652513853518) (lf 1576312652513853518)) (node (lf 14093884496544902398014) (lf 6124994650483552600078) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10773132748219717271556) (lf 1144031962157006934) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 97926681079912863791333380) (lf 138550143057966) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642343) (lf 9298185951520720978006) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260721) (lf 7305793440084505690132) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1187973) (lf 3457393) (lf 120957285662756) (lf 1187973)) (node (lf 1433647) (lf 927853678659469340) (lf 1433647) (lf 1433647)) (node (lf 1062962225558880396) (lf 9298276004821570879540) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175194319) (lf 15235022880) (lf 16175194319) (lf 16175194319))) (node (node (lf 11879587985) (lf 126454441500774) (lf 12617121852) (lf 11879587985)) (node (lf 103916265447603) (lf 1035926880945750068) (lf 103916265447603) (lf 103916265447603)) (node (lf 1108004270019068102) (lf 123157785346106) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 8523800663) (lf 6493893502061884063756) (lf 8523800663) (lf 8523800663))) (node (node (lf 1532043) (lf 1080966174076698682) (lf 1532043) (lf 1532043)) (node (lf 12685107381) (lf 1135033560538775654) (lf 12685107381) (lf 12685107381)) (node (lf 12986944727638820388896) (lf 9150548944137946316878) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3260681) (lf 7010609502809062080526) (lf 3260681) (lf 3260681))) (node (node (lf 88859811084653856798556166) (lf 1135039056419192944) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217785703672605851654) (lf 9372026949020989390894) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803301) (lf 9372081019704308629600) (lf 136905372803301) (lf 136905372803301)) (node (lf 3473723) (lf 91269531746326) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 548869) (lf 3178821) (lf 7010609507207108591638) (lf 548869)) (node (lf 783718705347707014) (lf 1135043454465704056) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 127007486189767) (lf 918833285130797108) (lf 127007486189767) (lf 127007486189767)) (node (lf 136905372803273) (lf 9372026978707803340900) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1384593) (lf 3539315) (lf 96768163708966) (lf 1384593)) (node (lf 34637770743823) (lf 1080976068271767580) (lf 34637770743823) (lf 34637770743823)) (node (lf 44535523139599) (lf 963872580610506806) (lf 44535523139599) (lf 44535523139599)) (node (lf 17114718415) (lf 1022421580024102948) (lf 17114718415) (lf 17114718415))) (node (node (lf 1220755) (lf 138549069406332) (lf 1044938474623057980) (lf 1220755)) (node (lf 103916265447589) (lf 102265185058870) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108003719927611542) (lf 138550948364346) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17114800375) (lf 6051198665889813790732) (lf 17114800375) (lf 17114800375))) (node (node (lf 33537319477261) (lf 1135009369000722439) (lf 33537319477261) (lf 33537319477261)) (node (lf 2072765) (lf 810743594062610478) (lf 2072765) (lf 2072765)) (node (lf 15101296800) (lf 9298167932724164952142) (lf 15101296800) (lf 15101296800)) (node (lf 3260685) (lf 855762000834707470) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1204359) (lf 3244369) (lf 90170691190816) (lf 1204359)) (node (lf 11342766245) (lf 139648580960284) (lf 11342766245) (lf 11342766245)) (node (lf 5973286981) (lf 9150422829054728552500) (lf 5973286981) (lf 5973286981)) (node (lf 614443) (lf 1022418279878557708) (lf 614443) (lf 614443))) (node (node (lf 1155085) (lf 3359103) (lf 8560118009296671146032) (lf 1155085)) (node (lf 8781442908838841073806) (lf 16912449564) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130855776895118) (lf 1080977167783411766) (lf 130855776895118) (lf 130855776895118)) (node (lf 132506990739632) (lf 1022420481317765168) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 98966046916740) (lf 1135002772669693998) (lf 891820483728162884) (lf 98966046916740)) (node (lf 34638441930775) (lf 1026922980225876026) (lf 34638441930775) (lf 34638441930775)) (node (lf 136903762043081) (lf 9298276008120105762874) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905641107641) (lf 720652912501719052) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 855771900802154638) (lf 1144027564110495822) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 12819341489) (lf 1135002771930923054) (lf 12819341489) (lf 12819341489)) (node (lf 128108474179749) (lf 138552827412566) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293463) (lf 6493974571253223391252) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1351813) (lf 3375457) (lf 103364830920736) (lf 1351813)) (node (lf 1532075) (lf 1026919677798285340) (lf 1532075) (lf 1532075)) (node (lf 13758980291) (lf 125356405981236) (lf 13758980291) (lf 13758980291)) (node (lf 7584194637) (lf 1022418280415428628) (lf 7584194637) (lf 7584194637))) (node (node (lf 96217938927759) (lf 229383) (lf 11811930160) (lf 96217938927759)) (node (lf 132503030849681) (lf 1117019159478976540) (lf 132503030849681) (lf 132503030849681)) (node (lf 101553901350691461298454544) (lf 1144031961552699446) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023651) (lf 15235252284) (lf 2023651) (lf 2023651))) (node (node (lf 1677910037) (lf 1144013270325116980) (lf 127556637229126) (lf 1677910037)) (node (lf 12416622761) (lf 1080977170870698062) (lf 12416622761) (lf 12416622761)) (node (lf 68725987057693) (lf 138552156323916) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852565098911132447113276) (lf 108861046964236) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 2617548835) (lf 16912523388) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 113261375242286) (lf 4765294659) (lf 4765294659)) (node (lf 131407143297191) (lf 139653412798566) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162407) (lf 96766955749396) (lf 3162407) (lf 3162407)))) (node (node (node (lf 598021) (lf 3178857) (lf 792723699739787300) (lf 598021)) (node (lf 15906250893) (lf 139646432886812) (lf 15906250893) (lf 15906250893)) (node (lf 100344827885064449117683724) (lf 8855464075059188760628) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8523751535) (lf 1022435872735952918) (lf 8523751535) (lf 8523751535))) (node (node (lf 2214731789) (lf 10604306486) (lf 7969849227131725791292) (lf 2214731789)) (node (lf 12550824099) (lf 1008901984646594606) (lf 12550824099) (lf 12550824099)) (node (lf 52232641470487) (lf 112162668904506) (lf 52232641470487) (lf 52232641470487)) (node (lf 16712114357) (lf 127558583386192) (lf 16712114357) (lf 16712114357))) (node (node (lf 14563877013) (lf 138546787041287) (lf 14563877013) (lf 14563877013)) (node (lf 12685107379) (lf 1117010365936238678) (lf 12685107379) (lf 12685107379)) (node (lf 53332690018385) (lf 123159127523406) (lf 53332690018385) (lf 53332690018385)) (node (lf 17114775742) (lf 8117288046444081840142) (lf 17114775742) (lf 17114775742))) (node (node (lf 15369281699) (lf 1117018060839911524) (lf 15369281699) (lf 15369281699)) (node (lf 918844288368394372) (lf 9298122879135705120814) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66527500738601) (lf 9298276023513268551766) (lf 66527500738601) (lf 66527500738601)) (node (lf 3424567) (lf 9932767252) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548871) (lf 3293509) (lf 846759199626461206) (lf 548871)) (node (lf 1035923583015338118) (lf 98966650126364) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127008023044291) (lf 1035926877187260468) (lf 127008023044291) (lf 127008023044291)) (node (lf 8855486620552901755048) (lf 9298240003512342544486) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1646761) (lf 3424633) (lf 101166210285606) (lf 1646761)) (node (lf 97318524510375) (lf 1008919572671741980) (lf 97318524510375) (lf 97318524510375)) (node (lf 43435743043599) (lf 1116994970222805046) (lf 43435743043599) (lf 43435743043599)) (node (lf 1974385) (lf 1044959919126413348) (lf 1974385) (lf 1974385))) (node (node (lf 12013723795) (lf 95661135872005) (lf 107764890763326) (lf 12013723795)) (node (lf 134702591025317) (lf 117658348077110) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287348761) (lf 9150548933142830039098) (lf 53332287348761) (lf 53332287348761)) (node (lf 17114783959) (lf 7231790286609372577804) (lf 17114783959) (lf 17114783959))) (node (node (lf 51129237020685) (lf 13691297868) (lf 51129237020685) (lf 51129237020685)) (node (lf 69823216705583) (lf 8264952088618760306734) (lf 69823216705583) (lf 69823216705583)) (node (lf 843875) (lf 9298194954321929224270) (lf 843875) (lf 843875)) (node (lf 3260687) (lf 882783597659455502) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335435) (lf 3473751) (lf 8560036935707285307424) (lf 1335435)) (node (lf 11879653541) (lf 11677319196) (lf 11879653541) (lf 11879653541)) (node (lf 7047159881) (lf 7896125296833490157620) (lf 7047159881) (lf 7047159881)) (node (lf 1941707) (lf 124803965763596) (lf 1941707) (lf 1941707))) (node (node (lf 9887797105876965343236) (lf 3473791) (lf 855780692532379696) (lf 9887797105876965343236)) (node (lf 1450033) (lf 1080981565829988380) (lf 1450033) (lf 1450033)) (node (lf 62127843434573) (lf 15033172022) (lf 62127843434573) (lf 62127843434573)) (node (lf 958515) (lf 1022420481854636088) (lf 958515) (lf 958515))) (node (node (lf 10256777027746147745798) (lf 98964972421172) (lf 1044942872669454404) (lf 10256777027746147745798)) (node (lf 93696104730989123407855654) (lf 1135009371282964538) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1117015867454570696) (lf 7896134317226884448332) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1121531563521802424) (lf 792710505600253964) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1297054836503805968) (lf 15301640197) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 12819243169) (lf 7896044228741662457902) (lf 12819243169) (lf 12819243169)) (node (lf 9003056068993060733092) (lf 131956428636256) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3490077) (lf 8117288049742616723476) (lf 3490077) (lf 3490077)))) (node (node (node (lf 319495) (lf 3514795) (lf 107762877497376) (lf 319495)) (node (lf 12550758563) (lf 1144013269854748700) (lf 12550758563) (lf 12550758563)) (node (lf 1695947) (lf 139650057355316) (lf 1695947) (lf 1695947)) (node (lf 16175177957) (lf 124804502519828) (lf 16175177957) (lf 16175177957))) (node (node (lf 113811198697611) (lf 136347495137285) (lf 855785089639366712) (lf 113811198697611)) (node (lf 1974449) (lf 1135039055815114780) (lf 1974449) (lf 1974449)) (node (lf 14430134467) (lf 1144037459110920246) (lf 14430134467) (lf 14430134467)) (node (lf 1859763) (lf 124807723745348) (lf 1859763) (lf 1859763))) (node (node (lf 2214797333) (lf 102258474139655) (lf 14764703824) (lf 2214797333)) (node (lf 136901614280857) (lf 14362591318) (lf 136901614280857) (lf 136901614280857)) (node (lf 16980353229) (lf 8486466156383682871372) (lf 16980353229) (lf 16980353229)) (node (lf 139104597278908) (lf 9396011020) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 12013838499) (lf 17046741118) (lf 12013838499) (lf 12013838499)) (node (lf 14161584323) (lf 9371873826633658515502) (lf 14161584323) (lf 14161584323)) (node (lf 8781695141208057757862) (lf 138555109113976) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3408175) (lf 846758099175309332) (lf 3408175) (lf 3408175)))) (node (node (node (lf 598041) (lf 3391851) (lf 8560118002699601379364) (lf 598041)) (node (lf 15906349197) (lf 963872580610506780) (lf 15906349197) (lf 15906349197)) (node (lf 112713566560397) (lf 8855473082258443518004) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449927759) (lf 10067140630) (lf 7449927759) (lf 7449927759))) (node (node (lf 5436088337) (lf 113260301967438) (lf 107764756545596) (lf 5436088337)) (node (lf 33538930286629) (lf 1135002774213197870) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311441748167) (lf 9371864826031473524794) (lf 119311441748167) (lf 119311441748167)) (node (lf 1135043461982748852) (lf 1044959922616074328) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 7969822190145161576596) (lf 12482723845) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33539064504349) (lf 1035953269224816740) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332555800609) (lf 136353267253326) (lf 53332555800609) (lf 53332555800609)) (node (lf 3482023) (lf 8560036925811680657422) (lf 3482023) (lf 3482023))) (node (node (lf 15369412773) (lf 1144039658604183652) (lf 15369412773) (lf 15369412773)) (node (lf 1026932878649892996) (lf 8855446057362144362542) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 136904835916005) (lf 9298185957018279116896) (lf 136904835916005) (lf 136904835916005)) (node (lf 3211577) (lf 127553281785876) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 286739) (lf 3260743) (lf 107762206408726) (lf 286739)) (node (lf 3825541159) (lf 113260301500444) (lf 3825541159) (lf 3825541159)) (node (lf 8486466154191170060422) (lf 1144013269854765108) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909421) (lf 9372081023002843512934) (lf 909421) (lf 909421))) (node (node (lf 1155211) (lf 3219847) (lf 855775194034716710) (lf 1155211)) (node (lf 105015240155279) (lf 1135020364117164060) (lf 105015240155279) (lf 105015240155279)) (node (lf 100949364644900102929465358) (lf 963882476215304246) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577312605488510795824) (lf 1022420480646676518) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1220629) (lf 11678048302) (lf 12751339582) (lf 1220629)) (node (lf 6936804533563976614036) (lf 131951999451190) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526963769369) (lf 8855446063959214129210) (lf 66526963769369) (lf 66526963769369)) (node (lf 66527500640313) (lf 666609716973174796) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10478164998020038557708) (lf 13825064965) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 17114325179) (lf 9297969756748374245422) (lf 17114325179) (lf 17114325179)) (node (lf 1859747) (lf 9298276019115222040654) (lf 1859747) (lf 1859747)) (node (lf 3195157) (lf 9530114062) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597603) (lf 3277145) (lf 96767761055776) (lf 1597603)) (node (lf 15637815465) (lf 1116988373152940060) (lf 15637815465) (lf 15637815465)) (node (lf 14564270277) (lf 7896134304032744914996) (lf 14564270277) (lf 14564270277)) (node (lf 1958059) (lf 1022420479036063758) (lf 1958059) (lf 1958059))) (node (node (lf 918813498284261508) (lf 10604306460) (lf 107763951239216) (lf 918813498284261508)) (node (lf 1369155862660448272) (lf 1080987063388209180) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 53331750412305) (lf 16643981366) (lf 53331750412305) (lf 53331750412305)) (node (lf 811091) (lf 1022435875017654328) (lf 811091) (lf 811091))) (node (node (lf 118208171548823) (lf 12080021511) (lf 120959433146436) (lf 118208171548823)) (node (lf 66524279136309) (lf 963882481047224396) (lf 66524279136309) (lf 66524279136309)) (node (lf 9150593986187843141784) (lf 9150512914241415659596) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1024123) (lf 7010609501709550452748) (lf 1024123) (lf 1024123))) (node (node (lf 10805829785) (lf 15435874309) (lf 10805829785) (lf 10805829785)) (node (lf 12416589985) (lf 9297996778346138517550) (lf 12416589985) (lf 12416589985)) (node (lf 108203214782563847118798918) (lf 126459138850916) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244321) (lf 7231862348601457147924) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1368199) (lf 3424613) (lf 10738073632) (lf 1368199)) (node (lf 11879669901) (lf 442396) (lf 11879669901) (lf 11879669901)) (node (lf 1679437) (lf 9298122882434240004148) (lf 1679437) (lf 1679437)) (node (lf 16980484325) (lf 15234924564) (lf 16980484325) (lf 16980484325))) (node (node (lf 7600842263877932630150) (lf 95668115906606) (lf 972878680890736696) (lf 7600842263877932630150)) (node (lf 1466419) (lf 1144052852273938460) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 1135033558256894006) (lf 1761367) (lf 1761367)) (node (lf 8389599349) (lf 1022435875957178438) (lf 8389599349) (lf 8389599349))) (node (node (lf 5972959257) (lf 123154362794038) (lf 1044953867785846872) (lf 5972959257)) (node (lf 1531963) (lf 16107421808) (lf 1531963) (lf 1531963)) (node (lf 69825498701911) (lf 9371909871923351961676) (lf 69825498701911) (lf 69825498701911)) (node (lf 69826438225983) (lf 666610816484802574) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 8338730055520019054755) (lf 1035945571099918422) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1613893) (lf 126455514972206) (lf 1613893) (lf 1613893)) (node (lf 62129454243941) (lf 8855446079352376918102) (lf 62129454243941) (lf 62129454243941)) (node (lf 3178801) (lf 8117423157731438084116) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1253511) (lf 3375473) (lf 104464611000356) (lf 1253511)) (node (lf 1062952877965000844) (lf 1116994970222805020) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 130306960629901) (lf 9150666023434607001652) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449731119) (lf 1022420480244023328) (lf 7449731119) (lf 7449731119))) (node (node (lf 11879456911) (lf 117658348478550) (lf 108864268189756) (lf 11879456911)) (node (lf 93091568025198314593337380) (lf 927840489888661556) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804250415255) (lf 9150512904345811009594) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121147479) (lf 1859678) (lf 8121147479) (lf 8121147479))) (node (node (lf 1302667) (lf 1026922976333217797) (lf 1302667) (lf 1302667)) (node (lf 12685107381) (lf 1144039660281905252) (lf 12685107381) (lf 12685107381)) (node (lf 12986944728738600517664) (lf 8412679181188222074958) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3178761) (lf 96766553096206) (lf 3178761) (lf 3178761))) (node (node (lf 56628540153895) (lf 1135033558861054054) (lf 56628540153895) (lf 56628540153895)) (node (lf 56630687899719) (lf 9298194936729743179822) (lf 56630687899719) (lf 56630687899719)) (node (lf 132506789404841) (lf 9371981940512506298464) (lf 132506789404841) (lf 132506789404841)) (node (lf 3359035) (lf 90170020102166) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204357) (lf 3440975) (lf 118757322850326) (lf 1204357)) (node (lf 7046766629) (lf 126454441230364) (lf 7046766629) (lf 7046766629)) (node (lf 5436416071) (lf 7896044232040197341236) (lf 5436416071) (lf 5436416071)) (node (lf 909411) (lf 1022398488668962828) (lf 909411) (lf 909411))) (node (node (lf 11476787339) (lf 3441021) (lf 118758396592166) (lf 11476787339)) (node (lf 131404458746023) (lf 15301640220) (lf 131404458746023) (lf 131404458746023)) (node (lf 131405532684431) (lf 13825065014) (lf 131405532684431) (lf 131405532684431)) (node (lf 1085498367919587504) (lf 1022435873809694758) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10182836929063844724740) (lf 1080959577006932014) (lf 990896377935134782) (lf 10182836929063844724740)) (node (lf 9002857884217955877012) (lf 918836589168787514) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12691900407449987383320) (lf 9298185936127558189114) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 136905775456473) (lf 6936696424625011425292) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 105014166282391) (lf 1135020364721520718) (lf 105014166282391) (lf 105014166282391)) (node (lf 140200551866527) (lf 963865983540707374) (lf 140200551866527) (lf 140200551866527)) (node (lf 107598678076773038304280612) (lf 125358687682646) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162391) (lf 127552879132686) (lf 3162391) (lf 3162391)))) (node (node (node (lf 303109) (lf 3244383) (lf 7010609512704666730528) (lf 303109)) (node (lf 3959808043) (lf 837768490630152220) (lf 3959808043) (lf 3959808043)) (node (lf 5302231115) (lf 9298086853637220974644) (lf 5302231115) (lf 5302231115)) (node (lf 1071986468854513834) (lf 1022399588717477908) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 9961593089371192508422) (lf 3624108039) (lf 11811815472) (lf 9961593089371192508422)) (node (lf 11879702697) (lf 1080989262411497500) (lf 11879702697) (lf 11879702697)) (node (lf 62128917192777) (lf 1035945568885194806) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023669) (lf 1022425979681292348) (lf 2023669) (lf 2023669))) (node (node (lf 963853893275631750) (lf 1116991671687872517) (lf 972886377472131142) (lf 963853893275631750)) (node (lf 11511025036863824265240) (lf 963883580558852174) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14765670602) (lf 125358016593996) (lf 14765670602) (lf 14765670602)) (node (lf 14020088513050675347548) (lf 8117423153333391573004) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 15100813465) (lf 16643981317) (lf 15100813465) (lf 15100813465)) (node (lf 104466222547104) (lf 7896125293534955274286) (lf 104466222547104) (lf 104466222547104)) (node (lf 131407277777063) (lf 139653278580836) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195173) (lf 7305658332095684329492) (lf 3195173) (lf 3195173)))) (node (node (node (lf 598023) (lf 3408231) (lf 10738188320) (lf 598023)) (node (lf 11879620749) (lf 126450682740764) (lf 11879620749) (lf 11879620749)) (node (lf 51132727140365) (lf 8855446060660679245876) (lf 51132727140365) (lf 51132727140365)) (node (lf 2072813) (lf 1022418280549646358) (lf 2072813) (lf 2072813))) (node (node (lf 1140973581) (lf 98966650789940) (lf 127555697705016) (lf 1140973581)) (node (lf 3959873587) (lf 918829992099020846) (lf 3959873587) (lf 3959873587)) (node (lf 52232775721031) (lf 1135043453861691446) (lf 52232775721031) (lf 52232775721031)) (node (lf 8389566517) (lf 15235334214) (lf 8389566517) (lf 8389566517))) (node (node (lf 12416393367) (lf 136347495350277) (lf 127558113624156) (lf 12416393367)) (node (lf 11585104751533025091626) (lf 1008923974879150166) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 1843297) (lf 9372026965513663807564) (lf 1843297) (lf 1843297)) (node (lf 14093884496544365527102) (lf 7305586271203111387150) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10773348921001831055364) (lf 1144037459715145824) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 11953940559313576148996) (lf 139649654702126) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129454243881) (lf 9371972927815693402198) (lf 62129454243881) (lf 62129454243881)) (node (lf 3309873) (lf 107762072190996) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1253509) (lf 3482023) (lf 11006623780) (lf 1253509)) (node (lf 26941189349391) (lf 13690830876) (lf 26941189349391) (lf 26941189349391)) (node (lf 1062970472097464460) (lf 9372062981116543303732) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175194287) (lf 1022408385884373028) (lf 16175194287) (lf 16175194287))) (node (node (lf 792721505079378060) (lf 131951999451141) (lf 972880879913992252) (lf 792721505079378060)) (node (lf 101716973740197) (lf 1080962877219536948) (lf 101716973740197) (lf 101716973740197)) (node (lf 972895731106496662) (lf 125356808634426) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8523800631) (lf 639588118269378572) (lf 8523800631) (lf 8523800631))) (node (node (lf 102265185779850) (lf 1116994970222804997) (lf 102265185779850) (lf 102265185779850)) (node (lf 139100906021045) (lf 1135039058096914544) (lf 139100906021045) (lf 139100906021045)) (node (lf 123709890961569) (lf 9298122896727891165262) (lf 123709890961569) (lf 123709890961569)) (node (lf 3293449) (lf 846754800640425998) (lf 3293449) (lf 3293449))) (node (node (lf 88859811120682653817520134) (lf 1144046255204073477) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821732469624815622) (lf 9298276001523035996206) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789388489) (lf 9150621013826612281444) (lf 132506789388489) (lf 132506789388489)) (node (lf 3506491) (lf 96767089967126) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 90119) (lf 3195205) (lf 7305757412386998288406) (lf 90119)) (node (lf 8486285992611741450374) (lf 1144052852743716988) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023060679) (lf 927840484519755828) (lf 127008023060679) (lf 127008023060679)) (node (lf 136905372803241) (lf 9298276031209849946212) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1646737) (lf 3252619) (lf 6936804525309719674918) (lf 1646737)) (node (lf 34637770711055) (lf 1117004865827602460) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232238784583) (lf 1008908577555300406) (lf 52232238784583) (lf 52232238784583)) (node (lf 17114718383) (lf 1022424878559035428) (lf 17114718383) (lf 17114718383))) (node (node (lf 12013707411) (lf 139648580960261) (lf 12617236540) (lf 12013707411)) (node (lf 103916265447573) (lf 112160789856310) (lf 103916265447573) (lf 103916265447573)) (node (lf 1777753) (lf 139650460008506) (lf 1777753) (lf 1777753)) (node (lf 16712130791) (lf 6493920523659648335884) (lf 16712130791) (lf 16712130791))) (node (node (lf 51129505521677) (lf 1144016568389681157) (lf 51129505521677) (lf 51129505521677)) (node (lf 1564735) (lf 6862999539014284247086) (lf 1564735) (lf 1564735)) (node (lf 15101264032) (lf 9371954909019137376334) (lf 15101264032) (lf 15101264032)) (node (lf 3162383) (lf 8560145012202737745934) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335431) (lf 3260753) (lf 6789149504627947126816) (lf 1335431)) (node (lf 11879653543) (lf 810743593928343580) (lf 11879653543) (lf 11879653543)) (node (lf 7047028805) (lf 9297996781644673400884) (lf 7047028805) (lf 7047028805)) (node (lf 109412288176133264657432618) (lf 1022420478901846028) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 42333143965709) (lf 3383707) (lf 101166881374256) (lf 42333143965709)) (node (lf 8781505959783715651726) (lf 17046683676) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130855776862350) (lf 1117005965339246646) (lf 130855776862350) (lf 130855776862350)) (node (lf 974965) (lf 124806381568048) (lf 974965) (lf 974965))) (node (node (lf 98966248267908) (lf 1144009971790233646) (lf 891820484667686980) (lf 98966248267908)) (node (lf 31339772698647) (lf 1035930179480633402) (lf 31339772698647) (lf 31339772698647)) (node (lf 136903762043033) (lf 9372062984415078187066) (lf 136903762043033) (lf 136903762043033)) (node (lf 136904835801273) (lf 87970325725196) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1318945) (lf 14362001413) (lf 1318945) (lf 1318945)) (node (lf 12819341473) (lf 1144009971319881774) (lf 12819341473) (lf 12819341473)) (node (lf 9003074085041039229124) (lf 139652339056726) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3326231) (lf 6789122476433113088020) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1613957) (lf 3408225) (lf 8117423164328507850784) (lf 1613957)) (node (lf 1400971) (lf 1035926877187244060) (lf 1400971) (lf 1400971)) (node (lf 1679563) (lf 131953475846196) (lf 1679563) (lf 1679563)) (node (lf 8389501029) (lf 1022420479438716948) (lf 8389501029) (lf 8389501029))) (node (node (lf 113810124972175) (lf 1105948) (lf 127555160834096) (lf 113810124972175)) (node (lf 1450153) (lf 1135033558256893980) (lf 1450153) (lf 1450153)) (node (lf 1728595) (lf 1035951066443415606) (lf 1728595) (lf 1728595)) (node (lf 2023635) (lf 124807321092158) (lf 2023635) (lf 2023635))) (node (node (lf 2214797335) (lf 1144013270459334708) (lf 118753564754000) (lf 2214797335)) (node (lf 12416622745) (lf 1117005967889727566) (lf 12416622745) (lf 12416622745)) (node (lf 68725718491165) (lf 139651667968076) (lf 68725718491165) (lf 68725718491165)) (node (lf 139104127525053) (lf 9395896332) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 2885984291) (lf 16912449543) (lf 2885984291) (lf 2885984291)) (node (lf 5570601027) (lf 8265069182209072152622) (lf 5570601027) (lf 5570601027)) (node (lf 135805189808295) (lf 136355548954736) (lf 135805189808295) (lf 135805189808295)) (node (lf 3227943) (lf 7010591491709087449108) (lf 3227943) (lf 3227943)))) (node (node (node (lf 204817) (lf 3228009) (lf 8560081973902582349860) (lf 204817)) (node (lf 12684927117) (lf 918836583665713180) (lf 12684927117) (lf 12684927117)) (node (lf 100344827939109294114947084) (lf 9150611980239078457396) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584211023) (lf 1022438071759241238) (lf 7584211023) (lf 7584211023))) (node (node (lf 3288473613) (lf 102265185689658) (lf 855787289602146364) (lf 3288473613)) (node (lf 12550824083) (lf 1035923582410866734) (lf 12550824083) (lf 12550824083)) (node (lf 52232641372183) (lf 7896125300132025040954) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980549861) (lf 1859664) (lf 16980549861) (lf 16980549861))) (node (node (lf 12416458905) (lf 138547525812278) (lf 12416458905) (lf 12416458905)) (node (lf 12819325099) (lf 1135024764445753430) (lf 12819325099) (lf 12819325099)) (node (lf 53332690018337) (lf 125358150811726) (lf 53332690018337) (lf 53332690018337)) (node (lf 17114710206) (lf 87970459942926) (lf 17114710206) (lf 17114710206))) (node (node (lf 125906229436579) (lf 1117018059967332359) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412634141899923931268) (lf 9371909855430677545006) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642281) (lf 9372081014206750490710) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473719) (lf 972858889681436692) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 155659) (lf 3342661) (lf 103364159832086) (lf 155659)) (node (lf 1384489) (lf 10603642908) (lf 1384489) (lf 1384489)) (node (lf 127008023109831) (lf 1080962874132054068) (lf 127008023109831) (lf 127008023109831)) (node (lf 9150634525732254580904) (lf 9372026979807314968678) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7379454317793767374980) (lf 3449251) (lf 7010609516003201613862) (lf 7379454317793767374980)) (node (lf 97318524510351) (lf 1026933971449659420) (lf 97318524510351) (lf 97318524510351)) (node (lf 52232104501263) (lf 1135009369000722486) (lf 52232104501263) (lf 52232104501263)) (node (lf 62129454063665) (lf 15235055652) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161207443) (lf 837765192095219717) (lf 891817186132803646) (lf 14161207443)) (node (lf 134702591025301) (lf 123155906297910) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526426882121) (lf 9298122885732774887482) (lf 66526426882121) (lf 66526426882121)) (node (lf 16577781975) (lf 7305577262904345001996) (lf 16577781975) (lf 16577781975))) (node (node (lf 51131384569877) (lf 1080976068271767557) (lf 51131384569877) (lf 51131384569877)) (node (lf 69823216672815) (lf 8486313017503677579310) (lf 69823216672815) (lf 69823216672815)) (node (lf 1876195) (lf 9371981930616901648462) (lf 1876195) (lf 1876195)) (node (lf 3293455) (lf 882783598598979598) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597579) (lf 3178841) (lf 91270202834976) (lf 1597579)) (node (lf 12416524453) (lf 963865983540641820) (lf 12416524453) (lf 12416524453)) (node (lf 13490512069) (lf 9298077846437966217268) (lf 13490512069) (lf 13490512069)) (node (lf 1941675) (lf 1044959917515800588) (lf 1941675) (lf 1941675))) (node (node (lf 9887797112474236461060) (lf 3506559) (lf 104465416306736) (lf 9887797112474236461060)) (node (lf 62125695688721) (lf 1135024762163740700) (lf 62125695688721) (lf 62125695688721)) (node (lf 53331750412361) (lf 15301640246) (lf 53331750412361) (lf 53331750412361)) (node (lf 974947) (lf 1022421581366280248) (lf 974947) (lf 974947))) (node (node (lf 84023517546404981246148614) (lf 837768490630152197) (lf 13153992772) (lf 84023517546404981246148614)) (node (lf 93696104730989123407855638) (lf 1144016570537721914) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1008925627905540248) (lf 8265069198701746569292) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 9187586568371679461560) (lf 8117360102938608271372) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10625756950164750401552) (lf 15301910628) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12685090993) (lf 8264979110216524578862) (lf 12685090993) (lf 12685090993)) (node (lf 9003074083391570215076) (lf 136354475212896) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522845) (lf 720657310548230164) (lf 3522845) (lf 3522845)))) (node (node (node (lf 581639) (lf 3539297) (lf 891800692518862880) (lf 581639)) (node (lf 12550758539) (lf 102258474139676) (lf 12550758539) (lf 12550758539)) (node (lf 13893197963) (lf 8486466143189543338036) (lf 13893197963) (lf 13893197963)) (node (lf 16980517101) (lf 1022435872601735188) (lf 16980517101) (lf 16980517101))) (node (node (lf 113811198828687) (lf 136348368306204) (lf 104465953177656) (lf 113811198828687)) (node (lf 16174686353) (lf 1144046255204073500) (lf 16174686353) (lf 16174686353)) (node (lf 14430134419) (lf 1135032458745249846) (lf 14430134419) (lf 14430134419)) (node (lf 1728691) (lf 1044959921273897028) (lf 1728691) (lf 1728691))) (node (node (lf 3825410069) (lf 442373) (lf 770128) (lf 3825410069)) (node (lf 16711622825) (lf 15033679968) (lf 16711622825) (lf 16711622825)) (node (lf 139103322218701) (lf 8855401037858544992332) (lf 139103322218701) (lf 139103322218701)) (node (lf 139104060407996) (lf 127552744914956) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 11476983971) (lf 17046683655) (lf 11476983971) (lf 11476983971)) (node (lf 13624729795) (lf 117659421818926) (lf 13624729795) (lf 13624729795)) (node (lf 9076843046387410583718) (lf 139654620758136) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3440943) (lf 8117414150532183326740) (lf 3440943) (lf 3440943)))) (node (node (node (lf 598057) (lf 3441003) (lf 101166076067876) (lf 598057)) (node (lf 846773498378748044) (lf 1008908577555300380) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 121509793849485) (lf 9150620987438333214772) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449927727) (lf 15234940950) (lf 7449927727) (lf 7449927727))) (node (node (lf 5436219409) (lf 1294341) (lf 891816085681651772) (lf 5436219409)) (node (lf 33538930286613) (lf 1144009973467955246) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311441748119) (lf 113262180548666) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023543) (lf 15235481688) (lf 2023543) (lf 2023543))) (node (node (lf 12550660243) (lf 12483338298) (lf 12550660243) (lf 12550660243)) (node (lf 68723570860085) (lf 1080989265498603620) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332555735073) (lf 138552290541646) (lf 53332555735073) (lf 53332555735073)) (node (lf 3514795) (lf 91268994875406) (lf 3514795) (lf 3514795))) (node (node (lf 8412526037914533249156) (lf 1144039658738401380) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630279) (lf 9298167915131978907694) (lf 1630279) (lf 1630279)) (node (lf 128108608659657) (lf 9371972933313251541088) (lf 128108608659657) (lf 128108608659657)) (node (lf 3227961) (lf 6789122477532624715798) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 548883) (lf 3342663) (lf 108861718052886) (lf 548883)) (node (lf 7046766631) (lf 1294364) (lf 7046766631) (lf 7046766631)) (node (lf 8486466157489772093574) (lf 7527109350565335220276) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 893027) (lf 9298276037806919712880) (lf 893027) (lf 893027))) (node (node (lf 11476770955) (lf 3375485) (lf 104464745218086) (lf 11476770955)) (node (lf 131403519221903) (lf 1144027563506122780) (lf 131403519221903) (lf 131403519221903)) (node (lf 100949364644900102929432590) (lf 1035940071326974006) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13577312605488242360368) (lf 1022421580158320678) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 29139004465171) (lf 1026916381478387758) (lf 8117540274411494113342) (lf 29139004465171)) (node (lf 9002857885867424759972) (lf 136350046027830) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12691792317210438467608) (lf 9298167921729048674362) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 13872496543863466164312) (lf 81373255860236) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10805829783) (lf 13825531982) (lf 10805829783) (lf 10805829783)) (node (lf 12819226783) (lf 9371756733043346669614) (lf 12819226783) (lf 12819226783)) (node (lf 1876069) (lf 9372062995410194464846) (lf 1876069) (lf 1876069)) (node (lf 3227925) (lf 118756785979406) (lf 3227925) (lf 3227925)))) (node (node (node (lf 7158066364012550996100) (lf 3293529) (lf 8117396142730743578656) (lf 7158066364012550996100)) (node (lf 15637881001) (lf 1135002771930857500) (lf 15637881001) (lf 15637881001)) (node (lf 15638012101) (lf 8486430114392524308532) (lf 15638012101) (lf 15638012101)) (node (lf 1859787) (lf 124804099866638) (lf 1859787) (lf 1859787))) (node (node (lf 1171471) (lf 98959536390149) (lf 8560181059691454447664) (lf 1171471)) (node (lf 11879702697) (lf 1135030259721961500) (lf 11879702697) (lf 11879702697)) (node (lf 62127843434513) (lf 16912449590) (lf 62127843434513) (lf 62127843434513)) (node (lf 811059) (lf 1044959920468590648) (lf 811059) (lf 811059))) (node (node (lf 118208171532435) (lf 1026919677798285319) (lf 13154107460) (lf 118208171532435)) (node (lf 66524279136297) (lf 1026932875830526028) (lf 66524279136297) (lf 66524279136297)) (node (lf 1117015867454455960) (lf 9298086866831360507980) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1040507) (lf 8117414146134136815628) (lf 1040507) (lf 1040507))) (node (node (lf 123705863954585) (lf 15436144742) (lf 123705863954585) (lf 123705863954585)) (node (lf 855787295642878112) (lf 9371783754641110941742) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 108203214782563847118798886) (lf 131956697071716) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277089) (lf 7305649324896429572116) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1630343) (lf 3457381) (lf 972865486751203360) (lf 1630343)) (node (lf 12684976293) (lf 117653515976732) (lf 12684976293) (lf 12684976293)) (node (lf 44535388921925) (lf 9371909858729212428340) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906676941) (lf 1022405086409916438) (lf 15906676941) (lf 15906676941))) (node (node (lf 7600842271574581174406) (lf 95668115193863) (lf 118759604551736) (lf 7600842271574581174406)) (node (lf 3691421747) (lf 810743601041932334) (lf 3691421747) (lf 3691421747)) (node (lf 52232775721043) (lf 1144040757645852726) (lf 52232775721043) (lf 52232775721043)) (node (lf 8121131109) (lf 1022438074980466758) (lf 8121131109) (lf 8121131109))) (node (node (lf 5973155865) (lf 125353251864630) (lf 14496284760) (lf 5973155865)) (node (lf 34638710399019) (lf 16644292728) (lf 34638710399019) (lf 34638710399019)) (node (lf 69825498701903) (lf 9150611993433217990732) (lf 69825498701903) (lf 69825498701903)) (node (lf 14093884496544902529118) (lf 8559955861018387841038) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1351717) (lf 1080981565829988357) (lf 1351717) (lf 1351717)) (node (lf 55530505183301) (lf 131953073193006) (lf 55530505183301) (lf 55530505183301)) (node (lf 66527500755045) (lf 9298167937122211463254) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211569) (lf 855765299369590804) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1384583) (lf 3408241) (lf 108862657576996) (lf 1384583)) (node (lf 1062952877562298508) (lf 1135009369000722460) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 1062970472097464516) (lf 9298239976024551850036) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16175194343) (lf 1022425977802244128) (lf 16175194343) (lf 16175194343))) (node (node (lf 10805715085) (lf 125354929586181) (lf 972880879511273532) (lf 10805715085)) (node (lf 93091568025198314593337364) (lf 12080889908) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 118211661586583) (lf 9298086856935755857978) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147447) (lf 15571116136) (lf 8121147447) (lf 8121147447))) (node (node (lf 1532063) (lf 1026922978548154426) (lf 1532063) (lf 1532063)) (node (lf 1548475) (lf 1080990365010231398) (lf 1548475) (lf 1548475)) (node (lf 12986944728738600452128) (lf 8486466157483194499150) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3211529) (lf 8560117990604973473806) (lf 3211529) (lf 3211529))) (node (node (lf 56628540203047) (lf 1144040758115811430) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630687948871) (lf 9371981913024715604014) (lf 56630687948871) (lf 56630687948871)) (node (lf 136904835915977) (lf 9298240000213807661152) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391803) (lf 6936723451720333836310) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335429) (lf 3457359) (lf 120956346138646) (lf 1335429)) (node (lf 3825606697) (lf 131951999451164) (lf 3825606697) (lf 3825606697)) (node (lf 5973286983) (lf 8264979113515059462196) (lf 5973286983) (lf 5973286983)) (node (lf 909387) (lf 1022405085738827788) (lf 909387) (lf 909387))) (node (node (lf 13624270987) (lf 3473789) (lf 120957419880486) (lf 13624270987)) (node (lf 131403384938639) (lf 15435874332) (lf 131403384938639) (lf 131403384938639)) (node (lf 130855776895174) (lf 963883575726948406) (lf 130855776895174) (lf 130855776895174)) (node (lf 1085498367919587504) (lf 1044959919260631078) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 810731505810817156) (lf 1116988373152940037) (lf 120959030493246) (lf 810731505810817156)) (node (lf 9002857885867424645268) (lf 927843788423544890) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709622509769) (lf 9371972912422530613306) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905775325369) (lf 7010483400919983849484) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10671546511) (lf 1135020364855738446) (lf 10671546511) (lf 10671546511)) (node (lf 140200551768223) (lf 1008901980485500974) (lf 140200551768223) (lf 140200551768223)) (node (lf 107598678076771388835266596) (lf 126458199326806) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211543) (lf 5903633724897170210836) (lf 3211543) (lf 3211543)))) (node (node (node (lf 565253) (lf 3277151) (lf 7969840204539308245024) (lf 565253)) (node (lf 3959775267) (lf 12080021532) (lf 3959775267) (lf 3959775267)) (node (lf 5167996939) (lf 9371873829932193398836) (lf 5167996939) (lf 5167996939)) (node (lf 1941613) (lf 1022405086275698708) (lf 1941613) (lf 1941613))) (node (node (lf 9961593105863934074886) (lf 102258473926661) (lf 972874282844225584) (lf 9961593105863934074886)) (node (lf 132503030849705) (lf 1117018059967332380) (lf 132503030849705) (lf 132503030849705)) (node (lf 62128917192721) (lf 1080981565829988406) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007267) (lf 124807186874428) (lf 2007267) (lf 2007267))) (node (node (lf 963857191877664902) (lf 1116991672560844852) (lf 118760544075846) (lf 963857191877664902)) (node (lf 94300641405253634983526424) (lf 1008919576832639054) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1810525) (lf 126457528238156) (lf 1810525) (lf 1810525)) (node (lf 14020088513050675347516) (lf 855760901323079692) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 15100813457) (lf 16644087928) (lf 15100813457) (lf 15100813457)) (node (lf 104465954111648) (lf 8265060175009817395246) (lf 104465954111648) (lf 104465954111648)) (node (lf 135805324288199) (lf 131956831289446) (lf 135805324288199) (lf 135805324288199)) (node (lf 3227941) (lf 8117315071340380995604) (lf 3227941) (lf 3227941)))) (node (node (node (lf 139269) (lf 3424615) (lf 127554087092256) (lf 139269)) (node (lf 15906250917) (lf 131948911968284) (lf 15906250917) (lf 15906250917)) (node (lf 51132458639373) (lf 9298167918430513791028) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941709) (lf 1022420479572934678) (lf 1941709) (lf 1941709))) (node (node (lf 2214731791) (lf 98966650806324) (lf 7231979464182001549372) (lf 2214731791)) (node (lf 12550840499) (lf 927837191353778222) (lf 12550840499) (lf 12550840499)) (node (lf 65427317923927) (lf 1144050653250650166) (lf 65427317923927) (lf 65427317923927)) (node (lf 7852564533) (lf 124809065988176) (lf 7852564533) (lf 7852564533))) (node (node (lf 14563877015) (lf 136348368306230) (lf 15570108510) (lf 14563877015)) (node (lf 11585104750433446281258) (lf 1026938373388664918) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 53332690051161) (lf 9298276018015710412876) (lf 53332690051161) (lf 53332690051161)) (node (lf 115457101795695841518534718) (lf 82472901722126) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 88255274414891845003001860) (lf 1035953267547095140) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125907571876035) (lf 8265105211006091182126) (lf 125907571876035) (lf 125907571876035)) (node (lf 66528037642341) (lf 9298194958719975735382) (lf 66528037642341) (lf 66528037642341)) (node (lf 3424565) (lf 891794096388620308) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1384581) (lf 3359091) (lf 127554355527716) (lf 1384581)) (node (lf 34637904994343) (lf 963882476215304220) (lf 34637904994343) (lf 34637904994343)) (node (lf 1062970472097415308) (lf 9372080995515052818484) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 17114718439) (lf 1022413883442593828) (lf 17114718439) (lf 17114718439))) (node (node (lf 1204243) (lf 136350046027781) (lf 118759872987196) (lf 1204243)) (node (lf 101716973740181) (lf 1116991674238566452) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108004270019068054) (lf 126456320278586) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 7986798679) (lf 8117206980551277395980) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143888187405) (lf 1116994971095728186) (lf 18143888187405) (lf 18143888187405)) (node (lf 16980091067) (lf 1144046257351671920) (lf 16980091067) (lf 16980091067)) (node (lf 15101296856) (lf 9371909873022863589454) (lf 15101296856) (lf 15101296856)) (node (lf 3326217) (lf 846754801579950094) (lf 3326217) (lf 3326217))) (node (node (lf 127004935774371) (lf 1144046255204073479) (lf 127004935774371) (lf 127004935774371)) (node (lf 113812943986883) (lf 9372062977818008420398) (lf 113812943986883) (lf 113812943986883)) (node (lf 132506789388457) (lf 9298194966416557129828) (lf 132506789388457) (lf 132506789388457)) (node (lf 3522875) (lf 6936804516513626652694) (lf 3522875) (lf 3522875)))))))
set_option maxRecDepth 524288 in
private def p36791 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f4c17890ca8e831cd43a05175847a45d2963c5f10e0e4b1a973c2530c794b961568288a40319ec35048a58be219dc34e481f8e7e480445247f590fa207a3b9c7730fe94b8e27686d0a5c30ba436852df8e7208f41c48358a5bb22c492052db8082011415d824104e54b661a492d787020c5296ac6350d414b4e3e887faa5a3166477b52b584223a7a057c071256a02ba967c67b0d354b3633c8762a5970b3434e52c98cf20e6c3b152c78cee172a962c7090a421ca2961c67d05861a7242fc58f2585207642f888f10394b0e37185fb0b4d215e43e8856817b012405e52c18f6e06c295fc66b0b691de6443877900e11ee641481af10021ee2948c4c5252201c294ac071252a076a95ec855111e227295dc4f303494a960d892a50a354ae694e929b0e5920be417879d91261e7295bc52b011d4a6e0b3929a9103226c44086baa5474a8c3d0483190621e5644a8794a56b1e043bb52b38f6a06ca3c7c7dd10821e3a958c10102594abe0af8138a52f323c94b8ce0a55b0b6416e8c12a557223c3f24883911e220c35d4833910e20ca954c7b10f0f224c3c352a7835e4a9641992a3910e1ed2950c8610ff54a7e1c48ce0905b1bfc274882d0b691e0644a8780a53b05a494dc0fb011d4a661c59297871a2e9294ac7bd0eed1f8e8bb87e28ef701c43bd8834a5234a443bc529390664a46443882493df0ebc34e47bf910e1efa4f6c9ed13de023a947c16b011d4a3616982d1011d4a2e15d867d054d4a2626583d108214a1e363853ca50b1c2c941c67f0ec5212e39c838b109508fe11f81da9057223c415528190061ffa93fc2b9054549f63f3886190fa2182905c7390716482a452c8a50fea1d6639b87590d660d6293dd1a7112d49e6915863ca4ef226c423527587ee3b72906c58d241949ce37c866b0ead49c607a80d2a4df0fdc2da5199a3320da2936c64f0e9549ae2218476a4d310dc04752678f6e49963bd80708fdf221c3f747f390821fca931c5c30c1d4986328869aa4bf19943ab525d8cfa1a82438c8710c4d496e33c87608e9b152c3a6862d0e9d4966329844d24891d362a5874d24af1b0429e52558e1a1d823b5c76b1131494e25686948ee71dcc44b873ea4a3033c252524f86d2493636487688ebb1cdc3ae524b810e022c0e052498ce21d728fcc6790ecd212e37e875a8edf1dbc425453180e247e41a1414182160502296c52d011614c2281c70d072a1d9227ec5030d8e13f2923c6730e6e1bf41c78758a48b19ec31e444f889e112c01b52438e6e1cf43b692418e6e1be433587588b7316342dc523f8886487291ec22b044a16a291dc5910b2a081a435c77310d6189a91cc7450c4e225c453886aa46f0b0c1de5235814605e42288036a46711242228036a4630dfc32e8270a45f17542db522da42622aa915c5930b2a00da914c6fb0ab21d5a40cc87d1031489e2a792258cb61d3a911c6932443226444d8876a43f458443a521d8cbe479290dc66524331cdc3ac5217a0963f640bf8f408fef092c15347d38b1e19648f2476da4022292246c58d0fee1fec3b5876d0f9a2174438828b0b72123431347718ee21f4a90ac7cf2427223c42f5211847a0a22436c86d0c4d483e1c291b6a41b0fdc2dc482d90c221f4416520b85ba0d62904c61b0c4a1a5413e8494a40f08f416e8360a40b132c29e47578e6e1d5a901c4cb0a09480645388968fa321f43e851ff840a1a0c10451fd80aa081434191c0a3f70d0403891f98fe21dee439877aa3ef0f24209431f808a08940e481ee862b0c54361831e852301541138291040947d63ca88950f65042607281ac820f042408386d0a3e70b7c1b451f180861b9409351ef8d921b3c27d51d78b8610cc8eb51ed80ae0f3c2218410a3d7163c2c983e6a3d3089c1128270a3cf10bc23b51e5848a18f28f1c681088618f28eac24123a94786009800107b1475e02a91d6a3bf0154114808ea3bb087c19e411f820a058c08f51db8482197c8ecc4470c79470e10c80110002076c8e182b0a3af082401a8414a3ab1a0c15251d380ae10cc04751d1a0be1a3c82a51cf8082472a8e6c5910e161b428e5c1050616047a8e4c0b50cbe09c28e3c36302f947161d583b5215d470e3eb87bd912a1ef28e0c22500aa072410451bf852246f602a82270415001e0098007000201c41fc87751023224c40851bb8e0a46e634383990ec546de32a86e70e9546d61a78351011d46ce8d98745112e1dcc3fa887f06b2188c35d51b38c2e186c35d83591106223c3fc51b1820604928d7c0830a5d46b634484a8a35705c40ba8036a353114420951a7914e1fd28d2c73705ba1bf41b091790eb1468e0dc80fca343155c8a7519fa30a15ca8cec4ab087a119a8cdc65d23214666361874aa32f12ac2bb51958cba0e1413a51938e6e0e34339823d0eba45e41ae5191870a1d2a8c7c2df063946362c785a6a3171e84443878aa3130d2418c5187886a1ca28c2d1611089460e370865d0e9546063a1861b06b145fe1f08036a2fb132c8bdc44d0a7945c61ad86ad22e145e6454917791361fda8bac2d906b145ce2558572a2e30d7430d873ea2df10dc308516d84e20ea418b516b8f0e224c410486d913621b28b4c6d50c961cfa8b3c39b0ecd459616e835ea2c70f2421786e307d1458645388a48c17154c21e83f709211826304808d0c15) (ReplayFast.packedGroup 6 0x4d429c4c22b0c254e1e29485f70e514e161158204a7070dcc3a2538187b2203c038537f8caa1b9c3a4537d886210cc394537b912a1c5c444c85b11114de682c905109c63fca2d3c6010b4d4dde32b83e323194dd61998316a6a719549a95373813603429b8c76b111548e621e9238a6df042c9b6c15d02714dae0b58536a6d306fc8da5367846e18329b2c6d70bae1c629b1c2a70552092410453618fba1df29afc16302454d761258368a6b70ba4016817ca6b3026c06c42b38efa1f74159535783da0c5a9aad1cb22bd4d4e373918ca5df1c2404485270e624bbc39653518cb61d22938c09b24e14d3e04d80d2a69b110c24f534b8e0a1d829a3c6ff115a4d1c455534985820af4047534790c220ac43f84e9268b174c2838730a6870e649a0c6870ecd4cfe2a0933d8c961cf299dc65b0a9a1d2299cc70d2371182e255860aa66708f4999533786f246da99ac44d0a9614f2999c3710e8a4cc693d835ca65f196c3a5532d8d0a4952995c50b22ad4ca63b78572a64f45dc44353258a9214f291cc735047a0dc491c5323834e0efa990c2350c194c6e16582c7011d4c460858138a6131df43ee82b4a5e7192c2a09242a5df1b8c30652bf8c8e1d12958c50b0e2d4a6e11e8360a52308d4308526f8e0a471a904c0f501ad481e31984a0a397436c38a9156a3930f2420a51c78d0a1d82246c675091946ce0279290815f00e405751a58cea48228c0c735236545d639a9180a2e3014498d51658b1e4c22416c58d1059229e02091c891371cd48b845a78b1e169a44ac6ff24dd224e1c591a48c1719b4305488f8b1a4c42446c6c725dd221e39c9174910b012c958487f8b1a4afa43ec65325e521ee119929a847f00f411f48738712481a438c163239521a604a91c686bb1ce41ae459b8b16166a08cc03b023116d62c685b483bb00f40ee41df807a077a0edc03d03b50f6e01f83da87b300fc1ec43dd807e0f72056c039015902a601c80a8815700e4055412f809604ba096c04b025904c602581308257012c095411d8076047205dc0490175030602480c0817f012405f41fb809a07ea0fec04d03f907e602681f8823700ec08d48678e7245921fdc04f07f50ff602783fc87f3013c1fc475b8e6e1d6a2dbc58d0b6d214e44d88528eff229c3bf485b914e216a405c87310151f2643987c88f8321cc3e0478590e61e12426c87310d11f6e43987da8f1b21cc3c6482790e6209a40ac8731029204e44388669013221c40447c7910e1f1a3d0c8870f411e5e44387969007221c40947e990061fa23f0c8030fc11ebe40187ae9037213440d47ad909a1eb2437c87d10e1215643e887a9087223c44647df911e1f7a420c88f10a920064008842901f20044074839900220e2414c8011051205e40088168fbb21043ee47cb90821f2a3e1c8410f85201e44a88069077224c41d47c591261f1235dc8850d751dfe43f86ba8c4f21bc31340718efe01c23bec77d00e11dde3bb80708eeb1dd4038522f8cc6163491752498e6e49221acc73906b10d8639c836086b71ce41ad435f8e720d7a39ec7350e791d1639a87448e871cd43a151698e6a45a23afc7370ebd16762c5859c8b3f162c2cf51a980ae46a2981c65326054bfe2c992fea55f014c957527180a249c298fc65124014a2602b9288a517090494551fd844a47f28ffc05523fd48f62c7923ca3ef015c8fb5231848a48c20a0c053028148a63389228823f010c08f51d78456475a8e7c163239d081602a8204840f0154103420980aa0822106c0550419105602b84148827015c209441180ae104220bc057082d082e02a820a816b010405a41d58b2a07521e9c59307a5049602181248243010c09040d580a2035206cc05101b117462c885d0a363010c8d8413b80a604ea09ec053027904fe029813e81af014406b40d180a20342069c05101a5048e02181228273014c09c41278086049a2d4c58f0b5116b62c785ac8b9f16442e745cd8b2217322e5c5910b9517262c885c883df01140f743e7808e0f9a1f2c04707c90fae02383ea87d3011c1f443ed808e0fb22d5c58f0b5516be2c785ae804f0114013485f8c9a217a96dc65325b548ee02a923aa3d7011c8f55163808e458a98ec44d0c794a46077841d25214c6e068809d013e18f298cd0a30d1e426a98bc1f70bb6428a98ac4150b260f44368424f8c72093c12686d1099f13342678036a627411487d857121fd4c4633585b6a61f1afc3628728a61b1b8c2fd87288e671ccc985c05709f94c262ca863903de09ca983c58b0b1a37fa982c43d09561252981c2cf2401377e37c86fb1bbd4c067c48281212d461e8c385570aaa35f28c3cd850ab2375a2d3c6e3230e169a7eac70909fe1b0439647338e1213f427f83d108251cc639886bd0e653cf679e8fd502fe411a97fc431086a0f4a95bc529256d4bde0af815d0e594b762958586a22719ec7f1c4430949009e03b802703dd3f7e78f8fab031a411a7aacfe31eaa12247ef4f859f0a444c244910e8fff1ffc40192dc8ee71cd43b952778b1a19bc38092f6913349dc44c52fd83760efa97dc5d30d394be60208045059a4b5413952f783ee16da97ac70524b54bce1668278903f1cd440f52f1829e47ea977c6c109de1cb2976d21505114bae36d86470e7f1cd439f52c78b224b1a3f2c7f9111e1f9419752e9a0e6)) (q (ReplayFast.packedGroup 6 0x53bc90c550f84e209dc16580b4a6af4d5c97583712a1d4dd645688ab10ae210c2ce871903ae4dd2a87cbab2a0b05dc5705357a6ae190ca8795150a7e151c5e98bd117562eec1b894fb0e7e2e2436986d517b2545c22389150692546429595050e56180c93481bf0b0954669fe95178d8e4c92a8ac74306e22eaaa89c6c9062d53fea7f88acaa1f190ca87836b0e7e1b741ba8b88aa1f190ca89873f0da61b745c48bd302f207b416f950eaa270dcc5c48bd322db0b7c375916caa2305e4a87d18f062e058c090550d83da1964138516d848a19648b6550b90a621daa3ad4751155541e2ef859d2a0e1c62a84c5df0b35541e429888aa9eb1a442b58716a873215ca1c5357a6ae190c5ec86d529ea1cf29abd3570c862eaca808a2caa0b195c23b550384f209d40f18247006d54062a283710e8553fe42a8692a9fb1b1c39753578c8653d43a1873d0da61b6c36e8bd317120b7c1b5834926ad53ee36e836f0e7d53e690f8756a9ef132c36853f98cb24fe2a7ac545145953ce1c58b9aa9e314fc8be54efa43e1a42a76c60725f2023a267c7210e3a1b42099c031005604cc26754eb820e536aa74c28703f1539e17881daa89f105420891ed289d539609e810d821e043436854e3812603c405a80d301a252ee221868929751e4640b8790a9c3040408e54df8c5218cc23d54058c1a5014309447f88fe18b423c54dd88ea11bc31e47b981da1ee4260480f88360f1408d880f07b1536e0b08120853f0a7ca5d54d98b6607eaa6bc6590b5153560ae94d384520d4aa68c79d0255533e1858122a99b1c9c21c860f0b5e532e39394b32993193430752078dd616ba253d207094d531e2b89156a98b020c29a54c3825600540fc54c18866105a7f1c6851fc552fe343839f0ecd52f6314863308f952ee32f941ca03b139c80e480f901e1e6aa5cc1690a6952de347915ea96b17541ed54b38e4e1842957c10b255d52c6a2e81210a6e1b9408352238c86488aa57d0c5295b15a485e54ab88421de2a54c21b007a012c0a49264a94f08dc21c87270c2552962d283e8a947044436854a18202046aa4fc11b28a22212a4ec1cd03dd526e2d181ee844b089410254998232003c054549789e604f2a4ac4d50a5d524e0828120a9231c9c1a95443a886046aa47c0950169523604880bd0156522e3c08788a9130464a28812ca90f1c343b140d3812603c40694759a2c2469c3ac54858e72520c43787fb115a1d62a41c6af0d6e520690c947fa2f20d62a3ec22d03dd488e911873ca8f7113ca275269808e49a200bd26500e21e8c40b812f002e0fe2a3cc5a507d951de26584fea8eb210c38c503fa1fa43dc2b4903ea8e7038406f9030a8e303b40718f60a8df00ec01f803d1f6951b62148ee4a8d74dc43a044cf899e13faa34c6f9248248b443f54678d921b3c27f51c9885e4722a32c2430c79518e42188aaa8c307140ed545fa31a4ddc8e452438db6490aa2ec165024d516e0b4852f010e0702a2cc76d0e85515e0ad813ea8ab03cc06b5453823251463ca879ea89f1a0431e544d8ce61d7aa25c7df05ed51262558d4ea88f087493254458daa1d02a21c7850f3114669328518a88319cc5f64519906a1462a1fcda10a16371aa1ec64b0e8550ee3789412a873075c2ce54378d021c3c20785c8a86b162c44154338d661d7aa18c36f110d50be1bb93baa85b1ba43a5542b8ba616729e6c39506f24f2c9e6874aa8531bcc441542781f60702a12c6e907061d2aa11c61b0e8950861208274a83f0904153541d848218f2a0dc1ed0639093e16f824f23e550661b286d0a82f1f643f78342a82b1bac9ab54138e7a1db43ad541184ee11c42d7540f8a42500293cc7650ece1b2493c540d8e1e1b429d4c4430d024ea29cbc6e3272d502e3828764a813024c01b54078a161c6aa02c7070ba14e3e371938ea8071c1c9fe53ed87224fb2a00c70927f94e0e36e9382a2db07b48b68368a7ff1c149fe53df85ba4f7a9fec6e506921cb29fdc15902714fe60f685a8a7ef48b493b53f58e1e172a9f9c70103ee49dc93ed27d06594fc62c6870111054fbe2e985caa7db092c9d353eb86e61b743a053e98daa371a3bfc77f112d4f9e93381aca7cb02340448536a7c7228c3a253e18daa4cfa9efc2d7184546263729188a7bb18ec13a53db85ba0d6a9ecc15f027d4f5e07b847aa7ab4f5463b836d1a414f561b9837118454f4e114820aa7a3021404481c0a79f174c2d453cd8c5218bc92753cb8d7a1b0c3b192798c6a0da21b3c17b02f20d9c93c53c985be0c62134c2690c794f1e0ad8138a78b07b49e1c6590b5d4f0632b83e8a77f0b641af53bda30a15d29ddc24506d14ee616f86d0a76f22a43b5873ca76b191c36d873c813b027406c53b3848a4e9a9d8c1e304e14ebe0b3808ea64b111c99253ad8a9216129cbc707272d4eae22d88a10f5a064a9d4c40f093d4e6e9cd8574a74f0dd48f953a58bda1ca29d1c3cd07c94e86385867f0ec14d761c8935ca73f0d24395539d900620929cdc847108a1dac8b0873d0c2a1d5a9ccc5d307de17229cbc5ed271b17242e786290d0648f49c68204a72b174c2838716a7271db439f53918d0617229c7c7070bda1ca43958507069e13a41f785c90b9e18a48ff938d839216a29c5c3c908214ca62a0933f09564ca445053518e7e49ec1ad454f8a9e) (q (ReplayFast.packedGroup 6 0x4040954ecf8b1e1644633cc6318ce176c6324ecd9d9a3b3c2118ee49d1b570c95a8e8caba700540ed546185e65182ae8c155029a393aae7c0f101260342ae6cead030a3892ae5c045008209da723c6390d9a163c2ca86bf04ea09c44e08e46ab93499438a87f1068551f62c7859528f9571e0b28536ab8b03bc0708e369c8f0c640f74c7582b2040c0904c6f98ea31ba720d5c51c8e0bb472055c585de0bc474155c3843a085c73e4e87807e00f47434ecd8856109c7665295838a4a52ae0c0e501da38a2adfc7790eee1e0ca4cc795293156c623883ea9c4f56c4713817f1c8d56c60c095b0ab7b008c03980b4ab770c2cacc55b98d7e1d2aadbcee50ae23bb2adac09301a956ce8f48208ab63061470e4ea9ab623aa41098e9eab63088410b8e909dc756c476f85671dc556c62b885691dd556be0b595ad886214daad5c7a3025938f672584e31c7956a6abc8ef6a9df1904a7755798b1e1644abc55a782c2049aad2cdb90baa3702ad1c12d2b4320bc28b5591820a0492abcd5792b22567e2ed85df157531d62ea8c74ab3b31942eb8c6cab371e1c05d55998b1e16547344df1ab3237a42ef8df0ab33175c2ed8deaab2f051c09655958b1e16446cf85d71b39564e77b8eef0e2a3ae2ac8c58f0b22563e56185d71579563606384a4ab1716442ca82089dc33b842b8856f1dd13b86770856d1dbd56262c78595046207baac3c23104e50b3e16786a0ab0b163c2c983e8ab071e04054557f9dde3b9c2b88e7aaafb0b2411b869c9383010c4e055798b1e1644565cabf1596175456255738b1e16445508a9f0baa2a72ab8d17706b555be2c7859100f201dc30647ff871a1ffc44354979566175455a53f9a6c20ac29bec31f0545498e36286bf26f93e4621887289de3156459f4ed982ea05c49154e69845e07ba4f3c6df0b320bd216dced91dd6138c7344117822e0b6c17b49c79de2060c0c38e531c5e27060828095245524de2c78591126b022c044860c8ea31b9c3a8480b8cca1bc490c479b8dd64fe2004c04b00123d7a3bdc77b0a2d1c8e3be87f323b9171e314862f054d171640a883489f307441744313863e017632c918c80b3057ca4b400d886214ca004c059009e3e4c27c84f31f2e24dc0048f9122c626c437585a10b8e3e72004c3131eb2013c7c984f909e63e5c7cd84d500b201347b78009126a00342e28597063e3dac2cc82f11f3a3de439194d4801b15947ca400989aa0034004805b00ba0bac374811d138e1e643cd880b10720f6428b84550a8215742a88f98862724dc0278f9309f213cc7cb8059009a3dbc8d88313061e1b943758f6b1ef226c47c889c11f3a08ac93149c18e2a16644f349b187920fa249bc04f1f2613e42798f971f3613540268f6f080e10cc21791c11f3a3e547c88f6b0aca16642e2c00d00b6017428b83dd101620d227cc4f9011604f6085813c89f313e47cb804f1f2601347b791d71f3a171409e815d1ef21cc4abe45c580b2013c7c98033006210542e285c70dd60fa47c889c113621c542cc8f79061a3daa2e3c04d1ede5354abf45c5809e3e4c0268f6f0b8a1af437291630dc655bc7c895791ed513e60278f93009a3dbc8eb8f9d00b2057c218813d0a66040c37291630e4a1b8c7ac8f911ef20c7c7b582f10b3224da02cc04d1ede013c7c98e3b00b2057c2798431027a00cc08685c7082901660268f6f00b208a411587311ef23e5cabe8f9c80b338ec0278f93009a3dbc02c8f6702b613e409e8031021a171c10444f982b6013c7c98e3b09f204340cb813889ef1134252410f89ee13e43684059834e01347b7804f1f2638ec08784f709f21b4408681d100b208241068089044e08a409c8397077d01660278f931c7613e427b86d109aa3e5cab8804d1ede002402c805b0b8655cc7ce95830e2a3de4a6a82eb05f60bfc7c18f59036206043d987950231560e02c805b00ba4a92abdc8332b01043e7cb804d1ede013c7c9957b0b86171cab9810f1f3956063da81b0821f38ec0268f6f021e55fe7bc957d8e2a2702087c15d29aa04f4171810f0da155ee0268f6f009e3e4c8e48f912382475c7b585ad1f3a55e62cc89b0aaef08a410455758206056409e55738b86171c39455718ace3e6aab7c1ef063e08c42e5556d85ca09341b4556b8ba24e142e455698b5e08c48c64bb9897212cc5dc55678cae0f842d755658cbe09daa84c6d72a11558e0799372aac305dc505555f872a47e2aadc587037a06fcaad86052abb1a8c1da8730aab746d404786070e61556637e9218849f1c3c1275557859a2292a15c6a303ae50aaa16c37d285955569c987568d4b4a34351c6a50c521a8aaa9c58d112904ee0ad813aaaa31cf4aa7d3710e2d55363868764aa970fbc24f537b8cce16342ed937aaa93057409f554790b6225aaa2c89f10aa1a42aa1c4cb09f55506207870f09f54ace3bc92b2aa7f196413a553d8bbe1c5a8f1c59123c554ee45588430e2d54e694088b1243154de226849eaa6b039c15880a90f021f5aa99c717111216d2a98c54b2a5f0e1432e874eaa5b48643108358aa571c64a94c84310f1549e38785c8aa4b06dc2918586aa4719e492a5521a8c64862a8fc5ed0e5d54761fb92290ab222b43fa8490aa37199432284b90d21546632d9424aa2f174ca8ac2ad0d2548f691e81c9040953be33286f10bbe) (ReplayFast.packedGroup 6 0x1e8c09756c9842e1664b63c1c503b95b1637185a8ad8718b42525479886e51e2b60c5a503dd5afe2b2848b09815af60ab8778ad77194c34f56b981ea4dca8b5c0dd0122122c2b4960722d61302b5bc6350c7612a2b5ac6290c6a09c2b59c2b52d631f6c3db56af8e121412b56c0a3014218f2b55c2e1006d5aa62dd863c844b072411247e382f200da198c2dd06621f8c1ac56a78d0e0e7c3b156a585c20b8c22756a3851e03d48b856a1887a1182b4fd2210d295a7636086c70e59223627e8709111a13eaac0c0df2b015a6e11783b104dd53163c3879d017a003c09542a9810e5312150c2a90c6a0a823a8c6550ea126a625089a9169d1d76458875cad3322a48bb93daad2f1b74aaa569585be0dd48c456938cbe11dab48c4d30a795a3e0f281d4a7834f0423e447988f211f432b89b0ad17227c42b859ead0b164c2c7808b07d153ae079934e935312844d493f18a8a285a995c161292526a62508b588af300bc019817c894312840dd81b50a7e4cacb43857902ea111c29e86c7033606ec4d487651b6526a60dd8a9b088e066c29e89ab135205dc67d837109a2134c01b92051b361b040da81b927e236bc36a94eb115a22ac454886110aa210c3b5968525d61cfc6d49377011e078431f85a8ad0b36bc36a86fb1356174c38c83332d0a5a2c98f968f0ce23592b47c5d307724c7c1b58d6525d6554c6d485eb1b555a2e328823524d211dab42cdaf0daa36b432186650d261cfc156836b077153ae22392051b3648a46b28177033233ec8898dad2d16202a9f8c1bb088e48146cd86fb0a7a1b2c36386c129d61b3c263819b2d0a4fc49148d6502ee066467d91131b5a199490c968b871632b29f8c1bb2d1626a44d58735037222ac39683b1236a55b465685f719f60b749f88daaad1b190ca7d568b8dba1b6c6218da90692079c18d56898daa55522bcc53f2d0e111c9028578ad0f2a6cb41c5471a754cae0dd8db0a50708f444951cba30e37ea250c1bb036a14fc94185430a8a27144e48d45088e066c9028da50a7a1b0436386cb09a61344a75817702ea00dc25085798cbe5a0a250c1990d8e1b3c2a289c5036a06e42bc8d6f2bf2472cb42968723a612828e5cdd10aaa4cac6e645798a8615146a2853f0aa615e4b428dcd0a163f9c8aa818f21fa0ec48e545798aa6341436386cf139227140da81b92d0e023c93485791ba211dc3148768ad0f08c4115824303a915e637d8737098e27240da81b9011a15e46e4865108ee0f8c9348dbb2d0a162c6e686d7245222ac44182dd196d15e633886fb034e497c25988ad115e21843b785790a163734b4285d30bee554c6e156858d8e1b0439456838a5e10d423b52838a7e2a942a08a7d088e066c0da853d2926065c0bb86c7099629ac54c968325062a9c81091211fd60e2c95ac10125694a0eafc940b25064b345458aa3153e2a8437a850b0daa4deab41c5530aaa2a2cafc8aa6ac53108c1e284872c5152860a294a0ac43586424396208a37499441a851aad03129c8e4964123da1a04252567f87ca59041e5849eacfb19342d4567b867e57a409556798822582420a54a38226528ab3bc45d031a59d604880dd015559ce32b85a8ace300640ee566f878a58eab36c4872c7559ae01f842324c959a6218808eaccf1c7c3928106accb013c959566388aa1302b30c7b7035d597e2be965d82d214da13cc4392cb109be137862f04f1596e175833cacb305a4afd56578b4a183ab2ac19929c5594e0bf9499836652643d9549182d65242b28c5c30411593e95181b0ac9b10dc1f4564b88661052b24c05d03dd591e23880b4ac8b05ac39384390a65590e07b80b4a3eb04648fa81acac830f2421783e4ac7f10d429755e7829a579ab1ec70d2bf15886412882310061e04b10963b883a0fe2b1cc149044604acb1bc3412bd31fcc3d252b5828a57a495a563581ba116c245948cac67065c09f56318122037405e562f8bf6193434e562d88621042af3c1012bcd58ae04980f1016958a627383f8ac4f08c48e9562582060162b11c6850ecd588600980aaac3f0254453561d820a57aaa55c04f2955586e0e682e88047006c011808ea3e347c4090430d820e048217ec30d05fa1b42b0cc41d090e1302a4cc7812931585e22f80aaac2b020c0438536ac27003c05551f1a3e2041ab08c47107c9583e384870708294e0602783c52701583617e81ee861f08dc30742ff82460bfc18786d0ac170f248e484112c131a042e5535f860e4d7a04cc307023d025e04b80990c790f9e2d283e6ac0f122c05e54a5886e5292b02c2870175580e24480bcac030a0405d4a7194e229141b78ac0abff0f142d983faabfb068c9b942cf8ca60b3aafdc04101ee023aafcc6850ed157de36a873eabeb193496742978936127431e428f851e0a5c31e55f38112022c2e186108b47168c18f55f18efa1fcc19e55ef810e02141f48831806a07ba08dc151023620c428b55ed84360c9419e55eb82ca04828d7c087235d077e10881c503bd57a6a28811a800b2054932800507f1579e0c195e5835e47d408d55e3861e047aaf0c6e90dce07ba8c8c65d0d7e4642735c4e31cd5214e2ce885310b9577e04d922aa92f525c55855d98c725762aeece411d023ab41798e44abb7037c71b55d984ee51f413a55d78bb636d2aeac2ef029e0462ae1c145256b)))) (q (q (ReplayFast.packedGroup 6 0x19642d5461f8c3e119a954d2a9035d5e1632b918ca8a7514c09557838bb61bcc38c575b8b1a5d6abc0c10702494b86019803525c15dfe25696a0aefb528c0be577b889a4942bbcc45308a248f401b81e3062d5dde2239768aeeb22444309552aee7031407e57718de616d2bb7c58d0cda21babb6c66d10d54c76344931caed72094b0c57698d12127abb3c08b2ecb02243095763ae2246aabb0c6410bbe1a42bafc4ad0d215d76120972b2e5247f4138575b8dfe220a90ac289242a16da9f7c7d110aa0a2434981f127dd5d662ed8dfeaeaf174c3cd41d585c20752baac67f0e16172aba9c43507c9075612181d4a8370114020826ea40f07c42e545a9a40e506c2d45751a78a1e6ca0dc43707c9476632286411ab14106375941a9f9f19448ec4469887a11a279bcfcf1e6e05fc820574f8316063482051b3890e46caba6c1632925494e3339252911307dc444517f8bb61a4a70bc6eb22fd383670b8e039c06175c7064e118bbe3842a83c6412a0d5d2e04b80b4ae93543c04a8276aa17542c34957478c5218cc23b5745886a0fa2ba1c7070b9545fe32b918d22fe16a2ba0c1e7006d0f2e1e583e4ae7f01c441484c09fbf1b8c2f693970b5216b421783c90cae0f9279ecf3d1fbe060c0c38f0aae7b0594091573b80ae103401b57398452081ab9bc3f722795cd62ea8e14ae67216c43a573185460a84344934eae5f080c01b572d8bb63802b95c2752c560a82b94c2752c56507ab93d56b0c660f4ab92c05300a20692b91d641231a10ccab4d5690c224632444c6f30cc6176c2db88890e3145fe0f3917eae431bc437d8da2a4a31a2492854398bbe1b5c32094ff10160ab4456943904e15c7e16686530d411f9e11e82dd03ee0cb414487d10fcd544e35e9512a763090c9d856dfa9fe5b7cb83571d87162c2ab8dc6830546545c2e55719818e129a1b3c4470ca20d9ab8bc6470db61672b8ac40b093d5c4e2298036ae231344228853cae1f111c90e41d583c60752b86c6410bbe215c42a950908b21a42b85c67b09495c26329824504e15c1e2ef9705a8ea202a976c1f725da5b8ab81c2370c2553fe33286411016177ca7f57018e0a1d8a93ec1f724fa5bfe2eb9276adfb19f412082bb0ca60a8c18f82708e9f225c310874eadf70904329863cadf310cc20856f78dbe177cb6056f589964c92b79c6690ce6372ab78c6290d7a1d8ab77c6490c823502a95d52b0d25466632e824523315bb62ef96ea90a719042ea88532dc55bae1c796c128c6202a9c9d39324315ba632186dd0de2202c2ef88ad115622a442b88430ed6167438c82ed0e7d5b9e38081f724fa5b8ab72d4fb24f650c2b71c5d524ed5b860dd839707795b7e15696cf86660ee2aebc5df2bad5b0619a86f70e315afe11a96cea9db1814a76547b8b2251ea00bc04b002d493e321924ea41f190c90754118cae5042af2c14d2bc958860749620a703106c9c0567b829259ea17fc16305fd391e3158e46800b013c002537b8dfe4dea98ac05726294ede37e93b6ad37020ca49568988525afaaf6c1472bd954763789688826701f409953fb82064feaa66c6712a39520e11b94cca8bf195ca2f461d8c3a520a977c08b25dd45963159164aab31994aac568384665a6a912c54d2449580e0719602ac0f038cb0355ff884e57fab05c42f2c15595e2a29682a8c30844a30557d8ca655f2a46c0dd2919536610b94d8a9cf086ca7354cb8872532aa59c23729654e1e3839386a6cb1bcc9b256518462595ab08c2312d81526e118949aac1b08bcb065491846e52421f3c43707cd57661159650ab3710d4b0855098c825422ab0c62b2bb1533e0b194ceaaa719b4aa9547381c651caa38c0ef28e1223e37c888e910b0514442487f8df221fa439c73910e521c602188708fab566c3ea4a2baac228aab66c0f12d9900260248008936310bc4d855b581e256d2b55c4352b094f1637593c4a71710bc9c551fd839247f28fbc42f23ed54e634480cf05554ede1c595392415493e9db9558a47b0b8cb55520fa726556244ad28111461d023a7d1a706b1185e9078db10c8636b491e8db30cf2185c67d824506ee0e5492746178c2e1fec9078db10c8636b491e8db30c365b5cb6f8359070e47e230bd20f1b62190c6d6874f1b5218fc166923d1b6619e434e85eb1b56192c69d931f1aca174c30b861510c22254a918d9aa47b483c6d886431b5a0b3491e96d919f65b5cb6f96e12daa1bf465656e1870e0e345e8867d04820a8ab6fc2dd19595b5e1b88a9aa41f1d3c9078da88e9f18fc32486471a7636c41c2854d0e9d48f691e8db12dbe36a432096d71b595b7e91e920f1b6148f631f86431b5a0b3491e8db32dbb19e4350523da47a32b2b6ac6150c36520291ec6471b52190c6d6863f2dba5b546d785fb0dc65b14961923cadbb0e2cb6dccfb2db305dc5a756d5995a1bf430a96d524315b5e31f9425059a0e148db831f2d6a1a82b6ac1f1195a22b4455886125565b5462182d7066a0cb2b6ac1f10c2a5b546d886430c8e36b46d4879b0ba617ac2db8daaadab18fca1256d3887214dab68c44724094a3e119928eabc7058caf1567387ca59cc1f456cfa51a1842b2bc4372cad578eaf1830cad9b024c069868901a15b2e34493728b8b13742b296cb0b8a145ab65c4dd090e0fe2097c70f0b9d005e00b80050006) (ReplayFast.packedGroup 6 0x52045eb58abb086045c8db838b3156202c4558843315a5bdc6d48a9d1ace0db425990fab15b310c6198c45096653bac55cdad1a822a846238d6b09560db487d51958e2646540cd983ca32b045c91287130c9e509493682cd311e0f04abe98852bc200b412180b5232962a608b874cb14f0c7cbfe91c0a99708dca6558a58dae19242ce58a18c665c7ac47c2cd09b75ad4b8f411789b60dac9308385022e623a26dc36b07160b7437b84db0d76210c95587df29020cd436c96c105ee0bd4197832d0e36085c0eec50b03ba1e944424117b1420dac1c582dd0dee136c35d884325561f7c9309481070a0e04bbd8a37172a0cd436c96c105ee045c17a832f065a1c6c10b81450a1607743d2812c83bb07140ee58a38a1615cac50c36b07161bdc93083851ade19c4b4c9218b13f0b0cc4ec39725f9626e120867d05760a8ac4cc3970545136e1c084dab12f12b46b752618dee498226dc38506d61bdc26d8c4b24c31b54c3244db8db2136a0fdc5db2aa507763e587c303f64d940ee5173897253ba26dc36b0dee0e2c16e861d0d76210c95587df066a5b0417b871b065e04040a2842d09b6568a6c6c55722e5267e2078504933b202c90c86711b21212e33d926081430e2c37b87132432212c92086711796461c6c6899f133a0b0c5a483970141625632992c2b127155c2598572b12319c42ac875eb11f0e045804bcb8ce62f2ac32c2dd07165b5439f986530cd62367e98fb1030a523c78b588ba40a18b4319869cb1130db45ca58878e1e1a0c2e55885810a020c1a95883ac8a161ac40c651301161fe128825f0c792f2e3388bcab0fb0e841de587b8ca66022c3cc5d30d455b8615c96e0b0ef0f0414883bab0eb54942c3851f251961ce2f9870f0cee101c2e4587185865b82311c2dd0e6e4c9426388830c46224ac2bc2b92eba09041db862905460cccc2b52838ce64a0a593cb1f286e2c9a2c0c7170a0e1602c35c657246661ac01b553f848a54fac37c70f09fd61b62ac8a68b07f132c387940d307e13eac35c3e108ed61a62a8853c8b53193437585a8b0cf5b549c95865912e18848d3920ab0c716ec2825861847a616aa06c5912819617e29d91e4b0bb07b49e2847104dd549e3419526a4af495c3a4585b86b2616693d8744affb19dcbfe585783e20cb2c2acbf12dca3182907c665241d481e33f870b240d614e321873caa230b7ca88477f8b161dfc9da585188120f4ac27c6650ce2360ac26c1670381512ea25889cb0970e3cbe7542d857250b2c24c3351111611e8c69641271961163b286bd0e9618a43b358438cba5092c20c65d2eb960fe170840d23555036265940caebb0ae4bae583d8c9e50941c282cd077a0ee40b383532afb08bcb5a957cb07707dc3fc92ab065960e62e992c2b06f00c40be541d8d125072c1ac5db0dee484c421978b06461c629ccc43d0d224e64248533b888e153492b933ab04702140629362b00b132cc11572f8b221a0c8ed571ba67a1db49144fcf84925c6a050c67d09961644c1a840d0142154429e863b08a605c4b9782a2814319f47e780a104926012c1ac70f0996141427d85c9306704d4b695831ac5609cac17d1770ed6508c1ac582da58660ae150822b26c55ff632697fca49f19949275829847a21aaa16c2412a190df61be91f30c5e50b2c13c4470a9a4812c12d75724ed608e387840f2a824abc28258218c420d82c0fc22b041560760fb978ab037176c2da58198de2497ac0bc2cd263d60568bc880ab02716443048ef6b0230254b21580f85b20be2c06c333077d602e4d88476b0130b0c92e580785b21bc4a40c38d0ce608f4a40580582e200dac01c0cf0d12494431d82a6b003521c3199204afff1ec40d857fd8bd61a72435c675087a21aabfdc2cd07795fe606781a4afef4a8c09857f58c6a09d2bf9c3e107a55c4eb8897130a795fc6310835ca72b50dc9ca9540afdf194c13a576d8b1a5db2bf6c66b0b715fae1c697cea6634cc43a057e985b25f9e11e835eafcb177c6f44723843e1c8abf1c53f2da122561b78894afc30b643bf94faafbf190443757dda40a18cc92a57dba1fe442438a90caafb31c34368577d8e1a481431b84532ef916a6ba085a8afaf0c0436857d58aa245f2be9c04500860c72b94c2410ca60aecb9457d18cf61a7a30ec7370c395f3e33992189de345844054b5d9de22d72be6c6650c864e4abe5c67d23b51aee3fc97ca8c3b187435d888325025f2e455952c8c3b188c30e57c98cca4e4abe3c1a50136035244ac895110d5f1604880dd01595bee33e96faaf8710d429b57c1886613f2bdfc4ff09fa133420957bd85b2302abddc17b02f248aabdcd6ad2ef95ede34391daaf6b416c7f4817f1e955ece269817caf63110c23d545382020514a295041a082578ca0a57afae7655aabb2d6d308725d92a0ec65d23225072bd6c43507d95eae38696a6ae83011c02285ae8b535d042d454298b1a50a2bd4c7410fc31f8445157a784ba0c52bd2c5492ec55e8e91e86d0af43188c35b8358af3f1484bcec70928ed137e26f8882ae37080cb8d579b8b320f6aa7ec6c129f95e662158778af2f1a2425257958e0e1722bc9c6c30d921cba91cc64b0cea48e2bc8c05500ae1742bc7c63b04e55e360fc87c90f4545fe331917e9a37174c3cd8d1aaf17198c2ed86f30b6d5e263869542af0f)) (q (ReplayFast.packedGroup 6 0x127ac71c49f31c310c420a58df859a5fbac6ec64d0bf61a6abb0c44d2ec1636e3429166b1b3155437d925eb1af17ecc6ac2cd0d45634e25986430ae6226439e58d18736502ac67c6f10ead49b61c2926ca63b092498e58cd82d2023c21884a6a987033c22691ab081246b2146c227039e0a34102529584224a523e3c7a10f8e530ac65c0910175632629c86d0827f04fc09c87090219631e3708748b18b1e6408e45c5883e171230fc61f0d21630eb8b92bd276960c633e8241057660c415258c18ca21a82c48d7510e7d55f62e982f685930b24abe58138b1e604abcdc4272f355d3e0bf974ead13038cb44413380ea04caa16c38128595fb637d9890ac1b1be4bf651d98ca25ec28ccc64323b10dfe1bf9198a96710e4a5954258c9e50920e6c1cd2c1962fe8e9808f00a2129a9bac6d726e9621e1a29886b17b021430958bb8ca21a72c5cc5d71c096166c2c93dab16f5f1c07a81a4a543465c950981cb0770b74c1d9196a4af152cc5b874924ae1af43198760b16f18a43169287a50e1d82c5ac39b308962c61cd91f8b15718cc29e5237872e48dac50c6290e95621e1188314b0ef123c59e58758e16471ac2bc6bd0ec1612e33c971eb07b05fca46582587061d32632c5db0bae3192c10c53f2fb9600629f839930015d063fd88613049195632a9740af970b341c081ed09b55d8606791acaeb31904a94c5df2a7a54a4b7e5751a4f6465ab7ec66709661a42b60c6630d215aee1c48b96a9eb1954a1254efa76a551cb7f548987364a128f7c70d0da214148f7815f021a04e29a9c3d50ba64d4aa35c70d25bf0e6c3b25261a8d61c6a929d8750d45465e16e92dea32b0404a445041847a0d626c8c64524a5356633384b32ec1267e387899e98d34af439e4c2f8ba65aea5b9c24304092d7e2858da49583031c07e499d8aaa455a311c4b30d290bd625c86450d2907763328690814302846344117a86e2d7a050c2412082188c2ae919507161bdc08b9241133a194c050977b263a16445bd4117822e090417a9041232a0e2c0ee865f315650e4c408dc883bb22b442a90410c4646540ee863f0ca637243328ac10d2212e46a24ac1915e1dbc456881905ea41048ca85df15822dcc6ac41dd83ba0bd461788ab255622b442b82b9048241048ca811707160b7413893b103ae3644c5598a51a89364615c824104ea58ac37b85d3232e36442c8868323aa025c0f880b5065a03dc1999876933b202ca77899c9b23380ca1c975896e7465431182f52082045c6c885df09722dcc2a18d890aae49826c8d1950c46410408b8d9129df5dec5be4d918a8636442ab84ab24c3467487d81850aed465e33e869e83bb1b6419a82f52082188c8ca838b0dee0b7445592ab10860cb4b60871b03e2085c2e9850b03ba2abc560988726ca2b1a17ac2f518d341048ca98b69127155c8cb42f5822e50b412086590b1e4104311919507161bdc98e82f5187a19c490c88ad10aa31a4be591db18ee1a0c2598c710bb6224c3484c69a4c25d7217ac6590482163c98e8117057209c40eb9041232a0e2c37b82dd066a1b6463487df05ea0db45524c6991561aec90c836d0ce22a52617d0410c46465408b838b18d230bc8b98c772dfa49861cb8b00a0830b741c586f70daa410429f92610c2a224e30d8892a4c3498439e50418daa188c1c586f705ba410499f9261912e45848d394f4a08349841b88a7d2ea2045c22394ef0b1e14f436786c7208153be22394ef24c20dc436a86f705ba1ce4c408a2d309614f445584c71106162c54e54efa9de4654c585751a4c20dbc1b88a3eab47131c29e54f5b0424862a77d26106de0dc436a862307161bdc332880b0c86493c45688ab10aa210ca7794f50ba628fc3cd8a9ca9df202c455884329de15aca9e4623a32a188cc1e55178296568aa86c79b2a2e54325b9d77b16e5188e1c598a1101622a43b598570daa483c321924f29f60dc429f8a3f142e5c441c5880b1156210c33286f70376160431185df2ea22a72c2bd195022e62d462598570dae62aca1698b7a5062f6ac2bd1950716202c4558665022e1bdc9419856b16b4654552838b101622ac33281170dee0b7436c836d2902615e5ac985717b562a62c58649065d615e955838b05ba06ec1cb862330ad6286c5a9195022e1bdc16e98b1314249841b8836f147e07b4c4758a18b1e2a94c50988f2df607b45ed98a9189562d68ca98ab31625c7c36b858b07161bdc16e87390cc219dc33e9219115a22ac454886111061dac26398b724c2191c9da83710a7e62d451658b79b865bfc5ed58b5865e10ec29e58b38ca64802c1ecdb1307a2a6ac58cdc9307a2a82c55cdbb153a60f61b89260865f1ce4339823d10dd0bde36c96c083bb22ac42192ab0fbe0e2c37b82dd066a1b641b6983d05ee0cb4197948103ba0bd2c54c36d290154f636b953cb07b0e2c37b82dd066a1b641b6871b10861aea698c4b3097234c2b6fc5572491465608b9225236e62a41c59195307a62ac22698b13086045c8db838b0ea61bdc1aa8b5523361b4ca0e83a121d25b7c1b68c44b1632a8454d8a9d22e629f2c1ed195022e1d4c389835524da1afcc1e98a12df60e828cad843232962be1cb8bd6a32b62a408b9225232a62ac1c586f705ba62bc40588a922ee5dec43993db17120db451658af9542311cbbd836d315b) (q (ReplayFast.packedGroup 6 0x191c2c588ad11521dac9da853f0a7a05dc21d8447065e643c67245e5969e178c28a87690d824c945858ae11666491c4548a170ed6151c9da45e3a41e1ba465b80a11a0a05dc5ac4515a41e1ba428a93ed320514562f2920f27da1b9428a93ed0bc60e5c59046e599f6028465645e3a7da1b4c36085151906178c677917b0a7e493c68083091641178e9f686c1264a339433885e28a2b483c3b486470de21b4c05086e5193a19c428a93928dcb483c05087690c8e1bc436986c122f614fc52a93b506e2225c9c991a72fe11796372920f27da179405080190eaa0e1c378876905d61b4c360875b113e227442b8855108632b44a9894f264a324cc788cb32e1a191c2ef92232a1254f438c8691084a055c25d87228eb7483c05087690a2a4baa372d3ed2e3a179600c8755070e1b0467d932519ca178e59087690c8e483c5358547276a227c42a977b19de144cc788d008a27177cbaf40198d82625c992920f326a1d6c3788769003219c43ab88a90ed64ed42f181770a25178e90799350ed200643388647323a547228ac37114a9144ec898cfa8033483c37899350ed2144c9da889722c20064369864728260e3c05098190eb61ba43608177175633bcc828d008a2714fc907801901421d6c360917b02ee33ba00cd20f326a1da43238019303219942ef9463115a22a442a876b0d224ed42b58cac803364d43b48019276a144c6b285451515144e29f806d8d8245ea00cd20f312e1d6c37886eb0d82225c8b087570ce6006429f806d196632743288443019e602c8d6406d8a7e45ec5e24019a41e1bc4c9a889722c21d5c33988a10ede2274421889f10ae625c22a875b0ed21ba417586d30d8201b400c8dad17a264146b240198032501a036d20f0de21d5c339991524e61d6c37286c1326232c4a1b8caa80b705dc641401989860064036805b00c21454c7944c38bca086cb8b40198c8e0cf43f687f10f7a201c41384c30e2e5c5c2cd851307b200640ed44c38bc61c542b9857501da130ac9cc1bb077564d63ad920f0dd264e2c87c54714d5625ec4b875b326a0c24907993d0ce61d6c90786f10ed21ba436999390c8e5554c9a875b0376625c1b5990eb27b2e6c0508177175564ee0bb8d04b26b1d6c90786e9326a64e60bb9902b26f02846555935a41e1da43ad86e90d8205dcc76993111521dac9da965714fa4f84b4359339a564f846b25931a41e1bc43ab8671325f33bcc96c0a11939649e0508ca2b22f33dc0508ca8b12f625cc93920f0de21ba46a08dc91b5a4f8444b91610eae645c9f68d01014232cac4bc6e9324e1d6c90786f10ed21b4c36098190c8219942ef9475115a22a419988550ed61a4434982ad31da625caaa93b506d612841e059298142326ac4bd8971a89649e3ad81bb0aba483c37887690da664a482e9927325a141c2c2914f0a7e03b49da889d112e210c8b0871b0eae054c33881b10f6e209c38b85e3098964b63ad992b8376161ac94c75b0376483c3b486e91b92649ea3199258a0e161ac91c38f141d648633886731751647e226970ab2370284531542b887a62a23adc769241e1bc4c8d942b0eb664761b880a114a950aea158b208eb74bac44b91612e3a1d6ac8dc6e9241e50acc81cd052e1f028465b542bb0b2483c378876928564ed444b91610eae19ccc81542ba41e1da432386f10da64fb41ba93b3048a0e1c3ad88ad10ae5c3cc8d942b17ad646e33294392e1a197c5dd570fa41e1bc49d983870eb622b443083752e1e285cc8cc54716655c3e9d98387048a483c3b486bf0cbe5c3ca1c8b0b2dfe2d5433b8b52b22f19943398bd6b22b4fb45cd54638de26064a31953cb22715145355903a7da2b82c7dcb5927e24ed2c2cc6e916b148de0508b0aa41f1b4cc7d99030ed2191c90799130a8a48dcc2c86e5196964160679904b2271b9455159118a9211da907c6e51b5e0e0490786e5321e06ec5ab590f8d821afc35e82cd07820bf426d4ba397460e2c5d9590d81f2523a184c1bb061150ae166942b09b528d651a924714c1642e15682a6b213183c35159078d821af42825905a22663b2a19c7370ce210f443787fb115a50cc1ac59038dca1ba46e658fd8f821fc2c2cc37107166162907d20f31f71b94681817716ad483ec7d92370dca371c3748dcd0da632d4c7e920eb1f748dc3728cb5071e0e2cc7d8bd8a73b59bc9ce9618b20317545bc58ff870e4ecac7ec371154563ee9f68d02b1f31754aa95237a46e1b945ab52398a8e48e2c7ac6e90d8263b62a8917aad831754b6051f5829a47d2c32c40b2ad548de3728dcf0d7a4b7a184c397061248daa11d1770ed6508c1ae47698dca1da43758db89b6b1bf4c3247698dd632bc3b48dbd014233f40bb8b508ed31bacc7c8db716a20e6c3758caf31ea2f4cc7686d30d821af43b492850c6636d429e81f70a7e551ac7cc6bd0dd64b341cd8b50b1eb1bac65798f50d7a46e2c7ad8f51b7963de1cc92ccb1eb02849f68cfca72b1b4c3609394b06710cc1188612aa8311ec2a85437a86e5504c19899eb1e715d42b9815301da57c29e5c39506ea4f2ac78d87106130c2416192fcb1df1bcc32185db2aa1551e321978b2a8e1cf2c76c6eb0dd236eaa3ac6f128ea6062aebc6670cd22f32ad2d5d72b4963ae2ed85d51c0d63a62fd86a2b1bb19e4c6e58e7b03212e48cf58e58d0a) (ReplayFast.packedGroup 6 0x6435e83d7047e4b24680423f87ae08fc1b387690c8e1b4c16e8485047a0e2422b830900321af49648aa0890b0f5c18480190d7a4b24b538bd687af01b4590830916aa0f5c57086d30ed2006411f83670d7a4b341c382dd0c8e08f450b845786e21514c2d43d78612006435e98f716a90d9e00c8367061236b435e92c9169d0c2600c83090d0e1afc8ed8457090a0f5c00c83090d0e08fc90787690bbe191c36984c3113e2154b7e8d630732521a261d33f276a600469c448587ae0c2411f920f0ed2177c1b380190da61afc37a850b038e5d64445876b2f6e64ca1ebc3670612006435e96a7169d0c2611f920f0ed2177c1b386470e6a162c1eb84c30902199c18484470a2a227c42b88552a125bf434883d517a208f4437865f07022a6c242848308f60dc4ada8f7e8a2b111c11f920f06ce1da432386d3276a4bac29f8371240a2a6c2ef96fd10f2210c0e38a9886131da4907823f06ce0f5c26183090bbe191c39a80191a762eec4cf8d3f2dfa08f4379887710ea5db4bac876b0876142c9da85151a710c2632383090a262f4443b876b27c1130e11f920f0ed2177c1b38647098611542f18d65178a64cc25c86692a89178e1b398f4898708fc90780190ed21b042618d2b1776267c69f917b0a7e53bc64945158a7e481222bc6c108ae45ea261c4470d8214f422bc53f0ed2483c2ef823f276a227c42b971703ae006435e84570da61af415692230cc21d8222bc3812d6a1d821ebc23f241e1da42ef83670c8e01b400c86eb0da61af467d8bab0cd20f5cb7e869119de12e434295f9089a0e6c252849f19ca197c9b989b1016611ea1ebc5df10f221dc421876b038e4cfc9da8cf92fc633921b3c0190d7a496c35e801923720d9c96f8ae086cf1af400c91c725be0d9c59d43c7a4f64baa1b3c6bd00324b7c3b4823f0c8e01b490786c116aa2c84184932516650c262c5980b10ea144a11fc0190d7a4b7cc2c41958dea0fdc33685e280db4f2c00cc01919721da400c86e91ba2191ca9986d3241e01b46a38aa7032a0d9c975889f10ae166cb8b8897234e227442187350b160bac37b87190e2e130c212823f241e1da400c86e91ba254cc0368d47154e06541b392eb112e469c8cb83091a0d0d9e4e889cd06d60dc468393ed27660b345ee8cb92e12075cb8b885110b65bfc6e2867706cd065600c8aa70dd237440ca83711a0e4ecc1c98b5a832b1da4a9980190dd23744975889f10ae5c5c0eb86470da6166c44b91a7113a210c42a806d1a8e1cd4907858b05d61afc2238cb90dee1c6438b84c3084a065411fcbdd27da341c16e8883078e0f6440687c3047e219a0cacdcb2de6465c3498d070702487415696b480db00643748dd10da601b4c4b888a80db00645ad920f2a661b4c1eb8da70dea1c6419981950dd23744553806d06e25c34683406d8032115c44b91a700da2f7418494eb1a0d0c2600c817716b501b60ca830900d90f5e0ca855d00da1da400c86e91ba2191ca99920f05d61b4c26a861f1b8a1bcc9b2871702ae60a49da889f10ae166c1eb8517106e1fcc28a830929de2f72184c0190611187e25d806c86130c245ad44bb8cee5c7a22bc0190dd237443699856832b115400c86e91ba254cc90786d31b664cfc44e8843032a12ac6b881c72faa369a0e3c6f52561065600c86e91ba236cc2a084550aa24532036c0190dd237446e587690c8e54cc036853f276a227c40c8855032a12ec34c80e70c3d06563b4920f00321ba46e88dcb00da14fc9da889f10ae227442195330da6191c42a85131ae2071c3318dc5272a369c37a8719098663c4b79859b07ae273c4e5877d0fba06541588698832b1da400c86e91ba2191ca9986d3241e372c036853f276a227c42b859b07ae273c44e884310aa144c6b881c70cc637149ca8da70dea1c6426189cb31e21df43f987770f2a5bcc5ee845b0ed2483c00c86e91ba214fc9da889f10ae227442195330da61bd438c84c331e222843d6873505d64fb419e8d0705ba1dfc264811d154e0dc40ca41c780321da490786e91ba2191c42a85131ae254cc36988570b360f5cc5288610e6a273c4e5858b05d61a4c34880ef0432115c43781c70f761ef4408877731e2369cb3793952ee23712c78c6f50a221c5a289c6670a2501b600c86e91ba2483c6e587690c8e1b4c0368d710cce144c43b98978ed6615e99e98298a8e2a9a9cac019241e4e5437b8cb8b0171ce4c1457f18c52127a0e3c219038e076abafc6512e3b111cc88570d86ea0e4cc9c5533a41e1da42ef80191b961da490785d70032371433b85d329e3194c96554eba32e32e2a31c7d1242150de85a859920d13d2682c81851e91504e0cc94eaa6e34dc4afb499f8cfe615a207c681081e267c0cf84a8a80f028466149538142327a3adc38d15d91d561b592ea8bc7175ca99451589860cf202dd161248d006600c85150aae1da437485e30eaa016c0bb8bab2ef633ba02dc6e90bc61da428a875500b664ea3aad8fb1642225c9f68723a2c2179657092471615178e00c85150aae483c05085e316163274bbd8b9a8bc7483c05080190a2a15542ab86f10ed21ba43608673071a4864454876b0bca178c65b45e596b22cec5a694f12769178e37886730e460e3490c45158bc6145490785e5327a016e90786f10ed21b043398723248e48641c6805a8e47))))) (q (q (q (ReplayFast.packedGroup 6 0x3a5415283270126397c085803693ff1644366935d13fe33fa704c62b2b712b267568e73030257344e08e4493ff0dc456449ef8b2264fc2c8859504f60ca61068ea083b3076477b89ef03b218c431c862b065227fa68fc34932650ca668f832913de0ccc31c86cd0b220ab41d48369059a383c66d8d230e0219bc1c487e69a3f0ca468f8ebd05722fea68fc62b13de0764318863913ff163c2ca869d1d0e0d3c1a481ef04e10ca6704834931ee16542c7834f03de1afc31589ef0e9627fc31c86cd0b220ca41d4836924c60dbcb678d1ea4c73b144f7c1d91dee39dc93183a3075e07644f7927524ff3a84ca28ecaa4eb163c2c88bf717f617545f952638c6218e41d783a305453af60ec8e978c5618c4965454f8b1e164c35f854f07d53a266f785d51bf13a1e704858f0b22371cc5c8e0e9d073a0c216842b1dbd3a0ea368eec9c17382c77b4e7d8c8e1b6cb4593b49cef16442ca95769ce32a9c6d985451ba1382e75085b31db927fe2c785912e69269677b8ed10b323a3a251c16f02e648aa0ecc1d9327a1c9c93f83b10b0d07660ec993d06925624194c6390c5609c20ecc4a32ade5cb411b893724d264f41a495891d0e163c2c8936724c6106493f855d0e4e1c4c2ca82090ba618e4366862b0d7e0ea41da83af06d21d2c4d283291d3a3a6c74c8e7d1d2e39c474a804f02aa03b415c851b13b6076460083891a51276eb5d8c2883b30dbc1b98d1f03b24aca28dcce1182a0dbc64843298d7e18ac3a586cd0c720da42c78591009a0ca46688cd719c2305464886410db60b641b78e831d7a084428d43298d7e18ac3a5858f0b22276c7008e0b18d607d432186dd0651276e35f862b0e96276c36f86db18fd276e32086bf0c561d2c4ed81f50651276e366863906d2164470a8c7319fe0dbc75d82b907122fda194c04d0b1214fc35f862b0e96157433181f70e02276c19485b51da63b547448e7710ba0554076876b25664e0c94a49db85723002194c1f70d9a18e41b4832905722edc1b78b968653013475d83290a35269635f862b0e96163c2c88e0f13fe381466d8c7927be386469186df06de191c74a8ebd03ea146a251d93d0e4e18acc8e84a306a20b4ca7644a38d8a18c431b86cb0b22014c028805713f2128c28089a524ea276ac9fcdc503ee32e293fd9410c6264fc31c85910b2a08dc104927eb27f16442ca823704126504c9f9942b28b09fc75559438d9a16446fa8bf1199a07dc74b8389285e3462ca0d93d0c7218ac1a483a90746562413852b9846e1b142c785910d7e4d9c95c991cb27f64f41a495890e4e18e4315957f07620ed4138593d8b22163c304993b8c625c7ac9cc439326b08d44cf5933ab3209c24f7c6310c5627bac98c6390c560b34138591d8c6218ac3505915860a09d29b8d3710e313abe11582069d0b1b6c9994e499d0a3abc1788e48b22718c4315869cb2231b1435f872cb21f0e041e05905843e03ac15a59038a82351ab9ad7351c1563de2c7859131ed54b6118952d08725012c7dc6690cc62fdac7bcc6b0baa31ca634cc690b353b0633186671b1d146e75f8ec10e6a15742c48e750a7e03b40aa87450a36227426c975ab1eb3b9c73d856f1de563ce7478eb905e23952b96c58f0b22384e04380850c1938262c88e090bbe17547094e098b1e1644b968e08b1e31a3c75558ef88fa0faac67c5d73025629639684392641577e08595deb12f1b142c785910d7e1824115872d30cf10e4306585981ca05340bf81acb0af615c7d881871e2d615e0c19856ac1b49cc916960cb0af0634793583ba0b645342b4915aa2a7416c8a9857122995b0e31496c2b05338c472a817f1cf56006c008f4aa897512c3a2481d8c162074aa9577383725dcac02c6050c0e023ac00d05b02fe524c7f457e39f2a123c89d57df8daa63babe9d14f228612247cd57a380ea01e4297576d8cf6015c028844309455d6621e94ccae1b19c4c6756f38e2614dab67c5d519fd59a633f870b2f21589e218849eaa670dcc43347e186e64fac3f082f8aa5b0114b135509886201642798033082153be1bc874ca9d7014c02b850496c753ac5aa4b4596c615645a254eb82ee3402a43c2b904e551fe370919aa79713742719020a72b015cb3452d3962e0e3c57551478aa612ac8a352cd83424aba207c4cb089a103cc0252b1a3ee13f23eec66f0fb91a9e33986a69e6b05fc79a521187120b749089197065a0ab41b596cea4871fec3569040a43b110cbcb520f8aae2d1a906c2ad05411da637f876888a7006431b84532f45476e37c875ea3031c04c1d516d8b165f7a35bc8970e851ad63b9835e8d531ad435486af0d6e4602235c2670b5d118e235861908c5267e2c8858f0c1d207e02d88968d4f207c35386ad28fd1a9e90c86a7103d21de1c5955890df0e14c5a48678c861cfa41bc6fd2a591f761c4919703ee4b4c14447bf8c865b9230fc2410c3d1dfe00c8225040a08a418b47698cda48323a7c6f92aa91bae22883d28dd3151c32593828c3f1a1c93f45e386f645b228ac095006d130e3239242890b5b54c33874f0e7d115e04d81a4849f006416f97d3049d0f5e00c83172bc60c721b3c5d13066172a184c55d0aa1002e10c82b10fb21efc3bc800b03b508fe026929480db19fc92a4019803201b4585401980da0c2400c86bd259232ca036c30900da) (ReplayFast.packedGroup 6 0x3b4474180af1c4a39142a781550b1e164c01d87790f6a02acad88e308157153c0bf81b2800f39142a7815506663b44023858f0b2656141f58079011611c4ae085150eee01c43c0882909823b4c71488d102fe02acb3a80071c6e138caef8e628a2b00ec01e80390a2a3872722ce771d31390606d8ebd2b82024cb234e259d2a3b42057ced10236163c2c98e41015e3894ad88e2e9c4b3b4408d8e41015e1b1435f872f0a9e163c2c983eb08e238ac7148e250e2a15c42a48dae9c8318e431585910b2a39041108223043a085c7518e811d26096cad94e41841e16442ca8eb7042a082474f40af9c42153c75a8e83015e39042a780e500723b442c789b12cca3b6a720c54f1da205fc7208e52815f153c76880af1cb605fc7208e449cb73b440578e210a9e039401c8eb51d063a54b328eb0815f388436286bf0e5e3b4408d80af1cb639047274e5b9da21c546d7858f0b2615241f548d1a9263932057ce210a9e039401c86c50d7e1cbc75a8ed11d0605fc74a80af0e2a234495940af9daa088c2a7817f01ca3b44027858f0b260fac22a80ae9c433b8c2a749c7846e49a228ace212b76389208dced10b1e164c315811b0c6e63ba08dc54f1da23b842c78e5b1d063b74ac289b100f2271c7338eed1ca6046c7488e6a8237046c07f85149ccf271c72d8e969c7b2a6454f83f71515271e7688edd2b0a01e42c789b11cb6153c02389c70d961b1474885011dde3ba471e81831ccd3ba677481831c9d3bbe36286bf2b2a1ca46d14edda9265a147684e5b9cb63b4276bc42909824a4c28b4ecfad620ac274cc04f009a3a62733ce671dad3ad60aa81531d693af607695da9cd73bb47358eda98df16447678c6f03b2177c636459b88aa0faa2a7ce7b1da23af42cd96ab0d8a18c431b86cb0b1e164c1f589b108e213ec24f8edd1dce3bbc77a84870a9d166eb55857f1cb6166a75eced12d563b4472d8ebc98df16446378ece8b3718ac318869b261e3bdc2cd87f18fe236ba75ec6310c563af274bc6c50d7e3a5c39495789d97084c14095349d9305148ca48b9abba22e24eace0b13a93af634d930f2b513aee20f96bc9ccf3ba42718e669d5b564c6e38ea59dee63c47734e958b1e26c22a7c4dd0aca153a732c169026539868c588849aef1cb4318858f0c56164430499350d4131a636d864718d1166e7738ef50aca3bba2a7ced12d5614fc6b9854f0b350b6e6bb82da8b3718e4366862b1afa166c1b8836b19e20da41d682749aef35dc26e84e11cc135de76a84e71cc935d60ad96328b3718c42c7862b0b2235d46bb8d7d0c8e1b6c3a2889f10ae166c2e985d50bae1a6c9878dc69d23014c08585149d0f05a40e04e5f81ee070272dc58f0b265932720c1051c81392631b86cb0a793906ac2808b024138d60cb81c09c0b522c0544df18d8a1b2c02980570a01335e028940899a30ec4c8847f18b1e16446f847c98c5633420fcc149064e07e41a087c90fe1334635f874897e718c431c85910b2a562c9e8819b03320a9c10645158b2a164c02085148527089c149923a93ff0e04ac449f9852a57f23b9c0ed035d176619f98fd03b50ca636686bf04b60c64a3e41f9842a0c9c0fc41598d8a1afc73b815883b3175c2ea8dc682b30564395413983b23ae42ec8139064616442ca8773065127de349922110cd1dce09c838703b21dcc77b86310c72163c2c8815905460b0c4f786088bb327dc09c83870b2216542ec820d24fe2e9a2ecc1d902720e1c36286310c7218ac35f82a302b21cac34e85d8827304e465c49f783b227dc16689ee93ef0b342ecc59119ae163c66898cf19bd04e609c85d9074a3b2a4f7c6c50b1e164435f98a50e550a6e14d8e908bb317644f7839713ed27be09c89ef07022c0a4f7c5d913f227bc1cb8391165d27e62ec89f78ee627e24f7c2eb0c7218c42ec919102720dac2c7862b13de27dc4fc839713fe56240ac9487054a58ac069981717061b749ed9281114639c43a28bb78c86191c70249ff83b21b1435f99130e56604a4fcc6310c720a8c0ac8ec893ef1dcc2ec49ef8bb204e40ec89ef05d627dc3b9981293ef18c4315869d318256240ac983093df0bac36286310c7218ac35f872d0e565174ac48159290e392415283a7275a58aa3b9c1d90d8a18ac35f85d325861cac74345d9a32204e41b589ef0b1e2fcc60086db0c8e0e041bb8b97176e1dcc16b813906d60d6a14dc3271cb505662c885950456082209cc9ef13ee27e475d81d90d9a1afc0ac8e5f02720c640d093fa827304e45cb83971605056609c81d91d5a1b342c785910b2a1afc025832702923a54104820d053646fc8e0820f045638d475283171d8603844a18c6b31ee1764159413983b216442ca82eb02723a5410491c10112049caee413983b23ab4175858f0b2a0c9c72f810b027202240ac81ef1c8104e60d0813893f327e44f786cd1c1227fc9ae8e479c1e31fc61483711499383e707837306da34a2707cad506de29e24ffcc01172e0dcc51c49f993de076436686bf062e27fc4fc4bf78c6218e4c4c49f98d7e0764366831703ae07a472391910b1e164415682b9059a2fcc6008bfb24ea191cc7d89f893ff16448e086310c72014449482b9054927e6a85971693ef16447048e1513de2fdc4ff859103b23ab44fb89f90c6218e431585950b260ae413882752382)) (q (ReplayFast.packedGroup 6 0x244c46a9285040e24ec00d4939922623549428e6700fe020449c860c9277448c14390a29207244c46a92851376399c4e2801d13e617544f2401d91aa502c489401b91aa006c03d88f5003a03547c3801f00fe23d448988d5250a081c00d807b003a035446e8043008a3db47b48f5704fe0bcc1788f731f020ebc7bb48e38dba24ea46ac8e312260e6c1ca89bb120623d446a49039266240c46e890b12dd238e489839b11c524ee1b7986092730114023807f010226bc32c86110b55247631d847a80431b74c29401d9226007401082ad00820114745401db1b6007400d817c9217190c444c3892dc9008646e8e6711ea242c0108889123a0e544ad897b06de1f74c3a89f0911349bc48586430042237447a893911120e6c46a48898c860e1c36e96e50cd223d400f807f072a08144a583350dee2224a958cff0ba65d5249cc38711ea2484b72839512fd0086afc80810e160084b1e8415125b1a14a9b490b921624cc9378940921724cc73389fb126623d449186690d0a1d9c1c3839512c6260c3f393a113e91f9e38087e691bb242c32a894525be2372485ce67127623d44858655128a007c03f80810e161c141038939127e184498b892c924f195447a89270ba6175cbaa891892670e148c18e43070a010c0228e63062a24ca731d84300fa01fc1a94e43870a01f4022807f05d6390c7318e8120e60bc41a990ca9d03390c1758e929cc7390c175838500fa010c03f8e8d1fa5390e4898705070a1b843a586290ec11f7611e87dc938b271472149cd83ee1da2033c0671f1a3e3c2438f8a938b177c2eb89f0922719544e648cf8cf654da32ac91328fe398c4e2893f070a1974ae5824512fe19541b688ce8cab3a54489947f1cc60e1432e95cb048a25fc1c6865513ca399c6e386410c6a08eca0d82ad138a24fc339898d110e1bbc37c87fb27de27ca731c9131cc60de432e8e80938b610c489c91313893a4e03e807f1d1b3a4c1a98e8c9d27010c02282ed05de3eea746c043008a41bc1798fc8931b0b64a40495186de1a9a489c8f512263a344c689509c57174c911498d8082011412283772ac925467498e9512a20e3c0bb88e292a33a4c735898d1c5624cc36e89bb249e254274ac8f512253a4e47a89131d1b25bc4dd86430d4e230e1b888c28d4f0e343534e8b86ee09ba741c5410972453273fc6fb1cfd26ee73389ba9d030914ae546a7847a1a9a73fc5550ead39de1c694309cd7010c022801906ea463a733c65325f1399692f8e4f8eda614a71cc04325ad38ce00c939e937f199434949af808a011c71948f591ea26fc02280471c6626ba715c5471185335e36d933e91eb38ac66b88f506d64bac4e24e2b912e4584715895125b626ec43b8e4e937f26fc7158e391cc725bc05089509cb7190caaa4e53a2c23912727ce3912dd39367a7913908b64542725cd8d230a5c32722c5572e19390e2ed89de9c831b5417982f126e138e61bb8cd69c6f190c3a148f5870a23d2719c6e3278538be021804525b138ae9a189cc9c53154cb9b4e25819e5adca9c4a058e1a51da4a0c96312820cd45024e23873258f2710c09101ba3814c654e1d882614126bbc4550aa1335e15c941a8cab1b9c32a48f584821974ae548ed91ea15644764b65878a01c440b949507f116662cc96712f3527e611584330b8618324e0cecf0361234614082b085671a3c21582b2905347fca0f82048f77038cb35408ba8ba00641864069b2362b42033c067225612248934067891e122c892402b80ce1eec06d802b1382001c1ea862b2c560664b8e984c80571eec06d948f000e0f54315971d00561b3435f87bb0b1e20a412e831b00ce036c2c8806903820ecc0cc95dd059a27bc3048c6f1c72038c772406990521eec033816900ea022c36686bf00821b142c880b1245605c47329315059a0b6c4f780692b262d92414c0670f76036c36286310c6e1b342c886bf11a220a40cc80d313f20704925816902664c5424f49f9800e0f54315971c80571eec033802b020a058436686bf1052048c468825d07660c5a015c0670f7600ac41489c1876a2346ae28e3301c63a9a015d5bb00ce1eec06d863900560ec41da88a6905301042ca859319ad1eee3dd8e3080cf019c73d47bb81d23b9a0d9c1610381019eae081b301da3af4130805105263afc74d806704ba3a2c4e094611c99019e07681b31d7a0a4c74d80510082024c91580ff00ce1eec7488e6329a220a41938ec707523aca414c067065653422a7c3c507f11456bc6812a836703ac755411b8442088c10e85151d4502be20e92648157108493240079da25aac768858f0b26593400340698d8a1afc6bb4007815e001c0348eed042e39dc74e4069800e02bc0d980070156085c08d80af0a9e20a474d857100d120a673b80ae8a2b18e43158e7f322a5662035d18b2b8501a603580691cee390c7118e8d2b320bacb2940ab8236001c0358069015e153cadb8e530156566417583051d86060428a94991c5d166e07a89f88a2b02bc00381b38156097473b8ea88237001c05795bb015739dc7464007815e5d340038e251daa38842a78ed102363b7c0768eed0b1e164cae88e4f007652ac3da83eb08e202ac71540079c423b442c785930b363b4408d854f1c82046c74180af1c4a001c0d985152e9a392a28ad74d1c9a121c72841b38236) (q (ReplayFast.packedGroup 6 0x21e4428803d007e17544df8e7d055a14fc44748cda376191c2cf8851136a620446685d513fa62048b096f513ae23fcbbb9229133523fec40803f000e23fca5d899a91ff152424089ba919b62048dd86470b3e210443c8851007a00fc73e918f0a7e0dac46689fd0572223a466c36b2376198c34982ad111e234c1b9837112864fb44c3488f90b64584920888f070e07c41de83b9054215fc0df834f00a23b4a0ecc991136a54c450186470b3e210444e885110b623fc49e88cd123e257493b85d331aa07624bec03d00760dbcc0748cdb10223347518dc691ff54c450186470b3e210444e92eb2a62280c47f897d06e2233247fd3b3072623fa8cac4b908c5463e32392eb257a167a8c2c65f088e1524a328f5688d300e401f84688b3f00f401f86db0b3d460e1939452a303082c106808d006a104a00dc01b2bbd128e00d84a2a2cb006c95c512b80366012229c01b08a5449e00d9394a24b006c92950a38036530a352c01b0d4941be00d98cc9f1f006cc5f4f8d80365eba7c5c01b307d3e1e00d986a9f03006c8d54f7780365c4a7b9c01b2f493db600d97789ed3006cb9d4e178036385a7abc01b2ec53bbe00d96a49ddb006c91e47e380361f8a774c01b251d3b9600d96be9dc7006caad4ed980363b62770c01b28f53b7e00d93489dbb006c9b44edb8036459276ac01b26353b4e00d92b69da3006c94e487b803621ea767c01b2519113e00d844e9d8f006c91a4ec3803648ca75fc01b23bd3af600d91d2806f006c01b408f8036023a75dc01903360e9c1d683ab2656462474b83150d920b8c9fe872b02d208c430286531d76008c0be4ebb803601cc07b85792a053ace0fb8eb29d6f09d4123824502f92e8e5d1838f071a323275ac6db257d3ace3b4922d2fd922062c586df05ae22020dbc1b725b93ac6af0874a9d53052409540af809e02ba03ec42900f9260e4c1822492b705a44ad4599843a1662471c2d911c53a9e0278eba83f308540fc423f807a08fa289c6410a25065636b81949ccf46447334945ad562512481c4ad12051eee02487ba9c6b056c71a42c185825dca751c6dd2a653a7e36a95469d3b0e248c049fb8dae27ea08cc1450231153e20d854e86f70b7c1bd40478862011a30fc3990c3d3a6e33295d69d330374c654e9780324f2274ac01927710c5e00c8316863b006418e431980320c62376c0190dd93a4e0cc95629d1b0064a4d42ff8d7e1b0435e82fe82c7058c0b287309d170b341bb97089d0300649ba4e6b84825caa733c65d30bd398e01a97269c871b64b754e418e0249f271cc0192a21225636e88949c5f1b5ca834a078de25c124fdc6f12e0d27d636c96ec93e700fc9c049f18c8a5dfa4f6c01b087208d494e49e9ac0e15a49544119820204622d1c0190b4502be07680ae93cb051408084e707f256aa03ec56500f9186e1b8933086b31dac8bb82d929f6186c1ac481f903e4cf2468c21326c223424efc05700a6132c4ef49e38a8e4cf24efc7090a01271602b805309965aba4ddd325088e4a2432f91e6935f4d3425396cd2979260e8e0897f8be262524bdc1652b8e25ec384852e92f70594a58431b80320c6a4bbd2a70a2d25be5a78b4d12d3142c5ab49638ca2555a4afc01b2369256e925853487f31e3440a80bd00260fe24acc6410c86333a4abc14f05e20cf21eec3c508360f724a5c03901ba1dd24a2c165086a14dc29787250e3e1c9cb3382ff299e1334b3943e588aa0f0c1f2494181ca03b47a3493f82160684434493b810e0214308493980361b1c394969d046e4eba499c6d50dba3122045c1650115249e00d97bb29ed248e32086f50a1654a2490c6f50a1654f248cc66710aa1fd42569398922f210c95586f7066a0bdc19685d3240d240e21e8667092123d610a832706830d0446ed5e90261235615c941f054247f4b5a48c39fa605fc79d437b80320dec18b487d8cbe091c0588272905f006c36486cf29d6614401b47e783424dba32ac03d288d184e00c82e3063917ceb7a948e878f052c096424b897212b4679420784960a8a060c65d04de09d40e581ee8103006c047928f046a1caa03fc64d0bf65b1203ec15109c2145c417888480f70a1ca7480110181011e279805900661052022c3252b8501062f9869a803f18a431a82768037011430988c3008a006c19980410c261954975889d112e210c8d3804726ca01ec00f93a112d1007e02280410c264bac44b91a7008e2274421801b066601fc47a801f040a1b6c8cb86f7124e1c6203dc8f51232465c4ac4047840e23d4490919712bd011646e896e8037006c0228e3880870f1c8cb404191ba006c0238041278a25da020c01b0caa23d403e807b0086010400f8045008e01fc0408903278a27b41c088d5040a255c18a887d055a0e2419983492e06278cbaa86690fce277a489d19724f645a2481c01b11ea011c9e2891691bb39ac00d46138c26235646a801a8c27006c4998047278a184c16689fa8c27006c30982ad11ab0e04a0d4613926627a4346807f0102081c309893311ea248c3348655140e006c00f807f1cd6260c1028963047a0e24baa92ed13e9081e717801a803b24ec7ce401b9226237449988f5008601144dd88d5250a24e410389030036248c48c8643003a24843798fed1c8241fa103c045008e16b4b7885aa803724e400f807f11ea) (ReplayFast.packedGroup 6 0x392e16c8e4a82db06d40b64f0581ea023a76ed03b21ae15c486947e585ba1bf43f293da9d6703cc07a83be9cfb0e34a794e4f847a4eda725c2d7190d390602a822b011d38be06793629b0f062c0c28fae9287068c0cc83bc9223244478f903d03163eaa488c94303022442674d4c7229d338e5f684ad178d328625c84ab15212a0655a8a81095a2a325b9c57d0a5d2d761a49513062a022c9fe4b3d871e28aa577cf391fa205fc821424b849633a42598ce29407033c2e349eb93d627f41fb8cbb071637624fecca10716361a4f5ccc7071637d24ebc70913ad27868268f272c6a3d9a4efcf951d323d1a4edc5690ace452a4ebd7c10e51270e578838f15ad26f64de8d19199a0e245f849bd937a2ebc1c78c86937b0e341c58b9e937326b458249b587162bba4d6c38d07122c6a4d3c20b1d7e1c1c2fb8f910b91266e2ab9432932b08f4bb7499396ba155c2aa8b3c932300cc01a82e8931f0234044852e931719c43af97ed10b21bf465e498799220b5c614497d8e1232124bcc95f077d224e457876f112525d636e836f1b6925b61b6898c92bb06d40dc912a929f41c486482f11f95250e79a8fca927b0e3444a4931837e06f4498912b0a521a92498c1bf037a44acaae492f89965f62416d37b0bb61aac416435d847a0e341ae445388a2114a44cc57711321d0a48dc7052d4d136637a9213108650a42da84d90e2d21060c08f2686fb0e4c1be459d8dae2104421859d0e32075c199831692233eac0c28f0a921f0cd437b871a92130814114822b0e551536a9793cd06f246dc6de854d1212091432e947f06fe399c4868cb91b9e0e1cba48bdd05ae0cd437b8e4103ae371433b8e2f1b9524361c8975c92134f34c218c4c86630cc427385b8920f406422d8f1891ff3c5c22d8fe491fb08c411b831a91ef0e2447148ef9c9e636221bc2432d1d0f3621b83cd07d123ae4ed838b071e2e1a3eac0e104320a0c15891c30fa923a61208b7291c308cc117826e91b70c5c1708204919b0404aea48cb864a06c49518ea88f8f155c725435986de0d6228ac58f0dc61b42159c6592d8902ee11082b28023084c3e3878b0176003c0088514916f0c9409848b3891602fa196c38d28990aae383833306a20d3c19681f10ba2172c15582a301ea3af2447c7070bda2196371872a90b71bf466a48598cd6476a428c1572be1213606381b9034920d632786a09037462cb1845c18b824702409c1b9036a023a3f0c44507a5167e01c803d007e00ec7dc8f0508e23ed217cc37728fe0dac01e803b0702270c3f088bf125e1b744099383113a1f7c2cf82f89027191c321897531ae25e23f0d47f0702270c1b587e1116e1b74bd485a48fc351fc1c089c3007a00ec40989310dba1f82409c2d905ba24aa2f4c64328b263622d2c6dd12f9167e16b89488a3b00e401f919488d341fc83b85b320c11196382872c86f717ec3cd430d8baa018a0ecc09502f9058e329930322564b3a032c039007e10f432284ad08c9018eaa9922d24510006a9889c3137a0764000806331a2272a031c063120e26d401f800724de46ec38288f70dc61ca439585290a420d249e98417061a23c401d89951222253c1fb81f71f79018e03188f7120e180437189b5007e001c9378065082e1c1493786e30ba6190c0b1837b11e20fdc475437b807e001c045803d007e00ec7db85a51fb50c36083973c82c7502c1ca83870e0a46ec9ff872d06660eac2c1853f061a23840b188da861b00ec4868909121e1b7416b836f2895058e16b93f280cb1c14937830c80c7018c38298d100ca058c2fd88fc861b1484bdf92f7027d0196382806502c7496c4f04065b1a223f432686790d35018e4f598d713f900064de81d9000226b44ca80630c06180423486e3007e001c01d88ef116664ac295871d1da6031cb40830d1fb9018e4de81d9000226b44ca8061137223bc4a7817712da21dc454876b2d1a1e6c49840618bf657d2000c1d9000226b202fc52106f500064a789b5137a167c1fb866b0df248a445688610b6a174c455882b0fea1564b0684690dc6076401d87550002017c481898b11664ddca2f8fe102c644ec34790b91dbe244202fc55d00be018403280630bd2246c409884d0f6a20d428e832b11fa06c40dd8397209500064de89b507ee19ac37c9229115a21842da85d309020764000805f00ca018c01c868d10be193496185e9239221947a287872b6a02ec7c9451d80c2019428e84ea8eab0e3c759459f934e11a629089df0a421c24371872d0e52180476e858683b307644de437b8e12550a0ecc1d906f611a4324859f108222744d3940f12621ba446044698c92167c42c881b10a2216c4da875508d263e4aa9853f0a8e174c447852b0a5222cc35289b8911f1cc42c483b50d46232a3aac94f0eaa2654bbd88ee8eab244436d86490b3e26d437f885110b600f433781f710a616e41f78995119e26e21bdd53113850766a9881d913861d544c5837b0c8e167c428854910b626d4488888f13725b8c4a7488fadea269c4478589094223ba447c8b30a5614a43528ecf0ba64c7caa9899486f72304323859f1082227436d874506d615241b8938312620d244da8039122225b474b837b129e4cac8e081f70782097479447558c8e167c420889d136a23343aa91bb1326223c4c7987111d1223e323859f1082)))) (q (q (ReplayFast.packedGroup 6 0x18b401798e29f8711fc21a84489ea705249764f1b83424f62224c47f005e11249e0491d854e171c48e4209a382082418d4f079e363f0c0c381831e0d3bfe77f8f529f873cbc0bf8fc2a66318ac31b8476a63710d4b8e531784863d5a98aceed0631402637a86f70de632f27e6cc170972307a7becf7d21f243bc80489e51f994be636a937aa5ef5c44b1652ed864e0042973c17f14f53d760258f5c879710d41e550cd811a4332970c07900ea14ca96cc2e106354b5e04380830a6548d621c8611219b022429950b7883a10ac85b50c984c64b9a84ac16b06a542265088a0d06de288a788c181030a3c42843c36d06e6323a7d6c6592ad13ea65218ab706de29ba7d2cad114ea0dbc5254fa18dba634a78dd0331e363e92298c1530a6109de315863904ed3e7e12a82650c793cde315863904e93c76b4980b49e2718b49ee4f09810a4d3a781c6292fe932867848ca11e3a3c0c0c88fac9e133c240c2818103123c4a784cf370306061c7844f1d831e5d3c7914ca19e3a5d3c7d44acb8d1a2b2a540cfa11f3d29ee3468a81194212cc53d4acbab3e2b2a134c431082d095e12b8268847f0bc411f4eff82fe060c77f402381fa008a09ec13d03493c6e0c68f1a9c03162c2c68e009d8319947605053999612cc6544fff9ffe4324195908698cb18b4bc74c638d1a31942ef8c62a09f48d46d74fef82be04f27b1d0531ec6123c8274e118c8655147d34dffb1d638446ff4fa78dba219a495c961129216944954f0d807600fc01c8f0c9e435924a4e92d69dfb3bf47904f5d809e3d727cfcfef1f3e05247d343138d1a18241895011841e082c10b45e1882a6392189c3130bc2429418992d89dfb03ac77e4f219dfa03bc0738f20a003129c21892ec96e305ac117835296db4b845b885db16d93fe67fc90cd20220c9c84a4ff9a11240041918ff8a1130c941959088a5c3177cc8052958b264b82069c0ed0096051cb359660812703c4049929501a53d6e0258f5aa5db1a14225c4a5094e112c20a50bb81d603b485d4efb81d63bea95bd2b71df53e860a68fa0a5bb051cbfb81aca56f03bc95b43138442086410f831320d94b6eb248035039259e2859c0910212560c3d95031a16640c296cc31320cd4b5e2ca86d086270c4c10b50b3884610ac85950678436088c83352cb85e2460a7adc04d00923d6a961c055044e023a7a8c0e301da3d42674c66928c5276e4ed8ce8a51f088c9474eef9dde4bfa816c0e901da3c9a34cc6991b5d3fbe0a7814d028a3fba813d027205937f675586d08bc3179c2f085dd1bf93c160288f04a06342ec21390b09ee326d45d34f6183d20d1418a433f864e0cfa796cf2d22a2108489d4f2d885610748a2479381ba03a47b847858f261e643c387852c6212b4b3a4efd9dfa03940768f2c9dfb3c6c07490308d2f1a5c7b080dd1e353be677e92c301d2038c77c52c39e4203747b14efd81ca03b406f8efc9f43054c0a38fa0a57f0144078808e9df751cca388f708d33176cbf2469781ca037c77d4535887214d230ac6990c2a1a5a95ec56f217927de32186d513ed4ae617082e31dda3da41e94f9182923e8a5dfc21f177e05247c84ce38d065e425dfd41705612ee63468bb919c62efa95bc0e11ec54aa602b842f011d4a9e8a8856f22b94a8e0a681aca52701549494f5d80923d7294ec0e101ce3be2702ce052c614a56b5380d482bb057409e52939dda00dc0e4831c8157013c055528f885a5722946c3c9006d4a1e32c927f8dc6463293ec23d0d6949d63ce852f09aa2212845c88528a25282841c43109e6057c29a508182d258fa814c04f009a40a210bd083042e0884109908a842f420c84082172149420e10a8223043e420a81cd08d0426429a813c2170446409a816d02d042a40e2148c1c9052141ae17782f320d501a60348a76a4c7088cbcc5253844e0812095c21b064a57b43f587ed0f3a1ef4ae9812aa47b307462b838d171501160a28325008a57a419e523b9f6e292291acdc7097212cc69a4011850200424f2c48f13c944d60a488f49007107424389e488bf123c401445d88be11747a584591e85117622d845d2269117e8978f4708be4532919cf75091242e27c9d7d30916121c7c9522d8436087c8344acf81422b3a915c3d508c5481e36a850b31a51d8e36486c3070662843b151ff826a05b28f0c2df23c229aa8fbc609086647dcab451e18d9247841c38764a3cf1b24361872b0c02180c04751e194aa0e2c55351df86920eea8edc6fb14ad3ebe2948faea3a7282c1c48a0e8dd71bac01b51c3a0b6064479351b58a42161a449c8931c89220644088a888c3191442a881908c24d4c34851ab848246562c786590c7920de8d3916105ba0e2c41b518f80325f5a8c5d3f7248d41de31d8635250d200e06e89e487f70f144018809296a0fea08ec14902020bbc08e482388b2108c07484c1104a208c404878123c2585a838c2230076053ca55425384a6098c14b5043807656fa81ec5f7011d3f6e238948e82770404acb410d821a04ea7e8c1690a5d3ef639a97e09f73089411588da80c7533434780629f6f2c5419a8dc69f6b15cc9a286909f5f14ac76f989c9c5f1a24717420983a208227d5c38914c9264698a899108293e460a781531f3d3ce6810832521b53cd616c82dd18293c7e193967a9e171bf437c86fb1979) (q (ReplayFast.packedGroup 6 0x1dce2b78772a957110cba3849ea16f42dc3dc5495a91e34caa43c4390e3a14caa3bd0bd090e42e2a39c6c527ed51c68a794b72189506ea0d8c652fe14ebe8108feb21b63e6c89090c52142051419293ae91a764645ac465ba6fe10d432d97ac917f234c45d80a1117d337e10f804497472e8ca388d270712337aa38cba317fd487e90d921f137d506e63282730c6a127a9ccc5930b2218dc31898e2a6b75ac40d84ab78c5218bc151445f956e190c22f510581fa5252854d0a9220a1a3c87c52e7844a08341708316a5c3586c17481d304e14a4656d89b515b143be37d898c856707ac1594f7da9f21a5222fcab914622adc53789511485073e01681cf114d00a6b0e802884f310e4ab4860880cf0d241e040299fde019c014409388724a42014c27900521614296406781263df4049806725ae523a049d26f00ce1c1404993a104d2117c598cf93167509e69a5863300ce502c22f8395012a5a440be402980520eb4a05845f12b60eb43b286c70ece18cc8774029a5c200a422f806712b615f404a8f6302fa111cb484029a5c24d2c319862900ce502c1d380f702d2117c0e0857d08ee2cc4b5a94a5046200a413c4b31a5c205a403380f708be0704937934b0c6615f4a058705075618a423b93a10e26000422a82692686573c59852e1b022019a598cf5d0a521574965872b1e5a4fbc80086e316620fa4107941a9f273e4cbf197d288bf019c22f839b297e588cada81a4a53b0e6c1df5235a46a51cc7d85235830651c28ddd40b0a5945c668b836d18bd117ec68845ea123038c40150019e5a3e5489d9019229e42f407089e496633e4cb9f85dd81c603bc7ba40d7a90e4e62033c06716624f62033c5dd01ae019c7bec5490a593d8e1ca837724f13c7e35e87648bbb035c2ee80671e3e3d566998a169e3f05a497385328bbb019ca5f85dd0736588c96b97c69a6b078495b4d33b0ae5ed22eec06708bf06ec29640d796624f649d0806716624d0c06b91c70d8a1a1480092d722e10a562f385dd16f1035e0338b3101ae1a3414a93a104d248d49b2845e9427161450940d7a7422cc4033868d246a34d4598934300ce4b5c06b852d0aba1a349d09235219a4b8413481690afa023c9b792cb22ba10d40c68d329e231d943b386c731550a5614a9341241134d60fa8a169a6745749b7845f08ba3e4c4118d351a66176c89c4f0f81ce03a485e479381ce1e4a598c067297e14b496b839b2c4606ec577cfef2f8d230e461904483eb51dc8e8406780ce0d240fa445f9e5a40647a38fe52276453c22f8f9483eb019c00c81f50e0a4e8434683150e5608c421c81ed0c19282e0bf81011e3e3caa432cf1902fe3e8a34bc21b042a41820fac38100cf07d4a05839b07520e941ca934b00ce537c31a87050d2e55920fad34b00ce537c21a81f510ca0f040b5852f0a9252f2432d34b00ce537ca0583a307360e549a586350c521c1413986978af25d14a52886484eb4a7434b41f58c6618a40fa908108f507d62be94bc80cf1c149ad940b072a52748dd827531a20eb478d83a915024e848df83a528fe166c9378269070e14fc5988ef90aa2282c2ae8f6303621edc41380671e2206140c084ad1eaa5864787406780ce3be47ae8f7d15de12b4b35848716722c1c0fa90909ec74d947b1549d886a4e8cbd697530dc64a524f0d05513c24172a4dc18503023c5a9add40b04ea49bc1d697112ea61614a30427584ea46ec937940b07364d64a4d853f072a51fc9a58631274209a41c38705166251fc5058539293a51dc3938721099e0f04a51935aa93b3e4c7b1549ba81649bc8dd839b072a09d4b88975328fe51842958a0b30ae6002a4cc14d028e3e8a13ad40b269618d431483a704e943be2be853ca1d705340a98fc896632cc456f8af5163e2d2432288e29efb43bc7be841b21d55256ac3808ea91708cc84a5487a032426c19390d29773092c11e8bb8a8f7457477d91d12596579c81152e7886a11fa509d2e730ae284aa3bd36f02fe4b2aa39c1891fa551c60c79044a89b51341dd546da91e099c9e18e12a8c70ddc9adc38126b55186973845d30ae29f2a2cc17f1e61004681a8f6728523fcc008902ea8a70b9401b544d84c20efaa25c09506ca05f2a23d05528673d1c0bf8fe4a5cf416c7a5914d25ce3fa2a14d03b1fe60c9c817541b80523b4aa0bc68f225d196e23f865b26fe11f422283e8a8131a3c7ce53f78cbe096431e53ef828a053c80145b38b66431a916d22d2071282e5068a11141e288c4858a0aa53b03ac94e53df8cbe09d29eec14702a6400a811d0231ffa1a3c80c45b3a10a16cc85c53db8d1e448a95bc65f048609ca77dcefb256d4f26474822504e54e6685e909b21a640649cc8f94a78341847e09097211a3fec9dcc2f100894ebe0708010a73303840a48010a72b0cac19390cea707404c7fd832320054e0612e9786a6eb0d2418b537185de433a14ac2952411020607c80809427288c5098e8314314dbe7988f4f0d1e3d1a9b4d095077d4b2e7e28fed0d1e3f9281bcff31f6240ec81792cb20493fc61d789ee83f340cc7f88f65205640dc14081f8a6cf0064183872aa2bb4534861868f22b94d9659d84ad16654d8ea1b90c6a6c31a342c8858f30ce3a929a9d47f0aa14d26b438ab6a68b3d1c8598f94a5db03d404051d1a3a240d28b8d17101a2) (ReplayFast.packedGroup 6 0x135414fc29f23a1195689d91450d1e42e22a7c5dd0f1d0c4e811854f027e042432a91d12cbe10c48f584d520464b2c44287a3028a00ec20c83b108e2012c90186bd0d921c3cb2a826726ee0c6c18990010bba499232ac147027e11c402584d5282e00fcb0e8267259622143d1879d0caa03ac7aa8775043241fa3bacbb90ee9153e0848789027e4dbc811845509aa26a4b2f8431086a58740cc92cb0f263e4c44290010a9e1e8c347878d2c623dd24d4d36f204613548e88efd028e587496581f51de661623c4d02309aa585474391d11dfa587496581f52985042609f935302123f843c4819713f11e267f084f302123d0c7c984550e1226a4965936f0f12431c7ba84f321723c3c7c996310f16065c8389163214d1e267ce9631296e1e227f0cfe120c60422858c88507f21e8a831c7090a0a1b041d8872a9fc3408c09f81091e861c244d492cb0a4e149426a805728e20514025803b1fc242f48638f750916177421588850f461e349329631041e57ec9b74fe1828a012c22a803b1f3a0384a63888526de1e8c7aa933122a13e76a048f949e87149c07981990381042608491d087f7013c3bb8071100e205c1fd421d843a088c10b831f20c5153e7a7914522723e742a780910f2202f25b2cf4f1fda60f47ce44699e8605fc7ee43fb878a52d41fe42399fc205fc7a24109821213cc09f87091352149c29284d526a63cb4965814d007651c422a829f08e211bca0b8239217a51dc86390b901da15a41fd976a84731154a3880eb047245448a28569090e4e7211cc4551e5a0884347913b009e2d941e287750eee12047c98811100e08e495f83fd2f3608bc1148468853f3cb4965814d00764dbc77e81f521620a7c85e94770ad242da858d151228a15a4b10429f84421a3c14f913a8213474438489a92596408c0a3804b09aa22143d181090caa4d9a2ccc5992161195685e90c701da10ac32a826720d14d9e084902309aa1c244d492cb110a1e743d881471dfa07d40d790bd0ad251c2084d02309aa04fc38489a9259622143ce87b10f4600ec0a380eb0212408c0258f5522a24d4c998c471227259ac10c826720fd3d56110868f0156499489d8427282e11c4b204109828e4dbc0fa81089de71ec43d9879d0f02584c0964c5f828e06b25dcd66b084e45424d4d36728b91f2695d84a683a7586c17481d303a24adca6e85cf0d1513e627c82a088932c242ab8b1a849737ec68b8c5f0ffe37ca09fc68d027e3a94b96800707aa4cc43e48ef322fa523cb0e89a928c104fe09f8449049610e4b2e424b827e092cb0a8a13ada2523a125c449027e092c34696d32eca05949bf917d2da2284a4fcc0f71d0d21a643483be889304fc12596151d0e474412594e122b904fe22494850e42149c125813e88932ee4a428727077e1c84a3f85270e12149412584d51352070407b80f30116132c22489f908ba3d547a594bd1f3152168ae8bb928fe1c2412589a9077e578ca4254e1a8e2158c5a74f559fd2221480f4bb9874e1c2412584cb011652143908bb91ea952168ae91d12596060c50b547b9442289450880a1141d234e4698a16a897037c0d752e78daa488a4f4c0ed13d13cd69e992e6930f3cd44c349b5871226d29edc67b2b1922ce07188b2916f051c45b49bb8a9226ea9dcc6432df9252e024894a92af086c4ab53af828a5382833c21f20cd3d861c08f60a69b058472f51f184225b1a222c4452fe53e8633d934c8567180c159401b80a2006a468c04d11a1002e01e800a9f1b05948f840bb81de02ea2ecc21b0bb13e2e3878f8c9edb00647b64a7b80323e2a50aca25142a28642ab8fa08893112453d534986c60efa953c79d110947ae1c0945ca34733fc2ea8d1c9f4328545118a191f4228328ccd3db2229458e392865a97731b44a51944a94f7528ca0c817c93f347acba994190af1196e293813e8497092c04c824b0762092c0b5865b2da614dcad7841922ba4b2c8e8803b029a060c54d915d0ade4af4953913b01d6088414f465b84961c9c8ae92cb23a2060c125872723a2457490296d128e218b42b198c726910a7e02793e684734afcada8267053e08e21e6c70922c61cac30183cd0cb51336ba289b1099a14124f0d3a32c821412125c24b033223d60d183be8f1f3f9483c90d3222a4ee480c42b189660ac2372d3af1c8251c2158c48b137a3e22125d46b2c3a1a3426a836b099645f490281772da25c44316843b0562523cc0880872c2a1c4c38498c7077e0e1c0d0839715021414209888f049645744fc88f48497466474d8e710d1a1b944fc80d704962ee4a4242b1a2fa5b4490283cb0c5a132c0b8961d0f1e27843a482b10d7a065c0b495ad0a092786a30816909425b4c8ae478fa40a18ec31684cb0a4a149c4e28f7704e607848d1808e8dcb51ec8ae465b93621412158d4f3056111fe6d786e51b650ac613a865b08fe587469989e114f64d1205fc0e1017e1e3c158481b9e963fa47cc881b203d23d686c901f11ea427a40dc81b1109458e38486c122c61412a79c1a1077d53b68578ffd064a429aa74c6370c621292a68c4310825533e1b284a30da1531ea5e8884a98722143ce87b1254552f63cf94b78f025f12697c56f14f636142a38d2ea96340d47b380e1002151ee8e8947b0ac651c2a0bd139282e42d29a2d3dd268952367b3948d1e4d))) (q (ReplayFast.packedGroup 6 0x27246e182d90aae168437c98950b562f6a306d1790659092e1258bee8b974ab41c69041250222c442c885b065916ae1c6832d22f241022cbc3770702165c26685270ca6229455385ab0d4617ec7008d0713a231346a3912b0c961ba4981987b112e35c4c058bdc8b7b00b4c1b45ab8a4e13344e886a30b43194c2fd912b01665c7ca6f86352bde09ca2cfc8f71471165ea3f8dd08ac3005c1b58507154235046238d011b5a595c32586e916aa1a9c4508bd70ede5dec6c68d6a899b0ddc1c084cd0a9e005c1b58d01188e1b746da8cb28a9f51fc00b8dc8899b005c6e54443877e031c4af40238c8e238a00bc023002e1a341d783b313de163c2c8868d1cf6604c77386990ad23bd21e6c8651fe50c4e1e68fc8857b1904a95429593fa33ca00bc385002d0a3e02892ec84a7172c70e41d38ade50ca09fc6430d4d028e1928fc8802f04fcbea8023027e005c05183af074a3acc22196b901360af4344828f093e195c27891270626149c37640a3802e04fc8be921d0046120429f840f09ee129c130961d29be015c27984f1099a165c26a802307660e9422a8ef9075e2a0405180090d1a096c1e5859f01262d3c8de81d30ac210ac14a856f27821df481287c323e1005e09f844300464cb424083a507660ebc34684d50f924ea4b92925104c258740bb819f15020f2c049825b04a63cb48de847f0ac240b42a7856f1fe64144a149027002d153e2a79036879714942938ed4827f008c1d9813f04c258742a894610796481209fc023027e49c401183af07660e9409f8eb3033e0ae4be3456f8ad23fac0bf8f4c8ac3415480c8ff9128250cc96e454fa1d606b42b48feb0f6a436c8a1907122bd0ac6c1d82b120aa158c8a742b18ac215bc82e413f827e10d4011826129be111c86440a38146523209fc023074a0ecc26a82b1034a5b44b0e82610a7e153c13d813f169e12cc59d454f80460ecc1d2954d034a0dac2a78b4916962b7c71b889722c2491c584454f80460ecc1d2954d034a58741308507169e0e04259944714290ac6158802289db190cb4f8e3688eb1b8429b42b182be014c76a4279936a0e3c56d402380463a9434680232d561afc315859104f21c4c49b84392e5a39042c786312a5a55bca5986c50c721b342ca85932c3a49544938f811d0e09cc1df8e9100560e8413d8eab1d7263cc5df427f85e241a211fd30104fe0a0c7b7413f9fca277c7309018821310748584023827e008c08481692da61c243908f8d0e4e10e4a3f85511e86132c2239419047e3a1c18985790cbe21f4a5293d6847f1c24a3f84cb2832528c4e294f70aa20e9c3b287130a7e13540cb81b90a0a39048f3808f08ea26c4150820f0b3e1b942a780d7056208fc9f7865b1f4504de8538ffd1f8a01148574023827e1a340848023026e10e4b0a96d32eca523c7ed82670112057c32b85af04b2184435e86c130c6537225ed2b9281904de09f81370212008cb69816b077e0d8c346843901121844387815f2eca195c25e84cb088e14142dd847b0b425ee225ec023021210e434696d301121844bb2815f0cae1c3c901844702e205d42dd94651ed10a7e54b8a9314d20284529402380460a7c084872729e50ff61e2841b07f911d68c7961a88df087c81c429f82121c843848439027e1a3414f846f0aa22784265853b0e8e0964a3696a90a0911be09f829f0212008c29384390d1a16ac0d2847508de51ac1cb89c5097a02cc04744bd8bf21a2c9fb44758b5604fc14f8efb08de11d4238809502121c9cb0e8a810e421c2438984390a7e1a3426a84812752129c27686d12946099c417859f0b5e0744306820f047f3d6c06b823f0cb622143d187a72cd649944009137097a156a11fcfa3200640547fa8ffb084608fa235c5bd0d15028e05181ac853f04fc14f9352879b05fc799429f82121c9c011961d08aa135423581090872149c39380232c3a0f3414f87210b56069407e83631c822194384871309aa480c2658ebd041e17e4209929505d6196c0bf8a0b1e65196e7e491351f8116ae084872711ea008a27cd4591f890a7e09f802302124d4c22a87272c3a135414f846b9f623c9c7f983bf298e068c7b3429f9dfa2a0426a83bf0346028c14f934507f715a40d743cd88862b047c783cd29be23d425240c383a22422051c7b10f661e743c080a32cea3bcc7af40a39e2e221478c402380464d4c09f402382121c8429387090872008c08487210cb6042438487210146025418940a38e12042439085f9018610e41fd8313099a00bc05194df094a0d921fdc70902121c8404d831280470c4c04a80228187042439080c30cae04fc238846a81870424390865b02121c8421c85ed01861c24189802f06cb104c90140238626026c0114313a94605f41b294f68187042430187210a4e1c2421c8f8f294601cc07e80c302fa0d94493429f84ea3d348598f9a83a72d9482f4109821204fc09bc3850aa10426084831307f604fc14f868d304e04dc277815f2f86420c23783d308ea13d4029817702ea067c49f8267094e55342d586ed29ee3bb427c81d287f70c4c63a92cb053e27e48e8814d007604240af97c32106115426a853708322d3c8e894710ad2538c85e9151225e44ec77d822107f50a7e3ba8313021251c48418c7509aa065c22a829e8eeb0c4c084908318ea51c422a96151d0e) (q (ReplayFast.packedGroup 6 0x1c9c1da86a302d206e429a834f224e0d241da947f07621c94393871f02ee3ea46d690a926c2366ca7290231b07139c87a49dd9baa37e46648bed1b061d546df4955a1f242a487990671efd14d60cd85348cab03847a9453582d206e432a91f912aa274c29a84390c0e3e3a4e9c67b058a2664b1386a492ab05dc4aa852c933318b4319869a92ab19540cc98d512ba015c4e9895513ba26644b9838b0ab23e1232ad1bb228a195416281b90332263c837465582ee1954296513b80320c647b6c6c90e5519567e8947f02d2524cbd1865502e205d47b683b921d20ae44de4f6d9f520c6498a8f6d21031b3c97f4f898ab233cc3538bc69ae71e4c684891d8ab233ca3c9c9fd1b6a156465d4655a27605dc1d981991aea19547e8898f210210c40cc8d75094236b48af915d151a472c2a88643123a537cbca8792923b4a1c6b94793a9be4dbc48e87931f1135ce1b581a7014a064c1c087af188a4f8a32ad4b908623e4c6b98d83204651c42738654a2c737e46ea85591b05457ea388df91b063454664838b1f09429636086c70e553e2610589bd215e404c7c490cf1ea6425a836c5c724b93a267448df4a0cf12246c14223a1d244247e990cb201e4ba41118044843b419c10e906d043242928a8d199215d451621c8fd0a27751fc29651358c5a18cc223974a9d97024476550eb842a087c84250b783963a32859c4332be6390210ec22104392d7e5af8dcca16335b42858d62a06f40dc69c50839a06142c67c50599882142c62449db93b64162831d1ab04824df24edc9db20c541664ed90588bff17fc2fe808ea0ff127cb6584a6a0e33c0cb8f5063a0ba159482a50378a16350a819c3251d5138160488e049f3b28547ce947f169e40ae0bb847e9f3b3e7450a96d895530914c6f4a8d951a2ae21a6ce71069a33ea546caa90ab22a327ced02702e205d47ab97111f3a0b840ea81e325265d3418b4f9d942a3ea4ac88f9d2205409e50a8b4e9d03177c74046d78dae177c332981928ea22b419988552a2a0eda800d47f08fd3ea67d491711f520dc41b98c1e9ff30dc409f4ff1830e41127f0c3710d4d2ace55c8a59292e28c48c58ab29f832ad46fd4fbfa31211fa7ced23515352ad66fb8df30efa17546f64831ad0e36c222fc45f15690fb61b7813e87d70fb41f5808d10613e3636e8f7185b21ad27aacf5515453d9606f81011eb30bbc8fa4f558a162a627a1c38d25353cbe2a28b589e53470c0c281891e953c8e91a905b03023fa2515d1d31456648c5124eff8df61bf452b4e619cc22dfa77ec36d19ed383e7078c2906e231fa601d08718053bce2a28bda9db715146e44eb3a7aa2924566836f14e53aae04398bc9cc32c541c58b28937326e44d68279165d38067b88ada9b77640c6e84d9382ae4a3a6afcbd90a162f3a622c6db0dba31126aed3fd0d92462269dc2cd00cd2f4e7078a4c8407080c1524a77b252357a417ca77105e2b423adc75b16592efe36a943a977334945fe928319b92d9636b8718946f28dcc448bb4959f1fe4421890f19c11b7e37d86fd1975187636f861c952f369c549c50b1b9d29a62a18d52942b157c8a949c983ca01fa3aec44d262e27221a6c6170eb90d2e1a6834a9417090c01b49ff844249922afc55f13fd0f5e0f183d693ff41742b691568abf157c2b1905893f336cc30b8cfb0eba36c24efc64b12a127263299244897b006426584bc936702846e549a98c5a196a4cdc7f130252506600929f1a5123d647a8dc6927f155c9de8e44924f3fac7a6817f20b9242616e86b491eb29cc5678a5e912b3bfc7b2485f9e523efc0bf902a90b76414075935a905f646c56a47ff9bf234540508cc8895735742558d928f1f3d641408fc08f1319dc3ba477d999637cc8c58bee8eeb1334c84475d8d4e2f423a7c67d305912a633d84a88ac3158481980e71e45158607580e51e5d133621c86a288ef19442664365a8fe11dcc9d836488ef0ddc23b454f85ba332223bc3650c6249541b285252b0a18dc31581390e9e11dc1c085610a9d1d3e29283651fe215441c089c50eba16542c98f810b22005c6df81390d7e1c24395874f2e5a3a1a3aec34f12be02cc76d474f9fe21b2c31c862b0d7e1c2439583bf0ba627fc1c38273127e14141f794688e8f4a043ae42c580a2015c25342bf857e0b14047436586ca27141e546e9a242412c2b491148dcb15149f546e18dba310a34cc67d018a507a32dc6330d41184668b8bef2506332a2d5d1612491168632897d08b2f4f6c3169200899b537c350434b8696023a1b2c4cd0a0651ac99687090a4a55349d08579259a0d92266c377070251fc2d085510b2e1c24266808b0a4e14941b585ab0cb6184454d8d3b188633ec4d586171b52622c374912b0b1661ec44b930317a2602c6b246118cb6149438485ab28fe1544c458653114a51fc2a885d30e4e61ec30885451fd2436437086e517121a645e946e5871a1a9c44a864b18551b8660d8cfd0d330bc4c61465b8a4a1c242d58653114a51fc2a885271b62351468289c91b764c1cc45912b0c9261ec9818bdb1ade0e3411e899a8b571b8c42f93a3252a5d4a2d0c4cd0b2e0e04293836b0b5616843514611947e29ac54f87ff1459168632888a5263e17ec2d089ab132e26cc4db86710aae191c36d874e8b571944452931f28fe36c46258d051ade) (ReplayFast.packedGroup 6 0xa8c02d84990f2653f467d8019109621346da854f198e5d84c7685d528be36a2425d42d13d51e4e67d86bb8dc236d4656454f8cca190c36f93930f26555224cc9bd09320d346ec8d191bf22fc46668df50e060b7411e8669208207dc3fd886107020cc4873434d8dbe0d3468a854f17d912664de8dad0c861264c2a8d188933190c36f885f10964e4c45486dd22ee307c5c691971815117e7098ebd094d0aae0dc80c514610a8e22f82a306923ea41558df91bee34541dbccc918ba1b746da42ab86923ea434183b71bf6345c66586df0cca4ab41c593b70d7608ec95582aa876f36cc1db85ed272e5dec9c59286876f199436f864306923ea424c93932aaa5dec6b942a388be1a0c3838ce300b625cc7d482b90482507c00c83b70546031439781b5040240f24b9c05b13ba25cc6fc8df71a2a33246f586db1b6925ce22f8db100b627744f589731b6527ae36d8da892e7199436f86430e0e338c433884d2726555444f85d31ae621549c88fcf08163e02426c6650dbe190c9c988672aaa35cc44f8855137e0ab4c0144998dba1b6c62c445f93fa26f424c83491f52117c4f54499937a1c1c02d89dd109a0dac7d480190e5e3ee40ea8499043b0dc468a8d1912e6321c68986db043a493a426cdad069a37ec68b8bef1996217c727434d937a0d3442649fd9baa375c6ec8d091ff22f7a4f5cdf91a2a2fb48778c5c93bb1c1c371951e93931aa491c498b8daa553ca2247898f121a824c3c2d924f9016e02d852c92ab465c666491da09643a40c181871fb23d0404c944c9083062c42049118e060b7444148958df61be46e9460d871a1834443454f8a9e520242fc66528811ace0a381b0876f0dac7d48349076d184679d8ff12205172e19691791e85158638f83be8a6b4a044518e3680b7634402d42639cf239440bf8e2c84a35f3c8bc835c83f313e481a40cba46a3c8c881405b81960b3454d853501961334bd191af12be0f041c0805b072e263c0658535099a5e8c8d7895f07820e4ca3f8653114a082c1b5852f028658740d18f1b070e1c4c0b88ed904a25c447ab81c313925d140fc84472d2507e6418948f0ac2225442f81f91e0e084c14089c084a3194c452853f0aa214e498f82510b9627246228cfb284622a430b933304c62f7c5f885591315172e17484cf0d45098e5e38e851b0109466fd8bef1a2e472c2e540cb80b60e4c1cb853501965e8c1d283a9070e51fc389859b1e3627ac308961d2276462418a843902220b8412e825f04a207b49908ee10d66098c6c38f2503023c52359c2eb0d6518467d486108d6741148658f8327ba037c0d887b50fde0d0c10a821b2126089483940cb80b60e4c1cb83870a6a032c39386b30781213671b889722c2212c6d946b386d651fc359484ba436556437d8cba8197016c0d180cb0a6a212c1e0816b069e46bc89384a6909751fc02d839707260e1c1b586b3870218466d6845f8932117c32186ad0d665f244c3445f89320d346d6864308bd12663088dfa88bf1d0c44b9161234e0d6c68c8d152ab2321a065c0cb02ca05ac0af805b07260e5c1c3947f0a6a068c1e0836b0702117c24c87070e561b4c42594711b59212e8e5916308ae190c8e892cb0306366c9998f8917e1087629f8f568197016c1c980cb074651fc1a48fa9069e05740d191af224e25548b190231b06366a065c0cb00b60e5c29a81a307823bec1c0945d150212644478707235e263c2979127083210d47ae85c90b9e47f4a37821d0ef21ed40d891d11b5912665408efb202209a44ee8f5d2596474401d81b11e5a499a131ca8d23960dc422b40cba59a016e02d82cd01961c9c02d947f04c614d40af944d02ca0eec24c97f906ee0e0422f89bd242d126629a849888af342448e8d1884c7032c29a805b08721c74390828f0279032ea3f89fd0196212c4e9816b214a63b2065c9fd00b614d4b92947f2732098c0b5871f0e4a0d2451883af051e033c0658431109a539422b484d82de55b4a17844f210200da22bc9bd14b1098e0bb89fd2732016c29a972528fe098c0af8165034a5fe44de8457109a3efc18a879b02220b8412e825f04a23b844888ab2909b117c52c8911093612747cf4457937a51fc1308381242e117a131c9fd00b614d4b92947f1fde115c0d297f9109a26f44c7852f2926449c21a826314b23efc98a86cf1ddd29667d490e7200a43842738d9a84c709841c0826308be5ec452c49fd8a6a016c7f78499857262da02dc53500b61c9c1df405b8a6a5c944fe816b0e3e1c941a78349077a28c424c80c72732257c893843501320ef4a3f80cb019e1a8c1b5972502ee05c422689bd08be4a1c52c94ab0a7e632429c805b1b592966b1585511e7928c60ae81a4893314d44fe815d034a02dc22b83bd0d460dac392871f02d65c94a3f817702e23b6451891af0a5e5f1c21a849894631a8ca3f8551106245746d649fd8a6a0efa4f5cab9146229649418a6e80b70b544de849f0dd61a041708fc1188a190c71b9351112e34645d7805b190d126622397852d26632429c84992e5e09a224cc2d51b5a4e4437582e10932342468c8d1319e60c3467f44999b5612646eb8dfb1bda0c346c244998e723b04622864310ce1ad49a8889f113a18944fe89eb0fea21847a984990d6235cc74485b49ea71634441975b0df2376229ac52d0a6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6ec5dc9283124a0e042c046b197961bec90c88a922ee0b749418a3706b5179e1cb83870bce64843588397070e179c68086fb070e0e5c2f39921243222a43b581bb0c8633bc2ac86bb1a0654745df818920b91aee2c887070692500c447808b19fa3fac975818f27691ac637d8387243222a43b5891b1a01179e37d82dd06e20874c56448586e2087424294810dba2e42287ccb70a1e320a2c0c01928064e1c033852b1da9143e37d8cb3043b0dc4321921b0d4e22a43b59356814f087435d80a70a1e374468281bb01420e2c6ca855920920e0487381850302062479f8fd7223a55d42a4962b0349143e2878d070a1e373c6e586d506e206ec433889f113a225c42a8843234e22546b8942d0b01143e2878d031a021b540dd85910c86199467785592452547445688a906d621543b586d730a6151c67e8ce52a1a25c431a91848a1f028416e83710716371caac95711151029e35d821d014e374468280a10716365463d97ed06da5a62053c6bb043a1ac4683821d0d761ac46e78dcb0daa0dc40dd8867113e227444b881910aa210c8d391971ae231344e589cf121e0bdc2c085110a1e174c2f380a71a8e4c944dd86c10d8e4e32053c6430a8e10f42568d9108ce029c9fc46b1922e246491488a90ed6246c75986b092373a8c60d491999de245e1b889331b69220663d8bfd0efb0db430646bb996e087465c8c8319660dc432186650d76156464e46bbaa3a32d22c0cdcf1b7a1bd42ef85130b0215246a346b18df624cc67786710ab255543218d008c3b3b541df421d843a1aac358861d0d76374468288811add1aee0dd877d0d7522566da86e1a32e2f7235dc6e10d7622261b9884b86e2306a35dc6b10d561aec67e8d0719de191c33885592aa91aee35c86ab098e06ec6da8d711b9631346de86430cce219c9928889113e22746a38bdd10321f7c2a384ad13e20ae470883bf0666279a30eccb7193a32e46418cb30ce215641b88e5a843b1aec10e861d111e0d24370461d83761df4381861d112a34a439b884a912b1c0c30e8dd1110315641c59120843b06ec3be821c90bf1b6c67e421d8d761c1c0dd85910dc2217c10e836b06e60dc41dd8c292bc628c4b7085592b6a249a10ec21d1a0e311438186710ab255543238cfc843b311439a870305ba36d46e58867043a2274a1a8c6a843b31146da8643043a162c6de485f988a21346778db51ae1212e3818d291a3a212c613461d9b3233dc61e8d8907160b741b6861c909b0dcc1b88c18909722049144793871620dc48e88971c6d1aee38381bb193a1aec6708cd9191e259c37d86650ab248a489088ad11560e3442a882b174a4e3c3418959069a3f3c7b98c9a8d771aec3bec38123bd1aee370877d0d7632ca3bec37118051b8638386e3272e17b47ef888f270e4e2c11792da8d773114433889722c248a465c40639536016e031805b279a1aea36fd73322fd1aee03198b10d76016c03186df1b5e33eca5f98b506d636b45e88cad254236aa36fd47f00b51aeea4480628cd747648e48fa080b7018cc58805a873f0b5c48b405b82ee016a190d7830642136202dc06300b636bc67d8dad1b3636c41b886d510ce227c4308daf0dea36b4a448dab0cc6176c0fd85b51aca0fbc496405b873e018c02d93fe8c2f5ccc348439f80c63ea43358db118861b8472586bb073e246c9428daf1b5a36ac43386630c2e227235dcdad0dc2219c44e839b31a24a146d786bb0c2e36aa35dc6690cc62faa335c7350e72345a30bc8430db2176c17b84d919751266340974284a30e3412844578d921cb20acc1593135018e0318a9a876f0e4c9d98e8b059a0ddca1783bd07721b240da82c9039a4c341a9437b8dba207a1aed0ff201e1384883406382ee018a1a6c6451231018e8008062861b19ec9369191070a53c4c4790b724b1092e4ae897880c733ec6d88db300c60c341c3835d112a0d3423f839704950d76186838706e2016c36f847f28061b841bd430d80c6016c186835d08fe0edca01847e876f0b0c33e83490e620efc0cc982a86f736d4bde848486bb0dc435d434d8dc20dc430b848527260b643358c5a861b0dc44fc424b86e2092c5cf8db50db60dec5f4424b86e2185c353406380b6018c1868dfb1a320dc41258df5072e37e46fd8643070e2fc4b72835d18c237bc6668bf12e82465a125c3971bf637e43218d1906e20e1c5f896e518c20d746f7824b1b5e1b541a6886686bb4bac1a6c897234e2552186ccfb1b620dc4031839706990a8e1c6981506b9018e031847e8497006438393a4843b1b747de40639b6608741a48fa905460c346eb8df71a2e332c6f9824b0cca0e2c9db854f0c4a472c6c28063057242b2186c21d0dbe0d247d482a30932153cc27830d08ae345460f86432d2d0c3618683b68a9f0d3c0678e2f076a28c2186c6e10a9d087615187931f52087468c83711bf5087610e8dd71bee345c6658df310ee22b4430830d2ef650b46c298f91bd90c3655a97570ef908761b88d151a1233fc10e977b285a33cc1868d12843b0dc467f8c8706d626f479a8baf03aa462cbab821c8f270a8c3c98dd71bf637dc68b8ccb1be61c0c332838b05ba4edca40862517de0ae4bbd91cb1b0a018c85647939b660a8c24c87931a2a33246da86dd0db63174a168dea8f271e4c42f85d305461264425884c90bf) (ReplayFast.packedGroup 6 0x5a04b61927f2e32011cc70820b1eb600d4017801903de543c031804303f6006495686d30b0a161c0ff971931c200ccaf58047150214a406396812d8649fc98381b7027a0e1c06d853f0e26000439c848106d60e941ad901115821fe43fe9281014a1eb44588193036237443d887b50f6e377c3af883b0ef21f6c441855b20620ad42729022880b1a0420285f72f2907fe22681bb0d021c1cbc884a50b0e127c0638ed3081617e4b0481ff1f01080610085f92e8507ee02198db03f5217e36a871683f7010c0fd87938cf65c7a2a7c1bb0b0e0b140db912b13a507ee0fd8dcb03f6018c021854f1a0d1b861c08ed500cd153ebbd8cb90376153c9d68d468a9f151c1b88e37112e469c37041fb808607ec6808da12ef61bec1b88cb305ba62b21ebc38d123107ee02181fb00c6010c67c854f0d721e4c1b583d72ef6217a1ebc91b30a6226c29f93252e2225c476c86cf0d8e0f5c7c0485f8df6225c8b086d724351e4ebbd86b90df61b5cbe6454f8a9e1b7442f8c1b0b1e24b22a7c1bb275a1bec3c9836b06e6226c44b916124360e1c1dd91df112a300c2a788ea9137278c67248958e0e06ec1dd83bd32560d443928a310a520a3a3c9c6fb2f9a5dec36bcc83071e2eaa0fdc0630dae06ec0fd46d78df65dec73e821c8d731b54681465b8cc6176cbc585b503e20fbc712448592da311a155c21d090a0b646284043808662c402182ab00c518364a98d7a865f19f432982413136507cb1598a704e50aae1978d05065e3744306832f05562254197860d0556196c2f346ab9826028463d46a9ae1e373232dd87106d61aa465b460d865e37441978d050d72196c2f38a770dae1d6421e86fb0ab20cb445698a90c1a0db435580a111025f2c703460d8ab21bec19688a922ee22b421e860c8eb32e940508bfc8c1b18348cb98a90d57304cbe58cce8cb71ae40dd86ab070e196c6be8be51aa6330c21e82dd0eb20dac1b68d3b18a91d6682087fb3152635c6ed465b8d560e1c0dd865b06d60db43ac879303760b3425d80671b861d545ca47939a76304a3acc36b1a7630f232dcd6f2fda22a48bb8bdb232e32da197c65b065e06ecc3882ab06d6161429f8d0719f233bc2ac848d1a05196e32d86b983764eb232dc32f1a0e196c67285471a062eac64186d5103d196e67c865b19dd1aae0dd97251dc606dc2948ecf0d4a591497e465b9756320c3aa886719fd0cbe197865b1b4e0aac36b465b865e1aac16181390ca6196cb7d46ab85560dc40dd85850a7e14442ac848d196a1aa61c596992fd91446c968d6c891b5c34198c76d28890aae33e81bb313e0e5c1a882ab2e4a44aca78432f86622f3c19881bb275a369c1b8838d1ac634e43258547087a1444354832f24850cc6198848d17ba06ec9d68bc50ce215641b88bbb0c9654745ec448d866206ec5e28bdd275a0dc45dd854710ce245c2ac8b9b17aa39f416e83f710b2443c87988a9074660bc355934686630cc40dd93ad091a1e4c6a38dcf19721b541c48510891b1d646b8407f8ca25d7c99284470a92134423e857f2e8a01fc12e98e886630dc40dd93ad10ce0cc435c823d0e6a32e46e28d470e060e248cb81f70c96123235cc3710df60e342ac97ed0c1a22a48bb919720825e8435c86ad2472325c60283f706924d1a198cd7106e20e3433986fb047a35a464e81f724161fec940886111620cc419648678cee17c4a78479386e215648c94759847a0dc437d8673071a5f3c3ac88a9112e45dc44d4687979a2f240508b988a230dc42a389c88a1f14fc2bf404380c6010cc6881bb22ce0e6cc95868725ae2bba053cbd5232e32c2021c0a70086369a26cc6430daa176c379886713ee227c44e886110aa210cbc585b50d225e0c38b821307e612dc0ab877a8087029c6d280a7008633e46cf8da10df20dc4655838b0a1d07ee1b886430d4e2f3c3c98caa814f029c6e880630086029c6e58d07123a37141b884d90a22227c43081fb1b9d14461b888670daa373a26cc6431d821cd46c789a31342365c37f86d50bb627dc39f889f113a218442a884309b25e2c2da86912f061c5c16c82dd042a0fd407785112be1247648e8d7092b343cc87884e1200d24766e281bb122e0dc41fb8139197224743b4885d0ed65a349758c4d125a36f248ec1f717ba0e5c8888323065643440ae9016814f018c02180a7123925563678436923b34146b78559123a25541b596e119aa4a0c5fa49559ade48a445491770ab233541c5919722420e5c5fa492d870207b45ae4925b24e362a053c0630086029c67f8cef0ab224761fb81bb122e450a053c043014e018a48cc38b17411e4e1cb8792814f029c6b581bb122e15646598dbf07160fdc3aa98af221d245e1348586814f0dc40dd80a70ab248a482e88a90ed638dc29f81830b0658747f540a783760dc437d80a7072e1e4c64e40a786e2190c3538b9907160872021c043014d2256a038de4814f369c6d280a71b411b5ec9b8da28d7735440508c94814f33e4655838b0dfa029a358cdb5193d010e02180628bcf645c6ca450f8c86199490d939311521ab4ab840a786e25a6490d40438a1e37442878d070a1e029c65c85e706e20e5c0218dcb1b9e2f7432186d53121010e1a4888f17ba010c6de45e7814e143c65c8397189a372c4858bdc8a1f029c1cb83870a1e179c68286b10142)) (q (ReplayFast.packedGroup 6 0x1d0467041d38db233b46949169113a210c0e942a39ac2386c3af8d270c963dc2145c28b26760a2c151813f108205dc155977b07fe368448d85452ef6614c321889719f20dc441b86a717390aae2aa84371dea52ea151c28b027e4cec6e58841152e15746e78e711ba22744bef89711b890a2e145813f108211340bb82a3283a0aac1f68c53183a028460443ed87da1bc4226941d081625b45e7440b82ee33e21f6c44d283a05dc6868be32e4225b2155c55d0a5a0e1415590591892102c1f685431855102e2058c2287db1554c738c2a85571554155850b21fa0db41f6854319c90fb6680850b0aaa639c67242ab8df6340c4b68bd8854721040bb828b027e5dec26e84050546314c62a8c1d247a1bc415542a38b4e1bc415183ec880b151420243ed9a163acc1288be085470a8c6a98bbd07da339a151c60106da02841518b9c8c031b6417ac2f51a1d169e6e38d0d1bca0fb45f144dd886e2102254cc2518f62e4c1b8825088c72204692428b851605dc09f88410aba14b454b838508c63132242c5431a8d118e683836d1b96351c25c90f6851705dc09f977b1c1e21041458de71236315c6f18d1117ce190c4c3428b9c1e0a2c6948e1b18fe300416c850b0db22b3cbf3428b851630a421fcc7d18622e5c4898c14851715149f586dd113a225c42191a705160b64bf38bff0a16243c5d3428b8dba349c28581d3921e324209fc28b302e51fc21f828b03a65dec0bb83ff027e0dcc1b88c1c87ff31545f289d91a1e25b44b88dde827f5dec0bb83ff18a2307409f8b8a87ff05dcbbd88410a8a4fac44b91a707fe1b742318bad1b6a2e72231c6430a8a4fac44b916102ee1a9c9238c84887f51fc42081d302ee5dec21bc437087e111651b837306e22e1a21fcef317b617a45eb44378df610fc18484371096312a21fc545189625b468244378612312c37d85e9090a3402184c6fb0aaa19cc3ab88a90ed625b49f58d0485171e4c14542f9a18a428486d8f9b0caa4082145d47f03a621040bb977b05160be462a8c51183a3fe45c542f982ee1bec2aa82f9172a309c95685ca85f315542ae854505f24f541b898d911de305c7e688ad115e1b6c40c88550ede3084a8d85770cb2174c0c2922b24fd0be637d85e9184609445c8428b83a605dcbbd828b05f2343c5f2928319850be60e9884105165dec2a283730dba4fac44b91a706125dec17c43ff97c239dc6854309906e39dc5ce42f982ee339c17acbad103e3212145d77b108205dc24086fb0aaa0be41ff866531b222b445788190fa221543b7840506120db451b8ceb1302261425c86452a360bd42bb85730ba6088415781a9030a14243bc846708c61e2c312843f07aa300c05e9287071e0a2c8d181f109310c2642081772ef60be420286fb0aaa0ffc18490f9097233ac4c68bc2880b150c6a243ff9a422fe416c85ca861321040bb977b05f21554c6c88ad115222bc42a91770ede0c2416c804706b50c26332977b02ee33ac5da84b90c8a323c1c78fb50746448217cc5550df615141b986dd27d623bc44b9161234e1d5c3108673277e2ec2174c6e30c024dda13fc4dd09ce402a0e9d47f03a5084613f90a683a7113442081d304220ace0288057095108462ae9817027215443ae41d382ee1014bbd8841121625cc159820b12aa21040bb977b061225cc15986e3121605c409c853903a625e41748f8107c2111402e83ff099e204c4ed41d382ee1014bbd88410612157473889730566082c371890b02720be41088f81086e1b240e94211889a0f84ab3825704ce537a0e9c5392ef60acc10586e32b22197c0b8871331924a542d3961b05d2105440993c308e24adc0e99719288e276c77483a5209640a481790251e4e40ec8288fb101d21074191821125e10c26bbd890b10820c248bd89290d8e25cc32c85a686130c2442044058e0e1014340979112e224a6420855d1b761544ac898ed1252454c8d7949492531b040dc8fd11271242e4c48a091402251c494890b12d525e612181e5282125568bd89551ead25ce2ae8e7112ce341c6e88c4d17ba242c65c49718cbe113434091e304865c547c049679c322edc6918e1918f22fec47b8cda8c3b18746df4953ae421d5a496d48f25ae161a48ec6d93091246e36a86dd18a52466b15831f18c9245e36a985291d70ddcbfd489b83023faa1e8c3d12c59225605a81fe908305dc00047fd8d065e523d6c683054d1d7e63e86dd1c3518766398ea31c29020ea478083027917e6074973e8a9f517469944e5aa62018a205c0a1181d0006031953100010b16256846083f702846034043894e10cc4cc400183f6341402198db00865dec00042038492080a0ffd88d1082230a0dbcf4b2206062c7f44001800207ec3548dd0818f37fc7064047a5322502000c0630376010c03182c503f607fc0db93ad0b0e14a400080470e3a1c8411a82310dc22644253962b2835011e042854f069e161c29493ad036e523ca4982c50c3a068c162813d008e3b541e04047874a07d46e4400180c6010c2c38529275a06dc16281ff1da6031cb8c84f70c6a198402380010e3a1c843708990808f0d2438f872513210006031804303f6161c29482c51da6031c0db813d00021cac377804705960f02023c38706d61b84956835b250222c490c8dd08003018c02181ff0b0e14a41628ed3018e) (q (ReplayFast.packedGroup 6 0x142c2ed913d29824552184c1a902b2210418498d106760d3221bc5d32eea071a1a6d8b1188d0cee2a98545240e3122184c13f108215140d48159291230dc1cd98b1281630e41848c3a835306a46d28159027e06a46b1884106760e6c1a698b1197e1b9444e88431b8e1b74a1f890e869b4a146cf83730cce12cc70885db1b450ceec688158835305641a681a931a2522419d98b11b910cee4208dcd0db2142c9bd8dc2835321040ac834d02ee1b9444e88a10ede210c41587df113e21841b986dd0a8a0e6c2a998b128164a1421b8dc70dea142c2b985750e36243c6df84af096a06a419d83f70ed213a4275804d09923aa43d1892b24c910de94288550a8a154c333864309664ee4c69869531462264284850d044206ac6e082ad10c21fd41fb8769086e125c02681f10f1602dc14087790542247a21bc8610fea0fdc3b48491092e1104b00434d827e35bc0ac813f0dba2104372889d10860d341cd98b1281610da1a6c8410736502c94286e5113a210c36e85451ada142c48797df1945056609f884102b20d3461a8c5518ae15142ab853502ee30741b8848d18a613746288963189e49cc45491770ed6147226ecc55183a0dc462b854509ba38da29ac159069a30b41a6815918aa210462b864b02ee30741b8950109bb225c41b8c08869b05646258159027e21042a28c33069a48a4454876b09ba05dc42589330e8113760bb8545245222a43b593b522ee1374623851d06e2635c610451d8e821ab460d8c4522ea17ecc4a8e7c89bb151442585e8869b31340acc13f02b20d3426e88411afa379c6f28e451156210c6f286d916be243c66144dd827e05641a681771b4e2104372889722c214742ab84dc8a3b183467844dd8ce2254a231c6a91a090d3609f884108c60d340ac8d6f1b9a1b6491488ab1086142c4878cb68953150c3e344639ba20d360ac813f10821b741b9834d0df61554372889d112e210c8b091a724521d5c310817708c6142c48793bf1901118e67a8db5194d10de6e3850b121e32921a6c84102b21b9444e88430dba373c285890f1971056609f88410aba05dc2318159086e461c687834d10ce377c3be8be50cfa0b0c1cb89d93046092ca78434d86da0b6409f8d7d108215748c38de1069a377c92f88a922ee330c1c5835a869b19c416c836d09522f946f0870719861a0c43b88ad2e5e0d346a944a9871a1d1c82044a38ba64ee221bc13f1082118c0bb8159086e1b9444b91610ce2155c3ab86fd195510de1b986dd0d6233c2125c6050495056609f884102ee118c25185550df612a4682877d086e13740ac865130122f6a0acc8410aaa1bec3be84a30a3a05645e1451d82b215545fa860b0fea22b4023885889bb25fc5ed44379b92210426e98d9115a215443087f5096619c42aa8dc3086e0fdca668769072e125c30c81f1016e483434a44dd89ba2102276d8d9115e1dbc45688550fea206433885550a861474a8d89f112064c146c88d8d084e013c11080e10a1a4fe226ec70731b222b42aa84370d060d34b978d44895304fc420817708c6128c6b74159872e056426e44a386e61b9444b916124521b746778db51939118e6d38dd102ee383c42084630952128a26ec2cd072e19f4945989b2df658bc48c44a98a8a219c6e282cd09523ad4c6b8dbc8953227c43098792aa5128e231884102ee383c6838dcb0aa61b742a286670c8612ccc6984ed113238444e589cf0952142428682210356128a254cdcb17ba190c11e8f8c894709ec9fc4463827e35c21dbc393048a0ddc47582cd076e637c1dc81b5099a0d3cafd443f8a8a1232202c5d3038d0fb69ea8c2317220fb460743ff8daa190cbef8c0d171e33fc11e837112110aae6e38c1117260aac61243eda32e49eca22413fb1b604fa184c50b2fbd0bd61b98eb306da28dc8438d25123a33fa159c6d9121d0aae1b88535232d0a8e37886d51cc90a2e3279808827f0a2c33d813f03a70b3441a413f83a60a2c33d813f10820b34bbd82a32eda16842e982ab05660ffc48d8c410a8a4fac44e88971086469c17a86f10e2e357c4b6908285eb343473b8be28567647c2ae852d2eda155415990591dd649644b89591033219ac7f3905704b2060487e42b38aaa1bec7d083ef2eda0acc28586d90e2e3bac448875d10c214fc4b8887f06122f52159c5550df6118c2a2830917b10aae251923e85475dec420844d02ee10141598ed924b208ec15182ab18aa307491e891b0c350aae15586f10db20bd416c836d12da2f945de864b0d690bd636c840505ea339a155cd0d1bca35444ef8be2854711341598ed924b2090c7c081772ef60b3433d86fb0aaa0a8c25482ab087e2e542e5832d0d5a0fb221fc5550cf61b541b883ed232649ccb8a8b8e8557155437d8c27170e1b5433983ed0ead0a8e2aa86fb089a0acc76c9259047605dcbbd82cd0ca619ec15186d905560fb43ab867308171d645da43ed9156210c61781c685571b649f5889d10864bec0e342a388c60dcc9f5889722c2469c3ab8673277e2eca0e9c28b061a0a2c09f884102ee383c0e9976d0272157492c991f0a5a2a5c4b881990cd6096481f41d382ee383cbbd81d31bce315c6aa8d1117ce246c325898683a721040bb8e0f2ef604e492c840503a630a421f8c7e83a708ec151850b0db2074c16c835f0ff24a0442188a3121e) (ReplayFast.packedGroup 6 0x3e4c05696f52b7a3b6429d855b04b251c423582f889bf0fb42c2853f027e0efc0d080a72b222a0415a81a307820dac1cb839309aa137c008cefb002202b42e591d089bf3bec084d0551f6241447b38ff31f2604221f6c3c106d60efc1cb8393014e04fca3581a10b2e11fc39980171db602b626f83ec814f02b40538197033b0b341df40a7859a029a0b6c4fd02da1682053c0ad014e04fc0ce83be8a0306e40da8ebd0d45029e16680a6896b141438497c308f511de7ec8f41031643a2197c6871751029e05683bf027e0ee428080a725fa06d42668536850f08fc8579085050e3dd2053c0ad027e13f4ac8816d0ebe06ec25080a73022154419783b3036d0cbe056813f09fa56440b6875f03760664053855109420cbc25a8654814f0b340bb80ad027e13f4ac8816d0ebe19447ea9809096a17d405384768b6b2eac73e8bdc814f04fc05684fd2b2205b43af865130120ee425a85f503320dac88984a1034e0fbc05281930d461eac3d485d3086621848d391a92f7e51cc37786610b6a029c67f475f80ae0efc16198b708063b3a056c2cd015a066c3a3c38507811aaeb0a89da815b0b3405640d7938a1422056c397034606840cd868d027e12d4056855d01ae56445408275296207e40d8846f2d65035e0d0839703360f0425a81a32b22035a15ac5211fa9035e54082670aba1a3426a93ad291e036ca5882f9245a035c0d887b10f6e20ec3ed855b056a122c7ba44b58ca61d1a056c13f0342066c0d1868d09aa12d4ac880ac8b2f0d947ea40ad9a6635dc5408275296207e4432846f056a1f643eb87a10f02565c442800f015a3c5a23bc75d08ed12d61c9819b0782068409f946b096a165c05982cf0cee1da42a886aa896b56441c9819b0782068c0d0813f28d6523c98f875f0e120d9496384b48ebf2a043af847e8ed31c241b284b48ebf52c417c856901ad11d687497db174506760da81bb23360e141dc819d0c16133423a475d8c5e4b522fac6770bea4fd2280c1bb0e120d94b4e85010e62015c4ae42118cf65b0c3504137826e08447e2475985e2429a3a3c6a10d4619dcc0f44778d46194c23b965104e51cce4ed847e8cab407c84f90d9218619547cc46ff8a7213fa35acfff064a0c8c7fb46b18b863aba356c7a1078d1aaeb0a8a1508fd0d0638a83408d5308a4414440b88163002099c709026519ae19287152c71180637886fd0c0117d638798732f2217d4409463baf864ac2023c047288a2e8a2d5ced9226915d67078fa909ba155c7d48e0f09ba15d449f8845174616aa0e7d385044a073a312ce0f28d233fc1b683710d55186627e84ff0e1e104a023d297008e25049238bb489d71c2438992050c6618ec0bb96d10996135427f84fb142a067c0d08efb054e20c4b2089bd2216445c823842509d5183631b913489bb213477e84dc84db100c203868a84b30964136863c8c171af436084fe8c0b090410682728c031be46694341864a0d022fdc4f125c514be9f290948a2314bc2889149084e44a22e5d0b30b8624ea297c4290a5d0836a0f91fd0541082e632865f10fa4adc946847a81ab0834105802d010a03522d3cc8b07ae336a2d0c4031e0914d62598d708a5f108c21591308a3b08948fe87f68a231094216912c8a13149c292808e89db1b74927407580ee01d41a944eb82aa4a92274d06b1f660bb47e344e58392073a257d191095d138e2dd868a85570aac63d43ed98ee0fb46e344df97ae37249f58897234e5fa46804133824e0494a2e813289bb213461e44d7884a132607088d089774f9489344b589fa1ccc27f843329f912be122865d1e063c4c31e44aba1fa138c80644a982d614ba162c4d709bd07ee33e97288353414c66c41598a8a29a209fc1592676056409f947f070a466c25d91b7311e0b3435190711d1a08c4016860f010e02d209fc1a9027e07ec0ac947f1b4504fe0ac886f03f604fc6b181fb058a12cc6d042c583f6056499d87130aba14b4254914b152e50fc81b86711c8a10f44568855058a35646ce44a98a8634e2145c28b1a5a12e46bc428b896651220fdc1fb02b251fc1458c4883f706a40ac947f03f6157424bc52d0a16154c8ab428b82b221bc0ac947f03520a2c0fd84971b8e373ca3f84ab2676350a24bc15928fe06a42ae852d051607ec09f84972676142c254914a8957154c37d925f115a21543fa87370966199c2a1843d09da0b148d2916d1b7112a625984aa892f06a4285815903f63914455884305664cec28584a919250a2e0bb84bb051512162a184851a86110667280a119250a2e0ac947f035207ec145933b1b82371469f850b09510a2e0ac864f28fe06a40fd85530dfe110424b828b1526420c81b877d103a60e46af428ba8fe0a2c6818d0709523392145c6ff0aa6193ca3f828b1b9e350c3be881d30722f62145c6ff0aa60a2c25787c7103a0e142eb91b71b7912be6a3877d1775125e29f854326fe40dc6a181951a79110699d81588677154c25998a283f70564437817702b204fc19d947f187e30ec0fd8c188677056499d833a869b1444677433b827e34ac09f8159035251fc19d8d7119de1bec2aa877d05162f1219dcd6b0aba14b425c90b1229506a627281598352056462043098bb6614c91093b882b306a40ac813f10820c24a448c3d18e20fdc2a9839b3162502c63b8c7b0052)))) (q (q (ReplayFast.packedGroup 6 0x16aa056c19701ae102204bc173006d01d600280b302ce0d4cb418075016603dc509813e80eb02cc03a8005076a0ec40b38353045e02b404b9642815b04fcc138075816606ec002852f027e02cc00283b1075605dc29f83b5037603dc0b384d500ea0d4c11b8229045e047c2a8819712863f6cb0f84550a221a8c15082431f020f0c056846b282e1e7c40383d8815b4f5405640fd8de2548438d40b3816654bc059854b01f9025e8c8865d2d6a025a07ec0b301fa0014a3f852e816704fc0c9813301fa14841b280cb01fa064c09f852102660d94023813f01fa064c29080050a4a27144af80b30aa1064e07e81930a9e04fc0fc82332dea58aa11fc907110a23fa0c9c19301fa04fc002948b0a7e047ca3585070666524435181f506a20ef41b58312832703f409f8005291607e429f8233023e147c2ae946b02d6141c19984d503264afcb158237045e1154238823f077a0dac18991d12596067c0a6846b0f4a1e7c3ce87c3100e1ec40d880eb01da42ec2cc90648627371c6e58dc90de224cc930423f834608ce07e82330a9e08cc00280fd02d604fca4581f90a3e621475f9491023e14fc35181f506a20ef4150836b02ee02b2119c13f000a07e4c4285f283f3001429780fd8b0e03f20b6c9670b4e0e3c4b383d7176103f609f80fd033e5e7420140fd800a047c0b68d3302ee08cca3f8551027e00140b6811f04660ffc0d08313075e03f41a7865f279251ac90b81f9047e16d2189c00502da0c4a1ffc1a508120e8c6504233800a04fc08f946b02da0ffc09a81a129aa0d4c11b82330542276c0fa86a317da37e4664838f242d0ffe002811f02da06941a8c3a3008d05b62c38005027e05b402880f1033e182c1a889d712bd0d46a3589db205505b60bb840328fe04fca35816d2da26434275416d880651fc4ed8fa9000a0d3c1a8813f0e121c4ca3583ff06661354204805302523a440d0853b2a8605b41308efb0aa202cc4af8ebd0832635423491d12596053495290c105f30be48a544699a2a33246fc838b0fc905b6bfd83bd02da3e7a204c7090dfd100e0bb813f13b651ac23f43ff823e0012189c11f008d03068db80c0857f19f415f86a085eb4fbc7c842ab8856108c89c42a788d2413213ac56521a509b601d803f1fb9088e195908c841b03b4b3541b7841a088c13090ca832306dc1368191031e3c5a136cf3b031a3f4a111c3132075083681d81811f91064eb159881263e56d2084c6b51ffe4014193908e814f223475e8730808b604cc798c6e800b01140dd8005027e564405383a52e4a64ac28f85231da9029e0dd804701f217ca023c093118501160bb8045037206d409f8197008e51fc084919a808f01140cb95a7000a0ecc0dc81b5027e128405381b70aa2132c29d82c70cbe011c89384b4814f00141638045037204fc02380d7000a011c283825d05720b1c02284a10332065cad383b3075a06e40da81a7027e51ac29b96d300f241bc2ba8222808f001415c82c7008a065cad383b3075a06e40da80a7027e51ac7ea84fd008e11fc75e847509ba383c9ea84b3234105b615c826d1da9042630584bb320d011600280a72b2201140d083bb289a05dcc2b9217070a0dac09f946b057226f44ed8365002e02b2022c1772b22011404988c3070a001409f80a72b22011404988c3074a069407a859730ae0b1c15c97c7015a005c0b64093a9363c9c0c58fb0808f47fc27e805708063b52022c13f014e0014ac8946b289a03e4130948f070e0e4c1cb81a3058e032c2388045304e03e409f80d70a0e48d409f847f02124f54023840f094e0bd404983ef05560ffc9c080c70c4904268229107014b15a487d40479c1e13742ba8557113501167ea87328023448488d8565222900160028275070a0ee2002c005037604fc13a83b90022065c2cb401184ea0424002819703320044250911f1fd2430c86c901f1f32087c192804505e20a0c83d820d173500460bb853f000a06640cb81bb014e04fca35827507720dac0d380472ef6090415085c7054e1eb40f88661099611fc07e80a503261eac3d788611146213c2048507002e00442bd4409827e182c27e84ff07de47dc37785b91b7e33fc30e94710aae2492023c275077214fc00281970376029c09f946b06d606d40d380ad0aa2132c29d80170cbe182c27e84ff00ae1c3c023846f080610244098d351f0111be31d847a808f14fc1b580a504ce11c40c985af0f521ebc30491611146011c8a843ed8aca0be6347915884eb066c0024109ab4e001207ec5c70c0900466e39445035234840508e18800b1d1c1f68587077e068c17c80fd027e54940029127041e161429f82750342029cac88a81056a15741c983c106d60e5c26a81f9015a00444e081f5036221942e587b1254e1e3a002c3ed0b0a14fc09f85870a3e0efc0d182f901fa549413a81a1014e564454082b50aba0f041b58397072613540fc8f930212511c05681b1047207d43db841d1c8211bc00241839f8a40d40c190c285f30efc1c983c1034204fc05383ed2b222a0415a81a30aba0e5c2c28efb09be06c43d8879d05f2015c29f813f012a0dac26a80ad2dea02d476c853b04b211ac2dd893a88d74b2c442902285f30fb41df81a3094e157477d81a1027e029cac88a8107260f0426f81b10f6220ec2c2853f056a0dac1cb946b09aa) (q (ReplayFast.packedGroup 6 0x16442c786090b2a55dc2a48e91004a1b1431886cb0b2658aca47892d29d2021c1294261805647ac13086310c561a84147802504ce0e04022428f866600ac0408ea50c6218ac350836b0d8a1d84283853f004a46441c0831281030094318858f0c561644350860880e700942c785910c1256a2015c5872656183c2c3802b0d9a3cdcab083b5063100ae1d883b3004f0094318858f0c56164435086091d5900960408073056e0094a6d802b0d9a163c1479189004e22e215bce49056e01cc36286bf06ca0c144f6872a860b020415b80730afa0d940b4802b0d8a18c4366862b0b221afc39583050d420ee42e983172e5a625ca2e81c117ee57741cd8a3b148e289c8c5813886cb01cc1da87270c6218ac34d802b000e0f542c78ea5157a0d24acc89a4856f1afc362828f0e590a4e10f8850851f01cc1da80810c7218ac68f40818d8a1afc14780810e550a3e14784391c920a6c039816916e50a3e668807281030ec4039c29306ca01cc3668081062e097431c98df13dd02061b2807313de0a4ca3e993080e701cc040862b00e61c9c0158631051e1a6c15b98f515350ade1b28073005614a415b428f86ca0a4c36685bf063a0974315800707aa18dc23d82930d7e18ac3a5855100e60d9414986cd0b7e0c7412e86bf02d61b14294828e8b7f01cc393862b05260d94a3e86bf0e9600ac00383d50d9a163c1d4942f1d8a269453843dd9d8a39541798e8e86cb0a4c1e08349052618ac31c9932860b1b14318858f0c56164435f86a10c4a1caa15bc58f0b224c84ab98ef685270a4c724429b8a420d92149c2930d8a1afc3958073052610e415b830528fe001c1ea86370c560984aa0428f851e0a6a182c9ef00e600ac29588c71d9d0ade03986310b1e18ac2c886a130ce0adc167c365131d0ade03986310c561a84b96956f126e10e429093990a923b64a4786108537001c73d8ee71dea38ec718842308b645aa139c29b0c7218ac139429380e61c9c14d802b000e0f5431886370b1e18ac2c885950b261a6c1678365056e63841828abb157a382c7529739052609848d6847b1a623b9a182c00725a23a3a167c0730e4e18c4315869b053605ac015800707aa1b142c785910b261afc29085290ec263849cc81391dea0b3c752828f1f26269454742cf955a156454842b78e4e0a6c015800707aa163c4d28ab08537001c1ea86c50d96163c35f822f060a3c82039d57f0b0e2a6c015c02b0c6201cc1da971f13dd01ce31586310d420adc1a4829b00e61b14366858f0b221afc31d872a856f0adc01582cf000a4d342df42b7853601cc0158169059e1b341ee80fb056d0f7636682cf00e600ac14d83dd1e6d16fe14d8f3687bb05a407b82b783824624002429b80e60b3c1b2802b0d8a1afc14d91450e550a6e318802b0c5601cc16783b30d420d942c8859331c2165439395771d4a382c6df42638eee201c1ee408186925172015c02b0d8a1afc040872b06921872015c02b000a020436286bf273d00ae00383d501023b3403982cf0e2600fc36286cb0c7218ac2c8859304c60d94a7585250a4e12d4748802b0a0a104ca7495cf01e24afc13d82b7041e47a4b0f8605045e16fc56493f9053647ea131c073059e18c49a58687027102062f980730e4e18c4366858f0c5616442e580730c624d2c09c82cf010212d413183652732264a040c0730c624d2c09c84390e4e0b3c36286cb0d9a1afc343836529d6149c18c8081012a56242fa4687a73219564c98ef48c770c5c312c23130cd1876a2e80728b97001447e831b30ce0ca435040738d8a1afc39685cb0c3a021c0399165261d187616786c50d7e1cb49fe80053099172e31b86cb0a7a172c167800707aa18dc315847b26a5172e16786c50d9616442c98e9109fe172cb25930e8b971b2c3628e9109fe55fc16d8d9a859f0b3cb0e85ca859f18dc365853d059e172c2be82630d8a18c43b081390a424e6431584b50aba2104476861d0d362d140bf8ea48c3b14a429587270c223b3c4f746118afa18c431c862b0d425cb49a791048b97161c2e582cf8d964c9430885210d8a18c43b0813927321574a47990d010a0b3c9b08841168a3bd2308c095000e0f5431b860f0b0e03dc78e460f8b0e1524c084605809a012c72c45f58c6218e431586a12e5a229a2f9c6c50d7e5874ba6872c8b971afc362872d07620ed479b45c787560da22bacb470aea2c2203bc07900ee267a0bfce7b1caa05fc1308e308b7f16fc73981491cad16fe0a381531cb916d611292d9040916be2e3874e8b5716fc30445a7a8a24eba184c6d5061116869c1832504451666192901e8af705240a98ff28aeb2c7c0508b4a8a9f23748ee452fa1d640e2275cf0304de3c4c3e981ee89bf0e54364942e89bb2c5c2858b0c897712ec37b86fd170112ee58b86f1163512d67138e1f1cea062c71f44759e521842237d097272a404a09fc13f16290f5e70783d7088911a6a1f8dac88131a8ca6486a08807585474343ff86e60dc457943d7871a1d6c1b98af286a31a8435186770c1d08ce2968f9c83f31e5408e4193802e00a20b9c0fb036504fe5748b771d3a2ca2099c0f7309902ce58e80a1160d02b65708b5b071e0e3458240759b8e2c545bf80a11651001609f80750266001405983b103720d3c0568191027e02cc03a81b9000a0d3c0569205138a) (ReplayFast.packedGroup 6 0xa3a010c0230b0e148429f8083274201e42c98aa10a42164c295852900420e1c09e80c502db032451c8fab14f1032630e8a4f071a28a2062c5291f5e03144af40798046161c04193a10e0e14ac29485210a7e080c5508021070e28ac76f80790d060efc769941f0e4e03242e485790821008639d816d00421b845e940219dfe486c454876b0dc20082101c58701064e8413082c1070e0cfc10183659c0226b4597433f8a5614a476f80790d060efc7698727283e03c422542c184c2161c04193a10a7e2d6c290830511521dac71b836b0b020ffa130c02316a9020e2c3852b0a523b5404142038c861652041c549010505b61b28aa68107008c2c3852b0a52148439d853f040663442c986e101060dac7598bd3077a19941c382610eda0082041c53f0dc218ac041977b0b3e05b41c38443027905b61b28a4914e6238c51940838a7e18ac39d87d3070e158404183bf293a1c9c4af92870582172c0b6859f112e458419f47d3954e0d9455042038e76008c2c3852b0a52148429f85792ea61b84a2e820306d63acc1e083bd00521c9c1c3928723a24b2c6228181141e493c5ad42038a42080c3d7c02916a9080e3d78387077a15841df872504051ebe3d786e3250e1c9c38e820307811ebe3d78b548407080c36847af988a2d6c78597cc8be31b6c6db444bac3a07d2011c0230be2161c294852b0d49058e33d844a8047161c29585291d9e1a9439383c106ee161c29585291d9e1a9439383c10a7e148497a98e90ba60efc1c0836b070e1574c3d8163074200045538a8b0f5e29b45178a4100462aaa2fec1f7213917ae32695f50bd648042fe8ee48c4b1b8c2f68659308d045e2e98b41022e2db204fc09f0c7512ae3128a6684ff256413f84aa8fa32c1467f832116551f1e77888748f870b34c8747afafda22b445488610ed6554c75a8aba8f5b29ac43b8a548b3f2994526859f14f11eae1c080468b1f163c6e347a982164c449b692ee8f271c2400c872d05f61bca19fc6651dfe1d5c90d833f0716294c2ac8a568f1f2cec2ac8b4c8bf74d241e0420787221a241034007800e17ea3bec00726391da600390c884af001c12b4761800e463a086c00702191d7e003892e8e9f001c5ae474b800e59523a3c00730fd1cce003897a8117001c04546ff800e5a8a379c00729ed1b4600398c88d9b001c8f746cb800e5e02362c0072d591afe00397b68d6b001ca5d469f800e5bea34dc0071d290a5e003829685fb001c17e4699800e599a087c007021d1a3e00394e28d0f001ca274655800e5372267c007099d041e00381068c7b001c8f2463b800e18f231cc0070da118de32181dc8c632a9c2c8c59115450aee39e82bb27d118ae321864b1509189652880a1150d18761c58b3c8c231bc437e8a608c1f24ec0fa4605871e2c32262c827098917d622697688be70dd474b45cb9d6a1d1436e8a44812f55b404b45bfa75650f2139c27317050c8636a9853113a210c39a86630bb60c8474f45978de612d22cac279160a3f8456c45938aba21022c8ca55014229aa2c7ccb31366340225ac6633035127e91b8b20862738dc189985288b300145aa44578e1e3f3c7b4952687bb08849fc43d5889a5e5a041d62b01050d9671b889722c2486caac91da867f61b453643058cca5564182921886530224a49431386e21ae2182c6fb16190bd605684bb24350b6e6548c3d066a365215dd8530daa2a8a15bc93324450ad6595838b162d0a3e0038539283100860108a3e84ef1b0c22b427396922d9c5768b190eaa2dea130cf0b24310966003825884a70ad42cb42038222518a095c147025508060a388ca82ff0ccc17a417381ba381209cc2bb0d3100fe0a4803e82371a0c101408186ee2aa203cc683040101de11489a680e705544bb405583764492022cab71cd500fe10a833e80570634411402786ee2432003c6370d96001c29e402588b2203a003c00704c21b2c36280270afa009403c94eb2971009e0038df1004a01dc02b805500a6164416d89d4800f009c003802b00e600fc01586310c5605fa01fc03f004e001c01580250c6218dcc9a8433093e0114abf80739db205ca022c6c50d9613ec31887610272018c32a4027800e094c0b08026807f001c01580250d8a1b2c29695c7086231d42824027a926001e0138261000e0ed419483b304ed009e130800704ba0ecc01386310c561a6c039402784c2001c0158025326a3b649254007800e382400380810c5618c434f80250b1e164475280451b8e3bdc7628e0300370dc45b1400784c200ac0138081004a001c01f86c50c621b2c366862b0d7e1d8434e827302723bd46fe8e551dee38c475c842702361fc4073814f0aae15545f98ea1009a1de4932878b0f4658c44428e3b003639ba013c02b076203dc0138ed91d0d05fe34d817e84c300ac12982cd02fd094e01586310c561a840bfc02513363bd477385691cf501ce77b8025000e0f54366858f0b22269418e83dd18cd011601286310c561a74ad4402b805658740228631005615f4012862b00e664e434d817f096a56a20bfc025327215f4318862b0d3600940bf95a880e70114318802b0afa18ac350982900e50116015961d005618ac1308631004a1b34129825d32720c7434d804500560984129825d0d9a0c74012948a84a700ac130857d0c6218ac35083c1004a))) (q (ReplayFast.packedGroup 6 0x99c8554575820252a417898c48ac315240e0450989c23b5a262c2371d7912262b1944a889719a42ed86173039110e0df81bd011d0a2e8da8521051624c21ffca6315aa2abc54a8755158d0cfeabd851685eb1ecc3ca94a080d70cac0359604851310e4c43808e80f30ab41c383ad07320e6c1d283a905ea0cfc03c82dd059a0b2c16382890e0a51fc22185090e5a4ffc36986e30896161cc108b590c860ffc1b788f726262b92225cb7d15d22bf45b7823d06de191cc10985a88870e6c1668b55075a00a42c38289075200a438293ff070e0eb41cc839b067e51fc1568b59088614fc81344438c860ffc4718ae087ff2b5c334844285130b3403c833f07360e641c383ff05124cb43d7428995c20ab459d847f0cea08f40fb82890f9a45dc43943ff867e0e6c1cc8ae1047a01e41d682ad070e4e848df8b530e0219bc0fb844b0512174c3e792130b0e16e41f783ff2f1225ba23fd3a116a5112e33781f724290ffebaa85fd16a50f2e7b783271ebd01e6225833f05ea0ea41d2839b07320eb403c870525ea2c541ff847f079600a203cd3a107520e941cd8395075a131403c84890e1a2c3c26583ad0b0e147c96685791c391226587858700521222262c3a9074a0eb426280798d0a113403c84a4898b0e6c9d0844b075a276c26295232fba2c5429f8b170abf2c241848b12898b15742964489859a2c5223fc2ad27fe1cb439886d30ba62c3c50a93130a7e0dbc91186691709112e166839b089651fc58c444b8736112c92b8b18889703641cd8b1507320e9419f844b0c8211fc1cd8b188897112c58c847fa36e2c42225cb19162e2c5456c85df0b161ce4156823d0cd21a4c43c887510862484586932d161221ac9128b06867f0e6c1ca833f1609110e39687310da638aa1ffc58706f71484014433f859a0cfc17a83a907360e641ca83ad05960b1c1bd8ed30b0d0dee16382cb28fe1c141ff85090e5a1cc4369837b1a010ffea3f8705165200a439687310da60dee2e982ad1a0a2eac06c86690abe488a19fc2cd067e0e6c1cc839516560dec5944203844e080a1bdc2ad15b6190c1bd86df30390f364ed80d8867f0e5419f837ba74233fa19fc39b07320e5456d839b072a2cac1d2839b072a0e1c59691b7164a610c1668af316520cd416b96e685eb0e6c1ca88e707520e941cd8399075a0cfc472966906f60bd41b888b485eb26dc48a823d03ee19bc17a87cf2426241448091b72dfe23e21bdd47f120a0dc4516837106de1c1411e837b0e0207dc33782f50f9e484c2db85d30e56006446f437bacd2232219fc39b07320ab41bd833f11b10dee1cd88e4867f59a43ee88fa8627169c44242f587760f041c392e48517014c98540d9adb60d5406c8c43051636b465682f51b6611fca3f8db110ee22a43b58313285a36a4b6b92ea86270bd46d9828b1b5a32b41aa847f28fe36c41c586fd043a2a6a17acb4f051636b406c8c4305ea51ac182c02927fd0bd617a80d918860e6c3b18db1195a0a2c6d68daf00c65eaca448bd11b565b5c95042f580c6036462182c380321d7a145c28b1b662d3c160d46b00c50a2e3a9835508fe0a2c16080d9188600644d587090e561cb430385090f8606e45a742c181b20d24621428b80c62d3a06cc2eb01b22d3a0acc7090de503660028a9a813f2cd404f855d108229fa04fcd4914fe0b046a98159166a00140bb8ce706e20a2c06c8d550736027cc5898d1250a1d046a78d511a9a227c32186632fbe176c42a85650d210a2e53f82c11aa62cd4002817719ce0dc46a481590702440429d828b0d3e62c45de91931aa90a2e53f8b35000a0e041608d5302ee339c1b88d4902b2353c71b8897234e0a2cbbd8bbd10e63252145c28b21f1027e1608d530daa1b6c6a88d4b013e4ffa06ccd49166a05dc06c42c194fe610c0028b3481b30b04673409fb1ba00a46a7409d813a027c06c42c1992a1aec37e838b05ba51fc6a98a7f06e20564152d6d5106e1ada147cecf0d4109861309489142d098654f8a5504c228b48dc86bd2335098614782dd04c251fc1c482a51b8e0e148cd9843236e1b4c5258acb157e49dc9f9885310ba0bb499342a5871207dc337870105ba0a94bc585db10ba218c9f991770ee21fa419a92110736610c50642a584c22a82147d3cd14d50986c588a168407089446d41ff848e282a0d8c0e309120fe209ec14b0202527a066c51f0a463b3a062c6d52aa102ce3ae82a4812713dc253868131c1008e50b80210b0e008c96b85492c3a24b41bb81fe80f30eec2cd83c08047008c2c3850727b200842ae853f0a9215e4ba980790ea65c845a6807528f60c4c44e88971086458491482f5060a15d434482b50bea13dc06686d501660034b15871b02ca0f34a2382a7012605f481685bf01fe080203cc7af16b5008e011955f16b600842c380230a92031459990cd00f21b5429f933d0e46225a062c02116ad01e616193ed07224da2011c5490d1a161c9ec80210aba14fc2bc975300461d4cb908079015a0e84809912120964454886814701da108c0d88b4d0f6e156426240798a0e0b0cc048b570d4618fc36a85d32aa1008ec258b5a804300840bb85870a4215240118029004214ac2948079018a2d6c29f8b3316162bdc1bd8ae0818b0d24b0e85f28047008c010808382ee2d5203cc3911dbe0ef42b083bf0e4a) (q (ReplayFast.packedGroup 6 0x77e2b490c48207115485c803d08e242f485a81df206a054c076810283bf42e401e811d1ffa052408181990bb9047e85c84872189040e10789f2807b083c0448085011a429c75f822f046e421483490c7038a047c81a8303062242f40ef90b906b6115401e8471216a4d8c1e283db101a20143e5881129b257fc13d84812b6a48ca01ec5b3217a03b4834803d210a013400990c302564af4959814702aa05347fe90c11f8a040c4a282ff26c65d1c2d685cd1bd10d6e042948e83bf429c08f9035217a03b411b8311045e41a401e8085011a022475f9085009a083c1ad87770f7a077cb2090c720d25b2485a41dfa14e047c81a90bd06b608bc834803d041e08dc1818311010a02340448ebf210a013407692650f6e0f6486381df08e250da1ecd0c302561dca0efd0a7046e0c441179069007a021404680891d7e4214026811f206a42f4076820f06b61ddc3de81df05d600149f3435b828e05540a68ffd218258947e24311a18e10ac85e4303a14e047c0c2830321890616798903509f2061404c90aa8607429c08f90351e6203941179069007a021404680891d7e42140268237218e083c18190c10622109c21090b521720f240098237045e022404685370e4a59ca188c20f214e021404680891d7e4214026822f20d200f408f90351e6203949f39035028e05347fe8c751f890c0e0aa842d0ace4aca17ac13103d71384862411f823a3ff41179069010a02340448ebf210a0ec48e2834521560cac0028a3b05e6047c7e2418d85d600120c4c231218d05761378f031e26418a009c15d0232004c08e8ffc82bb004c7fe855d02ba43042be8c75206a42f47e280ed029a07ac0c682f51eea062427990b9083a06c496042f5833e16520c6c1eb02ba43042be903500263ff463a8fc5029a42f407690c50aba06bc3d887b71022209c0c6851f09e642e4243966f2cda58641f290b483d713540c6c15d218206260098fef1ff905760098ffd0a0e161c08ec10b032e4f1a009c0132179034e89390b88027034c009961d0b0d034e009903501da15747e2810101a613e4af240d39f8a0474860801302324314080903501da15740ae84d509ce42e40c4868f2c5603c40d18471215e42d410090a702d6449c107859301a506260098101206a03b42ae95e5002643140ae84e72172135481a855d030242ac1bb8183800215e4049962c82bb004c81a80ed028e1574b278884817b200c05e9618823b004cc9240bd9eea1154b15402ba172590485a4013a17a02f47ba85dd0056430c009932b1f8a051408081831e6260448628803137642e2009c13d090200ac86190bd017a17747ba8013216a012c2ae803b028a04040c18f3101ee604408e846d08e6115425284a70c6a10bc1e492a90d0e083c26a973f062626c421581eb218e41a42628758817b3a4ca0985f50e96504c24d8013216a10bc01584792c8100ae9958fc5002642d485e855d0afa431486084e1085200ac7ba85dd13ca221485c87a32c82209c22a9688805743149958fc5217a1d2c74994131e621204787802b08aa59042fa402b8852138408084c10d5a2092009d32b1f8a051485e815d0aba0624009874b1e623c3c01590c30afa431428490c0802742f40c4815d084615747ba85dd0982209441088090f0e0f6400980bc83131204a098f75030f122c8624183831a510cb3b415d88aa116cc088f30827b4cac7e24119815640d2087d2750f6102ae86192bd0306061c0c1812b0156043c0c4813d0fce3ff42c090c302321e543d98773217904f62c08a0d05ea02647e2813d02ba3ff408c87950f660c0c0d742f5834e0ef20c4c1a70256060c055810f0b0a062209ec01909aa04f20c4ca4300c6006426a974d1f8a04f67648ffd0fce13bc27a90af23c218e2087c183025643040878ffd218a138409e8187ae9a3f12087d0c3218215b405581830256069c3f38187215e13540c4801923c2043c85c841f05ea160c50c42f5a18643042b6812b033e3dd406f80728313160c52140aba186069c05590c10ada0622055c0ab01ca037c7988f750d1e067c17a40ab862213540c182eb023e3f140a6803b0256069c0d687b10f6e1e744428ffd0fce13cc1de90b905360d6c10782370156431a1add09503050c460c1815d05eb3ff40c182eb023e0bd4181c0ed21790bd67e2814d02560bd40d641898b0603620c3d5490b06018a0c1d0c32646062486290a702a604ac0d18f7509121ec406f81a11ffa060c1758397030e0c9c842822520d20bc4ac88fc48313069c2fd81a702564c8c0c183c106d60e1c50882d906b64a0445188b12a5e288c97594fb1f4e286c31f8a1f2ffa287492096dd1449061e3ce90c5298a04c4240848f09aa138485c92f72181060e991812b034e17ec1e08183253a0e5c5168381147a29349418a3a83070e04506412ba186069c0c18189030e42ac7988099020a21a40d38183025631d47fe412b834e060c8618189215602648538005062241a4181801905d6061c798859f1eea04a40958363218a158c0008253240a45f43af96d10c5a18cc3508749217a1614827848b1a5e1ffa095c12b214d167e3478267000a067c0d1906905d63ff4095c12b215d16569fd868f09f116060a3814d1ffa4fec7e2411d82ce429c0ad8ffd02d243040b08fc5218a1384189888505e21e7c8348795023a) (ReplayFast.packedGroup 6 0x1ce22d85f880d70a6c3c9405986ea0b7c9ba404985c60c6201ec18b208500aeb0a829b235d004e01e9035002600ac0248fc52d3606ca024c03d206a004c0158049218204747fe8059215601cc798818b143209bc03e82ef214e61348e283ab01b603cc7ba809100d642140e486a880fb04545068ec91aba142c510407380b242ac01d802b007a40d40098049218204747fe804b02661a3c85382ef00e6431c6c985dd217901ce015803d206a004c09990a7023a3ff402c90ab00e60c9c84283b901ee01f40e782992c3d01f6015803d206a004c09990a7023a3ff40248059215601cc19390850772168c11291fd0b820e441cc82990e5a51ec0c790c30caa6042039c1011d5207e43cf4059807a40d408e8ffd02020ec41d390a7215e53b481987a50fe6255c83482671e6242f401e9035076204741d394ed214e3ff408090af20661e943f9895720d21e8c3c68049218219ac863803b0296012c21480e924ca14bc0e480591eea504c7498689089a095a02cc0912c063a6485c827b0d61012601e9035023a3ff4015801302d2012485381c1249642f407980f71eea3cc43998fc5020201640c590ab074e42bc81987a30f1a061cb184059805600f481a8013249605a429b80590536516a02cc03d206a04747fe81690056004c9258537038203dc79880f31eea42f402490a7215609bc17788cd23061e148428983143d0126009802b007a40d40248fc502d204747fe81c1249604cc8e283ab0762036c0798f3121563dd40c5809104de14dc035834928fe421428e90888093536c34c8402807b42f401e802b0026077c50c403d807a43040158581002658747e284f903021a3c85590c5217a3dd42458569167e08442538b69002e064c9ec818316d63ff41b183d5215e2b94ac0838f0f42570a01ec01300fa4312015d0bd017a43042148059206a15c40158f3101ca02bc7fe8013218a138403981850092040c853402b823200ac7ba962b007a1e9c41c87a3017a430402c9035015e3ff40a3804b0156431406e856700de145a01ec02b1eea03c405e90c1015e3ff401e80d3021e0f1c44290af29da0cac07f8fc5210a4d7c8e788e92c3d04660578ffd017a07ac860410f817a430402c9035015e3ff40a382f4817b016481a94af0179034e01581a31ee902f685e8059206a02bc7fe814700563dd401e80ed2c3a3f1408090c5034642bc10090a702d6043c44287a30f3a209c3d881af09f203c405e80d2821f02bc7fe961d1f8a040402c903501da00ac7ba81a3215e0804853816b218a051c00984d509ce016c85c81af0862043a057c02b033e3dd2015c059023200ac7fe805383420ef2015d0c50232016481a80532c3a3f140a6802b01be004c08080af02d6047c08794ad035d047e20c843113ca42e208cc11909aa016481a80532c3a3f1401580df218a047ca618ffc823f014c08c829b09aa016481a961d1f8a00ac06f801302be13ccbe190b9216a123c20d83f90f6e4a8a08cd0c50026018c02c94ad206902be855802b00b240d406f8f59214d014e8628059206a43040aa802b0026159ca2587b5106642f4214851709aa018a015c059206a004c862802b2182159c02d84d5217a159c0aa84290a2e20ccac0402b80563ff486281a1215e014c002801900b240d405b801318ea3f140c090ab217a15a4245805b09ea13bcaa687c9299e0a52015c0050032016481a812b01be004c01590a7217a02bc860961d1f8a060485582fb218a200c2b486d1217213c402d40af80b240d485e814701be004c2b8842900b6135419f402b80b240d400981030056587486090bd0093051c2b8842900b61354ad081308057040c1998059206a051c0958fc509f200ecae187a3217a1e3401581190a5d00ae02480af01ba1eec0154119a17a001401e85b504f622cc8624103866604a40028059206a04ac01e832729da42140818fc509f216d40c0829d215614ec12c4103a18a016481a80132c3a430403ec56701b10166862813d03323dd485e85dd00b2430408e8ffd007a200c85c80570862204a03dc1c92bb10166995811d1ffa01ec7e2403d841e00f419980592182055c194807d215e040c08e8ffd218a138409b83410311040e03e980d007901f61948fc500b243040d08ffd218a01ee03e90bc80b3022402c94931f890166044801300b2066c08e8ffd007a083c04681012de6040a02cc089011a004c29b803d206a58747e280591ffa040410787130206068c7ba80df00f60a6c85582ef030247d203dd035218a004ca56806280b301ec085805882073ff40a48333215e53b4b1b903281bb11c485e820d216901ee081807b217202240428013291e3cc408c903501ba107c20d8421218242d486397c30c065eb208ccf31218a039401c8ffd007a083c273811903463dd424796310f161e84753813b218258747e24119807a3ff40a48333041e42bca7688b725ba1e9400287f32cb5040e08e803d06660684991903480f700f4199807b023a53ca03dc103023200f47fe814921720ccc10781991eea066c85794ed218a139c24781310f4a1e8c3e5878d00f642141158311036242f2081d0b902063cc408f9035217a107406ec03d023a3ff40a48333041e06640cd8f7529da431406e894b091e531208fc1031e62115401e820f02a642f407280392172013c20e811f2e7e))))) (q (q (q (ReplayFast.packedGroup 6 0x22b442a8695055a18dc2e988a90ed61fd446288c10e6e10f422a80eb0aae036402f83ef2c82124c94380b7153a4ed48b696c10a7e09f454f8329023628b20a3c1770f5903ae26a843d0cce22b48b087f501d6124406c83ef00bd04ee44785ed06920a3a070ca8b087a199c28e88ad0fea2154248863707de174c3fe8e3c80cb19142ac86fb028e48a445688550c6e088421e86670fea1254070849107e2013c40c806511521dac2a0813b19ae27c42868262830b159c0c284550aa2123c50b41858ace2a942b8856d15460dec9a5940b0c66160c0c2853c8ae33a0c54d456d8a3a19149a193a1145a2a7c2258a548acf0984230d47f154654c41c28a8b087a199c28e8a9b0ace1d4429f8461115a3914553456795362a2c54e8d59154e394c43a4563b1a2285a297c1bb142d14762568a8a8a330e449f68377057223540ae81770d1d025e0b780968a2f0e4c50b40ddaa260372075c541054612e43228665108a21d42b985770d2a1a44216815501d6088428c40578bbe015ca8d42079b5e081ca8d8d56840f19046d786650c02546c34889bf1932356c82782ad231648bc5e081f1040d13e636a850b09f114263e88b2889f3154c99444ef8a8a4e6a25ec2ff19fd12d62228a2c893705ec12344999eaa0362220c68130c90f4663180aa855f27ec54e405980b2351c157809f28d62cca157c2af16650b4e0118588855f0edc02c8d4709aa00a4c9580591a8e636c69583b701b212cc2a9914e80b301645dd82af1a8612d49f68440855f51fc6a282af05a612d4a0784ef16650abe599849b28fe351402c8bbb076e4fb467282af30a6225c8b0887719250abe02c8bbb28fe351436d942d1a790a3e3718707270e223c9628fdf272e0d3cb2092da80b312d414785091a860edc25e8d450c860abc2e9827b00b2339427c86a680b3006438383490e5e0b7c02c869b044a12642e7800707a114261db82af0ba6177c69e879b096912f625a82af076e51fc6a185df29ea34f2157cc93055e33941c6827b076e1bf40508d4328fe351410e8a7c855f0abc14783b70d1a0dd416f8c930dfa491c45585e31a7a5bbc2ce8d4328fe01646a281d70e0e491c45688572e2e189469e42af876e30ac6498e43248e350c454947f0ed635147518a7c851f34fc25e85091a8a0a3c61582af06e629f2157c5091a8a0a3c61586dd1a7e0edc32186f90cca4e4c1c78c92851f34fc1db85d51a7a0a3c2f18ce4851f0edc2848d450c8634fc4a88c2b055e174c2ea828e855f12f469f41f38df20e34be788ad10aa218432189510daa176c05085972f1645fc08c8a0703e60abc20f88508a1334fc1db947f1a86176c25ed18b19250ede6a083b7284a12d21dbc5090a3a351c28b8bbb076e12f469f8b33192607dc1c79097237a4f4c97e45098a3a351c2848d4316660e4c220451d9a8219e48b38b328a2f145c9a18d468a2f324c2848d43014233949f684b48a132ccc6a083b7051613be2ae884114f90ede59984ef1a820edc6728d45096a29f42a883712cae0e0488144ef9a86350459998b109de351a147c79b1a7901060208677051d010633b8040897b12f46a044f986e229f225ec8671a8612f46a38b3309df05dc22044bd8e164b2459942d3acae29f2168c3d90d46162416982d1040112d653e80051665126e0028a7c891f06eca3584898052161a23fc67b25f511e6a60945e88e705dc50b445b88b62a9c236d46b142d116e2908a1702ee1642229d88113764d647c9444f80f21a82088c11126862b82088c385279a2c84c218af705b22d5c8db8b510bbe466c35e8765070e2c2c19a93f308fd014602881108207014408140dd80a20372144c0510511110e0288442887701442f542bf80a20afa066c05101990a3e028828e80470144011402180a2008204bc051012d08ce028823284170144105442f80a2204a1dbc051076d109e02886e084970144125442180a217fa20dc05109790d2e028834a87f301447ce43e580a24c521edc0510dd50f66028893087ab01444ae43c780a2271a1b1c0512cb10d6e02889ec86830144895433f80a2114a194c0511ead093e028824e80ab014402a431180a2428a181c0510d490bfe0288a7a85eb01447c3429d80a216a214cc0511f010a560288f76850b014470b425780a23bb2123c0510fc5090e0288ee884770144afd423780a249a2108c0511dbd08360288ed48403014476941ff80a23b420fcc05110f507ae0288ece83bf014422741cf80a23b1a0e4c0511d8500de0288036811f014404741b180a2257a0c4d54b0969015e2ce887880a3014402b84a71f26265a0c3d5452bed06161d5969c82d70e0400241478cca3df209ed1572796450a09dd19f0ead04de8498327219502ce33e80b282570e441d68e931e063c4c25241298cce188a088c11128a605f208fc65724fd0466378953b101504562ed85972e661852087c79b1911041eba8874082070064776863881ff197c121863a81d30dc4ba8950081bb006412381ff020e4c52067c65b242621e406780dd22fe08ecc8540dd8b1a198c32d885d10da10ec92840db87021e6c9e29415068a45ba069c667087a12b424a40bd8c9619c439a85410aae4cfc44f889710321fd48b0919d260a49243ab8e21050a1abc43540af84d2530439440ab9496001457f407d889a647c33d86ff2401) (ReplayFast.packedGroup 6 0x6ec1d983b5075a02b40a681af0155034612f822d00ba06f403d8127057206ec1d983ad01a2553407093c700623ac412e813b142d03861d6954d057208942be860b23360382068c2b9044a08b402e801f03760ecc07d83b5075a515c076945501a2588c967802d1d6204b2076c05d037616f407640e180ba007c2be807b057206ec1d983b5075a0382076c1bb28ae08b415c822500ba0ecc1da83ad1d620b3407686bd0eca04b2076c07b059a08b40f781bb28ae110c15c822500ba007c2be853f037a0ecc07d83ad2c924ddc95484a7007e3acc0c2928501d906160ff805d803e15f403d82b903760ecc07d83ad2ada4dcc9298539039e08640c286c305ce4f1c27f960b00ba5b0c8c681df045a3c820efc3b3075a55b40dd818505ce01740ef80fb05724dcc25286352d8606f42b0974880bb0ecc1d6956d02f6091ca7781cf0432007c15c9253037614e42be818505ce4f1c27f960b0d8649e41aa853f037a01ec156820d059a01742008212839f073c10cc6c90309073e1d683b32ada14e40bd81cf048e0f4c07d83ad076653bc0dd857d0a7213ec15c956d24a6007c2e7937324f20d5429f81bd00f60ab410682cd07be129c109cb631d3609cc5b682b6830b0eb4a17401f8a7208d422180fb037a3af40a3807b05720ecc1d681850bde084cab6942f040a07bc36482e70ba2007c7318095006d084e11a82b901f606141d69285037a3af40a3857d03760ed41094185823a0612109c0ad03f3433c88d910d222244540ab83c50b8a4482052c0a521cd06160c280fb046a06f475e82b9237a06ec1d982cd0c1246dc0fc81ff857206ec1da83ad025907e69b98245094e1a2c29d9194818b03148094185857246f407d8235037a3af40a3857d0a7e01ec09381bb0aba0ecc1da83ad2c46553493c984523f21d943b3920928ae182435e86611eb64f0c12e8f0d29be07e475980ed81da061402c41f9821209fc58a8da5197a330426c8c9e81c300fc50b83d701c206be867911b0e2a448a0a8c0ab029b13a44a7413b807e0f5c09bcf4103163f6203dc2b9037a06ec1d980fb076a0eb4024949300f660941668e9706321b243b28203025b02b450b8b5b16b212ec03a821d2026425c9ca8b0481db2d645a6827f06e21422024d3fb00924f1a075c3650eb609e41b88b0481c302fc5d1846e818b0c9c84b40bf99ba0dc464640a5a1ca438c7e590e121be05441e285c481170ecc01f407b9aba44ecc4382008017177c33286470de24ed463498c325ce031444f889d112e109410c88551086458431b8b65243203bc0ab82ed00160e3c428406f88723902027d05d01ca3d3201fc03f21fe013c07690fa809f00fc027835d007e43fc027900f014a3f4c0809517007e43fc21490fa807f013c80780a51fa6040401f855d017e411413195e500de01ec87a406f807e02fc052910721f6230c045806f208a098c2ae804f201e3f4c0808145090e139c401812d1f061e8cb1588272cc501ee05280bf1186022c218807b04ba03e4121827d20e501ee04580130426088410c9093221201ec839408b807e02fc82282630aba013c80780a51fa6051401d804b21f6022c3bc87b50d65022e01f80bf208a098c2ae804f201e02947e98145083a10ac21190f5221243b41e480e1035e1ec43ce88852b86135404540e1817e0294461959b019502fe01f81bb142e00fc88390fb0afa05a42ae804f201e02947e981450076012c0c880f70e9660447c1845501c6200c24590f50862449c106820f00265cfc05f842b050244241159092807f013c80780a51fa600fc21a843121ea038444284e7220d038687690fb009e403c3d188152c52441a01fd0fb009e403c0528fd3020205141b181691fa214dc26a8713025a1e943d187f3026e432c070803f212603ac009821f068504de027900f014a3f4c0a2803b009607e43938013221203bc21589fe81c30bac027900f014a3f4c0a2803b0096432c97481ff002603bc10f92652cd610ac87680e12211029699580a481db159488340a5a08a441c052961d00e1022e027900f2c8a475c09b404f809e0f9a038c58701b1013e7f7811d208a441c05280d909aa0a3c08e90450aba43ec2c380ed09e643d4027841d01163f4c01d814d02765cfc0388455102e0f0a09dc11d0b0e147c0af820f011e04ec1f8c11d255e161a09dc11d208a022c7e9814d0b0e13cc87a90fb0aba135409d8047034203e41de413b883a0a3c08e9045220e04ec3dc87b108aa20441e1d66f2c7643b41e19752811704742c384f501150f9e08e858707cd0a3e08e83e70902441c87d8587090e0a3a1f3c11d06c7411488380a501b10a3ea8490f484fb086c865426381da43ea11bc2e3062d06961d281a483ff08b40ff41cb8e0e1c3c2994147846a08da09dc0ed07f5046e2be8e8681d7089c0ff40e1886a0d6cb088231006a072c1b193df07cd01a66658371190d017e2b3818501c22b5402f847300d10386545851d0c8a038408d80eb115a22a442a876b0a2618dc2e98a9d0f3628fca7d847314d503ae07580d92452285c05b8a988237017c55140eb8aae150415140e1830a2a9a02fc18500be2a9a05bc1bb00cb116c2c3405f8e6e285c2b38a8b087a199c28e8455154a051c45687f510aa017c54c855900ca5d6407080d9153e28b48d2916d02762a7202fc6450cce)) (q (ReplayFast.packedGroup 6 0xf441b9803e840707ac74b826f2a7e3c0c12297ef063e0d9c304803f1e9e062c7f641ff947e07e4022820303fe48ea101c39300f501161c8804483ff28ac51681ff14c22b4c8c58ac483ff0cd45318a652dd2296a0fccacb2b1e371a0f5c26f2a7e09140e6836910e20eac1c98047142d077e9b99359010e17820e8cf03072a49349dd41cf82f205ec2a897110a7a00dc36086c703c61b2c0c884728387194423d41b388c63742091c07923f104860358120816f132c09180b6835f05dc53541a989562a220c7c0f52585061600593de82b7117402c415187b214fc2c2414d87b20a2cc4182d0828f5d4c2bf413b8a8e0162096d47f025a15f40108aa4825b14a429581eb0516164c2be92f50d465914c3d83bf07820ddc1d040e781de039c7a3412787160b7437e82a482470a6c38484ff032e161c03580050536276c54d40b7a8fe02dc01f4053832e014a05bc70902ee132c1b58121000a02dc7d48127024618b432f9868824f13fc0cb89da82471494293820d02460ef403d834f085d048e2938525041a04840b8817703360f04970872502b10486384817127fa38ccaf585250a4e621c2178426822b5e7c0cb91b4821f0d24166838107823aec03d4109859a0dd4033410189a20f4a07dc6c31ed9030e36180c281c31ce448840d1829215d2062c00b0a010306c2180c0817f0e14c2040a7b1b62c2a052c03508810186030843a811719e4a78407b8772002c1dd406981ae029a012c93508bd007e0a9885a803b0f2c7bc400b875a002c94283b3007e009400e83b5055a007cc6d954d24f2018c0348005003202941669843017e01ec66c81a919aa330c65483f7022901ee1b8854519fe32041848c8a803f002c1d983ad24f203ec00e81b300160ecc1da83ad003e0c643648764803f002c1d9803f004a022c00f400b801601a60128a54803f2c64578836f1609002e00583b3007e009400e80fb076a0eb40d98069003e0ae407581372f4e01ea00fc069001603ec00e81b3076600fc01283b5075a3a5c15c807b003e33841b98c1480f7433c7ec82ef15e1007e00f89c280d30eb41bf83b3001603ec00e81b3007e0eb415c80ad2676604409b400b818a00140349843001501a61d693b28017031400282eb036a01ec1d9803f004a00741da83ad00d20ae4166820d04061064068837100163242068c96512c2336494b80e0801700fc00c82ad06e215145d58c8b0ce6002c05f80d1062e50540eb8c8931861b6c2e988ef12fa1caa005c94d12924b9c00585d3021d03160da807b076600fc012801d076a0eb454d8a65117a22ec0628a6302ee293c051836f05720b3410680c90406297c20c80e1a19e404c84b8149042a57c425f9114818b0eb41bf802514ca031415c80c8818b0094a3f8a61076646dc52d82ad29fe0b3452f40a3949e28ec1b78a6280f703ec00e8e3480bb2eac1b8840a80633ce4890402580f600940b083b5075a46c409180490062017203dc0a301f60074012816103820ecc1da83ad0942048463a807b006208dc024855124a65cbc8e040a3804a610cad3407ba23e166486c40498b4211ba012c3b5075a0094024811d0b41012601283b300920eb414680a301c20da406282b9145a187403d40e183a20172051c3b3076a001415c8202804b0ecc01f8049036a009407d83b5075a433c17780a3044e065c809912101c23b2400297a7026d038627084e72236449c88840c5875a4a1415c91bc81470ed41d6811d08dd01261d983b5075a028c024956d023a11bc02ec2b924a5012615c80a3004a00741d980fb076a0eb402491b728fe0704743815b233600641669767035e017405593710211022e1d683b33089012605183b5075a433c1d9803f014600941d983b5075a022c02482ef15e5022e012808b01460eb416e80e1018a07c4112925320ea00c40e193c7202604043cc87c129cd031608e80c482030bbc15688cd25360dc43fd82cd19d231da070c0a307660ed41d680488117028c1d983b5075a0384080808b096a01261018049018904061d9803f004a0bbc8cd80191711038605183b5075a433a051c11d075a0ed41d980a30572038408040a58e0a029423241018446400a076cb2b28fe2cb2070d253237a55b4942827906c9034613b86c30d9202961ad872a81470ae401280a305de022a051c323064a0ecc1d680a32ada494c08e8ffa81470ecc1da83ad014a0e244da928515ae46f405140a587660ed41d68af30406028e024938280f70e2453c4025823a0eb40128fd880bb46dca3f831f02a100967d183b50145007e1b98b18803b06f403d8127057206ec1d980fb076a0eb400e947f28160b1c2218201014e1cc413b9457028e3af42fb942f237a007c13f80a502122e743028cc4803f007c0758a2a803f03ec1008731028e3af40fc401d858e0074166807b057206ec1d983b5075a110ca97801f0a3e10d4218945700ba0094ab693bb0d9e0b9c14a4025837a01ec09382b903760ecc1da83ad015a00fc88890cf1fb24454809911f221a05fc080818f004901769429279005246f458a8eb30211007e2bf801d875a15f400f805d01a200748fc80e0803b034402e801f0afa0eb400e94d71e3e038200ec0d100ba007c2be807b057206ec1d983ad0e9a0384b119285241246f401f8eb3142e11145b6801c81c306f403d81270572) (q (ReplayFast.packedGroup 6 0x444c048a2c82231bc4339838d243222b4545942b153903b6550919b0dce0064360802700ba1d4c23080ed266a2a6a076ca3f153a177ca8d887910865bdc52a405d81da017455340ed80ba1534c218385007e341c1b68c4c80bb017413040cfa686636c9968685089a15e40ef84f680bb017400280ed019e2d52076c67903a5033ea3f811080bb51fc1c19425316a04445aa4035872e0172013d33b2a62073c39d9843019e0014076947f3086033c00283851b5e1534013920f03ae0b3404080350d56523a0ebd04f229d009ec218385236e54bc32e947f004e1534067800525a6399c18686811b8e180490d88ad10c221545b68206839f033ca3f8385308600fc1b680aa819f51fc551405d8d12033a018c03100ba066c03d405d816e00c400581b503720eac0e7805d000a534c0a1405d807e51ac9d9984311aa075c143805d0285075e354822503ad073e018800b128500c61c2800b0762065c129816b03762a6c1d3954d006207940bb882f06d62a9c3088557053e45f429f81cf145a0944be7833114e907961298a9b2a9a05dc0b681e50aae073c14f41e5aa9a2a9a018c00b0762065c0b583a700261354810912121b600c40f082eb256a569c7f541e1864a05242a741d789ca09ba0e8c381007d073e1888a030ef907362aa850b31cd0636084858707990426166810905be1a8c00c961d0632591447e940d0bc61dd20c5c347068a023a060c58713b6018a016d843005a0b3401682ad147e46dc1998a9d0db21bc455086650bbe0af2016c02d236e0ccc918865d04e229ac1208a2d09b60e341578aa0805b46dc11780c11cd200b43899885244a02d20bfc36f14d5059e7ec82f320e9050e1508287145904fe1a086a2826f5c44208403d82ce00f2095c69b0af2040a085d6f5089a152432b932524d626bc23e9711012a044c1f1868705ea5a0412495ce81ef001451f40eb8016004a063c313031a422a043c28700922b6201ec005007a604472f80f70ac2050c11d865f263615fa01ec03d001604aa01ec1cd2b4e0ec41d58333000a002c0a1808702fe51fc01e811d2816042c2de820501d604dca48871f018e173c0e7813e826f129c0028137031503ae075803e831713f413f8f7b21c261dc873410b8762002c01a40c7a5964dbc0c5803e810f050c0e680050762002c0638087037e09bc7818f13006a12942de85792512104420981ef0a7a1c3c32c86c51d6e0144368810b0a2a100c30541cf9d6655b427540c78286001400581c11d7a569c1d880c704061d3401a8eb2839b0ec43a5803d1d2505fe1a98143876200fc114800527a208bc04283b10756238400598112c3e1d2c913824504820a1c222412b876241c2063c3b1007d0226a09809b2f6645ea01ec00b0756057201ac03d048a00d407b961f30220224ab693b300f639a417481b0811300f41228045006a03dcb0f83ab07264cacb4e8391044a60443a5860d039a14f472f8fdb02fd00d601e80f7048a587c01a808903c2031c0bb8e5e818f00f4c0881ff264900d60bc8034806f4d54a388dc6806b00f407b82452c3e031cc08807b07264cac1c882250e96011401b803503ca073472f924b01b2050c1f4812a839b15242bf4037807a0254c0880f7048a587c063807b07264cac2f98391044a1d2c02281ef006e07fc1f093251cbe05fe06c81430257004c136817f0256453c8508f9b085213220bfd133213a3e5c8a58423099104ae2b2909b225e135c7ca411ba1ae09d486d40c782ce0eac11793b306a5011601e80f7048a011406383ab27662dc4b0f40c7807a03dc12280c702f6229a063c07b007a60440b483931cbe03dc08d971104d6031c98d808e808b05a401e80f7048a01141b483932c3e397c08d82012e22031e0f0849a808b0b9417386cf052a00f407b8177023500f602280c7007a09149ef84af1e2609bc0bb945d025614f40e781ff0a5207842218ca1142d04ae02280c7007a0914bf793df2a7e09bcbd68539025615f41e088e10e3e529c3928f20825709141378f13095e4f7c0e740c7818e00f40bf812b078105fe137956d27664eec27582312f2504ae122803d04ee05fc2bf853f04de1cc4118838703a25fbc257804526ba06f409581bf1d263af47c98c33193a35ac6b784ed1ae105fe01e82452fde3c0ca9f826f0e6208c40cd80450256047418f81ef1faa00d4b7c924b2809031e137953f048a031c0e685c6818f0744063858707f1031e12293df095e161c2a8403d807a01160f58e9726560f0201ec1eb0426091402286c903d60f0408e826f2a7e0c7c9ae8e930026031c0bf803f03ae085c7ad86c727be12bc78980e70a7a00f42a84203a6de062c965403d8afa0fac786851126124dbc96582ef0079075e12280450d924d740f583c11d2609bca9f831f03ae5fbc25785d33066080c29f84a700263e4c06382db3186359a063cf33211a031c7658f78840701143638f130a79011610195910089084ead383c0840709bc0f1869b03ff05ec12385392e210116137953f1e060914bf781eb1d2e0c7c1b38609008a43740fc80c7807e3ccc0c58fc8808b09bca9f824503d63a5c18f93df008a07ac74b953f095e09149ef97ef03a209bc18f8f0306ce07fc00280c71b8e2c547db8c792b3a31b48c58b90818f07ac74b826f2a7e3c0c12297ef063e0d9c2578203018e) (ReplayFast.packedGroup 6 0x2c2c15982d7058a13847364073889a2d5c36a86430e7a225c8b09819113e215402a840f01b201cc03a85db2fbe15940ee40759626491c5734073942e2d5c36a86430e7a227c43084bb27da1a240c48afb00c30dcc1bb803e80a7127c5ab404f942e0dc40e8404d809a1222020c0410996014c02a83f1140a013c27e979f0af201342c3800b037e06f41d380730d4610cc72086190eba5cc4749991e809f014c1f8804109fa013caa6805500a60134b7a858700f66044995800b037e06f429784c50d46398423b404f8082014c2c383f1009e1d3402a805307420104026858707e24cac1d59467063261ec759803e80ab0104b7a85873022020402980410b0e0fc427e804d06aa002cbcf805508665bd4b2084cb09fe182cc378fad0b5501563518b62808301041aa804d00aa48142c2800b13522d8a02ac04106ee15f4020804d01060424291851f019a0c0ca4885fa8083147c02984cb0af2010438691c727421d9420992cd320e1b32020c0530af2148c28f85210996015403a83f10a0a0104209933500c2647c376809b00a21bca020c0750a46194c020407580a61484026807480ab014c290804d0e1e01542c785230a3e03344d492050afa0c0cc3e83c129960afa02ac4f10e1e014c291851f0a42013402a808707420e942c788cf0cfa1024042934f060608ac05940878a42014c0268073019a0efc2be89a9240901ce58a8dc713662d8a02ac4f10e1e147c2908053009a0e8c1d780551cc202b4467867d0b5e3c24204405581320ec41d1845b242e1484b7a948f07026212029c03100e6161c28f845b019a00140ba81712c3a014c364870f09e20e0414580312dea0f0418e805513520c3ca3c81010539014e03980310b0e116c0028053019a05d400c851f2dea132c4f0833f083601541c083c105fa520a029c019019a13d402981a10de60bec97e4073a8d605dc02680730a42163a039c0310b0d013e502857d2fb901363468087022a5e7c026804f0c5e18b4314840f232a1822027c68d010e18b490280e70afa5bd408a979f009a013cb0e85230a3e18a42a5862f08b601cc8ca86ed0c124e240e7940d03961744002840d00a101ce0ba819e809f025405a86591d550136043862d01ce5874902857d0c525bd4026990d23a24b2c12c845b030200fa026c0870c5a039cb0e92050afa148c28f8629022a5bd42ae84d5028a03d424096c32cfe013c782818f1e1a406478c90151ff63fcc10782ab009a526403940f5810e18b4073961d240a15f4291851f022a5bd422d804701ea06940cf40f5a4e2166c07a82112f8d013e31484812d8659fc2cd80f51e0a063c121820f15020124098804b0f461e9c400855b229e013cb359136828b021c31680e72c3a48142be81f508b5039e04381152f3e5bd4265855d09aa13fc27e85872c82604499581450016408c02585111e1a004c81180e705f2052c02c877b044239320a2c6290c5e18b434691950b55021e08a979f0d1a5bd4265808730220514c37860b09fe13f4b2097230b560164ad28e4c828b0514b7a80873022045426a857d2c3a45f4a09914d1f32456c245881a828b5bd404398110a7e5c440a3815a810f161cb0e85230a3e0454bcf96f50aba161429d81cd2c56643404a80b500ca075c77d868d0996051449d81d32742072cc4285050b8616ec8ea80870c7a0e820a2d61d09aa11ac965902323a21e740a297fe83af1a3426a800503a64b2c063902283a7073c49d93c5039627820e6c58708b607342c3961d0f5600120e7d7ad083618220e6c1cd0b0a14ec2c3961d022a5e7cb7a855d09aa073c22d840f0d1a074c14b849d0dfe07d4120893b26e5074e34685f520fe5ae430741cf89023be42539641142e511c49382a70ab6108c41e883f0f42209c11f84c0839b161cb7a8a172c3a067e9b29446822b0fc40bb811d033e068408a85872a9a4aec3e481cd1f2635c20e6cf930699061e79780d8822f05d408140bf8ba6177c3cd8cae80bb0064bbe40578c8e2af201ac643030d00b638385ce804f00d401380050059009e02b805d093e009a02bc02700ba00d4016800501b24cdc1bc922500ae116408b8af716162d444fa917315c20e1c05f411786f2489402c405786f200d4a3f802d2b220014912817b266e193c1668057310a00f444a40578bf64f449258350806b00d41be942516aa00641c1932f00b200d406c805d004e015c43a916131fe202a02bc383004e017400c82df06fa00b40e785570a86073432286f100ae51fca8d85e3022d073e2a181cd0de2497c45688552a36176c5a9940d169902ee0a280ba806b009c02e947f284a00b4a8c80d90ea6163c02c8543006a02840e7981931ce22b4283850b10aa32aca8d85db16160bfc65841cf81421bc42aa8557161632acc97840f1962176ca8d887910ea484c8b0859724360fbcbb08e7c806b036425c86450de21cdc64181cf0aaa155c5908cf9325e103c67f844b006a2eaa0e7c0d90a866064c7388ad0a0e420c42a951b0bb612f459041119cfa1b5a076c0170a5900b699d80ed00ba009c1c282cd005a0f04088808102f6590a076c0ed150a19741c281cf01da01743a9802728fe06a45288245266e1874a1c8a82839f03b402e947f267612ac99d8391017d044602e80ed28fe12aa076c0ed061a03b4327802723361b9c02e847314d6)))) (q (q (ReplayFast.packedGroup 6 0x1f459d8b4d035e04645ad41af8daa1154103971a80fb194c03e419d8d1a067403e8651076d067602c84531675059e0b3803e808b0ddc022418586ee01ea0bfc34906ea01ea09cd3a10f51049e2ae80268233035407a40d3895a10f444f889710321fd442a91612d42119c06989031b22492493982831d321e441fe40ff942e03be2a28371024d038616793e4804f009c50b40dd8aba010442040dba4e622a43b586e5142d02fe002807e8163341c641924f1a0101fe54c803580fe00d4553407f83a6295403f8a6b12ea28fc1a4838107161bec01a80db01fe199490d8643115a22ac42a80b1017e2a6c2aa84470df603bc54e8e650b1614fcad180e0817f00640f6950d2ace0372058c5492e2202fc32f834907020ae4a1083c101624cac1f240ff80fe29ac4ba8a3f021e2a8206dc07f14d625d451f838b01b628b415c942d01de03fc927805580aa2a8207fc05906920e0429f854115361d3c1e081e9037e08042bf40ef8db62a7206dd28314d502fe1a4838100f61d3c1d081e303760084194407f806a18c203ac0db03c900d650b98d1073662c4c6d84d500022a6c01a8dc7092e2a4201acaa300ea190c0008a9b250a636c36a86f50a1600d439f889d10861c5c2ed8a9e80eb636c0e6839b00024a140e798b131a2072c1fb866d1536154c0f2850b1059015e321805680ab015403a807f142e0b341cb98950272092a03fd2f5034a075c37e82cd153629ac5168a17016e2a642aa832d115a194c43088a5039e088423f927680eb4bd4535987b145a05b40878a3f06b222a4553924714a90156145807f153201641ec82cd00aa05341e0836b033a0e1cc6b92f502a2074c3258a9d0db61d1444b8aa722c25fb4c598a8a80bf0e6c000404d861233fa01aca6b00be111c36a8157147e006435f8a2d006a1d7c90282d523c214fcc29927b253500d601a8a9b1516017c35f84470daa055c51f871315321264491937b153a2a7c9e2867f0e164e2c07f956a806b29ac389804d053e22fc02f8157147e2a9c0508035117a02fcb97816d00e90136247805f06d601342a4932509a6076483b818480eb1bc436a864300ea281c90f8119096e12c4149405f8d1a017c389859101de2a9a0abc17f03a503bec6d8a1681b7285c0d780a103ad00d61aa86430cca1bc405087130d1a22ec45e8a5d0bb606cc01a921f13ee0dac05191e101b6167465740358daa210cbc183330de2176c42f81570cca484cbb8841f2f16085432181f327f203bc03a8035070e0dac03d41b38c86199436a80a1117a22ec0f98a2d0bb6163439b8879113a22ac8bf86370e7e202cc0c82ad070e0d5c50b86273006120c529419f8d1a0aea0c7cb57033e063c0b58177048a2eaa0cfc1b30472636c12181dd03be0e6c000819f1b5e0e2412380311b4600a42a982112231091e156800507020e6c1de424383660014156838107360ef40d98239091e36bc2a280050702636c0d380311b46090c122c371007d090e3218cf50966154c2bb8849108e21543b596fd276a346a0d9c177036600141c0803f06e2340a120ca3515a5035603c8000804725bc5aa8b53169a2cec0de92f916ad00069a0855d2a9a008c3b284df000247e49429623048606ec2c38269145a091456181f715223e4c06a8240848b15740008a5e8483428484c84872135008e8fc954d04860634a058f110482008a121c48f0486002ca0580f4848755342444241801603d211fd0cf2a92404a11dc3bd1d260a1a11cc39d2766001211bc5db0c86607422581f710c23a7c448856b10bd08d69d383750eba03341da807a845f02dc50b422b8aae10fa114c0e9142d089e183803c84470bac178803d21b1061e33c844e804f009c0c341b3804e06ca051c0270145088601383fe843b009c4174219804e179a10bc0271c8d084e0138da48423009c5af4207804e234a101c0271f4907fe013851a83eb009c66141ef804e35f20f5c027163107960138ad083bf009c6ca41dd804e34920ebc02714c5074e0138aa4839f009c56341cd804e2a520e5c027159906f60138b58834b009c56a419f804e33720c7c02717f906360138b7c8313009c6f3417b804e2c020bcc0270aa105860138d368297009c6e44145804e35ba0a0d247160904b60138b2116162bdc5ac897516b503c646a80f102b904560b0934d284e5fba037c16900dd042e1cd839915c1042607b8af681eb2d5c02080f516aa009c5a6802916b24e845a98b0b0a1e0c8207ac02716b219e4c608b5700b2557c5908b0b26862b8448980e786e2285a066c375031902ce2f18b74804f54c401340a58d921c7c18c4099831601ea043c707014902162a2874280bf2a8402f8058810308e482840758cca1f1c3484055825a161a029cb5b00a60152039c373142d014e5ab84bb00a6127c33286d50c861cec50b854501b201044698b4d16160e3c57093ed15ee0dcc7519555113a15644218b3b2dee042c5a840538cca12ec5ab86d50c864e4c90c836b00a6285c1b98af705be178c7408b5080ab014c5ab86d50c861cf444b916110160e1cc0c889d1086227c42a866502f605e4039807500aa03647228449010260d49f68b4315ea55f422b40819612491c56f40758daa190c39e889722c21e3cc0c407396ae1b54321873d112e4584c0c889d00e605042f293ed169a210c36a873515ee) (q (ReplayFast.packedGroup 6 0x5dc5aa80351966052c00d803931a236846808dcb0e060b746da94810be250b45eb4039806a02fa00dc0350296006c03f403599662d540bb8035016e163a01ad46b003a052c9f48dc70a06340438691b917ae0e2402080d9047a21cc94088a327c20edcb68853f0c362a8200ed40b072a49bc3828139099628149d085050af25342007c00f0781000e1ba969502fe000c9958066802b1b3c9928077000601ec00a80050d9e1b24166800306920bf43b28088802b05dc00a80032a9a01fa00ac2b90006002c0bb807f00ca2a6c0b686e8801f000c03d4009936247b423d400380e2000c148822d001201e41d48387055a024c1c982cb059a01fc09a8069041a003c0f688f5043a015c5538611243e174c0fc8407025d003e001809300e20ea41d28009072601fc09a822d059601a401f807914d6085c05180a10405000e068807104ba0b3415c800b006a15ec00483a5007e01e41d4859b1df2000c0658f271ece00e40488173015212043c187970f4223340988fb109aa003c82f801526f2138cb7c83cf0e8d005621c80b0801f012c93190548007012c12e8c5f0f621e743e2800f1e02007496e8ea9298a000c00a848101be135410a81fd27ce16c41fa8419082e3d1200ec32701bd003e3d987810f621e74054800f01223aa4112801c81bf089479540d180e2097400580350af600247f98f1901ca06b43d98781015202442cd8f5e81970a44a1440938012285a038c0090a2e0ae41638035074a00fc1d4800b01a201c47f9902502920bb410d8093067a1fac3f6879d0f7a076c00a8ea8812750a446d80ca80e3038c01a80d10b360b3415c82c700120e9403c83a901be01c404940df82a600fc7fa8f6b20fa037c62f87b10f6a1fbc078869720c20c9c96e94c5067a156417581fe81e3041446d812481c703442cd8009006a0e9401f83a9062a024c7fa8f6b1eca3eea068c2b900f206841d04071874a01c2049c035074a024c01f40cb807e4094049c2ed021101c603c874f0111002600583a50012161cb0e804701961524c864009874a0ea40058093008e097418a800500124abc1e640358752002c01a81b72c3a3b7403840358752002c81d8a170726166c0d08f7921b64f7480180df035a1ec43ce80352b2e003c4f490d281630594106400980160ea403c8077059a00fc02380cb036e03e4a47847104ba0c540588fe50b3614fca378fdd1f7600147d88f510012108c176821b01b215a42988b0315fa0a8c0bd40b1830241541778ff3204a413407b84230d1e3d9c07180d0811338e4058821d001603cc0448475046603e4509408981e6036471c80b1043a002c078817901f211c40448315063a184c0c586cf05c202541ed843113b503ce71c80b1043a03740de40b19c7202c401f83710c6102c671c8a6b1c721ae42c78d0701e614fc05882b9022103ce3218e391a06320c37b801900160ab423a82b904ca09540889439243e4f3c67e40f1808e00fc63a974d2c3a3d2418b858728ce053406c83712105035e03d8077077d030e018807e812f19dcc604077874a01dcaa68123012e4a14b11940b2a9a008a05dc1eb163617a4586409786ee05ac03f40938016022606c961d13b501de06c837707020e9400582b90dd205b400280ac801b01bc018800d0536100a037c00d28b600bc01dc17700fd00be006852d005e0014016961d037200ec1c0807a808b3e4c04b403b805a05a41d38289227500bea2d800d837e0034100820f0e2601dc2be81bb005e010403f961d001600b40b4801321b23fa40a7803b22ba01bca4387210462427c086907b038a407c11183270bb100ee016857d21b258747f4814f007645348ad85290aba46cc8a081370af20224049400d8082587403b857d0aba002c01681690a66003421c843522ba004c8ad914d21b23fa48a0826d043e011203bc02f037606fc2be855d008201fc2bc80890126060c03b948f028e04ec22e8f9302c101de992811302fa07647e14045829e46ca017c00b008900b6016857d001606ec1d8852f2c3a01140c881d93022044c992402d805e030c4ad83b101fa035c0b4802f284e030cb0e815107561c941a4834f004203cc0479127086a09b403b802d26e6515c00986a306660a1c05d80f120464c641958b9a80ef0894b5a807681e703cc51f8143145608940b340fd818600a41d5928501ae05440b4802f284e1a8c07e97010d0a515407840fd818600bc4ad40f1a7a60a1c57440d7876200bc061895b069200bc0b49427075603c205dc23f222a448c7ec804b0175030e061834901ae0ec40b4802f284e05441d583330266056407e9285265a4f4ca2a828681fb26e407e4159849e4f4c11d40fd82d2509c351850722a2371c5bf818d0ce61b5407e41338d465534099915115d104ce00c929123e60b7c0038e932d6e2cc2061c03d01ae05a4017942707563a1c07998850e4a1c7c0a180c302b103c6099815c81af056c1d88169005e509c1d580f102b605a406b808d069e14da06bc0d72129056e0b4802f03820d24b0a402f806200bc2964097850e0cba017c3ab02d206e41a781b100420ec403f9127086a05bcab68097005e06740bc80b502b506760e4810082a310e40b487270a6d053610880d880430d2401e401f80fa05442ae868d059a0f64009802120b6053400f90d880fb01040de819d16ae) (ReplayFast.packedGroup 6 0xd8494088a30ac6067a011c023027a405c270913e8077010400080dd007500b6016807a80bf02dc000405d82560072004c65f0011015e002800080a705dc000404f87020ddc00e404382222a5a013c067020a0e0405f800f016204042c3401d803a000200fc05504390076002807f003a030c07b836b28d6007c0208a9b002e276a00fc01f027228b200fca6b04f605b44439281114622c400f805514d609ec0b68887250222c41209807154d007e7d381a52ab2075a00ec03f000a055c07b40038736000600e80030002009c02081bd003e3d8c16983a7142e013c1828042809f007408c8002804f007c00e800301aa0dec07a402387de4f2c80e813c803f007400f81bc800706f400e800300a601f2001ca17037a008c001806115ed008e0968a1703a206f41b88b20803b009c7b1802301b206f400e8933142e1514444804f16ae245c44e8057268601749428387073e2c143df8ad880bb2d5c0de8917113a210c02e80a70abd01765ab82f70bb62d4a02bc1bd122e227c4308f6315e22bcc0838ad70732187c94281f12f162bea027c1bd12663d8c04580f3012201dc9a185d3070e1bbc3a0889d112e210c8d3804f13161c640e384dd066a2be2027c1bd01562caca188aea803b03640de80270226190ca058f630046007493780291676285c4448085007e227c1d1885509461cc2021c889007d009e0138b5a8047010c0118105004e03640de804f165e043c5c084bb0daa049c02b889d1086017419987190ba6012a02ec0270086013c59780230be60dd408280cd01fa045202bc1bd276a02ca027c04f0379010e9d0802300e2495402180231ec603640de873500ba2cec9a1806d00ae192c9f0843d09f2227c5918b61132a2b8a02bcb3b268601c43b3838700da04140098f6300ae2c8c47888f316c2027c57182dd00ca032c0fb809d0ba65304c0f8f6f27e6426405c833706720fcc9844057837a1b5403881050a1601cc59c8add032a273459b886100be2244202805680e70194099406d82263d8c0de8b2b1b462de457589cd10ba45dc073919680bb3d8c0674043804601c4089810501b206f45898b170daa01740368b0d0086071c59d888b01061dac9f08b0680db008c048405d8ba6175c02b805f195d010e0de8113162e1b54038810509f22c1c21b80ca8047010c039805d00da02b40538022815b01740218b5700da402403981bd01b202ec4b480ad27e2245a056cf63037a2d5c44e884310be176c5b6942d015902ee5ab9009037a2d8411b934315c501b602e80731ec6010c5ab80d9037a190c942839900da2cec50b8545122e22843b7833b16462c340748ae280db61d4039405d80e6010c06c806d1ec62d5c0de80bb16764d0c05e805d015902f67b181bd1626017602e853f061102ee7b181bd16ae58f471180a70dee02b411b810a815b06f43218ae7045233fa039c1bd00a6010e0138043060a2d6a021c027003a2d6a013cb0b004e036407f81bc804f2c2c01380d9037a2c849f6812715c2491c454876b276a178c5a84027837a2bdc36e802701b201cc3a088a10ede22743ef889f10aa02b43a980bd12ea24f42d280430c8617a405d840f01a62cecb97855731264ee42598129142e235c2168577035605541ee40d3837a190c2078b3b0aae034c583404381b206f40138af70dba01cc3a0889722c202b40218067026e036c2078b3b0aae123415a96de81b706f457b80bd12ea2c3406c81bd004e2bdc05e82d90dba01cc3a08897234e458473f862106bd02f60de8af70dba009c06c80730e82225c8b080ad0b62010c06d8059017a04ec0338137165608ac59d844d081e024c5918bab0ce639fa09dc1bd0c96227c42a85e92a362c8c2e98b270aae034a06dc043037a2bdc36e802700e61d0444b9161015a5cbc0a08baa80e706f40398af6817b06f499f80bd112e2cec8b0844d081e2c8cc6c8e7f012619cc5d540ad827606f457b80d901b603642ab8b3b0aaa04ec02181bd15ee285c372889722c2490409f8b2322fa0364021855716761d4c0bc86b5015904fe0de8af701b2285c372889722c222742ab8b3b0df2163436e873505b25fac441813f0d6a2b8209fc0d90aae2cec22684c702f214f209dc043037a2bdc67f89751625010e0de8af700c2285a00dc04300350076346801c803f007c00d407d80fa006a04bc097003504e6c3d801a80471a340114137aaae006a099c18700350336066801a822b045400d413186a2006a097c1c3003500de3468036824b41b400d4123827e006a089d2f50035043e087801a8117022c00d40398072006a086c1630035042669d801a820b0b3400d41018f12006a07ec75d00350316062801a81f307ec00d40f3a3f2006a012c68d004903c6210801a81cb133400d40e38d1a47da06fc3d500350346b3e801a819762ec00d40bfaf96006a05bd8b1003502c6164801a8153602400d40a3b102006a049c69f00350246a91801a8113444c00d4083a63e006a03cd28b003501de92d801a80e319e400d40698cee006a033c65300350196328801a80bf193400d40578d3a006a025c6a30035010e11a80048073010cb85403588a2040200dc01b006a020c2c7805f16a900d65aa817716aa006c06c803508d214b46d08dc70b1e636c6b59147076e0e6c942807f1b7e00140ca8e29003211e46db401b96aa))) (q (ReplayFast.packedGroup 5 0x12a40074015ac1e0102004c431003e001403584a901c205c429c961d088e005401280fb023e0c6c1338008804b007c00284310032133c38e83012ace00d401e9251010e0094086403d803202bc2dd876904b2082a01ac1a301ad00aeb0e802d0002001c00f80050056029401e8471006a010629c8116807b007cb0e802d008e00aeb0e802d0002001c00f80050056038401e8471086a0d2c047815f003e001403580630ade035c0d18081124e3d9c7f990911f6100f6000802d000e00d429c8015ac3a007c00281750532040c12b871f03c60c6a003c01f000a111c06c89db0a5a5874265817502e2001c9b595af086a4bfc1ed8257002a03b41d780e4802b078c18e400781b2276c29681750996587400f8005000e00541f287e108e2011a00ac52d02e205d426593e52c3a007c00280ed002a5f0c09a85050d921c3c18d965104b6012a00ac4cb088e106c1ed820903a9001e06c89db0a5a05d400f800509964f9400c84f10862001c081800f002a1d84076956700ca04c2016c001036a524c0058053005a00f4000804b0106025ca6081b5037201940548123003e00140bb8063034e1c4402e804300b2010202ec1b9036a007c0028447078e04bc01a80950a72040a021c17705d6065c037800b0336448402190bf2232406c86a8cdf1fcd01662a985571b4d01066b88d630aaa010202accf103de327c0778d7e80a700f400080630966007c037802d009e014c0cd807b004242c429a899d1ac5014e01e800100c6013c037819b037206d4005807b0026066425384c500a30fb4a3840419ae242c410c972109de1b546b6403d80620002016c02d0e1a0102016c05f005a00f406c84b30002358c01494bf01824e845e28d752826002c0cd802323020a1a020d2df000100f601e8fe30082017c014844731ca636c7b18579013600740288019239a105406c924b13b50106c6d8f630e1a132c04d805c807b1b1c8e3402d80020b0402f84b900b10036006802c804f002c28c8387004e0b7c9d38375049a1dfc11d9504804f009c01e801e804f0e1c0c2401f8002014c013804102ee007a029c04100bd009e029800102ee000400e8a6b00820154018810500c2019c027802727622a6c194853f00d201c40398075014201b452e407580c22b142618abe80e761740bc407180820e1c06480a301f101a6265801900d21c3ca06833f05c605d40498f8a80db29ac03080a10daa14fc0208055003a1d4c97984c30352617465740618082017c55340418082014e029807e8083010423681a5045e01d2020c04100a608bc31840418c864ce47b1954d2fba28b400e8a6b070e14fc161823d05aa) (q (ReplayFast.packedGroup 4 0x37c3984003807600040078003000e0ec400281931ec6036408d83a70ece18a49a180eb031e5534b1193a10016007400c82eb032e0094071981f004601240fa8c9f197a151418440038012000c0024009800a003c00480070016004c9a0818e801300fc002800d000a03640048145000200442a9946b042500460078005000251ac014814d22ad00260028f6301b215141b8800919020004942946b19fe0c846784009800a4a14004400db1b60002004c0051ec603642a28371009900160008007033600340038001000a00c402d400580020014003819b004e0042002c001000e06640cd8197000a0bac06c802d0056002c01880130022008480c8f95229e452c00484e11fca00d40f08227023500d6175807b0faa0c2c83c4021802612cc010843300a100b6000800703360032015c04f00550086011802080570004003819b000a005e0dc8098800f000406c800713b5002627080c6800f5874003800f01da011a003c02b2c3a003c0048175000e41547f280b503020aa400b803e80570ac406c4021894e0152007c04f0042003c1a48056804300040cd802100f500960258013006e408c8a882f909c2078200ac00f01ca4daa004c179005a007c0008005000e0024a0080c0801300b40008007003e00140158431002a0f2400481210862) (ReplayFast.packedGroup 3 0x7c002800300020e4c00d4005809e00ec0018005003a042406c8105002a276a002c0010332000c003808900ca0074018802f000a066c079810500f2013c9d8932b1ec208140628044800f000c00e8031005e00140dd8006800b0d2400240078006017c003804f006201bc0cc819b0006041400e8017024a02340cc8031023a069c06c8485000610bc06280390046368c04f8055112637740c48d1117ce331432480e8800f001c0ba8000800f00ec00e8003000e00cc2bc9711037206d4078828502f1001e00e80190006000414c81b9036a079c07880d0800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36791 : (runProg 6 (evenMask 217) (s36791,get4 s36791 0) p36791).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h42 h64 h77 h78 h86 h91 h96 h104 h106 h109 h111 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s36791 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,(R Z7242 u104 104),(R u1 Z4 1)⟩,⟨Z950,Z4720,Z950,Z950⟩,⟨Z1794,Z5312,Z1794,Z1794⟩,⟨Z2706,Z5856,Z2706,Z2706⟩⟩,⟨⟨(R u68 Z167 68),Z3835,Z7567,(R u68 Z167 68)⟩,⟨Z1135,(R Z4842 u78 78),Z1135,Z1135⟩,⟨Z1977,(R Z5420 u91 91),Z1977,Z1977⟩,⟨(R u117 Z2844 117),Z6358,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4112 u15 15),(R Z7763 u111 111),(R u1 Z389 1)⟩,⟨Z1319,(R Z4950 u15 15),Z1319,Z1319⟩,⟨Z2239,(R (R Z5547 u42 42) u106 106),Z2239,Z2239⟩,⟨(R u57 Z3014 57),(R (R Z6730 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z664,Z4413,Z664,Z664⟩,⟨(R u96 (R u86 Z1537 86) 96),(R Z5055 u15 15),(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨(R (R Z2502 u104 104) u111 111),Z5732,(R (R Z2502 u104 104) u111 111),(R (R Z2502 u104 104) u111 111)⟩,⟨Z3373,Z6999,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3689,(R (R (R Z7291 u64 64) u111 111) u128 128),(R u65 Z23 65)⟩,⟨(R u4 Z989 4),(R (R Z4748 u15 15) u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1828 4),Z5334,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2729 53),Z5974,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),Z3878,(R (R (R Z7631 u64 64) u111 111) u128 128),(R u77 (R u65 Z218 65) 77)⟩,⟨Z1176,(R (R (R Z4864 u42 42) u78 78) u106 106),Z1176,Z1176⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z5457 u91 91),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R (R Z2909 u104 104) u128 128),(R (R Z6446 u64 64) u128 128),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4242,(R (R (R Z7795 u64 64) u111 111) u128 128),(R (R Z488 u78 78) u106 106)⟩,⟨Z1343,(R (R (R Z4969 u15 15) u42 42) u106 106),Z1343,Z1343⟩,⟨Z2274,Z5582,Z2274,Z2274⟩,⟨Z3092,(R Z6787 u104 104),Z3092,Z3092⟩⟩,⟨⟨(R u77 Z743 77),Z4549,(R u77 Z743 77),(R u77 Z743 77)⟩,⟨(R Z1605 u91 91),(R Z5218 u91 91),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2600,(R (R Z5757 u42 42) u106 106),Z2600,Z2600⟩,⟨Z3425,Z7042,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3756,Z7449,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z4790 u78 78),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u53 Z1887 53),(R (R Z5373 u42 42) u106 106),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2754 53),Z6114,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z307 u15 15),(R (R (R Z4009 u42 42) u78 78) u106 106),(R (R Z7681 u64 64) u128 128),(R Z307 u15 15)⟩,⟨(R u96 Z1216 96),(R Z4892 u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2052,(R Z5478 u91 91),Z2052,Z2052⟩,⟨(R u121 Z2933 121),Z6550,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z545 u91 91),Z4306,(R (R Z7829 u64 64) u128 128),(R Z545 u91 91)⟩,⟨(R Z1419 u32 32),(R Z5006 u15 15),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2362,(R (R Z5668 u42 42) u106 106),Z2362,Z2362⟩,⟨(R Z3181 u64 64),(R (R Z6855 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z806 u78 78),(R (R Z4579 u42 42) u106 106),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5255,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2648,(R (R Z5780 u42 42) u106 106),Z2648,Z2648⟩,⟨Z3493,(R (R Z7106 u64 64) u128 128),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3789,(R (R Z7500 u64 64) u128 128),(R u4 Z149 4)⟩,⟨(R u86 Z1116 86),(R (R Z4810 u78 78) u91 91),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z1945,Z5402,Z1945,Z1945⟩,⟨Z2806,Z6206,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4061 u15 15) u91 91),Z7734,(R u4 Z340 4)⟩,⟨(R u121 Z1270 121),(R (R (R Z4927 u15 15) u42 42) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2196,(R Z5508 u91 91),Z2196,Z2196⟩,⟨(R u121 Z2973 121),(R Z6658 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4361 u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1473 u13 13),(R Z5024 u15 15),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨Z2456,Z5706,Z2456,Z2456⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),Z6934,(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u86 Z891 86),Z4677,(R u86 Z891 86),(R u86 Z891 86)⟩,⟨Z1744,Z5281,Z1744,Z1744⟩,⟨Z2679,Z5812,Z2679,Z2679⟩,⟨Z3570,(R (R Z7157 u64 64) u128 128),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3635,(R Z7251 u104 104),(R u1 Z9 1)⟩,⟨(R Z967 u91 91),Z4732,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1802,(R Z5318 u91 91),Z1802,Z1802⟩,⟨Z2713,Z5861,Z2713,Z2713⟩⟩,⟨⟨(R u68 Z171 68),Z3858,(R Z7582 u104 104),(R u68 Z171 68)⟩,⟨Z1151,(R Z4848 u78 78),Z1151,Z1151⟩,⟨Z1984,(R Z5425 u91 91),Z1984,Z1984⟩,⟨(R u117 Z2848 117),Z6374,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4189,(R (R Z7768 u64 64) u128 128),(R u65 Z422 65)⟩,⟨Z1327,(R (R Z4955 u15 15) u91 91),Z1327,Z1327⟩,⟨Z2247,Z5552,Z2247,Z2247⟩,⟨(R u121 Z3028 121),Z6738,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z668,Z4420,Z668,Z668⟩,⟨Z1564,(R (R Z5198 u42 42) u106 106),Z1564,Z1564⟩,⟨(R (R Z2506 u104 104) u128 128),Z5741,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3384,(R (R Z7008 u64 64) u128 128),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3696,Z7416,(R u65 Z27 65)⟩,⟨(R u68 Z1004 68),(R (R Z4769 u78 78) u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1836 4),Z5339,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2737 117),(R Z6006 u104 104),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z249 u22 22),Z3882,(R Z7649 u111 111),(R Z249 u22 22)⟩,⟨Z1180,(R Z4869 u78 78),Z1180,Z1180⟩,⟨(R Z2029 u111 111),(R Z5462 u91 91),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2916 57),Z6486,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z493,Z4252,(R Z7803 u104 104),Z493⟩,⟨Z1352,(R Z4975 u15 15),Z1352,Z1352⟩,⟨Z2285,Z5586,Z2285,Z2285⟩,⟨(R Z3099 u128 128),Z6814,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z771,(R (R Z4562 u42 42) u106 106),Z771,Z771⟩,⟨(R u96 Z1637 96),Z5224,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2608,(R (R Z5768 u42 42) u106 106),Z2608,Z2608⟩,⟨Z3451,Z7072,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3761,(R Z7458 u111 111),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1062 117),(R Z4795 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1907 117),(R (R Z5379 u42 42) u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2759 53),Z6134,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z317,(R Z4032 u78 78),Z7688,Z317⟩,⟨(R u86 Z1221 86),(R Z4897 u78 78),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R u57 Z2099 57),(R Z5490 u91 91),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2938 121),Z6594,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4313 u91 91),(R Z7835 u104 104),(R u4 Z554 4)⟩,⟨(R u96 Z1433 96),(R Z5010 u15 15),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u109 Z2376 109),Z5673,(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨(R (R Z3205 u125 125) u128 128),(R (R Z6877 u64 64) u128 128),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4584 u42 42) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1689 65),Z5265,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2660,(R (R Z5784 u42 42) u106 106),Z2660,Z2660⟩,⟨Z3503,(R (R Z7127 u64 64) u128 128),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3797,(R (R Z7511 u64 64) u128 128),(R u4 Z153 4)⟩,⟨(R u86 Z1120 86),(R Z4815 u78 78),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z1949,Z5406,Z1949,Z1949⟩,⟨(R u53 Z2810 53),(R Z6222 u111 111),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4073 u15 15),(R (R Z7740 u64 64) u128 128),(R u4 Z347 4)⟩,⟨(R Z1282 u91 91),(R Z4933 u15 15),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2210,Z5525,Z2210,Z2210⟩,⟨(R u121 Z2979 121),Z6674,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4366 u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1495 u125 125),(R Z5038 u15 15),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2463,(R (R Z5712 u42 42) u106 106),Z2463,Z2463⟩,⟨(R (R Z3263 u111 111) u125 125),Z6957,(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R u86 Z901 86),Z4686,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R Z1762 u106 106),Z5292,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2692,Z5838,Z2692,Z2692⟩,⟨Z3579,(R (R Z7169 u64 64) u128 128),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3642,(R Z7259 u104 104),(R u1 Z13 1)⟩,⟨(R u4 Z973 4),(R (R Z4737 u15 15) u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1813,(R Z5324 u91 91),Z1813,Z1813⟩,⟨Z2717,Z5866,Z2717,Z2717⟩⟩,⟨⟨(R u1 Z176 1),Z3862,Z7590,(R u1 Z176 1)⟩,⟨Z1160,(R Z4855 u78 78),Z1160,Z1160⟩,⟨Z1998,(R Z5430 u91 91),Z1998,Z1998⟩,⟨(R Z2880 u64 64),Z6402,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R (R Z4213 u42 42) u106 106),(R (R Z7781 u64 64) u128 128),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1331,(R (R Z4960 u15 15) u91 91),Z1331,Z1331⟩,⟨Z2252,Z5558,Z2252,Z2252⟩,⟨(R Z3050 u91 91),(R Z6742 u104 104),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨Z672,Z4501,Z672,Z672⟩,⟨(R u96 Z1581 96),Z5204,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5748,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3390,(R (R Z7015 u64 64) u128 128),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3726,(R Z7428 u104 104),(R u65 Z31 65)⟩,⟨(R u68 Z1012 68),(R Z4777 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1853 68),Z5362,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2742 117),(R (R Z6026 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u86 Z264 86),Z3886,(R Z7661 u104 104),(R u86 Z264 86)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z4883 u78 78),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2036,(R (R (R Z5468 u42 42) u91 91) u106 106),Z2036,Z2036⟩,⟨(R u57 Z2921 57),Z6506,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4273 u42 42) u106 106),Z7810,(R Z518 u15 15)⟩,⟨Z1367,(R Z4991 u15 15),Z1367,Z1367⟩,⟨(R Z2291 u106 106),Z5657,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3103 u128 128),(R (R Z6828 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4567 u42 42) u106 106),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u96 Z1644 96),Z5231,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2613,(R (R Z5772 u42 42) u106 106),Z2613,Z2613⟩,⟨Z3469,(R (R Z7081 u64 64) u128 128),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3775,(R (R Z7473 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1103 86),(R (R Z4801 u78 78) u91 91),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5386,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u117 Z2782 117),(R Z6158 u111 111),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z328,(R Z4039 u78 78),(R (R Z7717 u64 64) u128 128),Z328⟩,⟨(R u96 Z1226 96),(R Z4901 u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5498 u91 91),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R (R u121 Z2945 121) u125 125),(R (R Z6626 u64 64) u128 128),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4330 u42 42) u91 91) u106 106),(R (R (R Z7842 u64 64) u104 104) u128 128),(R u4 Z561 4)⟩,⟨(R u96 Z1439 96),(R (R (R Z5015 u15 15) u42 42) u106 106),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R Z2400 u78 78) u106 106),Z5677,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R Z3209 u125 125),Z6886,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4588 u42 42) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1700 65),(R (R Z5270 u42 42) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2665,(R (R Z5788 u42 42) u106 106),Z2665,Z2665⟩,⟨Z3540,(R Z7134 u111 111),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3806,Z7522,(R u4 Z158 4)⟩,⟨(R u86 Z1124 86),(R Z4820 u78 78),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1968,Z5410,Z1968,Z1968⟩,⟨(R u53 Z2820 53),Z6298,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4085 u15 15),Z7749,(R u68 Z361 68)⟩,⟨Z1302,(R (R Z4937 u15 15) u91 91),Z1302,Z1302⟩,⟨Z2223,Z5533,Z2223,Z2223⟩,⟨(R u57 Z3000 57),Z6694,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u109 (R u77 Z638 77) 109),(R (R Z4384 u42 42) u106 106),(R u109 (R u77 Z638 77) 109),(R u109 (R u77 Z638 77) 109)⟩,⟨Z1510,(R Z5044 u15 15),Z1510,Z1510⟩,⟨Z2472,(R (R Z5716 u42 42) u106 106),Z2472,Z2472⟩,⟨Z3339,(R Z6976 u104 104),Z3339,Z3339⟩⟩,⟨⟨Z917,Z4694,Z917,Z917⟩,⟨Z1770,Z5297,Z1770,Z1770⟩,⟨Z2697,Z5843,Z2697,Z2697⟩,⟨Z3585,Z7198,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3675,(R (R (R Z7282 u64 64) u104 104) u128 128),(R u1 Z17 1)⟩,⟨(R u4 Z982 4),(R (R Z4744 u15 15) u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1818,Z5329,Z1818,Z1818⟩,⟨(R u53 Z2724 53),Z5871,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3874,(R (R Z7617 u64 64) u128 128),(R u65 Z208 65)⟩,⟨Z1166,(R (R (R Z4859 u42 42) u78 78) u106 106),Z1166,Z1166⟩,⟨Z2003,(R Z5451 u91 91),Z2003,Z2003⟩,⟨(R Z2885 u64 64),Z6422,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z461,Z4234,(R Z7788 u111 111),Z461⟩,⟨Z1337,(R (R Z4964 u15 15) u91 91),Z1337,Z1337⟩,⟨(R Z2266 u42 42),Z5571,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3074 u64 64),(R (R Z6763 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u77 Z733 77),Z4528,(R u77 Z733 77),(R u77 Z733 77)⟩,⟨(R u96 Z1588 96),(R Z5211 u91 91),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2576,Z5752,Z2576,Z2576⟩,⟨Z3417,(R (R Z7033 u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3732,Z7442,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1018,(R Z4783 u78 78),Z1018,Z1018⟩,⟨(R u68 Z1864 68),Z5369,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2748 117),Z6094,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z291,(R Z3988 u78 78),(R (R Z7672 u64 64) u128 128),Z291⟩,⟨(R u96 (R u86 Z1210 86) 96),(R Z4888 u78 78),(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨Z2044,(R (R (R Z5472 u42 42) u91 91) u106 106),Z2044,Z2044⟩,⟨(R u57 Z2928 57),(R (R Z6530 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z540 u91 91),Z4294,(R (R Z7817 u64 64) u128 128),(R Z540 u91 91)⟩,⟨Z1404,(R Z4997 u15 15),Z1404,Z1404⟩,⟨(R u109 (R u77 Z2328 77) 109),(R (R Z5663 u42 42) u106 106),(R u109 (R u77 Z2328 77) 109),(R u109 (R u77 Z2328 77) 109)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6845 u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u96 Z792 96),(R (R Z4573 u42 42) u106 106),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5247,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2639,(R (R Z5776 u42 42) u106 106),Z2639,Z2639⟩,⟨Z3475,Z7091,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3782,(R (R Z7482 u64 64) u128 128),(R u4 Z144 4)⟩,⟨(R u86 Z1110 86),(R (R Z4806 u78 78) u91 91),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z1935,Z5397,Z1935,Z1935⟩,⟨(R u117 (R u86 Z2786 86) 117),Z6182,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨Z333,(R Z4056 u15 15),(R (R Z7729 u64 64) u128 128),Z333⟩,⟨(R u57 Z1242 57),(R (R Z4922 u15 15) u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2191,(R Z5504 u91 91),Z2191,Z2191⟩,⟨(R u57 Z2950 57),(R Z6642 u111 111),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4350 u91 91),(R (R Z7848 u64 64) u128 128),(R u68 Z574 68)⟩,⟨Z1469,(R (R (R Z5019 u15 15) u42 42) u106 106),Z1469,Z1469⟩,⟨Z2418,Z5696,Z2418,Z2418⟩,⟨(R Z3233 u64 64),(R (R Z6900 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z879,Z4616,Z879,Z879⟩,⟨(R Z1734 u42 42),(R (R Z5274 u42 42) u106 106),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2669,Z5801,Z2669,Z2669⟩,⟨Z3547,(R (R Z7144 u64 64) u128 128),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3828,(R (R (R Z7556 u64 64) u104 104) u128 128),(R u68 Z163 68)⟩,⟨(R u86 Z1128 86),(R Z4825 u78 78),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R Z1972 u104 104),Z5414,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u117 Z2834 117),(R Z6338 u111 111),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4100 u15 15),(R (R Z7756 u104 104) u111 111),(R u68 Z372 68)⟩,⟨Z1313,(R Z4943 u15 15),Z1313,Z1313⟩,⟨Z2235,(R (R Z5542 u42 42) u106 106),Z2235,Z2235⟩,⟨(R u57 Z3010 57),Z6716,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u109 (R u77 Z644 77) 109),Z4405,(R u109 (R u77 Z644 77) 109),(R u109 (R u77 Z644 77) 109)⟩,⟨(R u96 Z1530 96),(R Z5048 u15 15),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2479 u64 64),Z5721,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3353,(R (R Z6991 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z938,Z4708,Z938,Z938⟩,⟨Z1787,Z5308,Z1787,Z1787⟩,⟨Z2701,Z5849,Z2701,Z2701⟩,⟨Z3593,(R Z7221 u104 104),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,(R (R Z7247 u64 64) u128 128),(R u1 Z5 1)⟩,⟨Z956,Z4721,Z956,Z956⟩,⟨Z1796,(R Z5313 u91 91),Z1796,Z1796⟩,⟨Z2707,Z5858,Z2707,Z2707⟩⟩,⟨⟨(R u68 Z168 68),Z3837,Z7576,(R u68 Z168 68)⟩,⟨Z1137,(R Z4843 u78 78),Z1137,Z1137⟩,⟨Z1979,(R (R (R Z5421 u42 42) u91 91) u106 106),Z1979,Z1979⟩,⟨(R u117 Z2845 117),Z6362,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4114 u15 15),(R (R Z7765 u64 64) u128 128),(R u65 Z415 65)⟩,⟨Z1320,(R Z4951 u15 15),Z1320,Z1320⟩,⟨(R Z2240 u111 111),(R (R Z5548 u42 42) u106 106),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u57 Z3015 57),Z6733,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z665,Z4414,Z665,Z665⟩,⟨(R u96 Z1539 96),(R Z5056 u15 15),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R (R Z2503 u111 111) u128 128),Z5734,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3375,(R (R Z7000 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3690,(R (R Z7292 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u4 Z990 4),(R (R Z4749 u15 15) u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1831 4),Z5336,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2732 53),Z5978,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),Z3879,(R (R Z7632 u64 64) u128 128),(R u77 (R u65 Z219 65) 77)⟩,⟨Z1177,(R (R (R Z4865 u42 42) u78 78) u106 106),Z1177,Z1177⟩,⟨(R Z2026 u104 104),(R Z5459 u91 91),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R (R Z2910 u104 104) u128 128),Z6450,(R (R Z2910 u104 104) u128 128),(R (R Z2910 u104 104) u128 128)⟩⟩,⟨⟨(R Z490 u106 106),Z4246,(R (R Z7796 u64 64) u128 128),(R Z490 u106 106)⟩,⟨Z1346,(R Z4970 u15 15),Z1346,Z1346⟩,⟨Z2275,Z5583,Z2275,Z2275⟩,⟨Z3093,Z6789,Z3093,Z3093⟩⟩,⟨⟨(R u77 Z745 77),Z4551,(R u77 Z745 77),(R u77 Z745 77)⟩,⟨(R u96 Z1633 96),(R Z5219 u91 91),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2601,(R (R Z5758 u42 42) u106 106),Z2601,Z2601⟩,⟨Z3427,(R (R Z7052 u64 64) u128 128),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3757,(R Z7450 u111 111),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z4792 u78 78),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u117 Z1900 117),(R (R Z5375 u42 42) u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2755 53),Z6118,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z311,(R (R (R Z4010 u42 42) u78 78) u106 106),(R (R Z7684 u64 64) u128 128),Z311⟩,⟨(R u96 Z1217 96),(R Z4894 u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2053,(R Z5479 u91 91),Z2053,Z2053⟩,⟨(R u121 Z2934 121),Z6562,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z546,Z4309,(R (R (R Z7831 u64 64) u111 111) u128 128),Z546⟩,⟨(R Z1420 u32 32),(R Z5007 u15 15),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2363,(R (R Z5669 u42 42) u106 106),Z2363,Z2363⟩,⟨(R Z3182 u64 64),(R (R Z6862 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z811,(R (R Z4581 u42 42) u106 106),Z811,Z811⟩,⟨Z1659,Z5256,Z1659,Z1659⟩,⟨Z2649,(R (R Z5781 u42 42) u106 106),Z2649,Z2649⟩,⟨Z3495,Z7114,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3792,Z7501,(R u4 Z150 4)⟩,⟨(R u86 Z1117 86),(R (R Z4811 u78 78) u91 91),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z1946,Z5403,Z1946,Z1946⟩,⟨(R u53 Z2807 53),(R Z6210 u104 104),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4062 u15 15) u91 91),(R Z7735 u104 104),(R u4 Z341 4)⟩,⟨(R u121 Z1271 121),(R Z4928 u15 15),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2198,Z5521,Z2198,Z2198⟩,⟨(R u121 Z2974 121),(R (R Z6662 u104 104) u111 111),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4362 u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u77 Z1476 77),(R Z5025 u15 15),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨Z2458,(R (R Z5708 u42 42) u106 106),Z2458,Z2458⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z6940 u104 104),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u86 Z895 86),Z4678,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1750,Z5282,Z1750,Z1750⟩,⟨Z2680,Z5813,Z2680,Z2680⟩,⟨Z3574,(R (R Z7160 u104 104) u111 111),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3637,Z7252,(R u1 Z10 1)⟩,⟨(R Z968 u91 91),(R (R Z4734 u15 15) u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1803,(R Z5320 u91 91),Z1803,Z1803⟩,⟨Z2714,Z5862,Z2714,Z2714⟩⟩,⟨⟨(R u68 Z172 68),Z3859,Z7586,(R u68 Z172 68)⟩,⟨Z1155,(R (R (R Z4849 u42 42) u78 78) u106 106),Z1155,Z1155⟩,⟨Z1986,(R Z5427 u91 91),Z1986,Z1986⟩,⟨Z2857,(R Z6378 u104 104),Z2857,Z2857⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z4190,Z7772,(R u77 (R u65 Z424 65) 77)⟩,⟨Z1328,(R (R (R (R Z4956 u15 15) u42 42) u91 91) u106 106),Z1328,Z1328⟩,⟨Z2248,Z5555,Z2248,Z2248⟩,⟨(R u121 Z3036 121),Z6739,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z669,(R (R Z4473 u42 42) u106 106),Z669,Z669⟩,⟨Z1566,Z5199,Z1566,Z1566⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5744,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3385,Z7009,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3719,Z7419,(R u65 Z28 65)⟩,⟨(R u68 Z1006 68),(R Z4770 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1837 4),(R (R Z5353 u42 42) u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2738 117),Z6010,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z250,Z3883,(R (R Z7651 u64 64) u128 128),Z250⟩,⟨Z1181,(R Z4870 u78 78),Z1181,Z1181⟩,⟨Z2032,(R (R (R Z5464 u42 42) u91 91) u106 106),Z2032,Z2032⟩,⟨(R u57 Z2917 57),(R (R Z6490 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4253 u91 91),(R (R Z7805 u104 104) u111 111),(R Z514 u15 15)⟩,⟨Z1358,(R Z4976 u15 15),Z1358,Z1358⟩,⟨Z2287,(R (R Z5653 u42 42) u106 106),Z2287,Z2287⟩,⟨(R Z3100 u128 128),(R (R Z6817 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z773,(R (R Z4564 u42 42) u106 106),Z773,Z773⟩,⟨(R u96 Z1638 96),(R (R Z5225 u42 42) u106 106),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2609,(R (R Z5769 u42 42) u106 106),Z2609,Z2609⟩,⟨Z3455,Z7073,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3762,(R (R Z7460 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1064 117),(R Z4796 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1909 117),(R (R Z5380 u42 42) u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2761 53),Z6142,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z322,(R Z4033 u78 78),(R (R Z7696 u64 64) u128 128),Z322⟩,⟨(R u96 (R u86 Z1222 86) 96),(R Z4898 u78 78),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z5492 u91 91),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u121 Z2942 121),(R (R Z6598 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4314 u91 91),(R (R (R Z7836 u64 64) u104 104) u128 128),(R u4 Z555 4)⟩,⟨Z1435,(R Z5011 u15 15),Z1435,Z1435⟩,⟨(R u109 Z2377 109),Z5674,(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨(R (R Z3206 u125 125) u128 128),(R (R Z6880 u64 64) u128 128),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4585 u42 42) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1692 65),Z5266,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2661,(R (R Z5785 u42 42) u106 106),Z2661,Z2661⟩,⟨Z3505,Z7128,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3801,Z7513,(R u4 Z155 4)⟩,⟨(R u86 Z1121 86),(R (R (R Z4816 u42 42) u78 78) u106 106),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z1950,Z5407,Z1950,Z1950⟩,⟨(R u53 Z2817 53),Z6226,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4077 u15 15),(R Z7742 u104 104),(R u4 Z351 4)⟩,⟨Z1288,(R Z4934 u15 15),Z1288,Z1288⟩,⟨Z2214,Z5530,Z2214,Z2214⟩,⟨(R u121 Z2981 121),(R Z6678 u111 111),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4368 u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1500,(R Z5041 u15 15),Z1500,Z1500⟩,⟨Z2465,(R (R Z5713 u42 42) u106 106),Z2465,Z2465⟩,⟨Z3331,(R (R Z6958 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R u86 Z903 86),Z4689,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R Z1763 u106 106),Z5293,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2693,Z5839,Z2693,Z2693⟩,⟨Z3581,(R (R (R Z7171 u64 64) u111 111) u128 128),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3645,(R (R Z7264 u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R u4 Z976 4),(R (R Z4739 u15 15) u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1814,(R Z5325 u91 91),Z1814,Z1814⟩,⟨Z2718,Z5867,Z2718,Z2718⟩⟩,⟨⟨(R u65 Z202 65),Z3866,(R (R Z7596 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1161,(R Z4856 u78 78),Z1161,Z1161⟩,⟨Z2000,(R (R (R Z5444 u42 42) u91 91) u106 106),Z2000,Z2000⟩,⟨(R Z2881 u64 64),Z6406,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R (R Z4214 u42 42) u106 106),(R (R Z7784 u104 104) u111 111),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1334,(R (R Z4961 u15 15) u91 91),Z1334,Z1334⟩,⟨Z2259,Z5566,Z2259,Z2259⟩,⟨Z3052,Z6744,Z3052,Z3052⟩⟩,⟨⟨(R Z676 u13 13),Z4509,(R Z676 u13 13),(R Z676 u13 13)⟩,⟨(R u96 Z1582 96),Z5205,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5749,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3412,(R (R Z7021 u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3727,Z7430,(R u65 Z32 65)⟩,⟨(R u68 Z1013 68),(R Z4780 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1854 68),(R (R Z5363 u42 42) u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2744 117),Z6054,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u86 Z270 86),(R (R Z3934 u42 42) u106 106),Z7665,(R u86 Z270 86)⟩,⟨(R Z1207 u32 32),(R Z4884 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2038,(R (R (R Z5469 u42 42) u91 91) u106 106),Z2038,Z2038⟩,⟨(R u57 Z2922 57),(R Z6510 u104 104),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z523,(R (R Z4274 u42 42) u106 106),(R (R Z7811 u64 64) u128 128),Z523⟩,⟨Z1394,(R (R (R Z4992 u15 15) u42 42) u106 106),Z1394,Z1394⟩,⟨(R Z2292 u106 106),Z5658,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3104 u128 128),(R (R Z6838 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4568 u42 42) u106 106),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u96 Z1646 96),Z5232,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2623,(R (R Z5773 u42 42) u106 106),Z2623,Z2623⟩,⟨Z3470,Z7086,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3776,(R (R Z7476 u104 104) u111 111),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1104 86),(R (R Z4802 u78 78) u91 91),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5387,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u117 (R u86 Z2783 86) 117),Z6162,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨Z329,(R Z4045 u78 78),(R (R (R Z7722 u64 64) u104 104) u128 128),Z329⟩,⟨(R u96 Z1228 96),(R Z4902 u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5500 u91 91),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z2946,(R Z6630 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4331 u42 42) u91 91) u106 106),(R (R Z7845 u64 64) u128 128),(R u4 Z563 4)⟩,⟨(R Z1444 u91 91),(R (R (R Z5016 u15 15) u42 42) u106 106),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2406,Z5678,Z2406,Z2406⟩,⟨Z3211,Z6897,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z854 65),Z4596,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1706,(R (R Z5271 u42 42) u106 106),Z1706,Z1706⟩,⟨Z2666,Z5797,Z2666,Z2666⟩,⟨Z3543,(R (R Z7136 u64 64) u128 128),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3823,(R (R Z7530 u64 64) u128 128),(R u68 Z160 68)⟩,⟨(R u86 Z1125 86),(R Z4822 u78 78),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1969,Z5411,Z1969,Z1969⟩,⟨(R u53 Z2821 53),Z6306,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4087 u15 15),(R Z7751 u111 111),(R u68 Z365 68)⟩,⟨Z1305,(R Z4938 u15 15),Z1305,Z1305⟩,⟨Z2224,Z5535,Z2224,Z2224⟩,⟨(R u57 Z3001 57),(R (R Z6698 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u77 Z639 77),Z4396,(R u77 Z639 77),(R u77 Z639 77)⟩,⟨Z1519,(R Z5045 u15 15),Z1519,Z1519⟩,⟨(R Z2475 u64 64),Z5718,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3341,Z6980,Z3341,Z3341⟩⟩,⟨⟨Z924,Z4698,Z924,Z924⟩,⟨Z1771,Z5302,Z1771,Z1771⟩,⟨Z2698,Z5845,Z2698,Z2698⟩,⟨Z3586,(R (R Z7201 u64 64) u128 128),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3677,(R Z7284 u111 111),(R u65 Z20 65)⟩,⟨(R u4 Z984 4),(R (R Z4745 u15 15) u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1822 4),(R (R Z5330 u42 42) u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2725 53),Z5872,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),Z3875,(R (R (R Z7622 u64 64) u104 104) u128 128),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1172,(R (R (R Z4861 u42 42) u78 78) u106 106),Z1172,Z1172⟩,⟨Z2016,(R Z5452 u91 91),Z2016,Z2016⟩,⟨(R (R Z2906 u104 104) u128 128),(R Z6426 u104 104),(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩,⟨⟨(R Z462 u42 42),Z4237,(R (R Z7790 u64 64) u128 128),(R Z462 u42 42)⟩,⟨Z1338,(R (R Z4965 u15 15) u91 91),Z1338,Z1338⟩,⟨Z2267,Z5574,Z2267,Z2267⟩,⟨(R Z3075 u64 64),Z6781,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u77 Z734 77),Z4537,(R u77 Z734 77),(R u77 Z734 77)⟩,⟨(R u96 Z1589 96),(R (R (R Z5212 u42 42) u91 91) u106 106),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2581,(R (R Z5754 u42 42) u106 106),Z2581,Z2581⟩,⟨Z3420,(R (R (R Z7035 u64 64) u111 111) u128 128),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3750,(R (R Z7443 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1023,(R (R Z4784 u78 78) u91 91),Z1023,Z1023⟩,⟨Z1871,Z5370,Z1871,Z1871⟩,⟨(R u117 Z2751 117),(R (R Z6098 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z3989 u78 78) u91 91),(R Z7676 u104 104),(R Z302 u15 15)⟩,⟨(R u86 Z1212 86),(R Z4889 u78 78),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2046,(R Z5474 u91 91),Z2046,Z2046⟩,⟨(R u57 Z2929 57),Z6534,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z541,Z4298,(R (R (R Z7822 u64 64) u104 104) u128 128),Z541⟩,⟨Z1409,(R (R (R Z5002 u15 15) u42 42) u106 106),Z1409,Z1409⟩,⟨(R u109 (R u77 Z2330 77) 109),(R (R Z5665 u42 42) u106 106),(R u109 (R u77 Z2330 77) 109),(R u109 (R u77 Z2330 77) 109)⟩,⟨Z3158,(R (R Z6847 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u96 Z794 96),(R (R Z4574 u42 42) u106 106),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R (R u96 Z1655 96) u128 128),(R (R Z5248 u42 42) u106 106),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2645,(R (R Z5777 u42 42) u106 106),Z2645,Z2645⟩,⟨Z3488,(R (R Z7094 u64 64) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3784,(R (R Z7485 u64 64) u128 128),(R u4 Z145 4)⟩,⟨(R u86 Z1113 86),(R (R Z4807 u78 78) u91 91),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z1937,Z5398,Z1937,Z1937⟩,⟨(R u117 Z2787 117),Z6186,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z334,(R Z4057 u15 15),(R (R (R Z7731 u64 64) u111 111) u128 128),Z334⟩,⟨(R u57 Z1245 57),(R Z4923 u15 15),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2193,(R Z5505 u91 91),Z2193,Z2193⟩,⟨(R u57 Z2951 57),Z6646,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4354 u91 91),(R (R (R Z7850 u64 64) u111 111) u128 128),(R u68 Z577 68)⟩,⟨(R Z1470 u13 13),(R (R (R Z5020 u15 15) u42 42) u106 106),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R (R Z2423 u15 15) u45 45),Z5699,(R (R Z2423 u15 15) u45 45),(R (R Z2423 u15 15) u45 45)⟩,⟨(R Z3234 u64 64),Z6904,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z885 u22 22),Z4620,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1735,(R (R Z5275 u42 42) u106 106),Z1735,Z1735⟩,⟨Z2671,Z5805,Z2671,Z2671⟩,⟨Z3548,Z7145,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3829,(R (R Z7563 u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z1129,(R Z4838 u78 78),Z1129,Z1129⟩,⟨(R Z1973 u104 104),Z5415,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u117 Z2835 117),(R (R Z6346 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4104 u15 15),(R (R (R Z7758 u64 64) u104 104) u128 128),(R u68 Z377 68)⟩,⟨Z1315,(R Z4947 u15 15),Z1315,Z1315⟩,⟨(R Z2236 u111 111),(R (R Z5544 u42 42) u106 106),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 Z3011 57),Z6719,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u109 (R u77 Z645 77) 109),Z4406,(R u109 (R u77 Z645 77) 109),(R u109 (R u77 Z645 77) 109)⟩,⟨(R u86 Z1531 86),(R Z5049 u15 15),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R Z2480 u64 64),Z5722,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3355,Z6992,Z3355,Z3355⟩⟩,⟨⟨Z940,Z4714,Z940,Z940⟩,⟨Z1788,Z5309,Z1788,Z1788⟩,⟨Z2703,Z5852,Z2703,Z2703⟩,⟨Z3594,(R (R Z7226 u64 64) u128 128),Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3632,Z7248,(R u1 Z7 1)⟩,⟨(R Z964 u91 91),Z4722,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1797,(R Z5315 u91 91),Z1797,Z1797⟩,⟨Z2709,Z5859,Z2709,Z2709⟩⟩,⟨⟨(R u68 Z169 68),Z3841,(R (R Z7577 u64 64) u128 128),(R u68 Z169 68)⟩,⟨Z1143,(R Z4845 u78 78),Z1143,Z1143⟩,⟨Z1981,(R Z5422 u91 91),Z1981,Z1981⟩,⟨(R u117 Z2846 117),Z6366,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R Z4116 u15 15),(R Z7766 u111 111),(R u77 (R u65 Z418 65) 77)⟩,⟨Z1325,(R (R Z4952 u15 15) u91 91),Z1325,Z1325⟩,⟨(R Z2241 u111 111),(R (R Z5549 u42 42) u106 106),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u121 Z3026 121),Z6734,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z666,Z4415,Z666,Z666⟩,⟨(R u96 (R u86 Z1541 86) 96),(R Z5193 u91 91),(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨(R (R (R Z2504 u104 104) u111 111) u128 128),Z5736,(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128)⟩,⟨Z3376,(R Z7006 u111 111),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3691,(R (R Z7410 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u68 Z999 68),(R (R Z4750 u15 15) u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1833 4),Z5337,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2735 53),Z5986,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z228,Z3880,Z7641,Z228⟩,⟨Z1178,(R (R (R Z4866 u42 42) u78 78) u106 106),Z1178,Z1178⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z5460 u91 91),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R (R Z2911 u104 104) u128 128),Z6454,(R (R Z2911 u104 104) u128 128),(R (R Z2911 u104 104) u128 128)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4248,(R Z7797 u104 104),(R (R Z491 u78 78) u106 106)⟩,⟨Z1347,(R Z4973 u15 15),Z1347,Z1347⟩,⟨Z2276,Z5584,Z2276,Z2276⟩,⟨Z3094,(R Z6790 u111 111),Z3094,Z3094⟩⟩,⟨⟨(R Z756 u111 111),Z4552,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u96 Z1634 96),(R Z5220 u91 91),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2602,(R (R Z5759 u42 42) u106 106),Z2602,Z2602⟩,⟨Z3428,Z7070,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3758,(R (R Z7452 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z4793 u78 78),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u117 Z1903 117),(R (R Z5376 u42 42) u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2756 53),Z6126,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z315,(R (R (R Z4011 u42 42) u78 78) u106 106),(R (R (R Z7686 u64 64) u111 111) u128 128),Z315⟩,⟨Z1218,(R Z4895 u78 78),Z1218,Z1218⟩,⟨Z2055,(R Z5480 u91 91),Z2055,Z2055⟩,⟨(R u121 Z2936 121),(R (R Z6566 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4310,(R (R Z7832 u64 64) u128 128),(R u4 Z548 4)⟩,⟨(R u96 Z1431 96),(R Z5008 u15 15),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2364,(R (R Z5670 u42 42) u106 106),Z2364,Z2364⟩,⟨Z3183,(R (R Z6868 u64 64) u128 128),Z3183,Z3183⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4582 u42 42) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),(R (R Z5258 u42 42) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2658,(R (R Z5782 u42 42) u106 106),Z2658,Z2658⟩,⟨Z3498,(R (R Z7117 u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3793,(R Z7506 u104 104),(R u4 Z151 4)⟩,⟨(R u86 Z1118 86),(R (R Z4812 u78 78) u91 91),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z1947,Z5404,Z1947,Z1947⟩,⟨(R u53 Z2808 53),Z6214,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4064 u15 15) u91 91),Z7736,(R u4 Z345 4)⟩,⟨(R u121 Z1279 121),(R Z4930 u15 15),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2202,(R (R Z5522 u42 42) u106 106),Z2202,Z2202⟩,⟨(R u121 Z2976 121),(R Z6666 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4363 u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u77 Z1479 77),(R Z5026 u15 15),(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨Z2459,(R (R Z5710 u42 42) u106 106),Z2459,Z2459⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),Z6942,(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u86 Z897 86),Z4682,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R Z1760 u106 106),Z5283,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2681,Z5814,Z2681,Z2681⟩,⟨Z3575,(R (R (R Z7162 u64 64) u104 104) u128 128),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3639,(R Z7254 u111 111),(R u1 Z11 1)⟩,⟨(R Z969 u91 91),(R (R Z4735 u15 15) u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1805,(R Z5322 u91 91),Z1805,Z1805⟩,⟨Z2715,Z5864,Z2715,Z2715⟩⟩,⟨⟨(R u68 Z173 68),Z3860,(R (R Z7587 u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z1156,(R Z4852 u78 78),Z1156,Z1156⟩,⟨Z1990,(R Z5428 u91 91),Z1990,Z1990⟩,⟨Z2859,Z6394,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z427 65),(R Z4193 u91 91),(R (R Z7775 u64 64) u128 128),(R u65 Z427 65)⟩,⟨Z1329,(R (R Z4957 u15 15) u91 91),Z1329,Z1329⟩,⟨Z2249,Z5556,Z2249,Z2249⟩,⟨(R u121 Z3037 121),Z6740,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z670,(R (R Z4474 u42 42) u106 106),Z670,Z670⟩,⟨Z1568,Z5201,Z1568,Z1568⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5745,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3386,(R Z7010 u104 104),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3721,Z7421,(R u65 Z29 65)⟩,⟨(R u68 Z1008 68),(R (R (R Z4774 u42 42) u78 78) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1838 4),Z5354,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2740 117),(R Z6018 u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z251 u22 22),Z3884,(R Z7657 u111 111),(R Z251 u22 22)⟩,⟨Z1182,(R Z4872 u78 78),Z1182,Z1182⟩,⟨Z2033,(R (R (R Z5466 u42 42) u91 91) u106 106),Z2033,Z2033⟩,⟨(R u57 Z2918 57),Z6494,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4254 u91 91),(R Z7806 u104 104),(R Z515 u15 15)⟩,⟨Z1363,(R Z4977 u15 15),Z1363,Z1363⟩,⟨(R Z2289 u106 106),Z5654,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3101 u128 128),(R Z6823 u104 104),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z4565 u42 42) u106 106),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u96 Z1640 96),Z5226,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2610,(R (R Z5770 u42 42) u106 106),Z2610,Z2610⟩,⟨Z3456,Z7078,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3763,(R (R Z7467 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1067 117),(R Z4798 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R (R Z5381 u42 42) u106 106),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u117 Z2780 117),(R Z6146 u104 104),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z323,(R Z4037 u78 78),(R Z7699 u104 104),Z323⟩,⟨(R u96 (R u86 Z1223 86) 96),(R Z4899 u78 78),(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨(R u121 Z2123 121),(R Z5493 u91 91),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2943 121),(R Z6606 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4315 u91 91),(R (R (R Z7839 u64 64) u104 104) u128 128),(R u4 Z557 4)⟩,⟨Z1436,(R (R (R Z5012 u15 15) u42 42) u106 106),Z1436,Z1436⟩,⟨(R u109 Z2382 109),Z5675,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨(R (R Z3207 u125 125) u128 128),(R (R (R Z6882 u64 64) u111 111) u128 128),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4586 u42 42) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1694 65),Z5267,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2662,(R (R Z5786 u42 42) u106 106),Z2662,Z2662⟩,⟨Z3538,(R Z7131 u104 104),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3803,Z7520,(R u4 Z156 4)⟩,⟨(R u86 Z1122 86),(R Z4817 u78 78),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1957,Z5408,Z1957,Z1957⟩,⟨(R u53 Z2818 53),(R (R Z6229 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4080 u15 15),(R (R Z7747 u64 64) u128 128),(R u4 Z352 4)⟩,⟨Z1299,(R Z4935 u15 15),Z1299,Z1299⟩,⟨Z2217,Z5531,Z2217,Z2217⟩,⟨(R Z2998 u106 106),Z6682,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z595,(R (R Z4381 u42 42) u106 106),Z595,Z595⟩,⟨Z1506,(R Z5042 u15 15),Z1506,Z1506⟩,⟨Z2467,(R (R Z5714 u42 42) u106 106),Z2467,Z2467⟩,⟨Z3335,Z6969,Z3335,Z3335⟩⟩,⟨⟨(R u86 Z908 86),Z4690,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R Z1764 u106 106),Z5294,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2694,Z5841,Z2694,Z2694⟩,⟨Z3582,(R (R Z7172 u64 64) u128 128),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3647,(R (R Z7271 u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R u4 Z978 4),(R (R Z4740 u15 15) u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1815,(R Z5326 u91 91),Z1815,Z1815⟩,⟨(R u53 Z2721 53),Z5868,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),Z3868,(R Z7599 u104 104),(R u77 (R u65 Z206 65) 77)⟩,⟨Z1163,(R Z4857 u78 78),Z1163,Z1163⟩,⟨Z2001,(R Z5445 u91 91),Z2001,Z2001⟩,⟨(R Z2883 u64 64),Z6410,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z440,(R (R Z4216 u42 42) u106 106),(R (R (R Z7786 u64 64) u104 104) u128 128),Z440⟩,⟨Z1335,(R (R Z4962 u15 15) u91 91),Z1335,Z1335⟩,⟨Z2261,Z5568,Z2261,Z2261⟩,⟨Z3072,(R Z6745 u111 111),Z3072,Z3072⟩⟩,⟨⟨(R Z677 u13 13),(R (R Z4513 u42 42) u106 106),(R Z677 u13 13),(R Z677 u13 13)⟩,⟨(R u96 Z1583 96),Z5206,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5750,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3413,(R (R (R Z7026 u64 64) u104 104) u128 128),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3729,(R (R Z7433 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u68 Z1015 68),(R Z4781 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1859 68),Z5364,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2745 117),Z6062,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z3976 u15 15) u78 78),(R (R Z7666 u64 64) u128 128),(R Z276 u78 78)⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z4885 u78 78),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2039,(R (R (R Z5470 u42 42) u91 91) u106 106),Z2039,Z2039⟩,⟨(R u57 Z2926 57),Z6514,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z526,(R (R Z4275 u42 42) u106 106),(R (R Z7814 u64 64) u128 128),Z526⟩,⟨Z1398,(R Z4993 u15 15),Z1398,Z1398⟩,⟨Z2293,Z5660,Z2293,Z2293⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6839,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u96 Z790 96),(R (R Z4569 u42 42) u106 106),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u96 Z1649 96),Z5233,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2634,(R (R Z5774 u42 42) u106 106),Z2634,Z2634⟩,⟨Z3471,Z7087,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3778,(R (R (R Z7478 u64 64) u104 104) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1105 86),(R (R (R (R Z4803 u42 42) u78 78) u91 91) u106 106),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1924,Z5388,Z1924,Z1924⟩,⟨(R u117 Z2784 117),(R (R Z6166 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z330,(R Z4054 u15 15),(R Z7724 u111 111),Z330⟩,⟨Z1235,(R Z4903 u78 78),Z1235,Z1235⟩,⟨Z2189,(R Z5501 u91 91),Z2189,Z2189⟩,⟨(R u57 Z2947 57),Z6634,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4344 u91 91),(R Z7846 u111 111),(R u4 Z564 4)⟩,⟨Z1447,(R (R (R Z5017 u15 15) u42 42) u106 106),Z1447,Z1447⟩,⟨Z2407,Z5679,Z2407,Z2407⟩,⟨Z3231,(R Z6898 u111 111),Z3231,Z3231⟩⟩,⟨⟨Z859,Z4604,Z859,Z859⟩,⟨Z1712,(R (R Z5272 u42 42) u106 106),Z1712,Z1712⟩,⟨Z2667,Z5798,Z2667,Z2667⟩,⟨Z3545,Z7141,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3826,(R (R Z7538 u64 64) u128 128),(R u68 Z161 68)⟩,⟨(R u86 Z1126 86),(R Z4823 u78 78),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1970,Z5412,Z1970,Z1970⟩,⟨(R u53 Z2822 53),Z6310,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4088 u15 15),(R (R Z7753 u64 64) u128 128),(R u68 Z366 68)⟩,⟨Z1310,(R Z4941 u15 15),Z1310,Z1310⟩,⟨Z2225,Z5539,Z2225,Z2225⟩,⟨(R u57 Z3002 57),(R (R (R Z6706 u64 64) u111 111) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u109 (R u77 Z640 77) 109),Z4397,(R u109 (R u77 Z640 77) 109),(R u109 (R u77 Z640 77) 109)⟩,⟨(R u96 Z1527 96),(R Z5046 u15 15),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R Z2477 u64 64),Z5719,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3351,(R (R Z6981 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z926,Z4702,Z926,Z926⟩,⟨Z1773,Z5305,Z1773,Z1773⟩,⟨Z2699,Z5846,Z2699,Z2699⟩,⟨Z3589,(R (R Z7214 u64 64) u128 128),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3683,(R (R Z7286 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u4 Z986 4),(R (R Z4746 u15 15) u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1825 4),Z5331,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2726 53),Z5958,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3876,(R (R Z7626 u64 64) u128 128),(R u65 Z213 65)⟩,⟨Z1173,(R (R (R Z4862 u42 42) u78 78) u106 106),Z1173,Z1173⟩,⟨Z2022,(R (R (R Z5454 u42 42) u91 91) u106 106),Z2022,Z2022⟩,⟨(R Z2907 u128 128),Z6430,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R Z464 u42 42),Z4238,(R Z7791 u111 111),(R Z464 u42 42)⟩,⟨Z1339,(R Z4967 u15 15),Z1339,Z1339⟩,⟨(R Z2268 u42 42),Z5575,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3086,Z6783,Z3086,Z3086⟩⟩,⟨⟨Z737,Z4546,Z737,Z737⟩,⟨Z1595,(R Z5213 u91 91),Z1595,Z1595⟩,⟨Z2582,(R (R Z5755 u42 42) u106 106),Z2582,Z2582⟩,⟨Z3422,(R (R Z7036 u64 64) u128 128),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3753,Z7444,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1038 53),(R Z4785 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1874 53),Z5371,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R (R u117 Z2752 117) u125 125),Z6102,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z3991 u78 78) u91 91),(R (R (R Z7677 u64 64) u104 104) u128 128),(R Z303 u15 15)⟩,⟨(R u96 Z1213 96),(R Z4890 u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2047,(R Z5476 u91 91),Z2047,Z2047⟩,⟨(R u121 Z2930 121),Z6542,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4301,(R Z7824 u111 111),(R Z543 u91 91)⟩,⟨(R Z1415 u32 32),(R Z5003 u15 15),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R Z5666 u42 42) u106 106),(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨(R Z3179 u64 64),Z6852,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z4577 u42 42) u106 106),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R (R u96 Z1656 96) u128 128),Z5249,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2646,(R (R Z5778 u42 42) u106 106),Z2646,Z2646⟩,⟨Z3489,Z7100,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3786,(R (R (R Z7487 u64 64) u111 111) u128 128),(R u4 Z147 4)⟩,⟨(R u86 Z1114 86),(R (R Z4808 u78 78) u91 91),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1939,Z5399,Z1939,Z1939⟩,⟨(R u117 (R u86 Z2788 86) 117),Z6190,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4058 u15 15),(R (R Z7732 u64 64) u128 128),(R u4 Z335 4)⟩,⟨(R u57 Z1248 57),(R Z4925 u15 15),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2194,(R Z5506 u91 91),Z2194,Z2194⟩,⟨(R u57 Z2953 57),(R (R Z6650 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4357 u91 91),(R (R Z7851 u64 64) u128 128),(R u68 Z580 68)⟩,⟨(R Z1471 u13 13),(R Z5022 u15 15),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨Z2454,Z5704,Z2454,Z2454⟩,⟨(R Z3235 u64 64),Z6910,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z887 u22 22),Z4672,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1736 u42 42),(R (R Z5276 u42 42) u106 106),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2673,Z5806,Z2673,Z2673⟩,⟨Z3550,(R (R Z7151 u64 64) u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3830,(R (R (R Z7565 u64 64) u111 111) u128 128),(R u68 Z165 68)⟩,⟨Z1132,(R (R (R Z4839 u42 42) u78 78) u106 106),Z1132,Z1132⟩,⟨(R Z1974 u104 104),Z5416,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u117 Z2836 117),Z6350,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z384 u104 104),(R Z4105 u15 15),(R Z7760 u111 111),(R Z384 u104 104)⟩,⟨Z1316,(R Z4948 u15 15),Z1316,Z1316⟩,⟨(R Z2237 u111 111),(R (R Z5545 u42 42) u106 106),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 Z3012 57),(R Z6725 u104 104),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R u77 Z646 77) u78 78),Z4409,(R (R u77 Z646 77) u78 78),(R (R u77 Z646 77) u78 78)⟩,⟨Z1533,(R Z5052 u15 15),Z1533,Z1533⟩,⟨Z2493,Z5723,Z2493,Z2493⟩,⟨Z3357,(R Z6995 u104 104),Z3357,Z3357⟩⟩,⟨⟨Z941,Z4717,Z941,Z941⟩,⟨Z1789,Z5310,Z1789,Z1789⟩,⟨Z2704,Z5854,Z2704,Z2704⟩,⟨Z3595,(R (R Z7237 u64 64) u128 128),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3633,Z7250,(R u1 Z8 1)⟩,⟨Z966,Z4730,Z966,Z966⟩,⟨Z1799,(R Z5316 u91 91),Z1799,Z1799⟩,⟨Z2710,Z5860,Z2710,Z2710⟩⟩,⟨⟨(R u68 Z170 68),Z3854,Z7578,(R u68 Z170 68)⟩,⟨Z1146,(R Z4846 u78 78),Z1146,Z1146⟩,⟨Z1982,(R Z5424 u91 91),Z1982,Z1982⟩,⟨(R u117 Z2847 117),Z6370,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4117 u15 15),(R (R (R Z7767 u64 64) u111 111) u128 128),(R u65 Z421 65)⟩,⟨Z1326,(R (R Z4954 u15 15) u91 91),Z1326,Z1326⟩,⟨Z2242,(R (R Z5550 u42 42) u106 106),Z2242,Z2242⟩,⟨(R u121 Z3027 121),Z6736,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z667,Z4417,Z667,Z667⟩,⟨Z1553,Z5194,Z1553,Z1553⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),Z5737,(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩,⟨Z3382,Z7007,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3692,Z7412,(R u65 Z26 65)⟩,⟨(R u68 Z1002 68),(R Z4768 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1834 4),Z5338,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2736 53),Z5990,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z243,Z3881,(R (R Z7642 u64 64) u128 128),Z243⟩,⟨Z1179,(R (R (R Z4867 u42 42) u78 78) u106 106),Z1179,Z1179⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z5461 u91 91),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u57 Z2914 57),(R Z6470 u104 104),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4250,(R Z7800 u111 111),(R (R Z492 u78 78) u106 106)⟩,⟨Z1349,(R Z4974 u15 15),Z1349,Z1349⟩,⟨Z2278,Z5585,Z2278,Z2278⟩,⟨Z3098,(R (R Z6792 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨Z758,(R (R Z4553 u42 42) u106 106),Z758,Z758⟩,⟨(R u96 Z1635 96),(R Z5221 u91 91),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2607,(R (R Z5760 u42 42) u106 106),Z2607,Z2607⟩,⟨Z3430,Z7071,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3759,Z7457,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z4794 u78 78),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u117 (R u109 Z1905 109) 117),(R (R Z5378 u42 42) u106 106),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u53 Z2758 53),Z6130,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z316,(R (R (R Z4012 u42 42) u78 78) u106 106),(R (R Z7687 u64 64) u128 128),Z316⟩,⟨(R u96 (R u86 Z1219 86) 96),(R Z4896 u78 78),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨Z2083,(R Z5489 u91 91),Z2083,Z2083⟩,⟨(R u121 Z2937 121),(R Z6578 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4312,(R (R Z7834 u104 104) u111 111),(R u4 Z551 4)⟩,⟨(R u96 Z1432 96),(R Z5009 u15 15),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2368,(R (R Z5671 u42 42) u106 106),Z2368,Z2368⟩,⟨Z3204,(R (R (R Z6873 u64 64) u104 104) u128 128),Z3204,Z3204⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4583 u42 42) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1668 1),Z5261,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2659,(R (R Z5783 u42 42) u106 106),Z2659,Z2659⟩,⟨Z3501,Z7119,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3795,Z7510,(R u4 Z152 4)⟩,⟨(R u86 Z1119 86),(R Z4814 u78 78),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1948,Z5405,Z1948,Z1948⟩,⟨(R u53 Z2809 53),Z6218,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4068 u15 15),(R Z7738 u111 111),(R u4 Z346 4)⟩,⟨(R u121 Z1280 121),(R Z4932 u15 15),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2207,Z5523,Z2207,Z2207⟩,⟨(R u121 Z2977 121),(R (R (R Z6670 u64 64) u104 104) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4364 u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u77 Z1487 77),(R Z5027 u15 15),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨Z2461,(R (R Z5711 u42 42) u106 106),Z2461,Z2461⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R Z6945 u64 64) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z899,Z4683,Z899,Z899⟩,⟨Z1761,Z5284,Z1761,Z1761⟩,⟨Z2684,Z5816,Z2684,Z2684⟩,⟨Z3577,(R Z7164 u111 111),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3641,(R (R Z7256 u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z970,(R (R (R Z4736 u15 15) u78 78) u91 91),Z970,Z970⟩,⟨Z1808,(R Z5323 u91 91),Z1808,Z1808⟩,⟨Z2716,Z5865,Z2716,Z2716⟩⟩,⟨⟨(R u68 Z174 68),Z3861,Z7588,(R u68 Z174 68)⟩,⟨Z1158,(R Z4853 u78 78),Z1158,Z1158⟩,⟨Z1995,(R Z5429 u91 91),Z1995,Z1995⟩,⟨Z2878,(R (R Z6398 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z428 65),Z4197,(R Z7779 u111 111),(R u65 Z428 65)⟩,⟨Z1330,(R (R Z4959 u15 15) u91 91),Z1330,Z1330⟩,⟨Z2250,Z5557,Z2250,Z2250⟩,⟨(R u121 Z3039 121),Z6741,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z671,Z4497,Z671,Z671⟩,⟨Z1571,Z5203,Z1571,Z1571⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5746,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3388,(R Z7013 u111 111),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3725,(R (R Z7422 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u68 Z1010 68),(R Z4775 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1848 68),Z5361,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2741 117),Z6022,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z254 u22 22),Z3885,(R (R Z7659 u64 64) u128 128),(R Z254 u22 22)⟩,⟨Z1192,(R Z4874 u78 78),Z1192,Z1192⟩,⟨Z2035,(R (R (R Z5467 u42 42) u91 91) u106 106),Z2035,Z2035⟩,⟨(R u57 Z2920 57),Z6498,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z517,Z4257,(R (R (R Z7807 u64 64) u104 104) u128 128),Z517⟩,⟨Z1364,(R Z4978 u15 15),Z1364,Z1364⟩,⟨(R Z2290 u106 106),Z5656,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3102,Z6825,Z3102,Z3102⟩⟩,⟨⟨(R Z780 u15 15),(R (R Z4566 u42 42) u106 106),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u96 Z1643 96),Z5228,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2611,(R (R Z5771 u42 42) u106 106),Z2611,Z2611⟩,⟨Z3458,(R Z7079 u111 111),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3764,(R Z7468 u104 104),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z4799 u78 78) u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1913 117),Z5385,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2781 117),Z6150,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z327,(R Z4038 u78 78),(R (R Z7704 u64 64) u128 128),Z327⟩,⟨(R u86 Z1224 86),(R Z4900 u78 78),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u121 Z2125 121),(R Z5497 u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2944 121),Z6622,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4329 u42 42) u91 91) u106 106),(R (R (R (R Z7841 u64 64) u104 104) u111 111) u128 128),(R u4 Z560 4)⟩,⟨(R u96 Z1438 96),(R (R (R Z5014 u15 15) u42 42) u106 106),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2388,Z5676,Z2388,Z2388⟩,⟨(R (R Z3208 u125 125) u128 128),(R (R Z6883 u64 64) u128 128),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4587 u42 42) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1698 65),(R (R Z5268 u42 42) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2663,(R (R Z5787 u42 42) u106 106),Z2663,Z2663⟩,⟨Z3539,Z7133,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3805,(R (R Z7521 u64 64) u128 128),(R u4 Z157 4)⟩,⟨(R u86 Z1123 86),(R Z4819 u78 78),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1959,Z5409,Z1959,Z1959⟩,⟨(R u53 Z2819 53),(R (R Z6230 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4081 u15 15) u42 42) u106 106),(R Z7748 u104 104),(R u4 Z353 4)⟩,⟨Z1300,(R Z4936 u15 15),Z1300,Z1300⟩,⟨Z2219,(R (R Z5532 u42 42) u106 106),Z2219,Z2219⟩,⟨Z2999,(R (R Z6686 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u77 Z637 77),(R (R Z4382 u42 42) u106 106),(R u77 Z637 77),(R u77 Z637 77)⟩,⟨Z1507,(R Z5043 u15 15),Z1507,Z1507⟩,⟨Z2469,(R (R Z5715 u42 42) u106 106),Z2469,Z2469⟩,⟨Z3337,(R (R Z6970 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨Z914,Z4692,Z914,Z914⟩,⟨Z1765,Z5296,Z1765,Z1765⟩,⟨Z2695,Z5842,Z2695,Z2695⟩,⟨Z3583,Z7191,Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3651,(R (R Z7277 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R u4 Z980 4),(R (R (R (R Z4741 u15 15) u42 42) u78 78) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1816,Z5328,Z1816,Z1816⟩,⟨(R u53 Z2722 53),Z5869,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3873,(R (R Z7604 u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1165,(R Z4858 u78 78),Z1165,Z1165⟩,⟨Z2002,(R Z5449 u91 91),Z2002,Z2002⟩,⟨(R Z2884 u64 64),Z6414,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z446,Z4230,Z7787,Z446⟩,⟨Z1336,(R (R Z4963 u15 15) u91 91),Z1336,Z1336⟩,⟨(R Z2264 u42 42),Z5570,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3073 u64 64),(R (R Z6747 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u77 Z732 77),(R (R Z4516 u42 42) u106 106),(R u77 Z732 77),(R u77 Z732 77)⟩,⟨(R u96 Z1587 96),Z5207,(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨Z2560,Z5751,Z2560,Z2560⟩,⟨Z3415,(R (R Z7030 u64 64) u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3730,Z7440,(R u65 Z34 65)⟩,⟨(R u68 Z1016 68),(R Z4782 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1860 68),Z5368,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2747 117),(R Z6078 u104 104),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z281,(R Z3985 u78 78),Z7671,Z281⟩,⟨(R u86 Z1209 86),(R Z4887 u78 78),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2040,(R (R (R Z5471 u42 42) u91 91) u106 106),Z2040,Z2040⟩,⟨(R u57 Z2927 57),Z6526,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z532,Z4291,(R (R (R Z7816 u64 64) u111 111) u128 128),Z532⟩,⟨Z1403,(R Z4996 u15 15),Z1403,Z1403⟩,⟨(R Z2294 u106 106),Z5661,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6844,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z791,(R (R Z4572 u42 42) u106 106),Z791,Z791⟩,⟨(R u96 Z1653 96),Z5234,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2635,(R (R Z5775 u42 42) u106 106),Z2635,Z2635⟩,⟨Z3472,Z7088,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3780,(R Z7480 u111 111),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1107 86),(R (R Z4804 u78 78) u91 91),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z1925,Z5389,Z1925,Z1925⟩,⟨(R u117 Z2785 117),Z6174,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z332,(R Z4055 u15 15),(R (R Z7726 u64 64) u128 128),Z332⟩,⟨(R u57 Z1239 57),(R Z4921 u15 15),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2190,(R Z5502 u91 91),Z2190,Z2190⟩,⟨(R u57 Z2948 57),Z6638,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4346 u91 91),(R (R (R Z7847 u64 64) u111 111) u128 128),(R u4 Z566 4)⟩,⟨Z1449,(R (R (R Z5018 u15 15) u42 42) u106 106),Z1449,Z1449⟩,⟨Z2409,Z5695,Z2409,Z2409⟩,⟨(R Z3232 u64 64),Z6899,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z864,Z4605,Z864,Z864⟩,⟨Z1724,(R (R Z5273 u42 42) u106 106),Z1724,Z1724⟩,⟨Z2668,Z5800,Z2668,Z2668⟩,⟨Z3546,(R Z7142 u111 111),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3827,(R (R Z7551 u64 64) u128 128),(R u68 Z162 68)⟩,⟨(R u86 Z1127 86),(R Z4824 u78 78),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R Z1971 u104 104),Z5413,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u117 Z2833 117),Z6322,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4097 u15 15),(R Z7754 u104 104),(R u68 Z371 68)⟩,⟨Z1311,(R (R (R Z4942 u15 15) u42 42) u106 106),Z1311,Z1311⟩,⟨Z2230,Z5540,Z2230,Z2230⟩,⟨(R u57 Z3003 57),(R (R Z6710 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u109 (R u77 Z641 77) 109),Z4398,(R u109 (R u77 Z641 77) 109),(R u109 (R u77 Z641 77) 109)⟩,⟨(R u96 (R u86 Z1528 86) 96),(R Z5047 u15 15),(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨(R Z2478 u64 64),Z5720,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3352,Z6990,Z3352,Z3352⟩⟩,⟨⟨Z935,Z4706,Z935,Z935⟩,⟨Z1782,Z5306,Z1782,Z1782⟩,⟨Z2700,Z5848,Z2700,Z2700⟩,⟨Z3591,Z7217,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3684,(R (R Z7289 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u4 Z987 4),(R (R Z4747 u15 15) u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1827 4),Z5333,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2728 53),Z5970,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3877,(R (R Z7629 u64 64) u128 128),(R u65 Z214 65)⟩,⟨Z1174,(R (R (R Z4863 u42 42) u78 78) u106 106),Z1174,Z1174⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5455 u91 91),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R Z2908 u104 104),Z6442,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R Z487 u78 78),Z4241,(R (R Z7793 u64 64) u128 128),(R Z487 u78 78)⟩,⟨Z1340,(R Z4968 u15 15),Z1340,Z1340⟩,⟨Z2273,Z5576,Z2273,Z2273⟩,⟨Z3088,Z6784,Z3088,Z3088⟩⟩,⟨⟨(R u77 Z742 77),Z4548,(R u77 Z742 77),(R u77 Z742 77)⟩,⟨Z1599,(R Z5215 u91 91),Z1599,Z1599⟩,⟨Z2585,(R (R Z5756 u42 42) u106 106),Z2585,Z2585⟩,⟨Z3424,Z7038,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3754,Z7448,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1041 53),(R (R (R Z4789 u42 42) u78 78) u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1881 53),Z5372,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2753,Z6110,Z2753,Z2753⟩⟩,⟨⟨(R Z306 u15 15),(R Z3993 u78 78),(R Z7679 u111 111),(R Z306 u15 15)⟩,⟨Z1215,(R Z4891 u78 78),Z1215,Z1215⟩,⟨Z2050,(R Z5477 u91 91),Z2050,Z2050⟩,⟨(R u121 Z2932 121),(R Z6546 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z544 u91 91),Z4302,(R (R Z7826 u64 64) u128 128),(R Z544 u91 91)⟩,⟨Z1418,(R Z5005 u15 15),Z1418,Z1418⟩,⟨Z2348,(R (R Z5667 u42 42) u106 106),Z2348,Z2348⟩,⟨(R Z3180 u64 64),(R Z6853 u111 111),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4578 u42 42) u106 106),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5251,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2647,(R (R Z5779 u42 42) u106 106),Z2647,Z2647⟩,⟨Z3491,Z7103,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3787,(R (R Z7488 u64 64) u128 128),(R u4 Z148 4)⟩,⟨(R u86 Z1115 86),(R (R Z4809 u78 78) u91 91),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z1942,Z5401,Z1942,Z1942⟩,⟨(R u117 (R u86 Z2789 86) 117),Z6194,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4060 u15 15),Z7733,(R u4 Z339 4)⟩,⟨(R u121 Z1268 121),(R Z4926 u15 15),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2195,(R Z5507 u91 91),Z2195,Z2195⟩,⟨(R u57 Z2955 57),(R Z6654 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4358 u91 91),(R (R (R Z7852 u64 64) u111 111) u128 128),(R u68 Z581 68)⟩,⟨(R Z1472 u13 13),(R Z5023 u15 15),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨Z2455,Z5705,Z2455,Z2455⟩,⟨Z3237,(R (R Z6916 u64 64) u128 128),Z3237,Z3237⟩⟩,⟨⟨Z888,Z4674,Z888,Z888⟩,⟨Z1741,Z5278,Z1741,Z1741⟩,⟨Z2677,Z5809,Z2677,Z2677⟩,⟨Z3566,(R Z7155 u111 111),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3833,(R (R Z7566 u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1134,(R Z4840 u78 78),Z1134,Z1134⟩,⟨(R Z1976 u104 104),Z5417,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u117 Z2843 117),Z6354,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z387,(R Z4109 u15 15),(R (R Z7762 u64 64) u128 128),Z387⟩,⟨Z1317,(R Z4949 u15 15),Z1317,Z1317⟩,⟨(R Z2238 u111 111),(R (R Z5546 u42 42) u106 106),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 Z3013 57),Z6727,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z663,Z4410,Z663,Z663⟩,⟨(R u86 Z1535 86),(R Z5053 u15 15),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),Z5724,(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩,⟨Z3359,(R Z6998 u111 111),Z3359,Z3359⟩⟩,⟨⟨Z947,Z4719,Z947,Z947⟩,⟨Z1792,Z5311,Z1792,Z1792⟩,⟨Z2705,Z5855,Z2705,Z2705⟩,⟨Z3596,Z7238,Z3596,Z3596⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36791 ok36791)

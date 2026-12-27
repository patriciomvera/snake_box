import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s24230 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1144013269854748677) (lf 90119) (lf 90119)) (node (lf 3825541157) (lf 927840484922605620) (lf 3825541157) (lf 3825541157)) (node (lf 12396716465226405969936) (lf 140754334023716) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 17114783975) (lf 17181671518) (lf 17114783975) (lf 17114783975))) (node (node (lf 1812062219) (lf 117656804573268) (lf 1812062219) (lf 1812062219)) (node (lf 93091568007182266614972436) (lf 8486421110491804434490) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1810651) (lf 140754334449752) (lf 1810651) (lf 1810651)) (lf 3416479)) (node (node (lf 10182981044251920580612) (lf 1080962877219536948) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 4228341807) (lf 8486529207877977800782) (lf 4228341807) (lf 4228341807)) (node (lf 15638257833) (lf 7010483405318030360596) (lf 15638257833) (lf 15638257833)) (lf 3391821)) (node (node (lf 10805747853) (lf 837769590141796398) (lf 10805747853) (lf 10805747853)) (node (lf 8486466154191170060422) (lf 140752723214348) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911055) (lf 1153025969352065062) (lf 16040911055) (lf 16040911055)) (lf 3441021))) (node (node (node (lf 1597579) (lf 927843783054671877) (lf 1597579) (lf 1597579)) (node (lf 3959808043) (lf 9298239976024551850036) (lf 3959808043) (lf 3959808043)) (node (lf 12544308434414017740820) (lf 1044959919931719728) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 17248887001)) (node (node (lf 1187981) (lf 1035947767908483077) (lf 1187981) (lf 1187981)) (node (lf 93696104730989123407855654) (lf 1135009369000935482) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 140752254075040) (lf 7010483400919983849484) (lf 140752254075040) (lf 140752254075040)) (lf 3178773)) (node (node (lf 7896026202252887867526) (lf 963872585442574394) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 139650796044446) (lf 1135032458745249876) (lf 139650796044446) (lf 139650796044446)) (node (lf 614443) (lf 990896381692985366) (lf 614443) (lf 614443)) (lf 3178841)) (node (node (lf 105014032031895) (lf 1135009369000722478) (lf 105014032031895) (lf 105014032031895)) (node (lf 15638012101) (lf 124804502519828) (lf 15638012101) (lf 15638012101)) (node (lf 974965) (lf 891809489551409200) (lf 974965) (lf 974965)) (lf 138547525812229))) (node (node (node (lf 319495) (lf 1135009369605242938) (lf 319495) (lf 319495)) (node (lf 26941189316623) (lf 8486421108292781178934) (lf 26941189316623) (lf 26941189316623)) (node (lf 118211661586583) (lf 124807321092158) (lf 118211661586583) (lf 118211661586583)) (lf 2056411)) (node (node (lf 3288473615) (lf 1135033558995271782) (lf 3288473615) (lf 3288473615)) (node (lf 9076653869361651925142) (lf 9371972912422530613306) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 107598382910851810972958756) (lf 1153003977508569102) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3277089)) (node (node (lf 10805780629) (lf 963883580558852174) (lf 10805780629) (lf 10805780629)) (node (lf 14161584323) (lf 9372081014206750490710) (lf 14161584323) (lf 14161584323)) (node (lf 1941613) (lf 7969786161343779700768) (lf 1941613) (lf 1941613)) (lf 3424613)) (node (node (lf 12013838499) (lf 1080983764853276718) (lf 12013838499) (lf 12013838499)) (node (lf 14698504331) (lf 1044959918186889238) (lf 14698504331) (lf 14698504331)) (node (lf 2023635) (lf 140752253812792) (lf 2023635) (lf 2023635)) (lf 139648580960263))) (node (node (node (lf 1384583) (lf 1135019264605519877) (lf 1384583) (lf 1384583)) (node (lf 3959857203) (lf 9298122883533751631926) (lf 3959857203) (lf 3959857203)) (node (lf 1777865) (lf 1022435875957178438) (lf 1777865) (lf 1777865)) (lf 9445881521099734106302)) (node (node (lf 1812111379) (lf 113260301500462) (lf 1812111379) (lf 1812111379)) (node (lf 1531963) (lf 9298140910026889052236) (lf 1531963) (lf 1531963)) (node (lf 131407143297191) (lf 1153029266276384782) (lf 131407143297191) (lf 131407143297191)) (lf 3424567)) (node (node (lf 14698111123) (lf 1135024764445753430) (lf 14698111123) (lf 14698111123)) (node (lf 8412634141899923931268) (lf 9372081028500401651824) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1941709) (lf 990899680899006496) (lf 1941709) (lf 1941709)) (lf 3408241)) (node (node (lf 56628540153895) (lf 7527109350565335220276) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535523106831) (lf 1022424878290599968) (lf 44535523106831) (lf 44535523106831)) (node (lf 2072821) (lf 120959433162820) (lf 2072821) (lf 2072821)) (lf 918833288956182580)))) (node (node (node (node (lf 155659) (lf 837769590141796357) (lf 155659) (lf 155659)) (node (lf 7046897705) (lf 1026919677798547508) (lf 7046897705) (lf 7046897705)) (node (lf 6107619411) (lf 1130507971215212582) (lf 6107619411) (lf 6107619411)) (lf 16577781943)) (node (node (lf 10403045515) (lf 126450682986501) (lf 10403045515) (lf 10403045515)) (node (lf 101716973625493) (lf 927843783457488954) (lf 101716973625493) (lf 101716973625493)) (node (lf 2072797) (lf 17181925596) (lf 2072797) (lf 2072797)) (lf 3211529)) (node (node (lf 12147957909) (lf 927841589400289334) (lf 12147957909) (lf 12147957909)) (node (lf 8523341871) (lf 9371981930616901648462) (lf 8523341871) (lf 8523341871)) (node (lf 16175145161) (lf 1153025968144105492) (lf 16175145161) (lf 16175145161)) (lf 3408207)) (node (node (lf 87971266199692) (lf 981884780365135918) (lf 87971266199692) (lf 87971266199692)) (node (lf 5436416071) (lf 1022424877082640398) (lf 5436416071) (lf 5436416071)) (node (lf 62129454063665) (lf 7010591507102250238000) (lf 62129454063665) (lf 62129454063665)) (lf 3359103))) (node (node (node (lf 7158066364012550996100) (lf 963872580610506757) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550758563) (lf 7600896327959819272246) (lf 12550758563) (lf 12550758563)) (node (lf 65427317923927) (lf 140754334122032) (lf 65427317923927) (lf 65427317923927)) (lf 1153056760913527000)) (node (node (lf 9961593089371192508422) (lf 1144034160575987717) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 105015777091763) (lf 8486466146488078221370) (lf 105015777091763) (lf 105015777091763)) (node (lf 827491) (lf 1153011673955860492) (lf 827491) (lf 827491)) (lf 3326229)) (node (node (lf 3825410071) (lf 1080966175754420282) (lf 3825410071) (lf 3825410071)) (node (lf 516129) (lf 1135039055815114836) (lf 516129) (lf 516129)) (node (lf 2056429) (lf 1044956069896192022) (lf 2056429) (lf 2056429)) (lf 3293529)) (node (node (lf 855771900802187414) (lf 1035941170838618158) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 5302231115) (lf 140752723279892) (lf 5302231115) (lf 5302231115)) (node (lf 974947) (lf 140749300170800) (lf 974947) (lf 974947)) (lf 113260301967438))) (node (node (node (lf 1368199) (lf 1144016568860000314) (lf 1368199) (lf 1368199)) (node (lf 91277957943850287122169894) (lf 8043708257722201391158) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1108004270019068054) (lf 138003474792510) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 9445872513900345131228)) (node (node (lf 5435957261) (lf 1135039055815114757) (lf 5435957261) (lf 5435957261)) (node (lf 3825655861) (lf 9298239979323086733370) (lf 3825655861) (lf 3825655861)) (node (lf 9003074085041039229124) (lf 720654011073822734) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3260709)) (node (node (lf 14563942553) (lf 1135020366399242318) (lf 14563942553) (lf 14563942553)) (node (lf 8338874188302428700867) (lf 9298194960918998990938) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8389501029) (lf 1153018272367902752) (lf 8389501029) (lf 8389501029)) (lf 3408231)) (node (node (lf 10773132748219717271556) (lf 1144039658134208558) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 100344827885064449117683724) (lf 1022421579353014298) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2056371) (lf 1153030369009254462) (lf 2056371) (lf 2056371)) (lf 113258757996590))) (node (node (node (lf 1646725) (lf 113258758045774) (lf 1646725) (lf 1646725)) (node (lf 12550840499) (lf 9298140897932261146678) (lf 12550840499) (lf 12550840499)) (node (lf 12765696389844703002698) (lf 140752723689542) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 17249067261)) (node (node (lf 10403094675) (lf 131951999451182) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124557991190806554) (lf 9371981929517390020684) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9076843046387410583718) (lf 140747018469390) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3359035)) (node (node (lf 102815008776339) (lf 1135026963469008986) (lf 102815008776339) (lf 102815008776339)) (node (lf 1630279) (lf 1022399588180606988) (lf 1630279) (lf 1630279)) (node (lf 7584211023) (lf 87967239110688) (lf 7584211023) (lf 7584211023)) (lf 3506545)) (node (node (lf 127004935774371) (lf 8043618184630142189620) (lf 127004935774371) (lf 127004935774371)) (node (lf 100949364644900102929465414) (lf 124809335013408) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980549813) (lf 120959567265862) (lf 16980549813) (lf 16980549813)) (lf 963869285364187188)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080963975053443126) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637749927) (lf 1144013269855010868) (lf 15637749927) (lf 15637749927)) (node (lf 14698569923) (lf 1022435873809694758) (lf 14698569923) (lf 14698569923)) (lf 16577798361)) (node (node (lf 1155085) (lf 138547391594580) (lf 1155085) (lf 1155085)) (node (lf 1098979476296319140) (lf 8855364999165921312826) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 69825364451407) (lf 140753059471464) (lf 69825364451407) (lf 69825364451407)) (lf 3195149)) (node (node (lf 10256777027746147745798) (lf 1026920781202620470) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 69823216672815) (lf 1026938369496236116) (lf 69823216672815) (lf 69823216672815)) (node (lf 893027) (lf 6493974572352735019030) (lf 893027) (lf 893027)) (lf 3244369)) (node (node (lf 120957017686156) (lf 1144014369366392878) (lf 120957017686156) (lf 120957017686156)) (node (lf 7047028805) (lf 140752723230734) (lf 7047028805) (lf 7047028805)) (node (lf 141303419363505) (lf 828759094768107568) (lf 141303419363505) (lf 141303419363505)) (lf 3473791))) (node (node (node (lf 565253) (lf 1026922976333217797) (lf 565253) (lf 565253)) (node (lf 15906250917) (lf 8486340043499488362550) (lf 15906250917) (lf 15906250917)) (node (lf 52232641372183) (lf 124806918438968) (lf 52232641372183) (lf 52232641372183)) (lf 1153056760108089528)) (node (node (lf 711647915559436422) (lf 1135032458745249797) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 105015777091735) (lf 8412697184591615311930) (lf 105015777091735) (lf 105015777091735)) (node (lf 1876195) (lf 990896381021896716) (lf 1876195) (lf 1876195)) (lf 3277079)) (node (node (lf 5972893717) (lf 112160789921868) (lf 5972893717) (lf 5972893717)) (node (lf 466993) (lf 9298140915524447191126) (lf 466993) (lf 466993)) (node (lf 2056431) (lf 1153025968546758682) (lf 2056431) (lf 2056431)) (lf 3440987)) (node (node (lf 1319071) (lf 131948912214062) (lf 1319071) (lf 1319071)) (node (lf 13893214411) (lf 1022408384944848918) (lf 13893214411) (lf 13893214411)) (node (lf 111830139851395718072385586) (lf 855785089639366712) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 126454441230343))) (node (node (node (lf 204817) (lf 112155823800325) (lf 204817) (lf 204817)) (node (lf 1450033) (lf 981884780365381686) (lf 1450033) (lf 1450033)) (node (lf 1777753) (lf 1022425980218163268) (lf 1777753) (lf 1777753)) (lf 1139548161054703836)) (node (node (lf 9731956877) (lf 1144046255673950320) (lf 9731956877) (lf 9731956877)) (node (lf 11511025036863824265240) (lf 9298086866831360507980) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9003074083391570215076) (lf 1153012773601722382) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3440943)) (node (node (lf 50031738707979) (lf 125354929586260) (lf 50031738707979) (lf 50031738707979)) (node (lf 55531042086981) (lf 9298194966416557129828) (lf 55531042086981) (lf 55531042086981)) (node (lf 16980517101) (lf 828750298675085344) (lf 16980517101) (lf 16980517101)) (lf 3309929)) (node (node (lf 15369281699) (lf 1135039055815114798) (lf 15369281699) (lf 15369281699)) (node (lf 1062970472097464516) (lf 1022407286104293408) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9224480056518695862450) (lf 1153040264614051902) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 138547391594542))) (node (node (node (lf 1384601) (lf 1026933971449659397) (lf 1384601) (lf 1384601)) (node (lf 12282388643) (lf 9298239977124063477814) (lf 12282388643) (lf 12282388643)) (node (lf 121510733439131) (lf 15234482256) (lf 121510733439131) (lf 121510733439131)) (lf 17249067249)) (node (node (lf 12013723795) (lf 837768497341087796) (lf 12013723795) (lf 12013723795)) (node (lf 1126002723126591642) (lf 963883575726997582) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 62129454243881) (lf 140747018584078) (lf 62129454243881) (lf 62129454243881)) (lf 3350935)) (node (node (lf 120409073901723) (lf 1135033560538775654) (lf 120409073901723) (lf 120409073901723)) (node (lf 118211393167559) (lf 1022418279878557708) (lf 118211393167559) (lf 118211393167559)) (node (lf 7449927727) (lf 1153049058693939232) (lf 7449927727) (lf 7449927727)) (lf 3473779)) (node (node (lf 8486322021408760414342) (lf 9297996781644673400884) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 130855776895118) (lf 140754333990944) (lf 130855776895118) (lf 130855776895118)) (node (lf 8523800631) (lf 140752253927494) (lf 8523800631) (lf 8523800631)) (lf 1026919680147488820)))) (node (node (node (node (lf 1335431) (lf 1144014369836744758) (lf 1335431) (lf 1335431)) (node (lf 12416589993) (lf 8855464075059188760628) (lf 12416589993) (lf 12416589993)) (node (lf 12544308436063486623812) (lf 1022418282294476848) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 17248985273)) (node (node (lf 9731940491) (lf 1135024762163740677) (lf 9731940491) (lf 9731940491)) (node (lf 1098979476296204436) (lf 981886979388637242) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 17248788641) (lf 5903624713299868942348) (lf 17248788641) (lf 17248788641)) (lf 3162383)) (node (node (lf 118209782145171) (lf 1144014371514466358) (lf 118209782145171) (lf 118209782145171)) (node (lf 140200551833759) (lf 1144031961552699476) (lf 140200551833759) (lf 140200551833759)) (node (lf 909387) (lf 7305658333195195957270) (lf 909387) (lf 909387)) (lf 3490133)) (node (node (lf 88521357582479) (lf 963872580610506798) (lf 88521357582479) (lf 88521357582479)) (node (lf 13490512069) (lf 1022408384810631188) (lf 13490512069) (lf 13490512069)) (node (lf 1085498367919587504) (lf 1153025970023153712) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 9060384773))) (node (node (node (lf 1613957) (lf 1080966172666970117) (lf 1613957) (lf 1613957)) (node (lf 129754184630412) (lf 7600977392753112088630) (lf 129754184630412) (lf 129754184630412)) (node (lf 103367511405016791359471638) (lf 140752723574840) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 1007707)) (node (node (lf 927828394254614662) (lf 1144039658738401380) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 100617327796375) (lf 9371927876426256826426) (lf 100617327796375) (lf 100617327796375)) (node (lf 1876069) (lf 120955675066380) (lf 1876069) (lf 1876069)) (lf 3277083)) (node (node (lf 10268893333) (lf 1080976071359070284) (lf 10268893333) (lf 10268893333)) (node (lf 1441185969377509408) (lf 8855473100950141190230) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1859755) (lf 7010510433512864399392) (lf 1859755) (lf 1859755)) (lf 3318163)) (node (node (lf 2617548835) (lf 1026938369496236078) (lf 2617548835) (lf 2617548835)) (node (lf 13893198019) (lf 124804636737558) (lf 13893198019) (lf 13893198019)) (node (lf 2007251) (lf 1153030368606601272) (lf 2007251) (lf 2007251)) (lf 138549069316101))) (node (node (node (lf 79791760605869320014184452) (lf 1026932874152804428) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 16174686353) (lf 8043744286519220420662) (lf 16174686353) (lf 16174686353)) (node (lf 14564384969) (lf 1044959921273897028) (lf 14564384969) (lf 14564384969)) (lf 14093884496544902398014)) (node (node (lf 11879456909) (lf 1144052852877934716) (lf 11879456909) (lf 11879456909)) (node (lf 12416639129) (lf 1144026463994544204) (lf 12416639129) (lf 12416639129)) (node (lf 108203214782563297027211302) (lf 1153018271159943182) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3375413)) (node (node (lf 10671579275) (lf 139648580960340) (lf 10671579275) (lf 10671579275)) (node (lf 125907571876035) (lf 9372081021903331885156) (lf 125907571876035) (lf 125907571876035)) (node (lf 15906676941) (lf 990896382364074016) (lf 15906676941) (lf 15906676941)) (lf 3506539)) (node (node (lf 15369412773) (lf 819754093865517108) (lf 15369412773) (lf 15369412773)) (node (lf 1062970472097415308) (lf 1022418281220735008) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8389566517) (lf 1153049060707205182) (lf 8389566517) (lf 8389566517)) (lf 819754097288069172))) (node (node (node (lf 1138699) (lf 1080977169327194190) (lf 1138699) (lf 1138699)) (node (lf 3825639461) (lf 918836584202731578) (lf 3825639461) (lf 3825639461)) (node (lf 9224362949183415074970) (lf 124809335472216) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 2105585)) (node (node (lf 7748434236364146507923) (lf 963869286907691060) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8389091381) (lf 9298122896727891165262) (lf 8389091381) (lf 8389091381)) (node (lf 15638257893) (lf 990874391325884436) (lf 15638257893) (lf 15638257893)) (lf 3342661)) (node (node (lf 14832378011) (lf 837768490630152238) (lf 14832378011) (lf 14832378011)) (node (lf 127007486173379) (lf 1022435872064864268) (lf 127007486173379) (lf 127007486173379)) (node (lf 16175194343) (lf 140752253648932) (lf 16175194343) (lf 16175194343)) (lf 3219847)) (node (node (lf 2751782949) (lf 7896125296833490157620) (lf 2751782949) (lf 2751782949)) (node (lf 62127843418129) (lf 124805576261668) (lf 62127843418129) (lf 62127843418129)) (node (lf 2089207) (lf 17181671504) (lf 2089207) (lf 2089207)) (lf 1080962875541815348))))) (node (node (node (node (node (lf 155655) (lf 1144013270325116980) (lf 155655) (lf 155655)) (node (lf 7046766629) (lf 9298086853637220974644) (lf 7046766629) (lf 7046766629)) (node (lf 1728595) (lf 1022413883576811558) (lf 1728595) (lf 1728595)) (node (lf 17114783959) (lf 140753059414120) (lf 17114783959) (lf 17114783959))) (node (node (lf 2885902347) (lf 119852807913477) (lf 2885902347) (lf 2885902347)) (node (lf 101716973740197) (lf 8855355991966666555450) (lf 101716973740197) (lf 101716973740197)) (node (lf 14832853197) (lf 15235514462) (lf 14832853197) (lf 14832853197)) (lf 3514795)) (node (node (lf 83418980840614172431630340) (lf 1135006072748081204) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8523341883) (lf 9298185947122674466894) (lf 8523341883) (lf 8523341883)) (node (lf 16175145189) (lf 720657309608706068) (lf 16175145189) (lf 16175145189)) (lf 3440973)) (node (node (lf 14832378005) (lf 918834384642424878) (lf 14832378005) (lf 14832378005)) (node (lf 8486466157489772093574) (lf 140754333827084) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 17114718415) (lf 120957419896870) (lf 17114718415) (lf 17114718415)) (lf 3473789))) (node (node (node (lf 1335443) (lf 927843786880041018) (lf 1335443) (lf 1335443)) (node (lf 1400995) (lf 9372026952319524274228) (lf 1400995) (lf 1400995)) (node (lf 12544308436063486509076) (lf 140749300326448) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 17248886969)) (node (node (lf 1679501) (lf 1135026961187028997) (lf 1679501) (lf 1679501)) (node (lf 93696104730989123407855638) (lf 1144016568389894202) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 17181671584) (lf 720652911562194956) (lf 17181671584) (lf 17181671584)) (lf 3195157)) (node (node (lf 7896026205551489900678) (lf 981886983952089146) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 139650796011678) (lf 1144039658134208596) (lf 139650796011678) (lf 139650796011678)) (node (lf 109412288176133264657432618) (lf 1153025968278323222) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3211609)) (node (node (lf 105014032031887) (lf 1144016568389681198) (lf 105014032031887) (lf 105014032031887)) (node (lf 15638143177) (lf 1022435872601735188) (lf 15638143177) (lf 15638143177)) (node (lf 958563) (lf 1153030368069730352) (lf 958563) (lf 958563)) (lf 98966650126341))) (node (node (node (lf 581639) (lf 1135009369000722439) (lf 581639) (lf 581639)) (node (lf 34637904994319) (lf 8855355989767643299894) (lf 34637904994319) (lf 34637904994319)) (node (lf 135804116066455) (lf 972881979761164350) (lf 135804116066455) (lf 135804116066455)) (lf 2056379)) (node (node (lf 5435957263) (lf 1144040757645852677) (lf 5435957263) (lf 5435957263)) (node (lf 9076626847213796245654) (lf 8855473085556978401338) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 107598678058756990325784612) (lf 6125039686479826386958) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3178789)) (node (node (lf 12416393365) (lf 981897979068366926) (lf 12416393365) (lf 12416393365)) (node (lf 13624729795) (lf 8486529214475047567450) (lf 13624729795) (lf 13624729795)) (node (lf 7584194661) (lf 990888685782564896) (lf 7584194661) (lf 7584194661)) (lf 3457381)) (node (node (lf 12013854883) (lf 1135026961187029038) (lf 12013854883) (lf 12013854883)) (node (lf 1679437) (lf 140754333909014) (lf 1679437) (lf 1679437)) (node (lf 2023603) (lf 140749837156408) (lf 2023603) (lf 2023603)) (lf 98964972404782))) (node (node (node (lf 1646727) (lf 1135019265209892940) (lf 1646727) (lf 1646727)) (node (lf 3959873587) (lf 9371909859828724056118) (lf 3959873587) (lf 3959873587)) (node (lf 1777817) (lf 124809335324742) (lf 1777817) (lf 1777817)) (lf 1153061709118619838)) (node (node (lf 1812127763) (lf 10603888686) (lf 1812127763) (lf 1812127763)) (node (lf 4228341787) (lf 9371927886321861476428) (lf 4228341787) (lf 4228341787)) (node (lf 135805189808295) (lf 990900779202691086) (lf 135805189808295) (lf 135805189808295)) (lf 3473719)) (node (node (lf 12550627467) (lf 1144031963700510806) (lf 12550627467) (lf 12550627467)) (node (lf 1026930679425286276) (lf 17181925475) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1957999) (lf 1153029267484344352) (lf 1957999) (lf 1957999)) (lf 3441009)) (node (node (lf 30239724199971) (lf 7600896326860307644468) (lf 30239724199971) (lf 30239724199971)) (node (lf 61029271347279) (lf 1022425977802244128) (lf 61029271347279) (lf 61029271347279)) (node (lf 2007269) (lf 140752253911108) (lf 2007269) (lf 2007269)) (lf 927840488345157684)))) (node (node (node (node (lf 548875) (lf 837769595174993974) (lf 548875) (lf 548875)) (node (lf 11342766245) (lf 1035926877187506228) (lf 11342766245) (lf 11342766245)) (node (lf 14698602707) (lf 1022424878693253158) (lf 14698602707) (lf 14698602707)) (lf 16577650871)) (node (node (lf 11476787339) (lf 131948912214021) (lf 11476787339) (lf 11476787339)) (node (lf 134702591025317) (lf 7896134307331279798330) (lf 134702591025317) (lf 134702591025317)) (node (lf 16980353229) (lf 127558583386206) (lf 16980353229) (lf 16980353229)) (lf 3227913)) (node (node (lf 810731505810817156) (lf 100066162016310) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638576148527) (lf 9298239990318203011150) (lf 34638576148527) (lf 34638576148527)) (node (lf 16175145129) (lf 140747421122580) (lf 16175145129) (lf 16175145129)) (lf 3440975)) (node (node (lf 120957017735316) (lf 1035927976698888238) (lf 120957017735316) (lf 120957017735316)) (node (lf 7047028807) (lf 124804099866638) (lf 7047028807) (lf 7047028807)) (node (lf 13577312605488510992464) (lf 7231952435987167510576) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3383707))) (node (node (node (lf 106501) (lf 981886979388424197) (lf 106501) (lf 106501)) (node (lf 12550758539) (lf 837769591886659638) (lf 12550758539) (lf 12550758539)) (node (lf 52232775720983) (lf 1022421581366280248) (lf 52232775720983) (lf 52232775720983)) (lf 1153056760913526968)) (node (node (lf 81605370723237347941498886) (lf 1144034161180262490) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 101717107957927) (lf 8855401027962940342330) (lf 101717107957927) (lf 101717107957927)) (node (lf 843875) (lf 990888684440387596) (lf 843875) (lf 843875)) (lf 3162391)) (node (node (lf 5972893719) (lf 1135009371282964538) (lf 5972893719) (lf 5972893719)) (node (lf 4228325425) (lf 1144046255204073556) (lf 4228325425) (lf 4228325425)) (node (lf 1941707) (lf 140752253534230) (lf 1941707) (lf 1941707)) (lf 3342681)) (node (node (lf 855771900802187406) (lf 1080977167783411758) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 6107537483) (lf 140754333892628) (lf 6107537483) (lf 6107537483)) (node (lf 974931) (lf 1153040263674527792) (lf 974931) (lf 974931)) (lf 10604306516))) (node (node (node (lf 1630343) (lf 1144016568389681159) (lf 1630343) (lf 1630343)) (node (lf 91277957943850287122169870) (lf 8855364996966898057270) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9076770979996205891734) (lf 124807321206846) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1153060609606975724)) (node (node (lf 3288604689) (lf 1135039056419192944) (lf 3288604689) (lf 3288604689)) (node (lf 31339772813353) (lf 9372026955618059157562) (lf 31339772813353) (lf 31339772813353)) (node (lf 9003074085041039229092) (lf 1153009475066789902) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3309861)) (node (node (lf 14564139161) (lf 1144027565653999694) (lf 14564139161) (lf 14564139161)) (node (lf 1613893) (lf 9298239996915272777818) (lf 1613893) (lf 1613893)) (node (lf 7315693645) (lf 7010591498306157215776) (lf 7315693645) (lf 7315693645)) (lf 3424615)) (node (node (lf 10773348921001831055364) (lf 1080990361923141678) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12249124497688531386380) (lf 1022424877887946778) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1859795) (lf 120959030394942) (lf 1859795) (lf 1859795)) (lf 117653515911175))) (node (node (node (lf 1253521) (lf 963883579015348302) (lf 1253521) (lf 1253521)) (node (lf 12148170915) (lf 9371972910223507357750) (lf 12148170915) (lf 12148170915)) (node (lf 12765696389844703002650) (lf 140754334302278) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 17249067261)) (node (node (lf 12013707411) (lf 138549069316142) (lf 12013707411) (lf 12013707411)) (node (lf 1126004372998078634) (lf 9298239989218691383372) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9076870067985174806694) (lf 1153040261392826382) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391803)) (node (node (lf 120407194820755) (lf 1144034162723766362) (lf 120407194820755) (lf 120407194820755)) (node (lf 56630687948871) (lf 1022401787203895308) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584210991) (lf 140748226428960) (lf 7584210991) (lf 7584210991)) (lf 3359091)) (node (node (lf 127005875298467) (lf 8412553066105004310580) (lf 127005875298467) (lf 127005875298467)) (node (lf 130855776895174) (lf 124805307940896) (lf 130855776895174) (lf 130855776895174)) (node (lf 16443547829) (lf 1044943972181082182) (lf 16443547829) (lf 16443547829)) (lf 981883680853491717)))) (node (node (node (node (lf 1335429) (lf 1135007169977434117) (lf 1335429) (lf 1335429)) (node (lf 11879653541) (lf 9298122882434240004148) (lf 11879653541) (lf 11879653541)) (node (lf 14698569875) (lf 1044959919260631078) (lf 14698569875) (lf 14698569875)) (lf 16577798329)) (node (node (lf 1206973497100812292) (lf 139647037456468) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1098979476296319124) (lf 9298086856935755857978) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 69825364418639) (lf 5903597691702104670220) (lf 69825364418639) (lf 69825364418639)) (lf 3244301)) (node (node (lf 84023517546404981246148614) (lf 1035927980457377846) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015911309471) (lf 1035945568885194836) (lf 105015911309471) (lf 105015911309471)) (node (lf 893003) (lf 6789122477532624715798) (lf 893003) (lf 893003)) (lf 3375445)) (node (node (lf 88521357615255) (lf 918836583665713198) (lf 88521357615255) (lf 88521357615255)) (node (lf 5973352521) (lf 140754333843470) (lf 5973352521) (lf 5973352521)) (node (lf 141303419314353) (lf 8560118009296671146032) (lf 141303419314353) (lf 141303419314353)) (lf 3506559))) (node (node (node (lf 1155205) (lf 1026922978548154426) (lf 1155205) (lf 1155205)) (node (lf 96768433094796) (lf 8855274924974350483510) (lf 96768433094796) (lf 96768433094796)) (node (lf 65427317907479) (lf 1022435875017654328) (lf 65427317907479) (lf 65427317907479)) (lf 1153055660596461752)) (node (node (lf 7600770206283894702214) (lf 1135032459349426276) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 135802505339063) (lf 8486484160886587736122) (lf 135802505339063) (lf 135802505339063)) (node (lf 1892579) (lf 1153025967607234572) (lf 1892579) (lf 1892579)) (lf 3326231)) (node (node (lf 3825475609) (lf 963882481047224396) (lf 3825475609) (lf 3825475609)) (node (lf 466977) (lf 9371927891819419615318) (lf 466977) (lf 466977)) (node (lf 1958091) (lf 140747823775770) (lf 1958091) (lf 1958091)) (lf 3473755)) (node (node (lf 10805829785) (lf 138546787287086) (lf 10805829785) (lf 10805829785)) (node (lf 13758980291) (lf 1022418280549646358) (lf 13758980291) (lf 13758980291)) (node (lf 2023669) (lf 990896383974686776) (lf 2023669) (lf 2023669)) (lf 126454441500774))) (node (node (node (lf 335889) (lf 963882479503720524) (lf 335889) (lf 335889)) (node (lf 7583703087) (lf 1080963973643927606) (lf 7583703087) (lf 7583703087)) (node (lf 12691760790363645214744) (lf 124807723745348) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 2089087)) (node (node (lf 10805715087) (lf 1144046255808168048) (lf 10805715087) (lf 10805715087)) (node (lf 101717107974297) (lf 9371873843126332932172) (lf 101717107974297) (lf 101717107974297)) (node (lf 57731273252903) (lf 7305703364793423233038) (lf 57731273252903) (lf 57731273252903)) (lf 3457327)) (node (node (lf 1270046982567772170) (lf 126454441230420) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 97926090784102505085681668) (lf 9371981942711529554020) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16175177933) (lf 1153022670414479392) (lf 16175177933) (lf 16175177933)) (lf 3359083)) (node (node (lf 125906229436579) (lf 1144046255204073518) (lf 125906229436579) (lf 125906229436579)) (node (lf 990904631520952460) (lf 1022408385615937568) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007157) (lf 120959030509630) (lf 2007157) (lf 2007157)) (lf 138547525812270))) (node (node (node (lf 1646745) (lf 1026933973798649934) (lf 1646745) (lf 1646745)) (node (lf 12550824099) (lf 9372026953419035902006) (lf 12550824099) (lf 12550824099)) (node (lf 1126020867820241098) (lf 127558583386192) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 17249050865)) (node (node (lf 14161207443) (lf 918833290633904180) (lf 14161207443) (lf 14161207443)) (node (lf 9224227823600260169882) (lf 1135020364117213262) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 62129454227497) (lf 1153049057485979662) (lf 62129454227497) (lf 62129454227497)) (lf 3522881)) (node (node (lf 8043618172539877081226) (lf 1135039058096914544) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 127007486189767) (lf 1022424876948422668) (lf 127007486189767) (lf 127007486189767)) (node (lf 8523735119) (lf 1153018272636338212) (lf 8523735119) (lf 8523735119)) (lf 3252619)) (node (node (lf 1035927981128999046) (lf 9371783757939645825076) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 130855776862350) (lf 1022408385884373028) (lf 130855776862350) (lf 130855776862350)) (node (lf 7986798679) (lf 140750776680518) (lf 7986798679) (lf 7986798679)) (lf 1035926877187244037)))) (node (node (node (node (lf 1597575) (lf 1144014369970962486) (lf 1597575) (lf 1597575)) (node (lf 15637815465) (lf 9298185932829023305780) (lf 15637815465) (lf 15637815465)) (node (lf 12544182333624451366932) (lf 1022424879364341808) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 16443580633)) (node (node (lf 1155211) (lf 1135024762902249558) (lf 1155211) (lf 1155211)) (node (lf 1499191) (lf 1026922976333430842) (lf 1499191) (lf 1499191)) (node (lf 17248755873) (lf 666609716033650700) (lf 17248755873) (lf 17248755873)) (lf 3211535)) (node (node (lf 118209782210711) (lf 918836589168787514) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015844192414) (lf 1080983764853276756) (lf 105015844192414) (lf 105015844192414)) (node (lf 909355) (lf 990888685111476246) (lf 909355) (lf 909355)) (lf 3359063)) (node (node (lf 105014166282391) (lf 981886979388424238) (lf 105014166282391) (lf 105014166282391)) (node (lf 14564270279) (lf 1022418280415428628) (lf 14564270279) (lf 14564270279)) (node (lf 1153054011731837104) (lf 990899681972748336) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 119855827861509))) (node (node (node (lf 1105927) (lf 1080966174076698682) (lf 1105927) (lf 1105927)) (node (lf 129753781928076) (lf 918834385179476022) (lf 129753781928076) (lf 129753781928076)) (node (lf 103367511432038389123694614) (lf 140754334187576) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 1007675)) (node (node (lf 1187857) (lf 1080990361923141637) (lf 1187857) (lf 1187857)) (node (lf 105015642742935) (lf 8486529196882861523002) (lf 105015642742935) (lf 105015642742935)) (node (lf 57731139018789) (lf 140752253452300) (lf 57731139018789) (lf 57731139018789)) (lf 3178785)) (node (node (lf 10805780631) (lf 1135019266887614540) (lf 10805780631) (lf 10805780631)) (node (lf 4765294659) (lf 9298194958719975735382) (lf 4765294659) (lf 4765294659)) (node (lf 2056395) (lf 6789194540624220913696) (lf 2056395) (lf 2056395)) (lf 3514795)) (node (node (lf 2885984291) (lf 1035945568885194798) (lf 2885984291) (lf 2885984291)) (node (lf 14698537163) (lf 1022435872735952918) (lf 14698537163) (lf 14698537163)) (node (lf 2007219) (lf 120958627741752) (lf 2007219) (lf 2007219)) (lf 138549069389948))) (node (node (node (lf 1106053) (lf 1035940071326973957) (lf 1106053) (lf 1106053)) (node (lf 131953274978448) (lf 8412679167994082541622) (lf 131953274978448) (lf 131953274978448)) (node (lf 1777879) (lf 140752723673156) (lf 1777879) (lf 1777879)) (lf 14093884496544365527102)) (node (node (lf 11879587985) (lf 100066161770542) (lf 11879587985) (lf 11879587985)) (node (lf 12416622761) (lf 9298122895628379537484) (lf 12416622761) (lf 12416622761)) (node (lf 131407277777095) (lf 1153022669206519822) (lf 131407277777095) (lf 131407277777095)) (lf 3424565)) (node (node (lf 12550660251) (lf 981902377114878038) (lf 12550660251) (lf 12550660251)) (node (lf 125907840311491) (lf 9298240003512342544486) (lf 125907840311491) (lf 125907840311491)) (node (lf 1941733) (lf 855771896439357472) (lf 1941733) (lf 1941733)) (lf 3539307)) (node (node (lf 8412526037914533249156) (lf 8486322028001467220020) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1695823) (lf 855771896774901792) (lf 1695823) (lf 1695823)) (node (lf 7852564565) (lf 891820483728162884) (lf 7852564565) (lf 7852564565)) (lf 837768490630152197))) (node (node (node (lf 1006739467) (lf 1135020364117164037) (lf 1006739467) (lf 1006739467)) (node (lf 3825639445) (lf 7896125300132025040954) (lf 3825639445) (lf 3825639445)) (node (lf 1126020317460381850) (lf 124809066037336) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3162371)) (node (node (lf 1220629) (lf 981883685417205812) (lf 1220629) (lf 1220629)) (node (lf 1024053) (lf 8855419053356566134862) (lf 1024053) (lf 1024053)) (node (lf 16175145191) (lf 1153003977911222292) (lf 16175145191) (lf 16175145191)) (lf 3260743)) (node (node (lf 10403094669) (lf 98961684070446) (lf 10403094669) (lf 10403094669)) (node (lf 127008023109831) (lf 124809334849548) (lf 127008023109831) (lf 127008023109831)) (node (lf 17114734831) (lf 6789194543922755797030) (lf 17114734831) (lf 17114734831)) (lf 3375485)) (node (node (lf 3288670247) (lf 8043699249423435006004) (lf 3288670247) (lf 3288670247)) (node (lf 12396576851988690042896) (lf 1022435873675477028) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023655) (lf 17180639312) (lf 2023655) (lf 2023655)) (lf 1135006070465789957))))) (node (node (node (node (node (lf 286727) (lf 1144013269854748679) (lf 286727) (lf 286727)) (node (lf 3825606697) (lf 963869282075836468) (lf 3825606697) (lf 3825606697)) (node (lf 5839167571) (lf 1022418281623388198) (lf 5839167571) (lf 5839167571)) (node (lf 17114783927) (lf 140753058463838) (lf 17114783927) (lf 17114783927))) (node (node (lf 9597722763) (lf 125351037140997) (lf 9597722763) (lf 9597722763)) (node (lf 101716973740181) (lf 9298077849736501100602) (lf 101716973740181) (lf 101716973740181)) (node (lf 16980353243) (lf 127558584336488) (lf 16980353243) (lf 16980353243)) (lf 3547567)) (node (node (lf 10182981059645284720644) (lf 1144013272002838580) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 4228309039) (lf 9371972923417646891086) (lf 4228309039) (lf 4228309039)) (node (lf 15638241481) (lf 1153018271562596372) (lf 15638241481) (lf 15638241481)) (lf 3457357)) (node (node (lf 14832377997) (lf 927841584031383598) (lf 14832377997) (lf 14832377997)) (node (lf 1646665) (lf 1022405085873045518) (lf 1646665) (lf 1646665)) (node (lf 1974385) (lf 140752253665318) (lf 1974385) (lf 1974385)) (lf 3506557))) (node (node (node (lf 1597587) (lf 102260219002885) (lf 1597587) (lf 1597587)) (node (lf 1532075) (lf 9372080995515052818484) (lf 1532075) (lf 1532075)) (node (lf 1761367) (lf 140752723509296) (lf 1761367) (lf 1761367)) (lf 17248755897)) (node (node (lf 1171471) (lf 1135026961187028999) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407757334) (lf 8043744288718243676218) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 17181638816) (lf 990879888347234316) (lf 17181638816) (lf 17181638816)) (lf 3227925)) (node (node (lf 1677910037) (lf 1026922980225876026) (lf 1677910037) (lf 1677910037)) (node (lf 516153) (lf 1135033558256894036) (lf 516153) (lf 516153)) (node (lf 1958125) (lf 120956346040342) (lf 1958125) (lf 1958125)) (lf 3227993)) (node (node (lf 105014031999119) (lf 1135019264605519918) (lf 105014031999119) (lf 105014031999119)) (node (lf 1044953874296258756) (lf 124809334915092) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 958547) (lf 120958090870832) (lf 958547) (lf 958547)) (lf 98966650789940))) (node (node (node (lf 1171591) (lf 1135009369739460666) (lf 1171591) (lf 1171591)) (node (lf 34637770711055) (lf 9298077847537477845046) (lf 34637770711055) (lf 34637770711055)) (node (lf 1108004270019068102) (lf 1022435875420307518) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 2072701)) (node (node (lf 2214731789) (lf 1144040758115811430) (lf 2214731789) (lf 2214731789)) (node (lf 9076653868811560468630) (lf 9298194943326812946490) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 107598678076771388835266596) (lf 6493974567954688507918) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3195173)) (node (node (lf 14563877013) (lf 1026933975342153806) (lf 14563877013) (lf 14563877013)) (node (lf 14161600707) (lf 9298185953719744233562) (lf 14161600707) (lf 14161600707)) (node (lf 8389533805) (lf 792721501656055840) (lf 8389533805) (lf 8389533805)) (lf 3506533)) (node (node (lf 8338730055520019054755) (lf 1144034160575987758) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388872717) (lf 1022405086678351898) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056419) (lf 990899682912272446) (lf 2056419) (lf 2056419)) (lf 102258474074117))) (node (node (node (lf 1187973) (lf 1144026463994478597) (lf 1187973) (lf 1187973)) (node (lf 3691405347) (lf 8486484158687564480566) (lf 3691405347) (lf 3691405347)) (node (lf 1794139) (lf 124807858077766) (lf 1794139) (lf 1794139)) (lf 1153061709118554302)) (node (node (lf 3422773267) (lf 117658348077102) (lf 3422773267) (lf 3422773267)) (node (lf 3959775259) (lf 9298185946023162839116) (lf 3959775259) (lf 3959775259)) (node (lf 9076870068535266394310) (lf 1153030365788028942) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3522871)) (node (node (lf 14698111115) (lf 1035947771666677850) (lf 14698111115) (lf 14698111115)) (node (lf 1026932878448541828) (lf 1022395190134030348) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7584211047) (lf 891800692518862880) (lf 7584211047) (lf 7584211047)) (lf 3457393)) (node (node (lf 56628540203047) (lf 837768492375031860) (lf 56628540203047) (lf 56628540203047)) (node (lf 52232238784527) (lf 124805307826208) (lf 52232238784527) (lf 52232238784527)) (node (lf 2007221) (lf 140750642462788) (lf 2007221) (lf 2007221)) (lf 98961684070405)))) (node (node (node (node (lf 286739) (lf 927841587856785462) (lf 286739) (lf 286739)) (node (lf 11879653543) (lf 1080962874132299828) (lf 11879653543) (lf 11879653543)) (node (lf 14430134467) (lf 1022425978204897318) (lf 14430134467) (lf 14430134467)) (lf 17249001705)) (node (node (lf 13624270987) (lf 131950321729620) (lf 13624270987) (lf 13624270987)) (node (lf 134702591025301) (lf 8043708259921224646714) (lf 134702591025301) (lf 134702591025301)) (node (lf 52232909938767) (lf 17181728862) (lf 52232909938767) (lf 52232909938767)) (lf 3260681)) (node (node (lf 1237015) (lf 963870386419318838) (lf 1237015) (lf 1237015)) (node (lf 69823216705591) (lf 9372026966613175435342) (lf 69823216705591) (lf 69823216705591)) (node (lf 8855486620552901755048) (lf 120956211937300) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3178833)) (node (node (lf 120957017735308) (lf 1080963973643681838) (lf 120957017735308) (lf 120957017735308)) (node (lf 5436416069) (lf 124809334865934) (lf 5436416069) (lf 5436416069)) (node (lf 13577312605488510992432) (lf 828759093828583472) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3408255))) (node (node (node (lf 172037) (lf 981886982274367546) (lf 172037) (lf 172037)) (node (lf 11879669925) (lf 7896044233139708969014) (lf 11879669925) (lf 11879669925)) (node (lf 48934106488855) (lf 1022424879901212728) (lf 48934106488855) (lf 48934106488855)) (lf 1153056760913395896)) (node (node (lf 113810124972175) (lf 1035953265466703877) (lf 113810124972175) (lf 113810124972175)) (node (lf 101717107957911) (lf 9298122885732774887482) (lf 101717107957911) (lf 101717107957911)) (node (lf 811075) (lf 1153018271025725452) (lf 811075) (lf 811075)) (lf 3211543)) (node (node (lf 2214797333) (lf 1144016570537721914) (lf 2214797333) (lf 2214797333)) (node (lf 4228325409) (lf 1144052852273938516) (lf 4228325409) (lf 4228325409)) (node (lf 1941675) (lf 1153018271965249562) (lf 1941675) (lf 1941675)) (lf 3359067)) (node (node (lf 1318945) (lf 1135020364117164078) (lf 1318945) (lf 1318945)) (node (lf 6107553867) (lf 1022405086409916438) (lf 6107553867) (lf 6107553867)) (node (lf 974899) (lf 140752253747248) (lf 974899) (lf 974899)) (lf 117658348478550))) (node (node (node (lf 204807) (lf 1144016568994218042) (lf 204807) (lf 204807)) (node (lf 91277957943850287122137102) (lf 9298086854736732602422) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1108004270018969750) (lf 140752723623998) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 1153060609606975708)) (node (node (lf 5436088337) (lf 1135039055815114759) (lf 5436088337) (lf 5436088337)) (node (lf 3825655849) (lf 9372080998813587701818) (lf 3825655849) (lf 3825655849)) (node (lf 8707908163813707907236) (lf 1153011674090078222) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3211559)) (node (node (lf 1269787) (lf 117658348077140) (lf 1269787) (lf 1269787)) (node (lf 46734412128323) (lf 9372026973210245202010) (lf 46734412128323) (lf 46734412128323)) (node (lf 8389501005) (lf 828750297735561248) (lf 8389501005) (lf 8389501005)) (lf 3457383)) (node (node (lf 10773348927599102173188) (lf 1135033558256893998) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 12249124496039062568972) (lf 124804905173018) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1859763) (lf 140750239694910) (lf 1859763) (lf 1859763)) (lf 131950321729582))) (node (node (node (lf 1384593) (lf 981897974504865797) (lf 1384593) (lf 1384593)) (node (lf 12148170899) (lf 8855473083357955145782) (lf 12148170899) (lf 12148170899)) (node (lf 12765696388194831515674) (lf 124809065988176) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 17249067249)) (node (node (lf 14161191059) (lf 139648580960302) (lf 14161191059) (lf 14161191059)) (node (lf 1126004372998078618) (lf 9372026965513663807564) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1908841) (lf 120955809284110) (lf 1908841) (lf 1908841)) (lf 3506491)) (node (node (lf 102815008776331) (lf 1135032461027147876) (lf 102815008776331) (lf 102815008776331)) (node (lf 98530627489893313900199942) (lf 1022405085738827788) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8523735143) (lf 140752253616160) (lf 8523735143) (lf 8523735143)) (lf 3391859)) (node (node (lf 819747502366670982) (lf 8486340042399976734772) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 113813011087502) (lf 1044959918857977888) (lf 113813011087502) (lf 113813011087502)) (node (lf 8523800679) (lf 140750776565830) (lf 8523800679) (lf 8523800679)) (lf 981883683739484212)))) (node (node (node (node (lf 1138823) (lf 1135007170581987382) (lf 1138823) (lf 1138823)) (node (lf 12416524453) (lf 9298140896832749518900) (lf 12416524453) (lf 12416524453)) (node (lf 981902380672499858) (lf 140752723427366) (lf 981902380672499858) (lf 981902380672499858)) (lf 16577667257)) (node (node (lf 9887797105876965343236) (lf 1026938371845161046) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 9002839869819446395028) (lf 9371873833230728282170) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 17248788697) (lf 639588118269378572) (lf 17248788697) (lf 17248788697)) (lf 3260685)) (node (node (lf 118208171548823) (lf 1080963976731164726) (lf 118208171548823) (lf 118208171548823)) (node (lf 140200551866551) (lf 1080981565829988436) (lf 140200551866551) (lf 140200551866551)) (node (lf 892971) (lf 7010483406417541988374) (lf 892971) (lf 892971)) (lf 3424597)) (node (node (lf 88521357615247) (lf 927843783054671918) (lf 88521357615247) (lf 88521357615247)) (node (lf 7047094345) (lf 1022405086275698708) (lf 7047094345) (lf 7047094345)) (node (lf 1153054011731837160) (lf 1153022671488221232) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3539327))) (node (node (node (lf 1220741) (lf 1026922978682372154) (lf 1220741) (lf 1220741)) (node (lf 129754184630436) (lf 9297996782744185028662) (lf 129754184630436) (lf 129754184630436)) (node (lf 103367511432038939215151174) (lf 124809335210040) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1024123)) (node (node (lf 927820697673220230) (lf 1135032459483644004) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 101717107859607) (lf 8855419042361449857082) (lf 101717107859607) (lf 101717107859607)) (node (lf 1859779) (lf 990899679556829196) (lf 1859779) (lf 1859779)) (lf 3162395)) (node (node (lf 5972959257) (lf 981896879556739148) (lf 5972959257) (lf 5972959257)) (node (lf 401441) (lf 9298185951520720978006) (lf 401441) (lf 401441)) (node (lf 1958059) (lf 1153049058291286042) (lf 1958059) (lf 1958059)) (lf 3490139)) (node (node (lf 1319065) (lf 139646433132590) (lf 1319065) (lf 1319065)) (node (lf 14698520779) (lf 1022424877619511318) (lf 14698520779) (lf 14698520779)) (node (lf 2056437) (lf 1153025970560024632) (lf 2056437) (lf 2056437)) (lf 131951999623280))) (node (node (node (lf 598033) (lf 981896874993221637) (lf 598033) (lf 598033)) (node (lf 11216124826914795094032) (lf 1135007169977679926) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1549287205854838808) (lf 1022435875822960708) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 14093884496544902529118)) (node (node (lf 11879456911) (lf 1144052852273938437) (lf 11879456911) (lf 11879456911)) (node (lf 12416639157) (lf 1080976068271833164) (lf 12416639157) (lf 12416639157)) (node (lf 108203214782563847118798918) (lf 792711605111881742) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3522863)) (node (node (lf 10404369013426299748362) (lf 131951999451220) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 97926681079912863791333380) (lf 9298240002412830916708) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1974509) (lf 855771895499833376) (lf 1974509) (lf 1974509)) (lf 3391851)) (node (node (lf 12148088997) (lf 1144052852273938478) (lf 12148088997) (lf 12148088997)) (node (lf 1062962225558880396) (lf 1022413883174158368) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8389566565) (lf 140752253861950) (lf 8389566565) (lf 8389566565)) (lf 139646903238702))) (node (node (node (lf 1646761) (lf 1035941170838618117) (lf 1646761) (lf 1646761)) (node (lf 12550824083) (lf 9372080996614564446262) (lf 12550824083) (lf 12550824083)) (node (lf 1126020867820241050) (lf 17181728848) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 2105597)) (node (node (lf 12013756563) (lf 927840489888661556) (lf 12013756563) (lf 12013756563)) (node (lf 483381) (lf 1144027563506171982) (lf 483381) (lf 483381)) (node (lf 13282160193960348811304) (lf 5903633724897170210836) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3547567)) (node (node (lf 10805797013) (lf 1144046257351671920) (lf 10805797013) (lf 10805797013)) (node (lf 127008023060679) (lf 1022425976460066828) (lf 127008023060679) (lf 127008023060679)) (node (lf 8523735087) (lf 1153025969217847332) (lf 8523735087) (lf 8523735087)) (lf 3449251)) (node (node (lf 1035927981061849222) (lf 7600977391653600460852) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 62127843434573) (lf 1022418281489170468) (lf 62127843434573) (lf 62127843434573)) (node (lf 7986798647) (lf 1153049061244076102) (lf 7986798647) (lf 7986798647)) (lf 1035926879402246196)))) (node (node (node (node (lf 1204363) (lf 918836583665713157) (lf 1204363) (lf 1204363)) (node (lf 15637881001) (lf 9371972909123995729972) (lf 15637881001) (lf 15637881001)) (node (lf 12544308436063486623764) (lf 124806381568048) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 16443580601)) (node (node (lf 13758472331) (lf 1144031961552699399) (lf 13758472331) (lf 13758472331)) (node (lf 31339772698647) (lf 1035930175722389562) (lf 31339772698647) (lf 31339772698647)) (node (lf 17181671640) (lf 990873291277369356) (lf 17181671640) (lf 17181671640)) (lf 3244303)) (node (node (lf 6715326495144419672198) (lf 927843788423544890) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 139650796044470) (lf 1135026961187029076) (lf 139650796044470) (lf 139650796044470)) (node (lf 811051) (lf 1153018271696814102) (lf 811051) (lf 811051)) (lf 3424599)) (node (node (lf 105014166282383) (lf 1035930175722176558) (lf 105014166282383) (lf 105014166282383)) (node (lf 15638012103) (lf 1022421578950361108) (lf 15638012103) (lf 15638012103)) (node (lf 1153054011731804336) (lf 1153029268558086192) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 126452897726469))) (node (node (node (lf 122887) (lf 1080966174210916410) (lf 122887) (lf 122887)) (node (lf 129754184581260) (lf 7896125297933001785398) (lf 129754184581260) (lf 129754184581260)) (node (lf 119311441748119) (lf 1022424880303865918) (lf 119311441748119) (lf 119311441748119)) (lf 2072827)) (node (node (lf 1140973581) (lf 1135033558256893957) (lf 1140973581) (lf 1140973581)) (node (lf 135801968320663) (lf 8855464078357723643962) (lf 135801968320663) (lf 135801968320663)) (node (lf 107598678076773038304280644) (lf 1153049057351761932) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3211553)) (node (node (lf 12416393367) (lf 1144026466142371916) (lf 12416393367) (lf 12416393367)) (node (lf 13356277955) (lf 9298239994716249522262) (lf 13356277955) (lf 13356277955)) (node (lf 1663147) (lf 7010555469509138186272) (lf 1663147) (lf 1663147)) (lf 3375461)) (node (node (lf 3422904355) (lf 1135024762163740718) (lf 3422904355) (lf 3422904355)) (node (lf 13893197963) (lf 124809334931478) (lf 13893197963) (lf 13893197963)) (node (lf 2056439) (lf 101161378644024) (lf 2056439) (lf 2056439)) (lf 138549069316103))) (node (node (node (lf 1187975) (lf 1035940073407561804) (lf 1187975) (lf 1187975)) (node (lf 1466419) (lf 8486466144289054965814) (lf 1466419) (lf 1466419)) (node (lf 14564384969) (lf 140754334285892) (lf 14564384969) (lf 14564384969)) (lf 115457101795695841518534718)) (node (node (lf 1204243) (lf 102265185058862) (lf 1204243) (lf 1204243)) (node (lf 12416622745) (lf 9371909871923351961676) (lf 12416622745) (lf 12416622745)) (node (lf 131407277777063) (lf 990896381156114446) (lf 131407277777063) (lf 131407277777063)) (lf 3473717)) (node (node (lf 14698143899) (lf 1026938373388664918) (lf 14698143899) (lf 14698143899)) (node (lf 125907840344261) (lf 9372026979807314968678) (lf 125907840344261) (lf 125907840344261)) (node (lf 16980484301) (lf 8560145022098342395936) (lf 16980484301) (lf 16980484301)) (lf 3285391)) (node (node (lf 1368103) (lf 9297978767246163886132) (lf 1368103) (lf 1368103)) (node (lf 44535523139599) (lf 1022421579755667488) (lf 44535523139599) (lf 44535523139599)) (node (lf 7852564533) (lf 8560181070686570725444) (lf 7852564533) (lf 7852564533)) (lf 837768495663366196))) (node (node (node (lf 1812045835) (lf 1135020364855738446) (lf 1812045835) (lf 1812045835)) (node (lf 31339638464533) (lf 8043699252721969889338) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832853197) (lf 1044959922616074328) (lf 14832853197) (lf 14832853197)) (lf 3187075)) (node (node (lf 46732801122323) (lf 1026919681690992692) (lf 46732801122323) (lf 46732801122323)) (node (lf 1564735) (lf 9298140911126400680014) (lf 1564735) (lf 1564735)) (node (lf 132506789404873) (lf 6493974571253223391252) (lf 132506789404873) (lf 132506789404873)) (lf 3342663)) (node (node (lf 14832328853) (lf 1135006070465789998) (lf 14832328853) (lf 14832328853)) (node (lf 7896134315035445444742) (lf 124803965763596) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175194319) (lf 8560081975002093977638) (lf 16175194319) (lf 16175194319)) (lf 3391869)) (node (node (lf 3825541159) (lf 9298077846437966217268) (lf 3825541159) (lf 3825541159)) (node (lf 101553901283135817486237712) (lf 1044959919126413348) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023639) (lf 140753058463824) (lf 2023639) (lf 2023639)) (lf 1135006071070359604))))) (node (node (node (node (node (lf 548871) (lf 1144013270459334708) (lf 548871) (lf 548871)) (node (lf 7046832169) (lf 981883680853753908) (lf 7046832169) (lf 7046832169)) (node (lf 6107603027) (lf 1022421580158320678) (lf 6107603027) (lf 6107603027)) (lf 16577781975)) (node (node (lf 10403029131) (lf 125351037140999) (lf 10403029131) (lf 10403029131)) (node (lf 99517816152213) (lf 9371864826031473524794) (lf 99517816152213) (lf 99517816152213)) (node (lf 1810637) (lf 17181728988) (lf 1810637) (lf 1810637)) (lf 3383707)) (node (node (lf 12147925139) (lf 837769596852715574) (lf 12147925139) (lf 12147925139)) (node (lf 8523341879) (lf 9298194954321929224270) (lf 8523341879) (lf 8523341879)) (node (lf 15638241449) (lf 1153022669609173012) (lf 15638241449) (lf 15638241449)) (lf 3490125)) (node (node (lf 14832279693) (lf 963870381587218478) (lf 14832279693) (lf 14832279693)) (node (lf 4899528773) (lf 1022408384407977998) (lf 4899528773) (lf 4899528773)) (node (lf 62129856913489) (lf 140748629196838) (lf 62129856913489) (lf 62129856913489)) (lf 3539325))) (node (node (node (lf 1597603) (lf 102263507550266) (lf 1597603) (lf 1597603)) (node (lf 1400971) (lf 7527109351664846848054) (lf 1400971) (lf 1400971)) (node (lf 52232775721031) (lf 140749300523056) (lf 52232775721031) (lf 52232775721031)) (lf 15638143161)) (node (node (lf 9961448974183116652550) (lf 1135026961925505114) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93696104730988573316399126) (lf 8412679170193105797178) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 140752254075040) (lf 1153009474932572172) (lf 140752254075040) (lf 140752254075040)) (lf 3277077)) (node (node (lf 2214797335) (lf 1035930179480633402) (lf 2214797335) (lf 2214797335)) (node (lf 516145) (lf 1144040757645852756) (lf 516145) (lf 516145)) (node (lf 1941731) (lf 140747555340310) (lf 1941731) (lf 1941731)) (lf 3277145)) (node (node (lf 720663361889681550) (lf 1144026463994478638) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1663051) (lf 1044959918052671508) (lf 1663051) (lf 1663051)) (node (lf 958515) (lf 96763332132912) (lf 958515) (lf 958515)) (lf 98966650126343))) (node (node (node (lf 1237127) (lf 1144016568389681157) (lf 1237127) (lf 1237127)) (node (lf 91276186993368266130636814) (lf 9371864823832450269238) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 972895731106496662) (lf 124809335259198) (lf 972895731106496662) (lf 972895731106496662)) (lf 1711436586065756268)) (node (node (lf 3288473613) (lf 1144040758250029158) (lf 3288473613) (lf 3288473613)) (node (lf 1515577) (lf 9371981919621785370682) (lf 1515577) (lf 1515577)) (node (lf 128108474179749) (lf 7010483402019495477262) (lf 128108474179749) (lf 128108474179749)) (lf 3227941)) (node (node (lf 12416458905) (lf 1080977170870698062) (lf 12416458905) (lf 12416458905)) (node (lf 14161633475) (lf 9371972930014716657754) (lf 14161633475) (lf 14161633475)) (node (lf 7584194637) (lf 8560081971703559094304) (lf 7584194637) (lf 7584194637)) (lf 3359079)) (node (node (lf 1351717) (lf 1135032458745249838) (lf 1351717) (lf 1351717)) (node (lf 12249124497688531386436) (lf 1022418280818081818) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2056403) (lf 1153029269497610302) (lf 2056403) (lf 2056403)) (lf 102263507337262))) (node (node (node (lf 1384581) (lf 1144026464598868044) (lf 1384581) (lf 1384581)) (node (lf 12282405043) (lf 8855419040162426601526) (lf 12282405043) (lf 12282405043)) (node (lf 52232909840411) (lf 1044959921408114758) (lf 52232909840411) (lf 52232909840411)) (lf 1148555360443678910)) (node (node (lf 10134659219) (lf 119857371365422) (lf 10134659219) (lf 10134659219)) (node (lf 32439015923739) (lf 9298194953222417596492) (lf 32439015923739) (lf 32439015923739)) (node (lf 9076870068535266394278) (lf 120955809169422) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3309881)) (node (node (lf 14698373275) (lf 1080983767940464730) (lf 14698373275) (lf 14698373275)) (node (lf 1026932878649892996) (lf 1022398488668962828) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 8523751535) (lf 120957017128992) (lf 8523751535) (lf 8523751535)) (lf 3482023)) (node (node (lf 88858040197222780681601030) (lf 7896044232040197341236) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 52232104501263) (lf 1022435873407041568) (lf 52232104501263) (lf 52232104501263)) (node (lf 16980549861) (lf 1153049061109858372) (lf 16980549861) (lf 16980549861)) (lf 98961684070407)))) (node (node (node (node (lf 548883) (lf 981884783385329718) (lf 548883) (lf 548883)) (node (lf 12416524455) (lf 1135006070466052148) (lf 12416524455) (lf 12416524455)) (node (lf 14430134419) (lf 124805710479398) (lf 14430134419) (lf 14430134419)) (lf 17249001657)) (node (node (lf 7453250302387237781643) (lf 138546787287045) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 828761849185206420) (lf 8486430117691059191866) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 69825364451415) (lf 17181925470) (lf 69825364451415) (lf 69825364451415)) (lf 3293449)) (node (node (lf 10256632912558071889926) (lf 981884784928833590) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 69823216705583) (lf 9372081009808703979598) (lf 69823216705583) (lf 69823216705583)) (node (lf 909421) (lf 1153049057888632852) (lf 909421) (lf 909421)) (lf 3211601)) (node (node (lf 120956615032972) (lf 1135007169977434158) (lf 120956615032972) (lf 120956615032972)) (node (lf 5973286981) (lf 124804099981326) (lf 5973286981) (lf 5973286981)) (node (lf 13577312605488510795824) (lf 990893084902883376) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3441023))) (node (node (node (lf 303109) (lf 981886982408585274) (lf 303109) (lf 303109)) (node (lf 11879620749) (lf 8043618185729653817398) (lf 11879620749) (lf 11879620749)) (node (lf 52232641470487) (lf 1022425979412856888) (lf 52232641470487) (lf 52232641470487)) (lf 1108019664322756792)) (node (node (lf 113810124955787) (lf 1080989262411497477) (lf 113810124955787) (lf 113810124955787)) (node (lf 105015777091751) (lf 9371909862027747311674) (lf 105015777091751) (lf 105015777091751)) (node (lf 811043) (lf 1153022669072302092) (lf 811043) (lf 811043)) (lf 3227927)) (node (node (lf 3825410069) (lf 927853684028194892) (lf 3825410069) (lf 3825410069)) (node (lf 4228259873) (lf 8855419057754612645974) (lf 4228259873) (lf 4228259873)) (node (lf 1958115) (lf 990896381961420826) (lf 1958115) (lf 1958115)) (lf 3391835)) (node (node (lf 158331889188880) (lf 1144027563506122798) (lf 158331889188880) (lf 158331889188880)) (node (lf 6107521035) (lf 1022407285433204758) (lf 6107521035) (lf 6107521035)) (node (lf 811059) (lf 140749300285488) (lf 811059) (lf 811059)) (lf 119857371734106))) (node (node (node (lf 598023) (lf 927853682484691020) (lf 598023) (lf 598023)) (node (lf 91277957943849737030778894) (lf 963870381587464246) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1108003719927611542) (lf 140754334236734) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1153060609606910172)) (node (node (lf 5436219409) (lf 1135039056553410672) (lf 5436219409) (lf 5436219409)) (node (lf 3825655833) (lf 8855365009061525962828) (lf 3825655833) (lf 3825655833)) (node (lf 9003056068993060733092) (lf 7305658328797149446158) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3408175)) (node (node (lf 50031738707987) (lf 119857371365460) (lf 50031738707987) (lf 50031738707987)) (node (lf 46734412161093) (lf 9372081016405773746266) (lf 46734412161093) (lf 46734412161093)) (node (lf 16175177957) (lf 990893083829141536) (lf 16175177957) (lf 16175177957)) (lf 3539303)) (node (node (lf 12148056227) (lf 1144040757645852718) (lf 12148056227) (lf 12148056227)) (node (lf 121509793800333) (lf 140752723329050) (lf 121509793800333) (lf 121509793800333)) (node (lf 1728691) (lf 990910678028714046) (lf 1728691) (lf 1728691)) (lf 138546786975749))) (node (node (node (lf 1646737) (lf 981897977524863054) (lf 1646737) (lf 1646737)) (node (lf 12550856883) (lf 9298194941127789690934) (lf 12550856883) (lf 12550856883)) (node (lf 104576584825607806998102042) (lf 15235514448) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 2105599)) (node (node (lf 10403111059) (lf 819754098831573044) (lf 10403111059) (lf 10403111059)) (node (lf 1126004372998013082) (lf 9372081008709192351820) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 62129454243941) (lf 140752253468686) (lf 62129454243941) (lf 62129454243941)) (lf 3522875)) (node (node (lf 120407194820747) (lf 1080990365010231398) (lf 120407194820747) (lf 120407194820747)) (node (lf 98531217785703672605851654) (lf 1022408384273760268) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449927759) (lf 140748226543648) (lf 7449927759) (lf 7449927759)) (lf 3424627)) (node (node (lf 1035920284480454790) (lf 8855274923874838855732) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1071970524325265550) (lf 140752723378208) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8523800663) (lf 120959567380550) (lf 8523800663) (lf 8523800663)) (lf 1026919677798285319)))) (node (node (node (node (lf 1204359) (lf 1135007170716205110) (lf 1204359) (lf 1204359)) (node (lf 15637749925) (lf 9371927873127721943092) (lf 15637749925) (lf 15637749925)) (node (lf 48933972254741) (lf 140754334040102) (lf 48933972254741) (lf 48933972254741)) (lf 17248985321)) (node (node (lf 1207006482650996740) (lf 1035945568885194757) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 1098977826827436180) (lf 963872580610719802) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14832836769) (lf 1152999579327774732) (lf 14832836769) (lf 14832836769)) (lf 3326221)) (node (node (lf 118208171532435) (lf 1135007172259708982) (lf 118208171532435) (lf 118208171532435)) (node (lf 140200551866527) (lf 1135024762163740756) (lf 140200551866527) (lf 140200551866527)) (node (lf 909411) (lf 990882088041611286) (lf 909411) (lf 909411)) (lf 3473749)) (node (node (lf 105014166282395) (lf 102260219002926) (lf 105014166282395) (lf 105014166282395)) (node (lf 7047159881) (lf 1022407285298987028) (lf 7047159881) (lf 7047159881)) (node (lf 9445818464107210014896) (lf 990896383437815856) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 98965106622469))) (node (node (node (lf 1351813) (lf 1035930177802911802) (lf 1351813) (lf 1351813)) (node (lf 1062946280492531852) (lf 9371783759039157452854) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 103367511432038939215151126) (lf 1044959920468590648) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1040507)) (node (node (lf 927828394321764486) (lf 1144039658604183652) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 135802102669463) (lf 9298140900131284402234) (lf 135802102669463) (lf 135802102669463)) (node (lf 1859747) (lf 140746884251660) (lf 1859747) (lf 1859747)) (lf 3244315)) (node (node (lf 5973155865) (lf 1035940075085283404) (lf 5973155865) (lf 5973155865)) (node (lf 3825606689) (lf 9371972927815693402198) (lf 3825606689) (lf 3825606689)) (node (lf 1859787) (lf 6494001599448057430048) (lf 1859787) (lf 1859787)) (lf 3539291)) (node (node (lf 1319057) (lf 981902372551442478) (lf 1319057) (lf 1319057)) (node (lf 13758980235) (lf 1022425977131155478) (lf 13758980235) (lf 13758980235)) (node (lf 2007267) (lf 1153029269094957112) (lf 2007267) (lf 2007267)) (lf 131951999639664))) (node (node (node (lf 598057) (lf 1026932871938015237) (lf 598057) (lf 598057)) (node (lf 16174686377) (lf 1144014369366638646) (lf 16174686377) (lf 16174686377)) (node (lf 1549287205720621080) (lf 124809335308356) (lf 1549287205720621080) (lf 1549287205720621080)) (lf 14093884496544902529086)) (node (node (lf 10805715085) (lf 1144052852743716988) (lf 10805715085) (lf 10805715085)) (node (lf 12416639145) (lf 1135019264605585484) (lf 12416639145) (lf 12416639145)) (node (lf 108203214782563847118798886) (lf 792711606051405838) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3309873)) (node (node (lf 10671579283) (lf 138549069316180) (lf 10671579283) (lf 10671579283)) (node (lf 97926681115941660810297348) (lf 9372026978707803340900) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16980484325) (lf 7969849211738563002400) (lf 16980484325) (lf 16980484325)) (lf 3457387)) (node (node (lf 15369314469) (lf 7600878312461798129716) (lf 15369314469) (lf 15369314469)) (node (lf 1062970472097464460) (lf 1130500274231050272) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8389566549) (lf 140750239809598) (lf 8389566549) (lf 8389566549)) (lf 139647037456430))) (node (node (node (lf 7379454317793767374980) (lf 1035941173053407310) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1482805) (lf 7600977394952135344186) (lf 1482805) (lf 1482805)) (node (lf 1126020867820175514) (lf 17181925456) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 17249050865)) (node (node (lf 14161240211) (lf 98966650388532) (lf 14161240211) (lf 14161240211)) (node (lf 1024059) (lf 8855401038958056620110) (lf 1024059) (lf 1024059)) (node (lf 132506789404901) (lf 6789077440436839301140) (lf 132506789404901) (lf 132506789404901)) (lf 3260741)) (node (node (lf 10805797005) (lf 1144052854421438588) (lf 10805797005) (lf 10805797005)) (node (lf 118211393151171) (lf 124803965648908) (lf 118211393151171) (lf 118211393151171)) (node (lf 7449731119) (lf 120957285679140) (lf 7449731119) (lf 7449731119)) (lf 3187075)) (node (node (lf 1384489) (lf 918833285667848244) (lf 1384489) (lf 1384489)) (node (lf 62127843418185) (lf 1022424878559035428) (lf 62127843418185) (lf 62127843418185)) (node (lf 7986667575) (lf 14764720208) (lf 7986667575) (lf 7986667575)) (lf 1080962874132037637)))) (node (node (node (node (lf 1335435) (lf 918836587491065914) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 9298194940028278063156) (lf 1400875) (lf 1400875)) (node (lf 102762974708232082422267924) (lf 1022435874480783408) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 16443449529)) (node (node (lf 13758472331) (lf 1144031962157006934) (lf 13758472331) (lf 13758472331)) (node (lf 34638307581975) (lf 1080966172667183162) (lf 34638307581975) (lf 34638307581975)) (node (lf 14765719712) (lf 6493974566855176880140) (lf 14765719712) (lf 14765719712)) (lf 3260687)) (node (node (lf 7895918115861830975622) (lf 102265185271866) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1144019321196298398) (lf 1144034160575987796) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1007659) (lf 1153022669743390742) (lf 1007659) (lf 1007659)) (lf 3473751)) (node (node (lf 87421577519247) (lf 1080966172666970158) (lf 87421577519247) (lf 87421577519247)) (node (lf 14564270277) (lf 1022424877485293588) (lf 14564270277) (lf 14564270277)) (node (lf 1153054011597586608) (lf 891809488611885104) (lf 1153054011597586608) (lf 1153054011597586608)) (lf 131950455947269))) (node (node (node (lf 188423) (lf 1135009369000722437) (lf 188423) (lf 188423)) (node (lf 34637904994343) (lf 8043699250522946633782) (lf 34637904994343) (lf 34637904994343)) (node (lf 119311441649815) (lf 104460249071678) (lf 119311441649815) (lf 119311441649815)) (lf 2089211)) (node (node (lf 2214731791) (lf 1135033558861054054) (lf 2214731791) (lf 2214731791)) (node (lf 9076653869361651925158) (lf 9298185936127558189114) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 107598678076773038304280612) (lf 1153002877996924942) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3244321)) (node (node (lf 14563877015) (lf 113260301549646) (lf 14563877015) (lf 14563877015)) (node (lf 13624713411) (lf 9372026971011221946454) (lf 13624713411) (lf 13624713411)) (node (lf 9224444023323630321834) (lf 792721500716531744) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3391845)) (node (node (lf 11208532131) (lf 1144031961552699438) (lf 11208532131) (lf 11208532131)) (node (lf 14698504387) (lf 124804636852246) (lf 14698504387) (lf 14698504387)) (node (lf 2023651) (lf 120958627856440) (lf 2023651) (lf 2023651)) (lf 138549069406332))) (node (node (node (lf 1253511) (lf 1080976068271767557) (lf 1253511) (lf 1253511)) (node (lf 3691421747) (lf 8855401025763917086774) (lf 3691421747) (lf 3691421747)) (node (lf 14564384921) (lf 124807857963078) (lf 14564384921) (lf 14564384921)) (lf 1153061709118619886)) (node (node (lf 1543675923) (lf 112160789856302) (lf 1543675923) (lf 1543675923)) (node (lf 833265998702641304) (lf 8855419052257054507084) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 128108608413863) (lf 1153025967741452302) (lf 128108608413863) (lf 128108608413863)) (lf 3408183)) (node (node (lf 12550627475) (lf 1080981568917209174) (lf 12550627475) (lf 12550627475)) (node (lf 918844288368394372) (lf 9372081023002843512934) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 2072813) (lf 1153025968949411872) (lf 2072813) (lf 2072813)) (lf 3375473)) (node (node (lf 30239724216359) (lf 9371765743541136310324) (lf 30239724216359) (lf 30239724216359)) (node (lf 52232238784583) (lf 1130507970812559392) (lf 52232238784583) (lf 52232238784583)) (node (lf 7852433461) (lf 1044942872669454404) (lf 7852433461) (lf 7852433461)) (lf 918833285130780677))) (node (node (node (lf 2885787659) (lf 1144027564110495822) (lf 2885787659) (lf 2885787659)) (node (lf 3557072917) (lf 8412634134196832010298) (lf 3557072917) (lf 3557072917)) (node (lf 16980353243) (lf 140752723837016) (lf 16980353243) (lf 16980353243)) (lf 3260675)) (node (node (lf 10182836929063844724740) (lf 1035926880945750068) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 4228341815) (lf 9371927887421373104206) (lf 4228341815) (lf 4228341815)) (node (lf 15638257865) (lf 6789122476433113088020) (lf 15638257865) (lf 15638257865)) (lf 3375437)) (node (node (lf 14832328845) (lf 1144013269854748718) (lf 14832328845) (lf 14832328845)) (node (lf 8486430125394151096454) (lf 1044959917515800588) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 17114718439) (lf 8560118003799113007142) (lf 17114718439) (lf 17114718439)) (lf 3416479)) (node (node (lf 7046766631) (lf 9371864822732938641460) (lf 7046766631) (lf 7046766631)) (node (lf 12396716465226540187664) (lf 140752723410980) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2023607) (lf 127558113624158) (lf 2023607) (lf 2023607)) (lf 1135006071204577332))))))
set_option maxRecDepth 524288 in
private def p24230 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x47272fce5f0d213bbe4b8836b12913ba61818f009dcf0bfc53a4ee38bda17d453a4e3f85461e3c370c7750dc1323e2ee876f8eea1dbc2d84c4f8ee61c9250dc7770d3121163b986be902f205c7718b30902f123c2498afc8fa73bac27d850b106a18fc2de86430b6a323c3168ee90fa60b643ff831d189d1ffe181830714691f4e28584fb0b7a16d43168ee90c861ffc16a8e3f0fa6205c56289a1146a0c2477848178c7e190c18e8ee68fa718fc321831d11821f4c40b830914351ffe321825900ee211417a87fe9dd318fc46c8ee90c7e27545af8643159a01ac16c8eef14ea0c741808a1a8e3f17cc21a871f09a93c1e05183d49e030c044ea4c8f906a3bac285863f1e0223643208b4f0a7614c4231845b00ee2d0406a83f1191e12345874f019dd6142c41a86410a7614c4231845b1e02323a782c70f1e071de43484f019e02123c248889b15f201dc06a83f09e03229c5988077092603541f88afc9dff0524604c0db00ed286e0f28c08906714c441988598a061652419c8350a62216441988b58432142c2cb48358a6214242ca48338a62166c50d8643116a0bdc41a88331dd122d650d88b3116a3ba242cca1b0b7a16d4315850b0a1230ec19988589df7028411c4a1b8b7a190c2da8efb143618b461d814906662fc250dc50305ba3bfc55f82f514353bfe16e85031dfb0bec17b89ea9df716f42da8629029618aa42ccbf10a7614c42cd8c7710b2036c03b8e4b008a31ac1f78b9307c221ca77ccb9307ca323a77bc6910ef21ab277ac3db0706323c1ef8c6a9de3079431f8643063a3bc2779c6c50d113bc60f98c089ddf012471f81ef05b2004c727468d8d1a04043ae86a69ddb1a2c3b9871090b331dc29d803900660f5462e8b83078a2162775c5310b291b1e3b986c69dd3096403b4ee78606313a772c14b00ed3b8e2488af89dc338542eb85130c8d3b7e205834506f93b760ad8e229db709d41398ea08e3b1dd438e47098ad20fd4291870907d11d4e2b3848f0bde1d4a377c6f50ddd3b66371874d8ece1d3276bc36b18d13a062558e809dab17b42b686549da714dc2e584789da30dac26a4e6b89de1632707c3a100ed1d56321875505e2383c13982751d491ad63bb86b49c1b39ac02c47558c8614f4114822b1c191c263aa877f0e111b9e39c86e6886f102421b4ecf8aa61652766c5670ca91d5e3ab85229d9715ec32f4eb58aaa0eec75a4ec98c06197a751c6430b9e09cc13a8ea308f53b1e20880288efb190c240816708ee11d429e85cf05e51a06340877c9d8b0fd42c74e8f8c720eac2a68e8e9d87056c75b4ebf8ac23afa760c2251d7f028c11c472d8f161cb232dc6370cb53af62b9865a9d7715ec3324eb98afa394a73dc64304de39ea75bc64304de0c4c176444d814a0fc2223c44d0b82111a32bc5750c6e17c418886569d6b15f429f4eb3877a0ee40144eb18c6e191c36a8eaf8c6e17b42b6865689b312ac26c4ead896616041bd860709d53a461d88e909d57084410584ca8ea7386432a46878d0e1d4c2914ea98a4609243aa877f0d9d1cd625984b703dd1a0e34187349c5715343c4c4910c6e3aa4323877b0d0e1cb43c48e2a9d5312441d685730c6e16842d286551c6e11a2753c77f0e5d3a961e08ea3877e00a2750c3b7076600a274fc6551c6f38dc3974e9d9d0a1e3a74dc4b5096e00a274cc5ef09261952382c7670e093a5e0b4816d00513a562c6867d8efa1dfc3b042cf8cfa1a6405442a5859e0a9409383389d2738443af4e918ac2394a747c78d0d021cbc3c486870ef6191c2d284689d1b159c745c6370cad39c6258855b1ca51b5673887888d0b1a1436a4e8986620a82743c6d11d0b1dd43a54e838442092270bce170a453a061b584d88e3f1d343b3871e9cff036412d4e7d8a461ccc3b387569cf70c4c1754e79814608ea73bc4050869195631b86549ceb088412982489ce71cb4738c78b0ef51b4e3b386d2849f18dc110830f049e197436987670f2139be073810a9cdb01240f64e6b8eba1a32734c33d06fd399e01b820b037e076a732c2b105bd0a660188131082e0412147c28f0b760a62731c049041a07b2730c6a31cbf1de435e40ed881611d2075c0ed01d6174272ec0010006054a72dc26905d50b0613382c09cb300d40a180769c9b137c1ce8e4c9caf17941494e55841a082c11a4e538c86089429f4e518b020ec429f4e4d80923932727c049041e01da726c1f1004e0e02725c04b073a01da6b8cd710b1235aa724c2df1c8f179414b4e4582ea0a5a721c181052d1b163bc86c49c83082c02481bf03e138fe024820d03e538f6112823b02fe0bc22abc63d0aae179c3254e3b8e0e148c34187589c7317f422e84448dd31e2c3744e278c6e098c2f882e91c4e195a71bc6810f19382e705847a86ef0ddc0144e3582361122719c0a5035538c613482969c5f18f42af85e10c9538b625884c89c5718dc2b983ad0caa16ac23446f38d0a1bca714c39f0c5107560ea80769c3b190470e4e278f1a1bae3bf86ea9c4b18dc396872f0d0e1a043bd878d0c8e143c32a4e23844a0bba710c6990eee1c3270fc26f064538761dd8e1b881611ea70cc5230f1a385e3bf87549c2b18e420384689c270cf41cc85e306c538463c587889c1f11e42e782f09c1b11e4705c411082600a2704c6050ccd381e2b285691601) (q (ReplayFast.packedGroup 6 0x1d9c3b246db8eea1b6a38ac7750e291be63ba87408de31bc437c472b8de21caa37ec6f10df91ce639c87508daf1ce436b46cb8e721b2a33dc7770cf516c63b885b08d1f1dac2d845238eb6148a344c7590a45016634780588cff1a2402c40118cfe0042778c3510a96176c1e680910476071c262472f8f1a1dfc397846e9d7b18dc75e42e98c760ba2323c6350c8d197631b865c88df18e423744698c7211a2235c63908d511b631c846c897f12a425f44c38952130a260c4a90981131625484c498ef155463b4ec1808e3bc231ec5611d810a6631e82989dbf012c76f4e238c86388a76ec6431db93aee31f8eba9d9718fc7654ec98c7e3b2277cc20b1cd93aae2588eaa9cdf00d47374e998ae63a6270dc6411c3503b632080ec9cb7190c72d4e4d842239320f7c04903dd07c602481f083eb01240fa438180960e021bfc04b06fd0df6025837c8707012c1c146638c7e198a330c63f0cc1199631f86648cbf18fc32f46678c7e199a704c63f1c1107ce02481f288ef190423b44758c8211d2179c64305e511ee320847a88e7190423944798c8211e2326c63d0c99071625b81c4869312d41a440b5808a02d205cc045017113ae25984ea823f011c08f4121808e0482091c047024502de02280b68163011405840b3808a02ca085c03502150476023811c899712c426544cf8962133a274c4b309d1139e25984e689cb12cc27241db806e076a1b0c03906c10d7e01c835e86cb00e41b2436380720d8a1b3c03906cd0bae32182ea85db190c17642ef8c860bba178c64305e1133625884cc89a312c426846518c7a1942327c63d0c9d192e31e864a8c9318f43244dff8c6a37fa3a1c0370e8513262a784c89da71904769473580921cd2709c0391c2519ee33d8010811b023429f4ef5870212d41a285d09de714e411582290ba23bb6206840f00511d2e09880310e953bae2db85bf0c5120de2f184b1099618ac10a88369cd3178c28186289bff18e431b8b4e9903012c2234c7784b22fc2635cdc3066e35ba626c5ed0bde2cea405c2d9101518ce6ff8d7709763782318c6310b6618ca604c3bd015e023a431c4611811217609f813d0c5920de314862b02960b7a419c4630949202e16b80768f7717fc28582d70c551d0e030801903b51c9625585710bea079426b46d19d0e0922351c4b30e85016e368829900b621743dd85bf0e4a202c41986a310c63132405c5bf1d960c72392c70b18d507b61d68e1480b71b4414c87bb0e4a2174329805b0026019c4318c6b0e1607b418e87431b02202c17b87c690170bdc41b81e5101531ae17b87dc98bb00d401b8c008e4b317439286a298bb31742fc8833006a00dc60083170f49317601a8037100630062f28e308e8713ec2fd874297e315f42cd486386120c0c3e34835891e19523ddc2fb0da11d2e20b8f0a8e1717945f846d18e1613ec45f87d10ae213b401c84c9116612a414c88350f7620542fa81e509ae1d2c3ba86d118021f44019803704a2218c1244c3b84be0b24150480d8a6a166a3ddc7bb17e220323e9c033006e08ea3ddc5ff00ce016c38584fb002607bc2dd85e50c3a1ff415f87bb06261f4a5f8c035006e099c5f84c178806108241ac309106a17e446b4c01806600dc11e4bf185aa0a525e1c1f918252eae780805897070164780809690c7087c11d485d806600dc112823a906b0bf418488d7106715ec330480d8ffa00cc01b823b044a1f4e17a88408ef315e42ca47438af2139a392c5f91d951c8e2be85948e2317f422d86288e1700cc01b85950d1714d411d44c98962132229dc74b0eea1c2a264c5e30a06132214cc2990e2200cc01c853b07aa1a2c4314711853200cc01c8eeb09f620cc31f853b0c8615242ea83d50d461a2c42e881f06063ac2351c2f710911a463b387428d1731dc62e83c517050b3e01e82ce8b7b15b426a45318ee61a2c02c440187fe3bb402c4299853216d42de88351dd6142c298859b10661f4c4068f1309f616145f884010c4e1a4234cc0591de60722348c3331875117e3a087750f01100663b85b50b7a3c4c5f880cd0c5a32041c9813507fe1c44386870f0ee61ddc3bc87250d321a4422b8455084a10041c0833d18ba00c41a884171756322472c818701aa2e0c5c9807b012910066358043085a2f0c09e807701b203545c18b9300f602a214cc5b50b7a20d4775850b0a62166c41987d3101a3c4c27d858507b631dc5f880cd08be18b46408393026a0a641c18c1718d6035402180771cb204f45d58f1117850a6663b8c8107260f6c2e385bd084a115439287230ee61de438886a308020a6460b844b01aa04f403b42999cd231741e28b83191208bc0c38c01175609fc14c445f98ee3bd422f807701aa3be277acef518ed3c4e77f880f0c593c4606f842d08aa0444787c7210d571ddc3554c0988c601da422c74d0e65203e0a38c08901b14c42a4853b008a012c1f7880d0c4e203c60b88448edb1dfc3b685b0982f31dc63583e1172521162e38047009616f4225886b190210b4635480f808e2f0a406c53b008a14c402583ef0092011c320863f0b9216f4161880d1786203c14e8c3a901f012460b480d901e20343c4881a8d1b1a3402c46af835e21143574f0b9e1604043918f0d8ef21a8a785c38f08ad3c2602c80931e033c0c34447d38a621f4c2cd4ef1827e) (ReplayFast.packedGroup 6 0x3e5a829c3071d15414608d84468ef309bc17542e78a3a0b9c3b644f789ee1de2827c57b1d9141363a885b0a0973d0c1af833d088941263488732897b12f41e390478e0e1d12714c367074238a2822c3a106cd410e31f86052083099c2e8503f89da09442c6503d83b2156c11a503b8e761d8281cce111d1540de1368107052540d611e8239039e089c014503389de12f2818c5c10c5d3d7e1128f5ea05f17fc16a82c0a05b056c792502b89a6380a7b9c55b1ee53e063218f80a053175c32350278a023cc42755025823e0c6409050238a16016c03b502181e203cc308c61b0c22174280fc27d03914076090901b81e603c42e85019803e034c80bc19901610f66292853307a90f4e1ec852b07a509c6135827105bd4056139822905e1404e355810e8d1b0314015803f01be1a32808c52d0a7a0f5a807c28902150fce2f584d087db0fb41f946d78afe199a12ac0590dae0952806c30906020c1451b435386a61bc637886969f4f01c47d3500b8a6a149411c50098d36401e7818092a00b096c10c821b0c61400e10c825a8907120c7aa5001873a0e0a7ffc5250a660f5a7fec6f10d513fee2c48e04859f02041674ff984b6084c11d4ff7830e08ea74ac5451d293fd603a825a9fb3099c7ec4ff38a5614f411a4ff18abe17a62f486509fd70d9c1af801b0a0e218a7efcfdf1fd503d607a85d09fdf037c0804fed8382076a7f5cd5d072a35527f4c0ff0012024a7f3c5e309953f86363869301253f7e7f08fdf1aad3f9626383629fc7022c05a4fe1872635527eec07b1fb902ae03d80aa9fbb02a47ee869a9fbf18846af4fdd9e0602527ddc5cd0b7e0b0a1bbc3bb08f5045e7768fbb088a045c1bb4fdb8426076a74ace950c8d3f662ff82be9c1f00e47074fd7872603342004fd5898e0d9a7e9c3b11e7f121c79f4fd1881611227e7caa905ee2cea7e6c409080a2c72287c50f1d153f2e22f84bc9f93030405f8d3e9f8f02040544fc5819a030c6624fc38afa0fc27e0cc611822134c63e46cb8d9601627dfc2b102453ef603580b09f773bb42244fb98bda3abc74e85bc9f6f0884125477587321dd27dac1b903913ece5d3827f17f902de06980b69f6316040f584ea9f5f03fc78686ac9f5b15d432e4f6d84be3db27d5c54b1f0d3ea634a86a69f4f01ac12d4fa5868a10527d1c3ab07993e862f086289f1b17fc7c64f9f81de047a151c2c904be0a8a7cec2d51f213e6e3c987850cb6196428785a10c8d198630283150cc13e6629a82f29f2f09bc2e84f8d8bca3e327cac5810c0e0dec2724f938a420ba27c8c2671cad3e3e2f4864a9f1b0b543164f8b84ce0b541484f898bd61742235c40708d53e1e1a884c49f0b076414b4f8386463daa3b5c1d90ed53e061348ef31cb53dfe109825a9efb3acc29f4f1d8bd63c727a2c5811e893dee5ab8f398bc63ce27bcc5f90cc53dde0428028967317d42fb8b389eeb04e408e4f7383b2132a7b8ce9d0e493dbe2fa81e50e4a3b6676c82a09edb12ac2fa876e9ed709a41764f6989da139a7b3c3ad07562b3a34ec5310d393d9629e82389ec704fc0914f61841e07ca7afc1d90e7d3d7613482929eb704ec08e4f5983b2156c2684f578bae3c2c73987728eab059c3aa4f55876a3cfa7a9c40508313d4611282ea9e9f09a42e84f4d8f1a1a043234f4b8a9217543234f49844a396a7a3c1cf046938962038e249c7b0ed471e4f398bf63ce27a2c37b07d53d0e1a0835e9e8318042bf865e9e7f158405183d69e7b177c3b74e258bae1d9c71284690f1a146432a4f3989f23aae27284e90a4a3aac79c8e6c9e771c643c24f39837e132a79bc7050e2d3cd61088e6c9e67050c16f4f31838639b2797cea708d13cb62f282de9e57175c785435d8ab20d747164b8386a22e0a794c08901613b462f08ed09e4f08742864f25844a0bc2791c21905bd3c8621a871d0e613c7e04480b898d731ac6d7477f8a961dfa5c1cb830ee53c760ec82909e371e3475387729e33121c2534f1786a2378a3b3cea70d021d9a326c4890c9902ce04480b29e2b14ac3244f138bf2197a788c4bd08321c643a24f0b8a9a191a71ac3bb1c693c062a68e791dc339cc3234ed18aba122c3244e79881239961d584689c7b11f42394e35890211ca713c21b0a19382e1d684689707106438a8730901f111c222840f02391e2e20584728eff0d4425e47778bf2160e2c1865e87db14cc1f64775867a0e023b9c3ab1c291dc60158b828ea718dc3a9470987521c223b5c6431c791c7e255871e8ecf18d477047658c82382a3aec5f31da1093e2ba824e8eb70c3471347598c1638d22dec4ab0b791d5e10c880e8e8f04f4732473f8ac239e225ec4a9097903fe01680fe89ab12ac26a41cb805e072a0e4c02f03910d56018835486a700c41a9435780620d5a049c02b012502560158094812f00ac04b4113807e044a088c03f0221043e01f810e820700b408140a7807a029a055c03d015502a601e80a883cf01040f34105805a04120e6c02f03990406016810086df010c1b7436d80860db232cc6370cb1135e25584d68e031dfc380473b8efe1cfa347c78b0d1d1c6e3c587468df71e2c38d40118eba004237bc75d0ded1b263ae86c88d2b1d7434a469f8eba1a7a37ac75d0df51a963b986a48dcb1bd437247198e761c62383c73b0e0d1d463b387568e83))) (q (ReplayFast.packedGroup 6 0x13aa7f1c503009d3b9610c8ee48dbf1db436f82a0811b035405a8fe301190d562fd84e480af015c02980970de20d52875c45b088d3f561d08fd4a1d3131c0ed45998aaa1662859c0d51e5138868598e2107f5439e00d835ea1cb149429a8234a1c709ac01450e18a9a0eac1e34ecb8cda3b2a7a7c6431e9d17a624585e89ca73c9472990df82c6057c74d50dd87520f1a4b1c2530b19252e4b1894b091a25aa86dc56b0495436625585650d0d40ce3c186910989027e2a19032811f027c113808e8eb708843ad4fef824a3fba86bc35f21860cfc1f546a98d521cac22b40f786fa42d41c040f581ee03d286ac07b017a0252869c031071a3832843c67f1e06421a868c6150c3e03aa867ce0d0e4e115234ec69d1f8d433670690cb8d8206ba854c3c306bd08f61d190a8846708cc296823ca15305248545085a10a06ba864c3a106c5431e1ce8380809b01340ed50c580f6024a7c4c2671f11430e19e839906bd42b606490ac8d5f049c3578110a1830ad485fc20f05bd3f7605e83c507ca3f7285ec07b017a02a275dd01b023d0ace3368eba85530acc15485d0a177085c72550b98c0a198a145c28b05061742578cf0315e10f3e1e7835ea16f0a0c0ed428d82160a1414685d0a16b160427350b387ca02a27f2c3a11fc942c60d18f28a15f01ec856c3c501291fbe2aa87eea15704fc7cf50a98066035c03b50a786820d92852c54f0e45428e2168110a143009c011836300e6042a84fc02703b5427609380e30d5e043a760c0ef1d8139860d78e610201395672a81eea1370ccc19a8c1898570ccc1948c2aa133022474d509785aa110a84ac55f0b6e19d43255093808e01247dd5091a12224b417f8918a1230c0c183890697eb011c0778e9b02b204725cbcb9717ea09fc5cd508f817e2e2a846cb9502622f9a845c3c50192025a83fc27b025e03fa5fec12501be043a5e1d07f18b20e3463946cb8d962f0c5fe508984fe3ed25d1c135025a2e8a843c0c5210701f40495081896212dc7ed4b9784f609e45cb46cb840607fc5f941cd8d96073283fc3950722314a83dc1b90d313fa606280cd16ed2bc67868fe8910f035412d44458b7e172c222852f0a6e0fac5ca8be517c62f9c4438af117d541e61448442970f010401e8b869843021405a46f78b121bda601cc03184207ec6094c03840e07fc6014f738d620442788c0e10e952bc61ef842715e13c3e5ce84171879114e0888f0f08a5397e062807d0126397c0d74443896212dc2214e4d824e0442709c52108d931ee25884b7042e076a5dfc54b06a23c425c9cc5b082e31fa443cbe1082e2f9a3f7c2590b351f9e25884b506c51ce625884b31e4e389c22040598e72016237bc24104a9070e01a81c28bcf12c42598b23165613bc59344e3896212cc03180610a1913865fa84bb1859110e10a81da88832fbc61c833718490cae6328c7b085a2efa15ec20d03dd0ae610e82de838703a40438e9a82cb12c4259807300e2143209dc5e70ca1040e0b281610051013e2f58f72800f00fc0038cc0809b156c7164007827617940208cd1000e0ad466d813b008633947378cbf009a33ac70985e30c36338473381c319e501367378cbf0082334400382b519b604ec0278417009a3382027c04119a21f9c13e8ccd0bc6399a026c13b0086384c67240078276010c67280071c263382003c2bd197e010c67282b9087e33ac212813b0082334420b804d0fce001c25c8e67199a12ec13e8cf30c3a336a026c417084a000c026804f04ee040c354872b08a50af609d85e51cdd001e003804d009e114c1ab86f70e4d0ae609d804119a2010c6728e4d19e60ae4675832b00e601d4090802301ce0af40f8432b857233ac0218ce5008233447268cf30656420c090432b8276010c67280250046039c1c082bd997e010c672804119a213842d985e51c26178c83c8ce1199a105c25d88868573010c672804119a23934679813b027e048407385e51c26187c2f18cbf19c2336c73381c3999a09f425d87ee82770104668804319ca2e4c5c8813b027e10fc1cd81c30242009480d84e30701070e02382bd05720ad431584df1de904ee2218ccb008233440218ce520fe41ec0208cd1008633945c98b910276009401180f103e2110403a8380827704ec0208cd1008633945c98b9102420474220819b0386337c0f8820d041e33641958cdaa0ff01048408cd08887010c6728b931722421c220907f00863394020907b19a1110622084430ba1421e0208cd1210e010c67282b9038641ec0f85087841a083c66c833719b5421635e8f0d01fd41fe0208cd1008633948408e4d20fe420e09e8630a1030af415a862ca0ff048472680230c6241f610781f0a0f7137c27186289cdf04e4737507983b6399c10b84e6a0ef170c2dd8e2d067a3aaa83ac27304520baa839c4eb1e6a1392838c55906b61342837c561047541b606c83d4a0d7183c30c85d0a0cf034c7944ea382e23a8c8335069876a11f423b506782e2419c1794ea38b9e3a8a833c53d045208ac3b25065829a418e204846e897b0d4425e50618be23a2a82fc5511f1d167e23786830f263a622cec59f0a4a16723aec4ab0eb94176739846ca0b7191c7398e0a9d4711ec1e08ea2a0b3102c222505786f6181c22248358bde20d27cbc5ff1f2d41562ad82389ca312cc7284f978c86) (q (ReplayFast.packedGroup 6 0x3e9c0b08f8b039e445a0b0c56b044229d43688b5f0bf63b645a0845b081603b4224815d02c2047276cc2210ad61b445af82630bb612a42a3863b080a17dc76c904d0b020ea45874d8b9b2e0c748bf82d5067e362a7c5c5e51f153b66254856b0c76098c76c85f716be1b7c3b785fb03ba1d8c88f84e6a2ff0c7416a9104a2f345d41d585470c7608842b5917922fb2d6402784ed09f216345af90d90ebd45e631d84a90bb60d448bc8e7ca2f719bc1299174a2f3101c0a68977036206340c5809101f63e8c8bbcf37084145d633a89d4a2e719d4566517181f61072196c32d1a853afe05190111d7d446e2bc8598a08f411c7d1510d82ba11d2743c40b0ba117a608d81a889d31824274455d8aba17a226bc15d20d109261248e8709ad3da6086844e9d8f1b4c3a082490b1a07747b44e3d890e028c7ff416f890e446a0b5d0691c7a05bc0b58ec68b5f09ac886451d880e15ac110863b0a8e362473e85a90b5e14728b7c57f0c02139a39bc0e90215147631d87310e6e1dbc377851d05d145b61cf835ea2d704c48675169813606328b3c3ad08d939f61d58e7ca21b088c88651658682458a8b0c037006608ca265c17301d206421f9c3f322c2132a7c4c529009e3e241a09160a2c714a4027916187420d7a8afc5470a862b928aec02502e53e162f58f84a2b70cd46c7515987520f3273ece7d1b11455e0bd823a868719e41a15155839e08ea1a1c66f0685454e0bd8289046545464b9825311d5453e24380a30321452e1d6846e9d8b15a476251498902451e23a84770b9e14f4178514385e614d429e86672277170423d512792e2245c0f288ea8687449c33a8b612276125424c8481090e2d3c5778547068605340be817f02b6450c51285e5228e38c28a1caef029a362439987410a8e08948a181c7227a2d642ad85e304720944577854713aa42cc2b5858d0b1e13b41fa8e2d161e430c1f651438bbe36243988715080e08ec2ad8b5906a2452489e4343969e101c5778dff044a190c17885bb04ba170c2e685cf04d209d41378a2514ea177c164834301f6061c737810b051a1124038862f168217dc8a181c71fda0a0427c86d916be12ac34751439f4e08ca1a1c22505e209d480a83ab080e236446b81890122028404d8029044a0bc41348a2504de29d416485df04ba16ec80a8b610a8e23644ea914b16b2156c8a1834316be453625585f503ca1b7a8a5c5df06a20f3438186f90e2a13148a4c27f0841450e2ad84d11fce08d42838fa71c1d44ee33a913b2285451e0e381d9227a2d628a2cd8f0666350a89ec5db06a244f46c4c4071b11450e33a82250c860bc42e185cd0b9e09a413a826f144a29d4164914302160a340a08d4f066a3e9c6c75143831606c44bb51418bfa112289fc6910e0a3bc26c4c3ab08d9352e6c483351a9540ee81d858ca27b4124262513b82b625da66ec3e519b90cfe19f8364a27315ac2c6512989f215662fd84e683a7074c01444cf8996133c1cc833d0ab20d7a893c66f0cea44a48935137828a042a89ac53308f544ce2778b5ea0ef1c6c3af44db880e11b21a1c5cf0b8641dc263913309b60d0c7385133a0e614cc1a45131868e1052897c8ed060a2462894cec3225138263bc85351c1135061948d40a25b245c18288ea9d430f4c1eb80391d4144ae31c84070ed944a653a830513a9449e3378976a24b0c1c8304f2f906a10242478f2f0f19448e2aa859a8dc7088413181e50542092436986e29e8f088c7a35121a2420c0c17f8a56a2432a8c1838a2aa23f13b42c640b9815a0fb2045cf1f0172022c178511d81ce047a88dc0a30362063288cc5490baa12fa752c5cf04da3a9423d51178902444a4b1c56b12c544562aa848701461cfc1eb81cf1d41444e888810308ea11dc20983c10051444620883bf08e5443e11282690e7e073c112863d0e7e1584109825b006e017476d8e52a1ef009c1a290f6a21b073c0e2510b86460c74884c15b220f09a47925105a20a173c239510588ee11cc2dc84110522073c08150fd8aaa43d611282348da3079436890fc8cc3198429a90f4a207116c2058758a20308943bc437d873a0df2735c2531cd51d5624087549d7315541dd8eb8a1ff102c71e506f84de0bc27edc56120de3f6c11c4ed98bea079476c90fd89de1c9287dc26f1e49408e28490229fd70e7c7f54e198c6e38627a6c5451e990a360a1828c9cc304b473050278b86409a7ebc1351fad3bce3218ef29deb012c77a47098a8e1c227a9c5d71ea5258e2a289628d5f038c357468d824e06ba28fc1270d190b9e28f82e69707176c5c150f78afe43da830c56720c13e262588f88a14704ac85150af818642ba844c1f9211122d62aa88b4a03f080480f413b8ab204ea874c21721d1023e1db808ea16f085485b43cf873e0f3a7dac1f91f6943e60a1900e9fb30b547ec475d8ade1d7227bc54f09ed3ec63048fb0815702f40554fc981863f227e2c0cf1f893efe09e8fbe8b7b17b42de4f598cea3b42003c03d000d30860688c208fcf0e7c3f346d78c021b5a294c5eb1eb10a6629482989df306fc77c50f78c0241ca70cc4ab1c323aba87ac3150ef13d367a69060a1c709b48714edb9d423b6c0af82f08277122c09d50f3829a3c92878c5f91d9541c62f581d90e7e41c41138223005209b40838296a1df19cc71750ed8c12) (ReplayFast.packedGroup 6 0x3c928c7c15d01d9463619f90a708f5462e29e83bf07821f4c01451898a66386a1f9c3211ba9074e1f981d2a30f00dc01a8296a23b04e488e507386f6181c2c09072a3070c248bd4e198ada38628c0cf1b0cb13aa6255857103ca3aa274fce9f0ee53bce7798f24a2ff12440f64e25891e38928bdc5751d1540e681c877aa2e338dc7055147873a111a8a1c449088e10341bf51399842069a7b5c1671ed544be30186629feb01bc7fa46058c0a0c643315111862e05c48a1504b84d20894729873f039e3b6a1acc52922c60d64825410f81be049408742d384ce0424169829289cb15fc27250dd84a644e2867c39f06cd38ee71d90dca0ef094c2b5858e87e700e401b84d083a7074c1f950318742412a7ecc3171db93f462768f949707101c5c1408d8cf202327c3c2671e393c3e0a1810a9de7056c1914e21844a39ec4b5416182b63daa046c161011a19bc7108d969d4b14dc2e84e219c4219bc0468ea49d470c4c7514ea591a2234c3aa4e21811a05843378ea5011a19bc0b08d970cde0234710907715d938860b0808d0cde3884752c2fb14453886046866f02c2175c5a6854d0c8e1dec3968d89029a441c6cbc2f71595363e2fe85e504d23bcc4ef4c1784d63a92046c08d05ee058254ac58109c9162e87185d087f713b4624432d860223b2046c1610cde305c04683fb0a8a175c240815d08ee11d4834852b077616e45438a950ad20fd432387830e0a1d0486e858b06960d44276832c99bb116c2fe8fd0909b04340ee82c487f7305c337892c811b305c337808d15710cb67168ac0811b058460b866f011a0bf4424884d19ba24b40d885d70a8a191c3c1877b0e5a0fec0a685e9155e45e454a89a304a61d044b184ed035602b41968d8b85f627ca196cfd918920cb4106886299bb305c046866f201a268a60bcc17011931262ff85e505aa18ba196c49b0c4a12541968d8e982f19bc60b4c4788c6116c0904c1785fa3b74880912e968f16e481849df84d20bc2046c66f011a277c55c91810cde02344ef8ab90c82213442481610bae151432387810e2a12048889113096e008c00f83c3109a21242eb82fb13e617948719163039e2b04148829706a2183c07d8c170519277e7db81610cde277c046918293bf02340b085d70a8a191c3c186910cde277c13785450bae3edc5a382fb142d2d1e16a8f8b1e3a071c7c38b4693bf02340b0866f1f6e45fa1d3d10b1cb50236337808d074e268a1fdcd89228e2a1c7e98a94874f0e9c04681610bae1514323877b0e5a19bc1fd497f9e1e31121fdc26f1e4a05346c49147134e3f4c4d743af871e433a1d3c08d0cde268c1fd808d02c219bc17d85d70a8a191c3bd872d075e101c0a6846d074e3cfc4d343fb82c219bc04682fb0bae1514323877b0e5a36240a689a3075f388c885897e811b0584337808d0bae151432387830da6094c2b587410b1e258c27687810e2a101c3bd872d188e277c1d742cf81860fec167870c875f0e54203846b08da451c29083af0496030c7104c478bae151432387830e82258c27687810e2a101c3bd872d1b12277e2ff85d705f6277c4f985e505aa3e748b8862e93bf053487d41df808200f4126408d82c215142eb86470f061d04129856b0b1e1e0438a877b0cde077c0468487150e0bec8bd89fe811b1cb42eb82fb13be2a1c18e85611fa631246cb8c471ba638f40468cdd1529277e20389df230a388c0d8832293bf05340ad846d06460e9c7a48f3f13fd077e0b085450bae191c3c1874104a615ac2c7896309da1e0438a877b0e5a19bc1fa83f9230e125424c85d70c8e1dec3968d89029a101c3c087150f061c1417d81df13e6013c560878786a2362a0efc14d0f021c543c186d31c461e1c0ef910b13bd1e1e3c386f306720b1c7928e5d8b76170c31741df9c1210742108135035e1aec3608a1b0d6a3f1c72e824d03be434a8c3cd89029a05842eb84070cde46140d883231c4624b28c2c49f031645c62289170a3072ae457182fb20ee285a8c0c483150d45fe17d917d942e45ee8858f48a2f312340f651758aee1d428b9c049009613aa8b3c15d1251451e203916687970eac1e5511f82ce441a196c32d1b2d3c1678283faa21f06fc0f75085944e0fd451450779c7a443a266c55b09994136240816701d93ede2408167228d043e7d7810e9d7f038407f4e0981c204b4842475f805a00c4210452384ba0bca1a1c3151c11058633c83430cde45cc33a903b0cde41340b086750a46120c5a746878eba41dc2c645238cde41340b086751d7e236446b834322e641c45ac89d50952150c2038fd3161e0eb42b4863b0602088434485230d0e25dc34186850ebe05bc7db858f029a0f942374ebf890e094475f504d8cea2d820b0c67502c20d0c337917320770bd45124ed9877611da0b0c66f22f6058424c848109122d3c3378aef068645cc76c91749dc7176c2a3903b0efd3b662a383ab0c7608842b5917d0a8e0eac20384a90bb60d442c38e7d0d0e1c5c0a686ff1b1710847d180fb012206220b0c67502c1161e1a885db09520eac2a386910e0a1d443bf8587078d0586337834322e645ec5779179169e179446c88d713aa0c040b082c7206e4414368c3c1077e438c01481cf052105864ea856b02c2013c0ec84f91f162d7c53a8ee30dc505864ea8aef11b2235c5ac83511b16)))) (q (q (ReplayFast.packedGroup 6 0x3802174c48f08121bb47c982e90f1a146c32e51f589da1d72752c5f30add162e2f286410a6e0f042c5447b8c823a9423d51f38b82197a8f8c1eb21d9074e20884130a56074a79ec4071e79464e2549192a2d703248b543cb8a9a0f2a8f7c0a10465474e8e9877a88bf3cac22f8faaa3db0c3483051eb8bca3be4736820f05213a06139822905e515be2b78e80810f021c01451e98aea0c2432e4e878c823a1a300c5e5006e00d414a44cf82b6277a0e9c3c1076a074a1ebc6010afe0f5c26784e6a0f7010483d51e78af63b3a89ad1350ccd10de086843689ab15c426a4fcb8a923f2c7a551e58a923fba23ec3b508fa0f428f1c7811e55478617b8aa2a3bf083412d51dd8902378a8edc08d0cbd3d4e1a88f2b1e763d4a8e9ce110cad25364a7848f129947461b491cf8afa0faa8e6ce370ca945d60a68f829f630ea48d64f9b8ace15d44d8444f9d5e0fea08cc44f06f63d147d881191d65385670a86831f352136426843a9c770d4471d5115844245d2808c0a302de121c80881572229471e203835108413ebe06f81251f5d411e2488ebc80b30eac203854b06a218dc25489270ee62e0c39987310d221c143a887150efe0f341e3856d0842080c1ca80c9026201627b4c351208e3eaa153c2a706d23da282dc2f707f538962f78e24a097159c32d4fef880e416a7acc4ef0eb93c060a6846e8cfb19f47854787880e1e1a77dc66702ba44d2762c5611d893b862a290289ce736247398f2a9d8b38f48254e298086010426c4de5890e028c1d9c561076519562b984910ca92b1e1d68f0095870c5c3314abb8ca6023242cc5030b3913d62bd885880b3016427a49278ee641247d543fb87f6249a559c3eb15530e6c1c04a9d84a63b12547c54d0b5616847708e6490b3153c42c4a818aaa3bea4cecfa91fdd19f633e907689cb03bc044817287f72a744ce83fb1eb22a021fdc99d07f62aa41e1867509ca2acc1d591c715760d445618ac7091e3cbc6f285630ae61dd419f83eb151d2b0e4ce86750bc20fec55485f9158638a4547848d1bc9471e4ce8f4d8cea155a780c5731e5d2b162b38f2e89cb13944ce4ac38bf219a42c149ed8bde3b324cec99d15890dde0ae8376933b27b48e789ed158e3c04561899d0bf21ddc54782531e9a47345404f4d9d8a1d843408f2b15393c068e389ed87f62aa42f78a9d13da389455949ed953a135c5408f2b0ef638441fd8aa90bde27b2301c48f1e010fee3018abb0bfa116c7a683fb0cf239a2301cf4d158a15243018ac723a21e248e94f4d8bc219d432585410aa23d328ecc25f0bbe1db28e8d1d11fa62a3a301d04f0c05475e0d891c8a3ab196c3b3878c87f72b0c1fd8ac4a3a306c454091c91586151c7a651c98cf2472a1fdc54507f5414e2f890529e9b0fec24486751463116c24e49eda30626721fdcac513da26748e882fd1586180c5638ac5239247543238f4d0f0628c43a090dd08b60fea8ead1d5158947468e8899ca3ab175c54e51d38eb62aca8e8cac50c062b1c1848ac3153a175c8d08a31023640bc4f6c2fb13d9473e0468a9ca397116c25246039586473c54091d1158a19bc2a3899d04a6180c2c18a8f07ea0ea476287610e021a041e3834b23954746301866b0cbe14941b051cf8c06473654e8653011a38f432f51cb9e960bec55d852913d947268e48ac30ad626728e4c99d0aea471e8788ac6a0f707e483d40a780f6029a8e2c123023a17f480d51c38efe0d4482351c188a212928dfc10b0311004600886b902a546f62b48e949de73bcc7a851bb894a060c24e4e0b8812123470551b9a232117c7a551b7871e0e4c87051a58aa6166a8afc3ab0ea122d612b88b4a21b120488650b78bde46927d5c5db1f5513662f684d88eff176c3bf50398a8a457a23fc66b08fd07060e090b69e2b392c03b8649808a0fb223fc47f1e2a192481c85b30a66197a78ac5250a56197c2e0847289cb12240ae8f1487af180427243b387ae0f4c7ff83b321923b3a8dac31b0cc5133e77c84ce9e6f3cdc1e651b3808600fc21c51b1880e1014599478b9d9214cc240878a9c770ea471d504f8ce2413a8c2c15d034d3b162a38ec48c0f05348c2444f8c0e113a1b0c4890c9d0cf619e83609f271bac7538f92a27706c489d51af8afa0fba7bec57d1ef9114e0958452a07f010401f82a6a07b013c81f903c9f273e4c23751ad8952152c8b8c63b0aea08843a84f1b9e3619727c7d1a7092245c2377c55f1f1d1bb637787950dda1a0c204848f0cba1464237444f86f6113a8d3c5730922197278ac47508ee16e478a51a58ae6124c32e4fc3877638748598fc2a337013c59a4231845a08c429f518f851206428c4c0e9226d1d6e240918e876f15d43ad4265895e0994347409d813a0edc1eb5055844a415209cc139024144ee240815d233517ae8c48ec883a717ac0e9450f880e143a81cd1a50c91165e00b91a68a2f0eec89d85828a2315542cb450f8a1e144428b90390c8d46ae0c38232a353151432351a780be042a755ce2d21863aaa8d2c5b908e522d610a90e51169468e0ae8ed8a343159c7a64e139c260ba2287c6350eda1dbc3c687810a1d467e71b8834a33b159c41a4a958c122a528bac3ad22e9143e2878646a337063476c9199984206aa8cbc555047113662b684d8a32b0c3c8bd51938a861d428c8c26f02ce) (q (ReplayFast.packedGroup 6 0x13bc463920107f5179e25884b30d0d0fbe25883ef0bce14dc2938b5706a23c1c57643efa26a316a0b6c16d226a0afc62c816d0a72149c3128c8518fa3fdc2e685b7052e3ecc5d38417142105b60b684b3013212dc10c81f1057e12c46488c5b17fe305425d8b5314d607944e4416d857e12c46488c5b17fe309425d8b5704a627220b4c16902da3a6a15fc099043a189c31182bf02ca0b7c1f782890e5217342db81871c86129a394c5390a4e08ea1f7c5b70c46149c325821d01320afc0b284b109c61b9c707862709da173472481c717262c8c8dc8b2c85b32ea47888bce857f188c31382bf0b7e14bc29b85cb0966011c022804b118e0fbc225887f1dae227a15fc6230966026425b821d03e2305416c87290c46189c25884b521920afa394c5090c46087429787ef1cb10b6616c86230c4e1ca406d84a48e5312cc04c8509043a39643948b2703ca295a394c6230c4e12c425a90c917250b66311852f0a4e166a168c0990a72173425b84b50faa26443eb82ff13463a5c17942bf972626d204cd0951832236415f809905a214bc29387290c460b6406c859a8e53306404c82d5144a425c3948fb31832026416a8a2511b20afc0e185390b9a0bc439c4c19857e00cc04c82fb05ee0b545f9c52f0a6e173429389f3100e394a5c9cb9317512cde81d8acc85b30b643119022857f14e404c8527212e08ea04cc09911a6026439482d1057e2fb42c98bee857f0ccc61b85931871026625984b701320af404c88d1212616fc29785370a72173429382bf03360c843e98e528133026442ec5270a7208d204cc5bf0b6e21743178c7b013216dc169409985a216fc2db885d0c5a18bc2c9850918f600dc84985cd0526041c04c485d85a216fc2db8b37006e424c2df852f0a4e16dc284850b0c421fbc2cd807710ba234259bc6790c5510fe25984b5087e0e02584cbf30976302a0eac4b3096e0af204cce9b0a4e12d481a809903a922de25888b9116e14bc29b85cd0a4e0bdc7298ac0960b0bdc6c54af58a5e149c2ca472989da0b4429785270e521652468c4b3096e0af47dd47298cf20b42343d13316b1110625b84b51da50b4625884b305a2110479386270c460b5484b83a10d0e31fc62d87290a72149c20b8c871fee2ea2343c2d1096612c4220862305aa3c9c03484e30d0e1f9e29785370b9a149c5128e530e730bd456646878a4e16dc325444185a20b542df85b70d0e11043148675011a2cb4394c2fb14211106312844119211a1e16b85bf0b9a171425884b30b6e2d4c591808d19223bac230845b1dea31a42698735182911ce130868e8883425c5ff84bb0fce316a168c5bf0b9a2bd434382d123ee0afc16184b3096a16fc2db862d08b6431c1d18441092e1ce2220c52f0a6e172c220819b08e60fac4a58c8c85a3425416846e7896212cc037806d0a190b4614d88d115ea1a1c37382d115ea1a1c29c85cd0a4e16dc198909b046a08e45ec8c7b03020a4a373c4b3011a2c9a168c2d108af023459642d189da15942a2858d0ec61be460c8621183e30741c98137096213b404682fb08ae1ca437382d1040244645914687896612c457a84ed11a214bc29b82510436389c443839d07de42542e584b1096638e45848b5316b22c147038b370a8a1a1a584d20316be2c242ea91bca407150c2b2858d0ec61d8474286811e962c3c3ae8b40a3fb02345914ed382063b4a645c17905e12c662c48c2495eb16fc29785370b9617342e284b30b6e18ac31791fd08c2125477a847307d62bd489a8c8a95eb023458c8af5091a2c7a8fec5bf0b6e2f5622d862e91a7426c5ec833117a9234646891fd1596234c900c52f0a6e17342938e52a3fb16fc2e685b723fa47fc90091f70c5a0afc16183a30e72066c4ba52018b7e16dc31551ff811a2caa8fec2d523f9421e5f08b73179603140969086a3fb0bd451151fba06e026c74d51f98c5a0e8c713509981de42628fbc5bf096212cc2db82110c5a459e1d1850ca26b02342f350ed8b020dec8764fa188b63e827c0c5e5230e3e02888c5450f11136676a8e9d09b1435e2ad84f91fcd42ee1d090d6a0d317e4337865e9f27142428580769eeb37dc67683e11bdd3bee67483e71bd9192602586489de337ec6f983e119e13a262be804b008a0ec41f74abb8d023d2a4f7c4ef07f521162be852b0b2920f61cd83ea8f6f13ec1aa474f806e42ea372c20f1cd917ae2d4917a8a2f17c41838c3a88f7145c82685eb08f6145c0b389750efa257c24989468cc7076471345eb8a2e05c60b891488a2f120423d8acb0a2e2a4424989290eb62aaa28bd1671db10a9e2f681e50cae0c443c8878f0e9a1b8415384d888ff0bec4f7447b8cc61edc18b86531d12198c3db831708fe2b24422906908f617ac555447b8cc61edc18b8635133e3d041fd82fd063228cc541854d0a2e2a441d481e50bea12ac2bb883d10763a943a4874f0e021cec70b86e5043e30ec4f785e5182e17e423d865f082214948b18a9f1de22af2422c15d0f6d145e33187b7062e2a7c55d815d0a2d0f5e2f184f907ad1ede49487b70f6a1d523bec4811db1198e3be89290cc617e477d4663908a194c2e086631d13023454f484582e244442e185cf22691a160738f748a3715dc13182ff0bee0794752874f0d0a1b947448e82849b21147524247849a146c12346ed8926) (ReplayFast.packedGroup 6 0x109e0218041181909061208c62870b04cc619432f866630ba195c0cd211d0bce297853707d63082168c4b109660bca149c21d1cb109f60ab82d0800322dc00042558b7e16dc317424198f210b45de420f880a1082100cc91163231d20f3cc8318c610c45de4123824631c41f08c64834717547e5416d865605b4213842b176d05b663084311775021e02380ef010d048e1f283e718bd041608886b30e561152000cc5700022e7c0c18be1020a04d462a849518b504160008b9f03062f840c38b7302fa397c5e540e98b7e172c023804b089501be0718110801b01147bb400581ce3a6a001c04501d10006000806f185a03ec1028201183620645fb400198a601bc616812f00022ed406f800501fe1a9c00186c9019e079c60d8c0b11a207c2002c06f04f630b2001c0df007e314c0378c2d025e00b425984b50d421a9c3558e0d070a2f0c1c48c5107021094089829b053a05b4605400198a601bc616812f005a041400086a7000a000c5c4803d0cfe1b140918bf704fa03fc00681c8810f12dc25a8033010d048e6298005020a01bc0018b8901f617342db829300de03ec40c8c1b007a30b4097802d0962399c63d8c0b0dee3162001c0010d4e011c0378c2d025e000c5fb803721322f2c070827b01fd000e00086a718a60014082806f185a04bc016827d01fe000c0068698800b02ec06180c9019a2e245b98be1010a405a000cc530d92000406781e7183607546054001805a314c082806f185a04bc706800500021b2434a80fb18ae407c0498bf716e620640c288d2820b0e141c98389087e3152055c0c7210501be03786c501f600b42e585cd096e12d40828c0b0082079c0918c1b03f6083c5f0812d065e30f412a8241171201140d180ab0066034404280290bce02c2055c1a3041e04146058123183607ec02080ab005a421a0d1c12318360414605802d008201bc36281e703f6083c5f0812d18a60cbc61e825504822e2422181a31e3e0f6c7eb8c550c4a316a12acc53088602ac12a44438d9a316a107c06f0d8a041460581e71e06083c5b9818518ad083e8418bcb02f2315a091c1231712083c5b9807b00de1b140828c0b03ce401a107c22f041d0dfe13f80fe82470414605806f0d8a079c091804500de3c0c01b8443045e09dc5b98af1210604945e590991769083e03786c5020a048c60541e798a6033c0648c1b16e608bc091d08917ed0416107873480df1ab40378b530d0d01be07d802d181601040f3806f176a04945ab80ab0cfe314c0648b730b9a033c0668c1b17c2086411781471c9102ae40d8c5280df079c34d813d0cce30f40828123183601bc1bf8b7301562e240d280b1003a04721bfc1231836086409e81e701f617341178e4881571a6c08280bd014d01be25984b500de035406c8b8918a62dcc05583db07c20dfa091c667187a048c05d80c7019603045b98be1171202140cd80b08247302c3338c3d027a079c016852f11da31643548a37025a04c45f08c55033618940918ec9064504163338c3d027a079c6058041005a041460d81fb04822e240d2811d003a02c405d80d317c2314c096867f10370e4c5e1862718a904163338c3d03ce08643a38277020a0864605802d0b7e14bc32f90f10c46206c312825b18b2315405d8131146d0416191810503422f845e588c51c11199e333832718352636183898c8d9b16243118c588ccf316c10c813d03ce302c020802d0c46206c62c82df0c4a07fc62a81310cfe314c2e685b7019a03245f08b73045e390a0f3cc0b0d9a0a6c57a82b111da31640ff866703ce06e484b8bf68ccf30f42df852f0cce0c2404c4b5783fe23b462c4af585361ab457a4b53856a0a6c57acbfd176928de02081ff0cfd23b63118c5a820b066c0cc8c3d020a2e22462c0bf018a2e245b981a5010a02ec058481b896212cc1c286a905e63162354c3850d520e2c21fc43f18a120662e685b705264202179c21b0b261432168c1591d3505a61838980820b12cc25b824503ea302a04cc099020a0c1408282fd05a223b204cc0991322026440c881b020a0bf429c85cd201a0bcc0b48918900f0bdc51b410581320414403909514e9201e04c81051032206c17b9201146d1f9e2df84b1096616dc8fc862a83e312cc25b820d03e103a601a84b7096a022407480288bcf069407c416d896612dc10881f0820b0414258816d0bce005c02f8743100e042c5cb45e782da42542f388d70fcd179e17d85e68faf2ec45e084d3176d18062e686010b6e47ea0b6c16d0fae17340b68539118a0bc457a8b2785ee268a57ad09502da2752462c5b7020a17341498527118a05f432889d4918b04142e6860105ee437c4d1416d813212cc25b81f502da0c7460381e515ea0bdc84a8b5e82db173479284b3096e02640fa810502da30146038323032e0ccc5e9416d813212cc0b681e5118a437a57ac3fb03ca268a4e4c5f50ae20c2c37149b580e601d416f48c797c62f4c2698bec820b041445bc4b10a6e12d479f83648fab15242ea90331e951aa61c8839718a91a1e25984b720f90dfe1bf8c508bcf200c17b8bf287df2dcc5bc841716cd0afe17b8a86820b041433c8105057e2bd20b6c81b118e07943eb410582da110c13b8289057e0fbc62c8ba71922189463e838f0262105c354810487df05b484a803709660fbc2f382f7116e))) (q (q (ReplayFast.packedGroup 6 0x4c7254029802600a203bc01300ed204600985552069200e6558da5078a366a3fecf9d06451fe60f287e08fdb004c2e4827504e608947be47e19d4a1f7674e90b68fa712a42ee825f0ed91f460d9883283df15fc0f7467d8a9a19f2343c0430d0d1f3631c8f3c8f8f09a47c042e98bde0ba23e1c02f20f51ede2ed91e48f6b18e488a47ad8bae3fba3d2c5db238d1cd62a591c28e57152c7b4470b8a9644f237bc5e51c8903fe09280fe8deb038483f42d38bca0b4a371c5e51eb91b562f28f4e8d9b179481b46cb8bca410a2dac5b50b6e16e42d9828c8a1f175c28746c38c7239f2354c5e51c851a7e295918a8b0f18e42c3469b80260e8c10d8efe81ff037c07f4687819a1a1a005c12501be10c40058f728d17474c78546518bc21942336cca51ace0f146b0464d8ee641243bf43b18aa615f41d883d10696000474842958bca0a5221bc6190c1e406a1b6c451086d02a621886ae80171a7c37a80a900160db21abc33b070e0d5a29dc5ff0c5d0fa629d83e88b1b124c4ad44fd871a0e546ee42918bca0a4214bc13d1e5a4712136c5e504da0a5a211c19320cd044609581108837108c2d2841a848b19e42ce4069802601dc772821b0c55019e2a785031fcd01966e58cb1078a371202dc4fd0b2900ce292868a8027004c336858c802700cc02d884905ee004a02dcc5d00b500e666282451a6d004e326803311ae016c01c8529002619b446540138c9a1f44129858500ca019c12d864d00b61c2c01988d7116616140338069002614342bf864d0066235c2fc91db1121004e326881500ce004c73687d10066235c8b788bf09de07946be43d587ce367a02dc06500b60f52339c5f90cde160a02dc03300b619b4401405b8c9a00cc17d805b11ad19b6326805b8cda016a326c06500ce4584877825a876b0794752403380ca019c01983b4897b178401bc6750c9900d62a183090aea39ac7498eae806700cc87791610aaa09443e98035044a210201ad0ef097a15d40198035002600dc033830f05ea1ff4385828f1cda205416386a30be21b8c45f44bd80661f4433984bd0b1919ce01987d10f8619cc3e685510fa6089417a87c6806700cc339c5850b1900ce3398035006e1a6c2f28e3100660bdc413469b85ee15543e9822505f61f7234cc5790f6d016e2aa805a8ce72234019c0330c8a155433c805a806700cc408870b0ff20be441d8ec30f6900ce019858d80ca0f5603383b584b64582019c03305ee1f1c11285550fa500ce2c686570f1a1a0479582fb006619cc3f04033807200cc1da855307a919ce2f28035006e0bdc718881e8bcf079428b458d8b1a0bdc18385e70ce60bec3f64673860e17c42eb850f04ba097c81687a48bcf17c42eb87dd105a097c287458d8be2175c2f282f7060e3174416850f04ba461a19ec25f0679138636a91a8897b19cc82f44538ace163202cc5db00b110b6749912487df17547854399860e46821bfc3ab1e5d0cf62548c8e86570dac73b40a780f602f480480a685e7176c5df429f8c1617941338e8683ab151475841cb86063aba0dcc6751f4103e63d684930f5102d686a83e11e0902ce1cc833c810b083444340558b063d041c140518a9612f2006c051000a00340c0818717d10036028800d02ee001402a8084801b014400285cb0b9a03e400680850b96173407c8051030a02cc0068185171902ce0618c6e810b2e140618be480ab014401980bb0b961734022800d01f209f4794400d806612dc25a800c80a700041a584bb1612138414e8bae80a3014402980c9000a2f9424d8c7480a716fc2e58449010a014405e80c9000a00041a5852f0a6e149c1ea8be517722e2c63681b118e20fac02a80bb00a602cc5e6408580a202f4064800500aa00041a585370a4e12cc25a90c707aa2f945dc8b8b18da31cc638842b0362014c5e680031742105c2164051800a2db45bb80c316ca06c40288b75000a2db402a808509362e02042c001069614dc29383d516fa2da42df85cb096612d45bc84490856431c5bf805316d6000c1f7842c80a710ac00084b101c6114c4ae8351126501465b4805116fa10c45b380df00020cec34d83df16ed01460028b6d03062dea002cfe90d32033405d832b008a02140ea8c0f000a014c02886a90169014e1178bf9038642245d04051819a1a64000822f17f2014c25d8c730656011401980851d3602ec2e585cd00a203e205ac3291881014610d80330b7e172c25984b505e6431c72581450891001606680010d3208bc5fc8053097631cc19581d5181e011401980851d36037402880bb0b7e14e42e686c30d921a9c0028bb9202606e414d829d188230c431190b1016a160c178831c800b00cc0024053819a1a641178bf90656075460780450066021474d80dd00a2179c62080530d861b2435381b917720016002837f174106e6028829f2025014e0dc80530395179e34c85e7043203341178bf90656075460781b9008a00cc0428e9b01ba014402980bb0b96173435490b105e62ee407c8e59039631c41cd86c318da1aac359c42b0221179e06685e68d37014402a869a8d530694058469b82221ac437a836c8d33032c0668c1c8d0f0e247064667871638322f3c3331861112e601822f0d95110e06a90b0887f0874707442d8b7e12c425985b716262c4427786290cf22c52002c0470009) (ReplayFast.packedGroup 6 0x1c4c348874d0df6027c3ae8e77116213b42468fe70f72228c0e8816a858b223c3d085db0bbe22c444687fa841f1014018802d0df21c54742809f083e22c42ef835d0ff621ec8fa804e836704ec162888f0ce623543d0820f11320c2c45885db0792232433c843b18ee155425287450e462fc438c8b1315ea228c0d98fc2879300d43e7430b8792204c18587910f1e1d3436d82810ff6013c27688968793083c44c84c10ff6177c2f185fd0ab63f4c1e481d109a240c47f343c98f4200ac0188fd3116e218445184070ebe1c5c348870508763e8c2a388c8841f00c4016835d0f221e3c3c686910e9a1c5421d88c9013e22c41e484ed1112083c260c2d51f0d0f26202867311aa17b431b8031005a0f244098c49041f1fec2ef820e879312ac1e4409f8bb6027a21dc02f006219e43a9857d1162176c7d584c310c213b4767435d8ce6235418588130f423b542478eaf0f72228c18188cb107d0c2e33988d5060e3aba162c13b10f6216c185835d11320b1440984c1116213bc4648679111e10ec36e8791050213643fd88d50bca13d221dc5f30875130644785e30982136446a808d09eb17e431444d9860e42da260c5f30f2210ee3a6856f03ca1f3a140c02f005a0b2412f85df05010b1643d813b06160d7444c836b0be6216c25585ff18921fec26085e30c5219bc46a86371d32124c3c7878d09b21c740ee888f080a177c21d876d05ea043412e883f058a0c4c3dc44c18bfe22c427788c90cf213047658e9911a9130644788b1005e13d21aec85b027621ec2fe835d119219e48278e690c621c4446a88b1111e0b1c2dc85d30bca17b43fd84c110261d643dc44f58f221a447d58de510c11306017802d060e097c14086dd0db21a447088fab234e218487f88a286bb216c09d887b095613bc45885e30e2219bc46a86370bda21d43c8878d0e0a3a9c1d4886121fe223c451840706ba204c1e4d1d9009e1fea1aec35d0f710ea601580310752151c1fa83c886bb178c388866f11aa17f443d91030fe6228c1ae888f09221dcc430430b90b621ec09d802f006213d4464830b1162150c260873d1c221c6c3ae8899112e204c2ae88d50bda21d2185c13b10f6216c27a88c90bc61f7433788d50bda1fe444c85fd0c5e21d43c8874d0b7a0da402788a1102626d418548a18f72046c8754875a24a195440988a322061ee23eec4f511921c4431488990bf217fc3ae88d510263a143c7912489eb19e443a88b10bc613d4734871111aa17fc44c88130eba0c1c3ee48758cf221d439e871b0eba226438885b90f721d64444c8971025216e3dc885b116213b443d813b11121cf438d875d113217f444b881302361fcc1ce90ea912f1c943e7488989da21d601780310986176c447485b89da21ec09d85050a06232418588130bfe157446a87b90fe622643fcc75d1d3a3a623f9c11b2285157633786050f710c2e2f1813b0f72157446a866f0bf23f64316883f0f9e0b1c131830b1edd157609d887b0bea1e8489283071f721e3c3c6836906d61b8475388990bfa157445191430922043444782a30ee61fec44688608f3b15b41b584930e3d1dae07591368ea7140c852472b86221fe2242c5d7090a1c548f1455d8bfa4162245c02b00623e8a242c031005a083a1e6c031005a114422d841f080a226209dc13b114221d445e84850abe194209dc3cd0fe604ec17a83fa879b21d445e83cd1e9a22b21e6c875117a157442d802b005e1caa09dc875117a157c444813b0aba3fc43a9885b0ed6152c456413b90ea22f4112802b006200b43f983cd10b6028c245813b193a32d48508fda879b21d445e8889080e177c3af87170e0a00ac01883ab079a151c87788ba8ea721d445e8b57005600c42ae885b07560f3437f872d0e061c543ce8b131b12168c0a689df21de19a446b821f1176230c3a9889696af21d445e855d10b600ac0178557115a1cae39588888ed709a43b54b13880e1d7a43ac79d005e00c443a885b0faa22b444682fb0fe521d658988750a9a2c6438287832052222258cc02b00624562589cb13117615f40188001163222844448b5310b63a4482d4b538bae101c3af87170e0a00ac018854d1f45131601780310baa131258ccb13117600c40008eb920b52c4e589885b11123cac3c087151626216c5a988a1006200b42eb8421080638d2589cb1911122c4c24188a09627101c3af8f3b006200bc3ea88ad16a6216c2c28b1307f646a42ec8f5f0fe52d4e2c28b1307f61514015803107560f3437f87050e5a1e0c78585a50bb211b43f9814d220d2c4e58988ba9633175c4444b138a8a00ac0188b1310b60eac1e687050f063cac4444b138f3a00bc01882f90fe622343ea88ac93c30bec17b89e09623031c0fd8bab015509f6844827f0d921a9c07f4013802609f2584c01324011106009844095eb004c7c9458b8026162a08cc01302312bc60099010946f004c762495d80263c52476c0131ef9235e0098d8e9197004c75146d180261b420b5c01302d523160099112917f004c60b48b78026445a3aac0130ea922ce00991049123004c76d488d802641c2431c01321c521260098ee48207004c081484180262fd241dc0131fd5045e00981169067004c776480b8026202a416c01310c5209e0098efe8eaf004c3ab481f80263aca3b2c0130ec9206e0098e4e902b)) (q (ReplayFast.packedGroup 6 0x22b66fc8dad0b12380a454c93f07ea24c2450c5f92369226612990da81ab035403448979e0620aa447c50100ed222e6b88d4889bf137c1614889834242aa1eac3d519a92216293853707a1220e6e583251b7504e6073813890f70bdc4f248759a860cc46a7487184b6402a42fcc2b17b9215e2598beb17b22f8c5d68bd3118e10c414e8a5c8fe713f442f90cc83df04fc3f941bf837e07ba298c21b0ed1090e1098768847f08fc1218cc2877314c41dc46bf90ae1afa436cf9d1fda399c161486586660cd46c948618a4e14e411c412f8a563d92067c0cf025d0e0e1cd838286df00044638b8517ca2f8c1b78b6c90bf0e441c58dda90af0ccc1948db090a335a466483e71ac9010e77e82f713dd00f60218041007a333a0b9c01f02e501360268fed10ad1b066f583871bbd04be0978cf5025233fa35fcd55064a3532010c02122b905ce01181728d0f033401f812721a6432a298c333066a36321dccd3f066235321c0c3f107da0ee41c044fd819a06bc35f86c10a621a1c27e4815807e2142404c0cb101103060608808819f04b440a40c1819e030242dc0a100ed03de0268027037e03da42bc4b70ba121560b1802890a3010c0208d189073012410680769063032405e8ce890270334409412f825e04b40928d12905732dc8628ce89053422c049807b19c11da60228768904b35241998d94904320846fe838b1bd920861ca83891be9207640e88210192030c6494821994602f4664481d818a033405f8c948b1717fc2c548158266049c67b40d1808a034403b4813817e33a2404cfc91f8a33523fcc1b5036e01da3d9cd071a3e32bc3d98cda8fef0cd41988d528183030466442b5827a0ad4090411381be044a3d9c07b0f65199e02186668fe703bc09047ef8ab61fae2f18e2c8fcb060411c47df8fbe28bc188899a8fbf0c3418789888fbb35441988d448fb718fc19047cf8bca0a1c2e84205840a1f3c10381fb1afd1f3e1028d7b03fe364a102c1fd041208146be43539ffa0d5a005c3e7001506760ce80b6801f1d2c20b8009001e0d4a3e2c1b710291ece4ce80928d2f0f9c34b47a19bf232ec1e28de28f3f27d417a8a768cd319a4717479b9de20f941ef8ce48f3310247908e0a8dfb1794259860920811b767b886568d2f02f40054655873e185430f81c10dba17421b7c38706760f84857836f0dfa1a5a108cef9042219523cbc48f0ee51db62f885ed0bde29723b4c0d500ed1d7e3af8c9b019a32623afc0c9018a340a059c0b307d515a62b385ef1e3515962b585690aca26a23aec5db0bbe287225fc5db097d041621581048eab34b469985891a691c6e2fe871a8e47358c6538fdd19951c6e8a38628854317c4150441b86a21d1438c841a8e071f34398458b8bca0b5431543bf877e162a377c66b0ddd0b7e0ee8eac80d701ac16f46ff842e087414a46fb9892285236ec34106c51b6610c82150465195627a829104d639b22dec0df20fd16ae01580c71c190416095810486a742b41e283528adf12c42f185d08abb3b0c87d85ed0f66059c4b2814d0be216842d584bd12e20bec245855d146e24da2aec9db1d8623fa2a4c55b1fcd13d6133829089b30c740d444d1861e3eb2262c5fb0d3213ec1b4862908a210d2260c57513a1122e1d5905d1e15107e17b89208793082c88743bd8306069a1d8d0bd00f640221aec2270136056460441198c1216048b990ed03d6046441983bd1e890466304858122e604620d1d107044a09a47c2855b03b2455a0b5c63922bd04ee0b5835d0276107c24583c9005e130427684c509a217b40d186550f220ec4348911910ad068e1e481a2876319e46f241a38062068c17b885710e220c424383b089a319e41e48de521e22192262c13b083e122c26244c18276107c24584c1098b22bc2a485d5098a1d1438c8b131115130609d841f091619e426084c39c7a3b3a260c3c910ae15242ea84c50e8a1c64589885089170f2417d848b00ce140c260804f0fbd130633c8487048a3b3c1178ffe89171e7c42f888d0fed107e20f813a890b17e4316441f87920bec21d82f7083d10ee2eb8b131e7646a220fc79910a21f9451b8824879318d42a683ab16a6122c38186ff0e0e1be43b484c50792159486c82fb043e221481e87e48793153424587030df213145a982fb111622147f187e48753085416f435d82d60d7444187990eaa0bdc412435d827605ac2eb82fb05ee0f241d4835d223e211c339906921e2208471e88390f8a20741e6c3f50cf90d761d484810bae00c4000835d0a9a121475882fd060e3dac404829f10510f262eb879b10561fac1348a371ea2215417e854d07923ac445443c98062000401686730bf221b436a8b19080645da1aec35d07531e5c3aa87da86bb447c7aa881c82d712f40b542c5805600c41d585471e6e2c4a0d9c3071f1d05ae0d9816b119219e409d87a1058a0c2c41682570b390c2e12c859c858b1e84231820f10f619e4447845b1132101422884ed15ea1e743f7857b11a9083e2aa867918ee2bd4391416b911e116c44c840508c611443d0813b006200ac017802d02d61e443c786910e2a027c20f88b10bbe1fec02781d90a5218842838e0f014232a20b5c45b1132223c228813b041e1c0c0b5835d10f505ae09d845b113217cc44784510f4200c41b583a910c2158416283cd0e2e) (ReplayFast.packedGroup 6 0xeb439791a68ccb0c746ea46638a5614cc2cd464f9be638142698d868c970e8c2ce439180020e441c38c668c3717c4183825f0a1d146670a87670a321e3432d45e183d600a22e9cdf12056361212cc2f7153d095e12b825900ed1636494830f11d115be2bd91228acb0c0c18488dc836717c40d945498a0620da29bce8f1da9141e8c1899a89fb0b6c03b44f389f21fba272cac9061a29c206ac04501a911c63e08e290f61110e2e687ec816b0e2405a40339ec200ca1f3c4910b190f3e0cf84e482270494089420b8cf21d4a0dcc5fd037100962838024837f082c0df43618a961e1a1a0c56b1d8d02d606480b484871794368423b8a7a22420f7c8091b99075e7cb91c4833b0c14180890682e714dc29783f0828b37ec7fd8dae827337dc65c83c51bc103ce1848303132503c67468e9308a5033e25a84b30a6e14bc55940c19b7a0ccc6b4403da0de0c8a019cef903ea09ac148402583ae1522011c66f0b0a008c012911d007a00cc0bd84f280870f9c6f440338cde009401e8023223a16140198f130a5e18fc29a85250476010c86890f880873c4c10981bf1fea14bc2fc863f02fa14d47a084710ed6198c31540338b0a19bc019803d804608dc0c38023046e06041a040258cde3c4c29a8525004605142c28605027200947fa803d02fa061c0c1823b0486069a01ec0330302128a019cf130a4a14d449040258046110c3378f13030e402a011c66f0eee06740198173027e19bc1b081ef204a00941e780f101e630847a083830c7e17e4789856f0a5e408406785d30bca178430f80231ec6198415d803d04a21594021403d807a0302011c66f006605cc1b081ef0bf23c4c29780cf0bc217942e9813f204a18fc07880f30ade3d041c18317004609442b28c210087143410280431d29081654982f51405008e3378173006630847a08383027e0d840f79025004618140fa803d0bf23c4c29780cf0c3e18fc810819d004a0f3c060c8af0182222c102802d025a13f21b0c033030a06720f7d0b91ec607bc8cc419d806605cc09f866f1e8218fc2fc8f790eee3c4c610902511120e0c29285350a5e03c480d864f05e217940c5819b11a905ce337817306c21614019819d02fe13ce23180d904b60864279419d8cde06742514361833a19bc019836102fe128a1b0c19d0cde1ddc0198c2101823c4c2928f41070605cc1b0850d12921fdc31382fb0ea9067601980a30066035c2c2819d200619bc019818511960672286c79b1df63bc2279c5f91e2611844128535107211c62dd82c305e246d20cec1730066061433785f91ef21ddc334846100aa0674238831b1f3a2352238c03301ae05cc0c281770cde3c4c29985350eee3de40ce84610bf2015417890150b76173c13a862b10760d246fc879b0f52026c01441738cde00cc2388443036205ca238c7771841110e0d883418cde128a0b9c03302fe069a09dc6270fed03d606380c91b51022e18b8ac30cca170c7cc40338cde18fc2fc8f130a6a14bc01985e51f3a04ec8da86d504d20bc407a808b07b20d040b38414811705cc313866f1e26149431f85f90a5e00cc22187eb0bca3e7409d91b50a6a09a4178814d0eee022c60081c70daa3de40678f410706161411c8897094611c4279879b115224bc4a1870b128904ee3378f130276121c7ff44438c4e0e7c7a190cf05163f9a09dc66f1ef20c5c2fc8f130a5e00cc2f280cf1e821ddc1c18f9d02e63d8440a82db0c4e052c292864b0a6a161411c823b10e207647fa87690176036c867813b088613ce4108d27196e342c6f68dfb0d2e33a2221c44307ea13cc6f383c5197913ce391861b09fa13c42798b0088871e6c56882f714ed0aa686c83fa82e719bc7a080330bf21794315828f0746161410b81d90a19033e31f813f20364092019c0330cde38f478940338cde3de40198237088616143bb899d1e26149429a879f112e22242978f41070617e431f8489090208ec10982a90f6605cc0ed87eb0c4e033c40e88508f6716143378f791e26149429a8033046e1e7c44b88891f4e198479180cf133a3d043bb8383047618fc2fc852f055212042448443103a053439181af0d7a3c0c415879b115224bc4a18e7312911e7e2c2866f0eee3de4019823708862224789852f0a6a14947a083830bf218fc3028317032e3e9c40e8f23019e08ec1548723035e1af4781882b0f360ccc3d98d1f1b6e341c66d8db91b861e7c1a7800a8e4735ac3918d6e85533f54154499d8cde08dc78985350a4a1614490c4a3112f036c7fc42a9873e433c2f182a90c55186e096812719f508de337900b1e2500ce0c4866f1e2608dc30d8585112e036c12d82130065235646a879b1bd237dc1f3c3e719cd225e3378497115908de11b818890a323543cd8851035e225c35e48d591ea247417c8948846f19bc2fc8585092e06dc41282371197189c45642a98c4e3d0c86782a9106d08de2c2866f0bf23de40db8825092e3c4c2308777033a14d42928f41070618ac41d8df90f421e6c11b884f042e1fe2412c46308c22092143c287042e3fb2463c8631c8d1fce05f80c5192d1b0687b841489fb13f486687f30d811d563aa888b1c1222ba461c561047120262c48dd88183202406048bd824e433245dc62b01d60a32458c3331b812096034806104b51fde3fb8824915f341468785891a15))))) (q (q (q (ReplayFast.packedGroup 6 0x4018803b008e0034406867f1e1a165c029d0930096012402385cd096212cc40c8295172e1f643f887f500a61f5c61b85bd174d0136026820903fe3012026cc3703fa304a009c003002e188406a813708b6125433c866f0132033c584804d010e08bc0c68013223a0c84468816910bd021e58484b3096a2aa42e682911cde23440f88857063a30aa026cb0900020d2c442818b0322021c00988d10636013200bc13701aa173400b8291045e0594022816c802f05940018017226e04dc84080d5172e0594001804502e61f8c25987f50096116c76b87e882cb04dc2df85b701aa18ac00183a30fce118c12b40d58006189464381650006189409b85cd03c2391c11785b7029616fc23080d483c304dc84087290006189c312852f0a4e16541c78136838716fc29784b10a4e12cc2db859b15ee18aa09bc003026e18944694137826e2fba06ac0d502db000463a8c8d17223f745c04165830e05b209bc3351849043e000908321162f32007c22f0311001600084b110a622041a88894800716fc2e685b7000a18b412a867902ca1b9c271800f021e000c0e1873705221d3c0be812300020d2c5f28b6d0cda2f8c05a8b8482470ccc61a410f801e16dc2df80050c5a19e433a82550b9a395c2718b090579003e2db85bf000a18b412a867909c614e42e68527001e0a4410b8601156608e2026cc2b0a762f72007c00504aa31ec394800504aa31ec02685390b6e16fc316867902ca04dc1c68527096612dc0c38e6f0216003406e88d305a239541ce8427070a003c087832f035e1aec3558123214607e45fd404d8b9a16dc2df80050c5a0954000834b1cae31ec42e82d1073a11141998b9b18663c445e34005800a41e4026872882db41e43944123981a428c608410f975e07e45d8404d800a061c24f400f97a207e45e94005871a00041a585bf0b96171425884b3096e16dc59980050ebe003c16c8eeb0cea19bc04c8729042a013484b827705ba41f458c81910312120442084490246043c0258013063e0ca4000834b189625fc4a6410f8b9616fc2248041000200c4259816d1f9e3f043eb83af03fe07840878ba68247172c2df844902b62c24022804b0c92048c0b6886a85b300143118b00800b2ccc1c684b3096e0b640028087001a221c84b907d08962b0c0bf8384910f0b64775867910ba0e3e10c8e7e857b004c3aa400585b23bac337867900020e3429c85cd05e22bec42e800517ce2e547888bc4800b2ccc0028219096612dc15e888708962e1c1c74afba12e2bea16cc623094e05fc311800105b231fa1c7c001006219fc86686c5172a2f4c8448bd0870b000401890cd17d104de09b838517cd003e1c6800117ce2f940078b94871b00041c6838f18d92bee04c831d02d22bea599cba321191d7e00080050ebe2f9c5f2800f801e2db258cc00116de3044607800f17312c4e0008c7918de2e940078b7a9603000463f838f000231fc63a8ba9001e2e0257dc001188a2e747888bc895ef085c8b34ad9842e0a4209bc137026a2f62091c12307ce2e3a561c041007e2ec2559c6e704b520364068bd902522eb2406c12702662eca0edc0f3134e0c04543401da01608cc0978e7103b5005600f8015003a089c476466783fe199a390cab509222a4235fc52d101907d679a911b03e914ee55986be89bf137c29d45b38b6616e4224455f8e42157a1efc3e51f8d010e02183df07ca338a13cc2790f852ace890808d06060c1c8428a32943b0f941ef8cd28ab313fc2ac4a0989f21faa1ecc35b07b1223e18385f11c7e414a27fc4ff111d27d60468a108a7f425429f4169860605a22afc39308a914fe112855f201604bc29f406b80da01aa195c5f3065520e62e7840306d617cc38e8e8510711c0e38181ec8ed310243b449ef93de12442478af693df2bec2498b2e931b0c244c649a9811a2c7a36fc4ab04be079416483050dbd267618483071311257659989b70cae29622f0c609152a42d41bc85e0928b11bc71b8ebc9243023456c476b8bde123c3b548db8ace22ba46ac7491d4e382a33bc67723fd1b0e28e85a30d85232e1fa84a91c7522be2f7848f1e35225e3ff8ee68a03179444b43738b020dcc27f835483d317ec28081e9216922a6129854706810cfe1108301113102ce19f80b2912f13f43164891827a4072445c0ad12b905a61848168911320b4314424d83ca0932438c5e30c5121861108e1890a313b43f743dd86061d04369822104a641dc8b883dd21b521360ec90d6908b175c2ea8a9a90771d8c86e4839909a3a92167c395059d20de2c08558904b170c31648218592097c182914c8fbb17dc131876e8c3b18743ee481d8a5614cc2ca48158b8618aa404c5b90b8218aa3f6c845235d07be0f78d98833b067446e82ff11b51f3e43087cf04651d563aa87c185ee0bec47841558d6a05523d9c5ff0f35187619a83331b21184e30e86130ba11ec63078619027a3aea3d4c3350652366230bc36706ca01d484f459f88120eb42cf460d8c2e18342e8479f922a0c34494458d8b1a25d23cdc5e5208119663b686588f0f175c2ea85d914111dae2b38e9e8ed3159c8cf846e8ecf247c492835112351d5649582f5120513f616e84fc8ea72bd4314472f9cde44e2391c33510e91c2e11180288da31b4419383251a751b466a583311a791a5e3208eb48cd3) (q (ReplayFast.packedGroup 6 0x38ac7588a4b14da3bcc2c0837b017912d64c685f10a1e11c612e8ef282c3056c23840e9896a12dc2eb91a90ef638443c187411c4a44442b385451bfe414c0748983147228f418490dd1d6213b47ca8a4081d3159c2eb91a90ef6384482987810e2a1e0c3a087051c4a101c888854502b60eac27181610a46144c18480e88a470bec4eb40e98ace414c2a2851321ba13b40748f9505f6276a074c0e91de620dc80a86e51cb9144e220822984e63bca0b0c15b099e09a40b088d70a6a08a48f5803b05fa03a48948a5a896f159c0ad82a714760dfc52788d705f62762153d1110ace15140ad9125060e1e448d085a30b4e1764153910713ed0a9e0ad901506fe05ac10f84cf05e225ec5008a050b86173c1539073141512d604684b182b60bec8838a1082db05b412c447f85ee28ca0b6c5d705ee05b2238ca5315aa26c47cd837f0d162c542ec88d7141911ae2f5917086b32a8c8888a8885cf0f344cd410f821e0b7e33784a4859b0bdc23f42a185ee29e2104c48d0f59059616681ff0541043e2448481021e25a4087848112ce05940878481090e253c49a85d71e561dec7089125121e17fc1049125121e239c18483cd2306412c4a185ef0aba103c8d487830e8209bc21389b712c613b485a8a951e4a07ac1bc815f10a9082617b89228397175c0dec2f715310596087848112d5043e2408489090e043c0b281bd1276255c20383ab12e624ac2b385471e5e25842fe830308ba0054104840f12e2072c2f68e190f1a3a9c17a8d8912060b9c13382d50bb63c744b6420986060eac7978961080e082448b87910f1e1e3413187050e2a3a9c37582f51c26240c0a6803b06b225b20dec1bd05ee246a0dec4b11bfe06f417b8928837b3cac3bd8e111c560b7c0de846b081e0bdc48e446b9c4a107a0decf2b0f061d34382877b0f0239cc712847120b6039638a8b530a9a0eac2eb8407095617b486c876f05ee020c0de80e502a6004435b834d189e106421091b70262115216fd12505ee241a0b2c4870912059449d84890902043c0b289571bfe25cc2b3876b12c20b7c13788eb0612117400a840f0aba3a343c68ea721e6362216fc4070412245c3c7878d03661b8475389491b12053446b89030bbe3db428b82df12e105960878481091237fc24384b508d638947158e731e5605343bd8e1102ca251c4af88d71202186c48a840f096e23a20b2cf2b0ef61e04739814d1c5615341d58e250bae101c27190fb02c912de2ae918282cb3cac3bd8e110f061a440b284b7224a244c7ca84ed09f21dfc48844e39c2212ac2f68eaf21b21dbc17e821f0a4512de892890c896b24c42a68e2b12aa24fc026894d096a103c4718953061200d475889510bb2068c47b44b592aa0eac4859125060e1e348d08ea70b4a1764236917511ed12ce1fd840f8b023d1482b837b23e2103c40f410f821e129222ec45d0ee512c617b891e88d724c449c88df0bae38942b391110612094c0ea8933125e3a547e8893688bb1a0c3c9904a889717f441982aa888b159c8ea431186223c6a221c4091f1d11064c2898720e6262a21bc9c304a62d2a213c3e71285005624889488003000400a43b1800222421d7c0010c250e7600087b0872300043d9438f800218321c6c0010d2d0e16000879a86df000483541d78002075a1b0c0011d750d5600088ba865f000480e42d98002195214bc001052d0b46000843684630004118429f80020a7a167c0011d0d0af600088ec8557000436a428b80020a2a146c00105190a5600086ca84ab000430840eb800203aa120c0010ba108d61298575080e196c3c8878d0da61d0475390db08d611a428990dd059e41da0f6c491239a07b20e5c92b039625c2104d053122d08060fe877b1c2227b44ad41fda3520bec2eb8a0683f3029419f41f58a5a14d42ca41f182d23abc4c541e792c2123c4b44123824625da0b6cacb02da267a0f0c2f714f9070e543878914ed05ce49188e7121e27244b2416d94661a2c5414165a24a242209bc5bb1049048e4a4896111d6245c3958970821f02344ac40e98eda3a2a06ace6303e9033e247876880270aac00940bda04e0d5204cc66b0ced021e05e83b0800b15ac002400388ba000a029c555088501367478a8f1d9900ee2ed8360806317fc436401780562c42009c20d1e6100362468798800b0c0473a40038b661c6a000c00300020d2c442800d0026012c023845b03ce0012001c003092e004e0098001069622140068047009603a41208004801b149c001800d029216fc29c85b708c2126c0db8069002e070c11a40178a5e149c001800d093611840a481b70b7e16dc034859b1e26026422d80cf0362005c2208b090c4e202c100831f0f3e27bc6254017801a125c001400d8b7e16dc00b862d04aa00342938255000614e42e680311cae31ec11a40318a72149c3f240178026005c584803100060e340d8803b0e5241e4589403b80062c2429386510b9a08bc35487548063149c29c866f0472000c0c0817715f6217200bcc870027000c24c800303060614580400d85a2164c7fa4003826e03542e68087052208bc00180170c42004c024804d00960e4400080310076011c006880d0cfe3c34029804506de043c0be8122821f0004018800d101a19fc781810f06662dc2043c13701aa000c00b862100260124026804b0722) (ReplayFast.packedGroup 6 0xda42ff82a315ce137c16a82f513f90a8e7dc84ed05ea31244fe42118912121c08784811bfe03a40ef814f02a207e43b58547075617fc1088ee908ba12441518759023616e42e782a5088e26b44308205160e0b5426f42a587561dac15185470ace41441bd82a50b4216a42f689cd044245c428e868905ea1c5c0a687070076287c5a882d51e390a961d5876b054641441b8811b0bfe3a343c8878d0da63a9c17a8d89029a069c05280af015a0cfc08b880b12fa0a460e782908547151c2b389bd04a6088470c82f51676284c4268c49166a13b477142118ed62684556830902361174223849106d2430c549837b07f600d47dc8851157d07e62b38ad713660b9c55083ab0a8e0c0c11087590236386417a840d088e2c94507916306d20dec5908af309521244384415181d212240e1414f8912077c0748487021e070c18e814f148a2a144d291ed076e1e440a686d303f206aa0a7c489090e12046ff80e903be070c15184070ffe0c740a8821108ba1244526814f1359084654981b31469054624480e903be121c08784811bfe070c15184250bfa1ffc2a383ab063a0a948e583f7044238640a78a6f05ea3ab47ca89dd0c4608420a7c8db0a8e0eac2f8826323da0edc3c8878f029e05448b886e10b4612b42578c4317b630fc81f82c50cf604d42af43f7931e44943c8878f0f1a1c1438a8ea705ea36244be814d035600ec05789c7022e009c8b142a587b610942a387ff108620fc4d08a3504a6195c2f880f10f221e3c3c6879509da1b4c3a086e11d4e1bcc7ca90771b120fec1fb83f9054910963ff88db0a8e29844de8aad0be2449412982210f2203c417a858709da466c50942a38ace1ffc56b8a5513662a841d58547224a08843c882f51c32464c5078b25109a2c820efc0e909021224087848703be2d3c57082a31d8629a2151cb4b224a1e54379878f0dc21e443a086d3060e17c42a388a51146270c21b90dd153a41dc57e839507f20cf42678a1504be0b241518165117a0ce219ec21f0a6a14f422690da83bf043c0748489090e077c5758b291d86101c5b0815b14e217c418381b3161627442ba88af167a414c3c786e1220e288461d85e703ba3ab45ad41df821e3b0c0ef4235958e08d2173cad706fe2c5a0efc489090e043c07484811bfe070c173840702b6077c52289a5060e06cc11a8adb148a44943c786e10be2235c2fe89fd0bce0cf457381f115c908d62b3848f1e5e148411a41df8912121c08780e9090237fc0e182e70882122424384811bfe056c227830908ba124446b81df149a27742128a6f20e60dec7408447034a0fb2212c4ab0bda3abc3c784710f99077e184845d0922094c21285470ace17c489280f10f221e3c3c6879509da1b4c3a086e11d4e1bcc0ef90771b120e541fc846b14061fec7ca82a5143d11ae16482a30d5e0ce2152c25303ca13c4152869d048d113e203898f224a1e3c2f888d70bfa25f42ef8f6d067a27340f889c68883151c1d584070ed629844de85f1224a0c1c0d982530f221e3c57c80f10dc213b42208b3b0bf6160485a88a903ba087c28b84cf1425110618385e71d52284c10f84ce85cf159c0ad8ad714aa0eac7978b17136644943c786e10f221d042a38a9d21ba2bcc2768f95164a235c2f38a0e8387115c25240e9821e120407481c3169a072c0f0c2f71569072e2408b1b0bae121c56f81cb1d86299a0e5c68b1381070e0748481021e121c0e1844103aa072c233811b088e078417b91a90ef63844173899b151a0c241bd844e88cf0bdc0e591a90ef6384455285ef0a0d110622081c381d2043c24081c303aa072c8d4877b1c220bdc1ccd125145d075617b8ab883871204243815b038607f42eb81d5073228fa0eac5d71e561e0c3bd87411c22103c4ce91a103aa29944c483cd12c63f44524440f8ace26744ae85ef1d1507f652891250f1a1a0488381fc838726a425240e9821e120424380e908ce070c6cb840f05ee2a0a207c3ab0a9a09642eb84b50f123cac7398f570f061dec0a68e110bd20bf475884b308d626ac20789ca896712cc39044b59c4a0b9617b8aaa8387119c074810f090e12d417282a10bae38941ac811b088e0bdc2a2899303860c241bd81d507f50d6617b8a7a85cb043c0748467096a44442b3848706b239cc0a68f2b0ef638443c185d70a8a143c3ac811b0bd216e42e782fd03aa3a342d4816b05ca111c30583fb081e137c16a82fb13c5143e17b8f2b0f061d042b3837f0a8a266486e84ed18920bec4f344f9861e45c42d48e8c86b3159c1bf84b70236111c86182f706d2159c1bf84b70a8a0d644cb837b06120fec7588fb910a2211225bc2f7152d12d623391e1011a1292233c0e908833b0c08740e9890212240878487094a03a40b68489090e120408784a501d237fc25a8115096d07c62f184f90ab63aaa0f4c5d7073104562eb91a90ef61ba4708872d0f061d047128407222215140b4831d088a468474681d50b5216b42878e13029a119c0d481ab22e207c44c3898508820dcc7ca81e9022a222a287c981145a28a41fd8fd121b912de0b482a1096e0bdc51544b78756159c2a2839920c216942d185d90baa1e443c687410ea23a9c10f846d05ca2a6c81e89e4896b12242438481021e1294074808d23c103a607491ff02c202f671285d7131a12d45218a5f0a9a))) (q (ReplayFast.packedGroup 6 0x193445c4249814609242818679090e0eca124c679098507962b881e50491091e668829d198108fe22d8022844f03a4250420181d2127a0fec047190107a63c087150f061c1434884070a9a175c1a88fab0efe1e948708fa30832080c1ca916a83c73c9470f8e2283c317f416741cb88160efc70d41bf952a012c2f0403d807a0bba0b6c16915b619d40b48e2f15b505a6499835922120bec4fc41618cde3de208ac15d0ef9043e0e7844a81cb09ac148404da01a0132067c2570aaa089487e8239042e216a041c08312e902f60a680ce809b05a40874039844e1c2a008c23f007100361628059092a0034008848709023b0c302845b08a2013405e91e10bae46c48d487810e2a106415f85d706a22c9c1a591a90f061d042a290dd09da0bdc3f78ac0817b159c23382a10a8a175c712840723520d643c187810ef60eac73987050e821c54708841906960d4405e90dd09f213b43f78aa6817b389431a87cb1372039427989ba809b18146cb81e105ca389412c4011801a0b1402c845b092a12040088661009a02f408a8d6f05f60ca447d8905088a23da08ac2fb11f6241406ec48f11f102f6330816c809b09bc7ce817d1e49004600682c500b2125422d8463090e120405e80110046240417c892880230374582804d129a3b843bd8e11129a004420f40dd864216344ba80831bad0136100804d13c102f67ce911d1f1640bc3ed82d504ce17942ff82a306c20c8416181bf1e25020e08a895e802338942f788e71d1a0c3c491400d858a016422d845101ba00340118481017a121c0b084b1058a0164228845b01ba00340118481017a12542308463090e05840e581e90bae46c40418add1e561e0438a8419083a0dfc56e8f2b0f061b4c44e85d702b606a40d382fd014a26fc1e68253048e078c0084083858a016422d800d0046114423180dd090202f424a8461090e05848d885d7039607a431a85f723521e043bd87150e3a1cb41328419083a46cc8bc837f0023175c8d487830da6056c17081a9034e0bf4052801115a6269c1c08253048e07945744011814a0bf42eb91a90f061b4c3bd843b0a8a18d41d58e73069a0384008808321b222644d78381139d07a62a28a5714c6291c2eb91b11e563d4c3c1878114d61d0438a841913220d2c42890dc8397008c5718b1f0bae3b748d487830da60bf44e283cd04a60bec57f833d099e285a0b0c161039607a415341cb82b6103c17381fc82c3159c0ad85450c6a0fdc2eb91a90f021dec38a8e11081e46742038a3d08320eac1a5835109c6296c2798a5c817b1204162805908b6003401180dd017a121c0b0896b127a2564739814d1f060bec482416183d20bfa05ec4871232159c18883f6801b0374162805909020aa47ec8487001a2c6c0b08b2a801b0374162805909020aa422d8fd9090e003459780bd167d00362eb82c500b2120406e82a91fb2121c2318461092a114431a833f03962d34576800d06ff311c13a8ef2801b17dc202815b034e274c1bf8b5d07022c34246800d17060da47bd4381815a16042ac91df10361fda1bfc6df2212288a0e5ce2503950cfe5398e2514cd0aa622d849508a224540b686731e820eda0b6c95512ce0cfc4ba4115891e259a06ec2c500b2116c24a8451090203743398f41004611fc59c82f715562ad4548823507f503761c08481090e0b1402c845b02da04541bf91e108b60dfc0ea854508a218d42eb91b105ee212c5438aaf108e0eac2fb91a91ce63d4c3c0877b029a2b0426c87150e3a09940868c47083210e406e834d06d2004479c808305510dfe2b381e9037a0a86150837f096d0456403845b0ace0fdc2eb91a90ef63844212811514b110962f78e250fbe3a321fbca3b14a20dfc527438189020b1402c845b092a11441c086731e82008c48a83b79672259c4af8947046a25ba1c0c2c500b2116c240848707020edc1f3c2f712590ede17f85d7062242448d0438192ea09644b3833f9c4a257a188c90f1c4a243217fc94d126201344a742e78bae1382162c0e908c2118c12b867901d2118c2ce8af50d7e2a02152c57d07010a8e2ff85e506c240ba11ac36b001908466eb81f99296109c4a583e7091e25020efc2fb10f5076e2aa859482a317c42ba8310829f0bec4fd411b94f238ac544410f93220bfc4d140e980b202be33c84a480a7014c779405985be043c2408487091237fc07481df00b22d3c5a58ab7015e2d2c4e1843704422b8418185470ace2c740a88b310236111c1b490c3029e2d241bd84f315fa232c5a2414f806a053c7dc4151860617bc07884ed05ea1bea057c481091202ba0a7c4ed0fde2d12057ca69169e44943c886d3156e270c18e83b7067e0534719405983be03a408784870912053c5b08aeb16522b24057830302a22cf408d844713a2430c1108aeb02a22cf420388c9119a076c585917f09223e3c39980590b5217b45aa87b516b6150450441db8236111c1b48aeb07560dec5ad88611f72152c27687ef16a9054626088ae815f1224074814f1652101c2438aeb03be2d840878a7109ca17c47c78b0b16c2139453883ab1592274418e8575115e2cf42fe8657076e1e440a682f5235a06ac5108b55015e02b42ad8025022e096c7a3414f82a2053c0ef80e9090212246ff810f090e07e41088a85134a076c11a8adb0eb2046c2dc85cf088e) (q (ReplayFast.packedGroup 6 0x1e09a80490b0a0184025801b008a018c0038dcd1b920e240058d0902960f0c07c835f1b8d002e02480611b9a012c6e480471a460e2402280070186002c6eb414b81860ff4386870f14363c0c7e390d51a6205ec65940f9878a37540c38cb2817b19243e4404980c2012c022804907da1434878887f037221ac07c848f029621ba024d0f1017a012443f813580c204ce022804b0a1902f60308049008a012c8d783bb0fda13b42818e890eee0962024c2fd00c2012c02480450d320fb42868df31b0e02f443b84d30f221e3432786910d02140c43981331e9621f2099ced1109e1dfc43440bd9daa3af443b40618cde19d409a80bd0266012c023806121d6012c022889f1c5605a4243804280c319d409a80bd0266018424683ad008a011c7128e990f1a1eac75381b120ca069a05ec133075a011402388d903fa226c33c87bf119e06c405e81a6826b19d409a88a702961efa09ac6750266011402381350f5e06c40d3815b05ee20ba0a5c045008e06c48c241358096011424080428267011402583ed10fa04cc437804500960fb417b8fb7104504ce022804b07da21fc023813321d621aa099ce2510d1044e78081e2817f044c6d04061811a224a02ec58500ba018412980be8087010c7ba4125831a46240c8411399ae0f846d34111a2ca14a2080c1b105bd03d62f28863048103862fa82530e4a079474285151075034624a80e8819711dc23a853323e503161dd815d0ec902c67f6838e8117022c3aa40a9960a1ce204bcb051449022e24081b102ba06340c58ed90e5d017e4f089fc80af056c045402d80b2127a00cc0ef1eb5001e0038ccb003206146774019800e332c08880b119b6012c672804919a2011c660805f003232fc13e8ccd005a015c3a190e90aae33cc26983a909d21fd417d88c080af006c0318363197e011c660804919a209f466680b119b60a0c7c2402d805a09dc02b402d808e33040248cd104fa3334016874280af011c6608c9701fe1a9c34a823a805b33840238cc1024a037c0588cdb0096339425c80a906a60402003c04b19ca011c6608127005a025c66687430972031464b87f30b2e32fc0038ce10676032c02b83c519d1032e0258ce519c20e1c0238cc10162336c28f80a981521fba003c04b19ca01246688007098e33cc0ff838b0ee20f0c14e40c5812e333411783350101025e04b8cbf005a165a04bc04919a2011c13e8cc0805b012466880471982025c65f802d0fe6032c040822f04fa3332016c277008e330404b8cbf01fe1a9c34a8f0d005a049c0258ce50092334400d80070cce33cc0628ccd01a219fc7f2804919a207ec040822f0476325a068c04b19ca006c1c380d0818b09dc0238cc1012e32fc07f86a70d9201247da8cd0812f09dc0238cc1024e02c466d804b19ca0124668801b00c60a246668813018a325c7da87c30d8e0e1c3498ce12152025a062c18719dd02c602480471982091c06280e101ea02c465f40f581ea04460c18cee81eb0ccc66540e786620202070c0e104f632fa070c2770b2d03467f28ce0818b012c6728047198210c467840bf84b60202058cfaf022502a620b862719d5025640e91ce811304f486040819b5a12240408d49092e05e40d88185030636ac6568d0501ea04c46968cad01121a9475f86f504ee09fc6ca87551ae6085480a813281131a4c84140818152039c0408d2d02fe32b406281af0d7a3c0c09a80a9010234b40d680951a3a02247de91cb1f3d020605480e71cbe32b4050809b010202c466c40818152039c72f8cad030e341405080e1035a025468e8047017e020470481af04f609fc35d8d951ae61ad409e821502a601dc1718d991f7e116407440a9812a347405481a50f5102a666c80a91b52061c6568daf07ca021a054ccd9015234b405f8d05025a06bc35d8a1b1f8e36a41f28dae8153025468e81a10f5102566d480d11b5a061c65680d10222352406681271b5a06bc35e8f0303ee42b404a8d9d0786430c6d18daf0152052a0fbcdad00fa052e0be8d2c81a304446a480cd1b5a049c6138c231a0a037c0688cad035e398435d86bd0d563c0c7868e4d17fa03fc20285f704be177c3478713218a336402280e908a2422c20c40d19a0a037c0888d49019a309c61182a71b5636bc150868d1c121aec35780a9213a398450d842f0866368c12f85df07361a3c38984190d0e07dc1658d950296034415142a1854236b2153c11123810a860bf8d2c82230a8469680e31b5a125c6d78dab085604443568f03054e061465642a781ea420a151c3df19b10a860bc8dac826b431466c413384ee0072073cc29026a04cc093812d1b56365468e8d050d0a039c88e82b7055a16d421e824080031554000423b906220ac418882883a308ec112873f03a2028c24382a1229e42841e942a1849206dc112873f1efe18f211dc23b02bf09d40af8f248477028c1128fdb047639c439f863d042615841518f250b8609bc15085910a910a8e05182251fb608ec738815f02c60f6401442a184763e9c12d810b01b641b40c4835b10a90a7603190e684cb153c28184c90bc6092433c8e690a9245b43dd801b061620b20dcc67904ca1c442dd845b0b6647242f2863123ae167410c8747093a05e417681b90ea90a4622d914084cb142c0fe85090ff247220fec45b03f9096643388931156) (ReplayFast.packedGroup 6 0x2bc0a381b703a606c487786790c5201cc2dd830f02f23c943aa430f8cf21272173c0af028e06dc0e982e6854b19e40578147036e074c791859c83b719e40578147036e074c2be81da8417254c4ab82a712b214dc01b40b988c6118411d86790add02568778497001a43c42288679049206e41888481012a2d3c5968aef1682101c7328b830e622d6438e820b09ee2c3c1958b5e812b06e4124867908a2118c2308497001a0c44240833b012a0cf411d8858812b11447e685ef054a00dc1538e650e621c7421a83690d322c9411a8af30172074c04a42a59f9a114411d88590b3a13b427d82a5061e1e745688b0317062bf2152c4ed09f60a9418785310ada1c7c33191d0867b2cc40b68b1717062cd219dc311092e00342288679049206e44b0893b12ae25a42f7877317061cc44b6871d041613dc7778e7686230c4424b800d08c606e424081fb102d0c4624b800d21e2118c0dc8b4109022d3c24681fb161d0c3e5a48b5117062b9a185c00d09450bfe01287ef0a0a07fa17cc36b07d20ed2179c1b103750bbe2fc887085db19c48f3421b84363c640ff80a307420f4a173c6790af6076a172c4eb06fa139a0e6c351069e0732171c5bb10290b7e20d8faa80e7179403942cf8c761f72070c30501c105961838164859711ec390429385c2225a121c645011508c6321853e81a31264068421382623afa106c5c11071005e020801683af190c0eb405196b201445a741c98aa60f420e1c4cd1a2e34946948d1b046643942c48599143209fc0c08cf883770164250404b8426012a0c9c23102fe44c20a9c20d009500660c9801880ff01fc59140e38bfa2f52054c0e30209025e209802880fb02a404b405182a6014425e81d1159a0bec0a9807d13e5054e17b8099897a40ea03fc0fd00fa2a8c17c8a1080fb0744028c09902a601fc2ee807d080e0d4402881bb083211440e484bd12ee06c40e141c982a601f403f84070bba0d4402881bb084209fc3ea41bb844a12f41a8854b0756101c27685dd095218e438b87130e2a1a44382913f0e5a1e047d58fa30a4a15546c481c7012205341198f25202a09742e1826f0d1e398c27381bb09de17d453941bb9e562d7a0a9c07f097a054c17d8acc82a712f403f82e105f22cda07ec4bd1659026604c807e80a301fc0288099897a0bec596405180a201f2049c4bd15dd01f603f84bd05f62bba028c40700fe1774254863907561cd4326877f05e6014439e874507261cb438c8d890f4a072403e80fd01261c9c35c8455085211cc0a940938192024a03fc4b913fe28441d5875d00fe1cd43bf805101921cf43a2872d0e3236243d281c900fa3afc35380938d2a024a03fc9ff142201fc3c189051e56090c512407f9422152c1a883ab0d221c147d583c71f46080c0648395013201fc7f081ba813328441a8854b0e0a3e8c1d583c70192026425c875d10022014254816b0b0e0f8c1ff84010e1e3c0c0e487130e5a420c26d41c9880e0d443d28131083102662a58a1106a20eac400880509521dcc3268b83124e1ccc398868309da080c1cb87050e2a1e141e38fa30f4a0324098867f0d8a06ec0b585870ac6288c04c8f4b1449026604c85510b2906ee0dd81c8848712244fa81b10945037606e88fa833743c45644073852601cc12140038596237400182cf1332066c4ca89a31d321e3434089971c4a3cac4cd84d713250b3e0cd899511ba000c4d181b9133e15143ad899b09221eb44cb419b91ba06c40cd8999058b06e422d802c8337000c4d188dd036200348d1899b1c4a265a001c0030ce62652001d0f1132e267c11f82cf0ef61cb433783db058a266c2fc9179133223748978f41044e066c0019142859f267c16789790dde3b844d042cf85f60b2e25e89a0858b0b1446e90f1133e008c08042c58cde1e2a15fc22322a90af62c387170f490abe15784f4856f132c0c6412583620492159c2670bca44741b082b71cad0ab63058384855303ac08541f18bf607c2153c2a7097a2b5a153c2a712620bdc8848a78819f1424067405b8af2016a153c2fb13ed0a7618580f90a2106f614e84a2806f00dc25e8b1c806f06f401b894e854719bc04041a18342074201bc225099e056c5038f250b760bec01b8b1c8543126424a802c81eb03ac7874007800e03d2068c00701a1031600380c4805b001c0164201800e08020e8c00703a1072e00381ca844f001c1134039800e00e2067c007019d0166003805881d3001c074429d800e0b12087c007021d014e0038052801b001c0064293800e140212cc0070ab1095e00384fe848f001c4444243800e1d4a11ec00709f908ee0038256845f001c750420f800e231a0ffc0070ff107f6003843e83f7001c10741f7800e20420f2c0070d3501a6003806883c7001c14941d3800e2bd20d7c007077d06b600381d2834b001c57841a1800e28da0c3c007057905fe003869e82d3001c121414b800e231209ac007117d04ce00388b6822f001c4594103800e223207cc0071091032e003823c8187001c08140bd800e1f1a03bc0071c1d018e003811680c3001c419405d800e20b2025c007104d01260038756808f001c40f4029800e00a2022c00700ed006e312861c80171204065400780c2001c005805d026a02f2005c1330c9221e2003c049026a001c159804500960fb443f83090f91)))) (q (q (ReplayFast.packedGroup 6 0x12f450143a1897a23aa1c7c4bd122d0e2e25e8aac871312f44f84387897a25a21c2c4bd156d0e0625e8b3086ff12f4510437d897a255a1bdc4bd13650dd625e898e86e312f4526436f897a29d21b4c4bd12550d9e25e897086c712f44d64361897a27521afc4bd16810d6e25e8acc86b312f45af4353897a2cf21a8c4bd14e10d3e25e8b54869b12f45854349897a27421a3c4bd16c10d1625e8ac8867f12f45a7433d897a2d2a19dc4bd16b50cc625e89dc865f12f4512432d897a240a195c4bd14250c4625e8a14861f12f4568430b897a2baa17fc4bd13490bc625e893a85d712f457042e7897a2912171c4bd13f90b6625e8a84859f12f457342c7897a2d12160c4bd12d90ace25e89c6855f12f457242a5897a2cd2151c4bd14a90a7e25e8b20850f12f4594427f897a2c9213dc4bd162d09d625e8a0e84e712f45504259897a2bca063c0c71e1108de04581672292022e25e808a846b18247c8911d04630c841604029868e104c014422f8cde116c764904f036e40141178185201508be3378a30845b12f44b94217897a449a105c0b7094d002e3378167001507f60c1817508f107d60b18f2483b712f44bb417d85aa3e74883817d02ea45120e5c575000504ee1938d40825f04ec097412d825a04c46ab413f827e0cba0e1c4050bb60b3a031c27300c5070654f8ac5152d06b60e181c1036202bc0d641c3892a02020e0c1c1035a0a8c24084890cf2025403b80730a1614240ff800d02e631aa0e0c1b9035900564b4801512ed02fe05f8a1d07a906b61508080832f17cc11a40ed8c0e39ca00cc29f19ba1d6c24080ed00323b0424f418f8bfa072a0acc18b0e5e06320a3c15922d105162b080a3057e08ba09dc2c706661b42097c6d10652352a091c1ad08ed030609180c08063159401841238c4a37ea016c585005903de14f82b280530f0401440dda2120742069c23f020101b608c806c819f116c179406d86f6116c83983ed088e4064100404580ea01b437f804503c62b62007c00f0b3a04ec252400f84d23c940078109019e03740ad81f50b16034a007c00f01bb15ec789400f84d2391c00782691c8e03741168e5a81bb056c3fe40d78c860ab413482f11cb60abc0e2816300c1034e1918e5a81970b7408486e28163013c0fe85288137342413f8d7480ff074c2ce40778cf201cc3184031865a24b200ed0750039006e0d8822501a60bc42dd801b220e170c0c0827504de173c8a48f5b097a18f40c2807721ea43f42ad8031028e26d485f82b90136112431483670cde032c319807f0385026e872849b08b6197c04d88ad0105026e24d8e0080ff35dc686827d1b0500c603b90f50ab615047f980d3202a089417882750036026c01481850c7a12f41378f5b0b76441c2e185cf229200c417e80d70162126c224862f09da41141a48369036a19bc12b80cb00fe19647dc878d0d0225c43c38646819705cc03f82fb01b901fe4d4808d00fd02c60738dc080ef089406982f104de441c00d80f7019606d411280d305e209bc88380f7003616ec2e185cf01ae126c31780b1042e01dc17f40f7828e0ea2065c13701960b8a069c177003500c6018801a8197085c065403182ee388a00dcfb70062006c23180d301ee126c0ad818c81ef0894018801b08c6034c7619055046603dc0ad82f1031e0a1c17140f7a2120ea2069c49702be056c88491be803700c411b8225232e230c118812f2016415411981450246006c24d83f1032e034c36c805c803700c4091801b0946415411288c30062433c22d8123025e402c1198231232e08dc0a2883d07d6076c36c81c10c2a189c30f80f705d6162c8854123844a415411888c3232e08dc018845b02e6048c04190cf029e082c24d87a08417053c18586250c42200c1dc866d0b1221920a7c497001905160a2845b03f10516228814f0542082c3138145092e0c2c5948aeb16aa2e0c5a5420b8542065a0edc4970c39053e0a78197093618720cbc20b0101053e32181c10c4a1854313861f05b20bac178824105fa0534201814502722b7c5678f67128a2bb2018c0310c86415411981c103b608941788179093a0dbc20186230db207fc0b1816702be0bac0cb814d05fa08dc11c8541038e465c4618231214e09641d28345005210540e7837106ea053c15380370272124449f414f829e200c8a8878708be39cc7588b42829f24ec0a78789125d09668fe89a9011a2cb449085d50915076e1129197005900c6112919703b600c401641db846641d47a481db1ea100c612c8197006109661198225202a441c17881db803a085c72e40318062441c0ba86e280630a94112823320aa402c018823713ea0bf411c85410462399c0db81b504b2240c3c38eb111fd00c611290551186465c15282a1046e08c47db815f036a076c80582330c2e0a8409781750062108c1f882fb04f6115c49d8803002a10da018c175046600c410b8b4722820b9a018c175046600c419142e785f605cc13d42a5844a04dc645849c84f7343413d8dbe8163085c32182ab0161048e091893c84170cc46e141e785123cca0edc10b031d06760a1873682e7079c4bb412382da123c49a40738cf202bc0ed82e700e617fc152849d028e06dc0e986790b3a09440fa85fb0bfe06c487782c7049206e40bc848113be07e4105812302e6067428c83e680e7) (q (ReplayFast.packedGroup 6 0x9ac06a40018c8200041c68379016d00ce009809d01220bdc5518fe31536120c00c80b3152d00be32082d301ed004e04880130c82179405c82db05aa0a5c0ae818f076217048864013813a024405c82d52216024417b80a301720b5432082fb1a4600bc01c8dd10256004c0838285051a0ebc2fd8dd9072e00cc1448d75020e16bc6c0817f0f8607f46af80cd1b99004e6e882d50c82179468480df00260a0c14581e1075e17ec6ec83fb1c8236042698dc90eea1d2c6e340139a120b5416e85e51c8e35d42e1826b04fa18a46c0907d002647bc12b403985aa0b6c2f286270c2a0d54120828b1a1209ac6ba827d1cda3602017c03f01220bdc05c82fb08161044209803900f20a2405d873f1aea010c8b6862700fe04440178d5f1b8e3764093820309762af454d8dcd07f2073203cc4110b82173c2328e471a12073c07f80df0186001c3508d3100f2055205dc09105ee0a2439f807f0222429c0dd818303021e8205cc6cd02d2120408b40a381220a8401486cd02d2045a04ec0bb01220bdc0b0866f013a06c418c8f41044e00cc2d7813308a219bc7a083fb0ce643c422d8a911556065c55a409d85ee027403f866f02c202ec048831b04ce0b547c68f9d1f163c7422880b901f6071c54f82df1579027633780bb01220bdc0818561014638f47e982bf1d9204cc04e8a91157a2aac55a848d01760bdc3db8a9e813b158405182bf0266069404e40bb8176024417b80030ad6094c74a84ed01a619bc0b0858b063502ee04882f70bae21140818003108a2134027811107f613b414a80e11455024617d82f70c6a04a40a082cd0a8a049403f83ab000615ac129819b160a06a42c7867d0ec61d842d285a10b4603e42ea85d71d0a3a9c3808e170ab611b41e590e1043e0094048834b04721fac504825b09da0fec05d84d521061bc41ab41a980fe0fd433989e28337050416682f7000615ac17d8129024a01fc1d58f2f13ce23c40a9c1b1058904960518153160a121c3e081250201054e0a082cd0a8a0bdc17d81291fa6278c24887ad03bd0506878807d05ee0bec09481b913ce38940ef409d8cde15ec2aa848701460bb48d2809d056e079410d40e98952070a05bc223000d01ae22d822f0375019e2f182490532132403385031cd20e7c31582651e860a2a034c4f5038e117a02cc20b016e016202bcf25220e01aa005c66f1e82050407485f90cde160c02b800b02a6008c0cd8253010201a40dd419b8a8a239447088e70412238a0a9c66f00ae25bc2fc866f0b06015c4a3800b12ce05044af848d11d2068449c86611cf2093448a414188b60502074c66f00ae08b407480eb847e0502074c66f00ae08b43378057076e058418a838f0bf20e842c183a900160e1c1d6848d01d20d9c075832d04be17dc1be83d7058212a438140eb8afe17e43378583001618fc2f282ab21ee1b0417280eb1df209b2074c57705f20fd40d082f080d716ec09b862900d626d415c81e3036a03a40c541418cde08bc1134129848627a207cc5d90baa27aa064c92d01e60c7489d40b380fe032407c85d50c0602cc4918679036206f2059c0c91d3204a448e86790afa02cc3b391dc8253032474c807f02ba463408a8481151219e478b40f9825203e41c241298b0a066c1ad81cb106903262c2807f0f1a3a9c064819b06b604a41c283ab0812123c2344129819203e61b4858503360d6c08a867909021bb41d940c98f1a1a041f7807f80fe032451382d913c203ce7c581cf026501fe03f8a8701f22a0c53e80f3091e06e40b640f394fa0a9c16c807f150e03cc28c40f9854e01fc54382d901f205b47128a7d0252045448d412985b201fc54380f902da175c53b84e11d3103e616c85d700fe2a1c2a280c9144e03e453b811907f603cc75840f985b2175c03f8a8723521dec396917f14fa1d6c48d40c9819229fc03f8a8705b203e455d878c81f3195c00140c985b22784426807f150e0fec02784ed0dba000a03fc07f21e22a0a03fc66f0b0a08fc0dd800304a60204034c0db2009015631780290c51012e320910d02ba16e42e081a9027e127a022c33f03aa38848be82fb067d010e0db818100ba118424d8141008616e42e385cf0b820aa411e80451011010e230849b0282010c2dd85c90b8601a43e782a88087125c0ba84750362118424d814100fe012c0218e01046e020a021c0230bf21ddc02a80b70086251a025c497093611840d881e50096054c07c911d197634ac6fc8e031af236146e080c902520e5413c407f847601fa11bc8ad19120952107c34504c60d420d7d1ab1c8d025e0a58271039e3fcc723915308ed001e3208097000d007e00f820e80531894100823705b619e401480db04b500a61f5860f046e06bc014852b1e8d0fae11b83eb07da0b7416d827108ee073c37b43ed846e009c00f8183041f073c10743eb8932052a00ac4bd0029017e25e805e82e712f40b94051897a01420cdc4bd033501f625e807c87d312f477443e7897a115a149c4bd05250f8e25e8754840b12f410243e1897a40e21efc4bd22a10f6e25e912c87b312f47e643d5897a31321e9c4bd1bfd0f4625e8816879b12f43de43c7897a1ee21e2c4bd16b10f0e25e8a34878312f453443bf897a29821ddc4bd13850ee625e897c876f12f44b043b5897a26f21d9c4bd15250ea625e8948874b) (ReplayFast.packedGroup 6 0x1044003808f06163e247d8834e803f0d4c2f784430679004e009822d003e3f641a3401f86920d4c00f833d091e004c0d0830b02a20a1a00fc01302e208b2009c0410616007c1a9822d068e015c1a2830d0bee0bd41bf8013067a46041434013861a12040ae811500260a1c1a6834f216e03a43c74057891e124c19e81150699010614d801f068a0d1c186820f045a0d4c26b833d05d200c60a6816e804f0bd41bf401f8ce60d341a283530cde3d041a4851b0675006e1978275062215a41714017804e007a005c00100361ea46af8041196602046eb816100ae002c6e88dcd237612741c98d0902f212040988d3102e6005400b803100da36041e4809a80af02040208cb300361ea46af800b1ba2375c02b8199032a348c698842b025602ac77b806e80af337c04383e51b9901063d48d5f030a3752018c0ab1f52084a00dc0e71b69002e0db80410362006c1f18057036206dc00d800b0936125c0a480311bae01640ff881b043a22d42d781ef08b6052c04140599bae01d422c83a30c96025c0f7808280af06c400d800b0641006e02b801a8017189c005805781b6010610c805c8017010424d859d0362002c16b88a0808311840ff402b87d2000c184835a803b0c241a4401180be0bd403f4009803a00ac0088009025e0c9c0408d1119fa188c31280df1a8e04ec1cb81051a8900ae0978009003a00ac2ff82d5064e02045eb861901e900ae119821503cd00a601081da802300ac077801d00120c9c64f8081000204bc09e860f00220b5408e8121033e02f466280a7060a0c041e14011825e00241938081005200ac00e8bd70112004483a8619027a056c0b1839d00c2075a008c327193e0f3c6628011014d00ae00e8009064e2f5c040812f05a208cc0c4813d201d0076194800980120cd400e812f035a06340ce8190803b007409781ad231e08ca00ec335001334f46af812f0c46357410386251aae32840158fdf003a345401f812b018e16ac00486b10d66356a00ec233025e186401486250c46183c5ef82d1003a0b5414583b1081a463c0fb82a0803b04bc36c8d3d1aba081c650802b1fbe00740448d390082015c6808189025a0f3c063807b198d015e09e8bdf0551015633c8dc101020cdc6b681b5036e074c122404d83460742010c66f0041012e17a832c809317dc2d84043a2e21e44268403380020ea2010d0f100d63c4c2928f410eee0edc1ef83a906ce08b411f8059037600841c3837d00660b042778f590e921cec04f877f069611f417840339e821ddc17785e30a0a40042428049017d0086878822d047e06ec3bb83a900d60edc7a0836706d6123401082c105de178c2829001090a01246d0402191aa3d62009c123221900361128643055a035c0e7806080030004006800fa1e2002a006c001006600840078001006609a4006804b05aa3bca007c001006609a40fa81a12212068c883815f044a004c00780cb0c860a8401083a70bfe0e4416a8f9d1f1605ec85380e5021e047c7d282c30792010c859819309ba160462481f9018233b465c8139016a37ba021c2d50e4605f2007c6790042003a019c0010066056c76181b1001a06340c5815f1de6028489b810b0b8601c40a180570cf2096c43a833322b500ce17d890500020744112801305f600cc47b88f30f461e9c47d85d71e5638942a68e2b1d6223e40f488f511fe04640f888fc80670bf4183877911dd00861348ef31f3a05d488340139f6e000617b80910bca008402682db05ba0b5400080130066027402a805b0bfa010c17986650e2200343e2880e80870b54311804f108a010c04680650a32124416591a11451016e048809d00660084000804d05ee179416d82d50026016c311804f108a010c04680650a3238942488a8a80cb28bc8d08ab480b7199400681b1063e084202ac2d50c4a053c33240138cf2004c0dc807307f60e0c313814f03e6174a026c2f7004200cc04e8091009a003410086250945013616d82dd1fa601fc2a681b1036e07fc0588373108a0fec758892c80872a8c51591a1153d00860198001013a024417b80210362010c026805b00722a8c01b807f00aa153402581d90cf2211454f8eb10c0646841fd8a97023228aa02ac2f70122010c01c807f0002013401b83ab013a2a8c02d828f021201540fd845b0381016e0218001013a024417b804d00722a8c08d803680ab00840d88200809b00840d88043012200e4025808d0bae010c01081b10066000404882f700fe1534785804b1d621e043bd867907f61c54708884d009a2ad45588069073101362eb840701d9010e01081b10019008602180210066027404883211b6a0ccc6af8183092e04dc72b404b916235b2021c09d004200cc1f940398d9a0512010c0910d9a03440a28091013a010c06883330d9a00cc00082f700fe19e401c831f1ab2126c7ad88831b9e374c6908393015234bc010817722c60d9403240438066027406883211b6500e615080910d9a0bdc1338f8b028a3c740e3807f123e117c4924033813a00c41928329013a02440d8800d1a9e0b540264001813a0244000801901e6120417e90910362012a000c09d01220bdc00080c8802715e42aa85fb09f619e403b805b053a18aa000c0330bae004c32080910bca0bdc241807f0a9a3ac41fd86990bf61a8c27d80550736000476f86fd0482))) (q (q (ReplayFast.packedGroup 6 0x18ec2a383610442094c7548359002a0d7c20480fd03e20f1425485db0b0e007200ac0270081004e008800d005e0cfc009814d06b60d84110854707d21b0c07e4013802200141b0835b001a0fa400984a909560f141ac80990c12009c5b18f888027094c110802f067e0eac0d8863b0a8e385c0b586890d9e1c5c383824b05ea0294197826701fa06ac0d382b11e3a00ec1e2401181d6008c019400d80020034049804d00090036000800d02da00bc175848f002201fc2f7802505ce0bfc268878f0e3a0bd41718f8b00261794204801500b601c41e4401584ce17fc16a805b05860db47c64011804a0054173400d801a009417380051d860042006c02505ce01d400c86531d8600f40064025804a05b40a98004804b0c1c002802f05d600940ad806104c601fa012c025000a00bc17581b1060e17c4187805f234d009600280350ace009402a82e2804b0b2412f83070bde18dc892888f0f1a0434002802f03620bac204805f0fa60abc0128061034e02b402e802c80c305340ad82e900fd017e162816d0f1a3a9c705830e80ab441c00cc07f00270b840008011002600641738055109a0b3c07082fe80ab0b9c89287910e820f8402a40198002004c17391250f1a1e3c2f8826305c2004415384ed009e0abc25485db01d244ac0b6801905d5004e1708011054e179400086531f3a3e2c16a8107038e07641f082af00be13b42778c490b16038c1678083093605b4009802f028e17bc17581bf03da0c3a02fc2a7097e1be43b18055a1ba0bfa026c0d300c100f60b1822b0079012e0a68048806b016c3e8806e805f00bc01a875b000900d6240804b006a00140ae81a718420632025c0052276001488685c10c82120424f85b9027e04cc01a815d08ee14f42e782bb038a073c0ac4035822a0012019c101000900be0d88004805306d4035807680430bf476e83da802b089473d8005800200a41708015000a17fc0108033065a0b540178230806709dc01482e107c500a61b480052322005602a8075002a0bc402a8387000a00d41b4826f06fa3c940a683a11b121a0c3c987330e82151c00280290612437454e917b09da00cc7ca855c806b0e84014830305c200541788547070e0eac00282211c320f8c1b38f9d109a0df407d82bd05810056014856700420e1c31b805f00ca0e8401a8033002a411c3c8878d1d4e012c1b4822105ea464c19681030581012e1c3802106fa101c08940358742158402a802900960da432182251ca20d9c01a804d0581012e1d08005009604641b3404b805200d4160810300950196002802905fa0c0c880836880bf0e1c1d68fd3006501561c38029076e2b1c019805507563f4c1784055876e0e1c0148f2f0aea0e82002c029071e17c4010830700aa0df402f807905e200141c38173230100167db800480bf01d402ac37d071e015416080290be20c1c746878d0c6e017c19687d304be1e3c25480050f9a10141c3904d076d017e002802106463d2202ac055000a068c2ad82250c8600841c78029060e17c40e8815f04520bc40348fb7070e00548c0837c80ab00141c781a303a20bc401485f1060e3a343ca86f3065a097c1648567111e0f341e3800b00ca0ce2005c5470be20c1c746878f0dc21e443a08567066a049c2c780f1072a0fe40b290cc800b002c0328029071e17c4183800b1d1a0da43c886d307c60e841108005042e17ec42682c10952150c1ee83410b0200ca005c38f00420c7c014830700aa094402d800a80ab0da41c78029060e17c41d08575232a1e443698e8303ba017c10b400780aa001a043c1c9000d019e0338006810b161404240838b0a0a82040c0af000d01de03b800680f7025400340798492001a03ac1b9000d01ce11d800680e31314003406f83f6001a036c81d000d01ae0e9800680d3061c00340658b0a0f7a030d0f1000d017e351800680b719e400340598a12001a02bc59d000d014e0008edd062e0d8418983750be20bf402b805306c63edc0dc83bb08860ed202bcedd2212056c00380570ace0c4c17e8fb700020dd41dc83bb20c2097c164878d111e3a9c06e8f25021a0bfc2e78291076a1e5c1bd4057801e00041b04049892219a2023c487028901060dc80ce804f19bc1f3401f8002081200ec2630091004e16a8234800f000400381530459001e0038013004e0cf2009c013003a0d4c247801e80270074009801f8ce60d1a009c041067a007c1a2801d000e0534009835106a60c0c174825d04c20dfc16a8f8b0d9a3c7407281c7008e0a1c1a789271e7e0c2a020c007004f0574116401f845a056c003401d800e05341a9834d003e0d1c249801d0b3e0cf200ec01d02ce001a00fc01306a20d0c00ec34d000e05341a98345045a007c19e848d075a418c39886830f2601041a3802700260d4418c8353052a083400e40418bde15cc181865c803f0574003c01306a2001c1a38161063208b200ec6d70675001e0038353003a123c19e811504590076003877d000e0d4c2f7833d069247a43c68ea71fa60c2c3cb8286800f0d3400f83450ae60d4c24985ef003a0bd41bf80070b5e08b4099816f067a0c2c78d8286803f08b40098eb706a1001e0ee822d06a6004c1a887e1067607ac1a480071d6e0d12003c353092617bc00983510fc20cec30485730cba1e4417a824f06fe029400f86410dfa) (ReplayFast.packedGroup 5 0xe02c846100ed00060028001000600248848015002500260078011000600040178045080e0f4c19780510bbe01f419780dd1d86014c0f8836f10420d62001c00f00020024001910901ba3b0c0068331005e0c44203876b065606cc01183a480070024008800f0002054c0018389065600bc18184050bde0c44247801b1fa6007c01880488007054c001800f0002002c181802f00320e0400b85ef1d1a1e44348878f0a8e03c4276804f003a3eac07481c71f160f0200cc1b1005e0c0c2b380211fa600343b580251d1600641ea8f9d109a03ec15283b504420af2012c5470f221e3c3c687050e821c5475384531b1213b40a6804f00760a92010c02f07a2117400bc00d002b05bc0ab80468017159c1c5802f080a0e1400b848f0ed61e340068ea702de3f4c0a6914b0765002613b80091d86022c0048ec30002002c17a83848017002c007840700123b0c008800105ea0ecc24883ad002a411c22e878d001a3a9c018846e8017003c0048ec300023f4c006876b02a60bd41c540098012003c000802f0782002c01081a1001a11743b58491077e008c1b8400b85ea0f0a004c2770ace000c0078001224a17c418382c904be1e3c3ca888f05ea1b6c379803f05020ce4005800d01ba120c1c28fd302de101c025801e80070024129800100060bd41dc400984a6004400083610ace00243c7800307d23a2c2f7802480130024129800f000200bc01283bb0ed6003416a84870071009612981b100020b141da400984a60004004815307690026884825304a20044007800100060dd418e81b101d2002409782b301420b74058401d805e0b1a00cc567224a0f0441a83be802f0e1441a838a801f005c00082750032000400e8259001e03f406e8ec306f60034151842d15390076000801704ea007413d801900470d740ad8f250bfa116c031401d800219cc07e802f006e159c41a878d1d4e0f642478fd31cca003200cc2f504e5005e000801904b20d7400e803702ba3b641bb80c51c3a04d420981cf0b5e039400b81af010a0ad41de401d80024424139801904b219cc07e83031fa600341d581b10ce603f488482730c76008c00e8791058a467413d4023a21209cc110837a803b00342a385671c32464c13f829f0b0214a485d804e803300048848019005e004401b83ad04e60a8c07e9125092217c43c88741003a040c14f84a90a86010c1bd401d801a2a741bd4019803200bc01b40198002442413983ad009a03f418190470f220b54133910904e63c7414f84a90a8645c41bd400380a6000a00acec30055004e00880130ad60d82009c013000a00441ad829306de0034017833f0756)) (q (ReplayFast.packedGroup 1 0x118c00081b501010026312800b000201ec004400b8c2a000403c8067219d0026000862700ae0864036861f0c2a021c00687a101b2091a002c1b70051) (ReplayFast.packedGroup 0 0x2002c0018005001201ec0398006800b000400280808017))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24230 : (runProg 6 (evenMask 217) (s24230,get4 s24230 0) p24230).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h46 h64 h78 h86 h87 h96 h104 h106 h111 h112 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u94 := (R u30 Z1500 30)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s24230 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4309,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z984 4),(R Z5363 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2056 u48 48),(R Z6400 u64 64),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z3036 121),(R (R (R Z7850 u46 46) u64 64) u111 111),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4556 u106 106),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1312,Z5527,Z1312,Z1312⟩,⟨(R u112 (R u78 Z2378 78) 112),(R Z6688 u64 64),(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,Z3331⟩,⟨⟨(R Z462 u14 14),(R Z4948 u15 15),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u32 Z1555 32),Z5738,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u124 Z2701 124),Z7073,(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3672⟩,⟨⟨(R u78 Z689 78),(R Z5208 u87 87),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1815,(R Z6026 u64 64),Z1815,Z1815⟩,⟨(R u117 Z2844 117),(R Z7604 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4377,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1038 53),Z5413,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2161 u46 46),Z6486,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u124 Z3095 124)⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z4629,(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨Z1363,(R Z5549 u106 106),Z1363,Z1363⟩,⟨(R u112 (R Z2503 u111 111) 112),Z6784,(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,Z3412⟩,⟨⟨Z543,(R Z4970 u15 15),Z543,Z543⟩,⟨(R (R Z1603 u87 87) u96 96),(R Z5777 u106 106),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨(R u53 Z2735 53),(R Z7261 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3725⟩,⟨⟨Z743,(R Z5233 u87 87),Z743,Z743⟩,⟨(R u68 Z1860 68),(R Z6146 u104 104),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 Z2914 57),(R Z7670 u111 111),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z3966⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4414,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1135,Z5449,Z1135,Z1135⟩,⟨Z2230,(R Z6578 u104 104),Z2230,Z2230⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u4 Z340 4),Z4704,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1390,Z5576,Z1390,Z1390⟩,⟨Z2583,(R Z6916 u64 64),Z2583,Z2583⟩,Z3472⟩,⟨⟨(R u68 Z583 68),(R Z5003 u15 15),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u65 Z1694 65),Z5816,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2753,Z7429,Z2753,Z2753⟩,Z3778⟩,⟨⟨(R u65 Z845 65),(R Z5288 u87 87),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1917 117),Z6226,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 Z2937 121),(R (R Z7729 u46 46) u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R Z4119 u15 15)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4505,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u57 Z1242 57),Z5479,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u124 (R u112 Z2285 112) 124),Z6634,(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,Z3259⟩,⟨⟨(R u1 Z392 1),(R (R Z4926 u15 15) u87 87),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1447,Z5685,Z1447,Z1447⟩,⟨Z2658,(R Z7015 u64 64),Z2658,Z2658⟩,Z3575⟩,⟨⟨(R u78 Z632 78),(R Z5027 u15 15),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1761,Z5871,Z1761,Z1761⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z7464 u46 46),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,Z3827⟩,⟨⟨Z926,Z5328,Z926,Z926⟩,⟨Z1984,Z6318,Z1984,Z1984⟩,⟨(R u124 (R u121 Z2973 121) 124),(R (R Z7812 u46 46) u111 111),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩,Z4266⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4313,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z990 4),(R Z5376 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u57 Z2095 57),Z6416,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3040 121)⟩,⟨⟨(R u65 Z212 65),(R Z4569 u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1328,(R Z5532 u106 106),Z1328,Z1328⟩,⟨(R u112 (R u78 Z2390 78) 112),(R (R Z6700 u46 46) u64 64),(R u112 (R u78 Z2390 78) 112),(R u112 (R u78 Z2390 78) 112)⟩,Z3352⟩,⟨⟨(R u78 Z478 78),(R Z4955 u15 15),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u32 Z1562 32),Z5746,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u124 Z2709 124),(R Z7144 u64 64),(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3682⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z5214 u87 87),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u4 Z1825 4),Z6070,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2878,Z7634,Z2878,Z2878⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4385,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1067 117),Z5420,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2195,(R Z6492 u64 64),Z2195,Z2195⟩,(R u124 Z3099 124)⟩,⟨⟨(R Z303 u15 15),Z4645,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1368,Z5554,Z1368,Z1368⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6805 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3420⟩,⟨⟨(R u4 Z554 4),(R Z4975 u15 15),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 (R u30 Z1609 30) 32),(R Z5784 u106 106),(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨(R u117 Z2739 117),(R Z7288 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3730⟩,⟨⟨(R Z754 u111 111),(R Z5263 u87 87),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u53 Z1874 53),(R Z6166 u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2920 57),(R (R Z7677 u64 64) u104 104),(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R Z4080 u15 15)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4418,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1151,Z5456,Z1151,Z1151⟩,⟨(R Z2238 u111 111),(R Z6588 u46 46),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3205⟩,⟨⟨(R u4 Z347 4),Z4713,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u32 Z1395 32),Z5582,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2607,(R Z6940 u104 104),Z2607,Z2607⟩,Z3493⟩,⟨⟨(R u68 Z590 68),(R Z5010 u15 15),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1706,Z5830,Z1706,Z1706⟩,⟨(R u53 Z2758 53),(R Z7433 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3786⟩,⟨⟨(R Z885 u22 22),(R Z5302 u87 87),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1947,Z6258,Z1947,Z1947⟩,⟨(R u121 Z2941 121),(R Z7781 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R Z4212 u87 87)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4516 u106 106),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u121 Z1268 121),Z5486,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2316 u46 46),(R Z6650 u64 64),(R Z2316 u46 46),(R Z2316 u46 46)⟩,(R u124 Z3291 124)⟩,⟨⟨(R u65 Z418 65),(R (R Z4933 u15 15) u87 87),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1473,Z5701,Z1473,Z1473⟩,⟨Z2663,(R (R Z7026 u64 64) u104 104),Z2663,Z2663⟩,Z3589⟩,⟨⟨Z637,(R Z5034 u15 15),Z637,Z637⟩,⟨Z1765,Z5962,Z1765,Z1765⟩,⟨(R u53 Z2809 53),(R (R Z7476 u104 104) u111 111),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3831⟩,⟨⟨Z947,Z5332,Z947,Z947⟩,⟨Z1998,(R Z6334 u46 46),Z1998,Z1998⟩,⟨(R u121 Z2979 121),(R (R Z7819 u46 46) u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z4280⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4354,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1006 68),(R Z5381 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u121 Z2126 121),Z6430,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u124 Z3086 124)⟩,⟨⟨Z228,(R Z4582 u106 106),Z228,Z228⟩,⟨(R Z1336 u94 94),Z5538,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2415,(R Z6710 u64 64),Z2415,Z2415⟩,Z3373⟩,⟨⟨(R Z515 u15 15),(R Z4960 u15 15),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1571,(R Z5755 u106 106),Z1571,Z1571⟩,⟨(R u53 Z2722 53),Z7190,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3691⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z5221 u87 87),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u4 Z1834 4),(R Z6098 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2894,(R Z7640 u111 111),Z2894,Z2894⟩,Z3884⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4397,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1115 86),Z5426,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z2207,(R Z6510 u104 104),Z2207,Z2207⟩,(R u124 Z3103 124)⟩,⟨⟨(R Z328 u87 87),Z4685,(R Z328 u87 87),(R Z328 u87 87)⟩,⟨Z1373,Z5560,Z1373,Z1373⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6852 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3427⟩,⟨⟨(R u4 Z561 4),(R (R Z4992 u15 15) u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 (R u30 Z1617 30) 32),Z5794,(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨(R u117 Z2743 117),(R Z7369 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3737⟩,⟨⟨(R u112 (R u78 Z788 78) 112),(R (R Z5273 u87 87) u106 106),(R u112 (R u78 Z788 78) 112),(R u112 (R u78 Z788 78) 112)⟩,⟨(R u117 Z1900 117),Z6182,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z2929 57),(R Z7699 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4103 u15 15)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4473 u106 106),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1182,(R Z5465 u106 106),Z1182,Z1182⟩,⟨Z2242,Z6602,Z2242,Z2242⟩,(R Z3209 u94 94)⟩,⟨⟨(R u68 Z361 68),Z4718,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1418 u60 60),Z5661,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2611,(R Z6970 u64 64),Z2611,Z2611⟩,Z3539⟩,⟨⟨Z619,(R (R Z5015 u15 15) u106 106),Z619,Z619⟩,⟨Z1729,Z5855,Z1729,Z1729⟩,⟨(R u117 Z2781 117),(R Z7441 u111 111),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3799⟩,⟨⟨(R u86 Z897 86),(R Z5308 u87 87),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R Z1971 u104 104),Z6294,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2945 121),(R Z7790 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R Z4246 u87 87)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4529,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 Z1276 121),Z5504,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2328,(R (R Z6662 u104 104) u111 111),Z2328,Z2328⟩,(R u112 Z3298 112)⟩,⟨⟨(R u65 Z427 65),(R Z4938 u15 15),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1498 u94 94),(R Z5708 u106 106),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2673,(R (R Z7035 u64 64) u111 111),Z2673,Z2673⟩,Z3613⟩,⟨⟨Z641,(R Z5049 u15 15),Z641,Z641⟩,⟨Z1796,Z5986,Z1796,Z1796⟩,⟨(R u53 Z2819 53),(R Z7488 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3839⟩,⟨⟨Z967,Z5338,Z967,Z967⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z6348 u64 64),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u57 Z3012 57),(R (R Z7829 u46 46) u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩,Z4292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4366,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1013 68),Z5404,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2157 u46 46),Z6450,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u124 Z3091 124)⟩,⟨⟨(R u86 Z257 86),Z4613,(R u86 Z257 86),(R u86 Z257 86)⟩,⟨(R Z1340 u94 94),(R Z5543 u106 106),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u112 Z2496 112),Z6733,(R u112 Z2496 112),(R u112 Z2496 112)⟩,Z3382⟩,⟨⟨Z535,(R Z4965 u15 15),Z535,Z535⟩,⟨Z1598,(R Z5760 u106 106),Z1598,Z1598⟩,⟨(R u53 Z2728 53),Z7220,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3713⟩,⟨⟨Z736,(R Z5226 u87 87),Z736,Z736⟩,⟨(R u68 Z1848 68),Z6118,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2908 u104 104),(R Z7659 u64 64),(R Z2908 u104 104),(R Z2908 u104 104)⟩,(R Z3934 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4405,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R u86 Z1126 86) u94 94),Z5443,(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨Z2213,(R Z6530 u64 64),Z2213,Z2213⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R Z333 u87 87),Z4692,(R Z333 u87 87),(R Z333 u87 87)⟩,⟨Z1381,Z5565,Z1381,Z1381⟩,⟨Z2560,(R (R Z6878 u46 46) u111 111),Z2560,Z2560⟩,Z3446⟩,⟨⟨(R u68 Z574 68),(R Z4998 u15 15),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R u32 Z1631 32) u64 64),Z5807,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u117 Z2748 117),Z7414,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3756⟩,⟨⟨(R u1 Z814 1),(R Z5279 u87 87),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1909 117),(R Z6210 u104 104),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2933 121),(R Z7717 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4113 u15 15)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4490,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u86 Z1224 86),Z5473,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u112 Z2273 112),Z6622,(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u68 Z372 68),Z4732,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u124 Z1430 124),(R Z5671 u106 106),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2639,(R Z6981 u64 64),Z2639,Z2639⟩,Z3563⟩,⟨⟨(R u78 Z627 78),(R (R Z5020 u15 15) u106 106),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1741,Z5862,Z1741,Z1741⟩,⟨(R u117 Z2785 117),(R Z7457 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3808⟩,⟨⟨(R u86 Z908 86),(R Z5317 u106 106),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R Z1976 u104 104),Z6306,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z2953 57),(R Z7796 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z4256⟩⟩,⟨⟨⟨Z175,Z4540,Z175,Z175⟩,⟨(R u30 Z1299 30),(R Z5522 u106 106),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2346,(R Z6674 u46 46),Z2346,Z2346⟩,(R u124 (R u112 Z3307 112) 124)⟩,⟨⟨Z436,(R Z4943 u15 15),Z436,Z436⟩,⟨(R u30 Z1507 30),Z5723,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u124 Z2694 124),(R Z7049 u46 46),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3641⟩,⟨⟨(R u78 Z682 78),(R Z5194 u87 87),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1803,Z6010,Z1803,Z1803⟩,⟨(R u117 Z2833 117),(R (R Z7563 u46 46) u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3868⟩,⟨⟨(R u4 Z973 4),Z5354,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2046,(R Z6378 u104 104),Z2046,Z2046⟩,⟨(R u124 (R u121 Z3026 121) 124),(R (R (R Z7839 u46 46) u64 64) u104 104),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩,Z4298⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4310,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z986 4),Z5371,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2083,Z6402,Z2083,Z2083⟩,⟨(R u121 Z3037 121),(R (R Z7851 u46 46) u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u1 Z192 1),(R Z4557 u106 106),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1316,Z5528,Z1316,Z1316⟩,⟨(R u78 Z2383 78),(R (R Z6690 u46 46) u111 111),(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3337⟩,⟨⟨Z464,(R Z4950 u15 15),Z464,Z464⟩,⟨(R u32 Z1557 32),Z5741,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u124 Z2703 124),(R Z7076 u104 104),(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3674⟩,⟨⟨(R u78 Z691 78),(R Z5210 u87 87),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1816,(R Z6028 u64 64),Z1816,Z1816⟩,⟨(R u117 Z2846 117),(R (R Z7627 u46 46) u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4380,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z5414,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R Z2162 u46 46),(R Z6489 u64 64),(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u124 Z3096 124)⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z4641,(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨Z1364,(R Z5550 u106 106),Z1364,Z1364⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),(R Z6787 u104 104),(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,Z3413⟩,⟨⟨Z544,(R Z4971 u15 15),Z544,Z544⟩,⟨(R (R Z1604 u87 87) u96 96),(R Z5778 u106 106),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨(R u53 Z2736 53),(R Z7264 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3726⟩,⟨⟨Z745,(R Z5234 u87 87),Z745,Z745⟩,⟨(R u68 Z1864 68),Z6150,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 Z2916 57),(R Z7672 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R Z4057 u15 15)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4415,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1137,Z5450,Z1137,Z1137⟩,⟨Z2235,Z6581,Z2235,Z2235⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u4 Z341 4),Z4705,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1391,Z5577,Z1391,Z1391⟩,⟨Z2584,Z6933,Z2584,Z2584⟩,Z3488⟩,⟨⟨(R u68 Z586 68),(R Z5004 u15 15),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u65 Z1698 65),Z5823,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2754 53),(R Z7430 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3780⟩,⟨⟨(R u65 Z851 65),(R Z5290 u87 87),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1924,(R Z6232 u64 64),Z1924,Z1924⟩,⟨(R u121 Z2938 121),(R (R Z7731 u64 64) u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4190 u87 87)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4506,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u57 Z1248 57),Z5480,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u124 (R u112 Z2287 112) 124),(R Z6638 u46 46),(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,(R Z3260 u111 111)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4927 u15 15) u87 87) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u30 Z1450 30),Z5686,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2659,(R Z7018 u46 46),Z2659,Z2659⟩,Z3577⟩,⟨⟨(R u78 Z633 78),(R Z5028 u15 15),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1762 u106 106),(R Z5950 u64 64),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2806,(R Z7467 u64 64),Z2806,Z2806⟩,Z3828⟩,⟨⟨Z928,Z5329,Z928,Z928⟩,⟨Z1985,Z6322,Z1985,Z1985⟩,⟨(R u124 (R u121 Z2974 121) 124),(R (R Z7814 u46 46) u64 64),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩,Z4272⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4314,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z999 68),(R Z5377 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u121 Z2121 121),Z6418,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z3041 121)⟩,⟨⟨(R u65 Z213 65),(R Z4573 u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1329,Z5533,Z1329,Z1329⟩,⟨(R u78 Z2394 78),(R Z6702 u111 111),(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3353⟩,⟨⟨(R Z490 u106 106),(R (R Z4956 u15 15) u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1564,Z5748,Z1564,Z1564⟩,⟨(R u124 Z2710 124),(R (R Z7162 u64 64) u104 104),(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3683⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z5217 u87 87),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u4 Z1828 4),(R Z6078 u104 104),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2880 u64 64),Z7635,(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3881⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4389,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1069 117),(R Z5421 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2196,Z6498,Z2196,Z2196⟩,(R u124 Z3100 124)⟩,⟨⟨Z304,Z4648,Z304,Z304⟩,⟨Z1369,Z5555,Z1369,Z1369⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6825 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3422⟩,⟨⟨(R u4 Z555 4),(R Z4977 u15 15),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1611 32),(R Z5785 u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u117 Z2740 117),(R (R Z7289 u46 46) u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3732⟩,⟨⟨(R Z755 u111 111),(R Z5264 u87 87),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u53 Z1879 53),(R Z6168 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2921 57),(R Z7681 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R (R Z4084 u15 15) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4419,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1153,Z5460,Z1153,Z1153⟩,⟨Z2239,(R Z6590 u111 111),Z2239,Z2239⟩,(R Z3206 u94 94)⟩,⟨⟨(R u4 Z351 4),Z4714,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1396,Z5583,Z1396,Z1396⟩,⟨Z2608,(R Z6945 u64 64),Z2608,Z2608⟩,Z3495⟩,⟨⟨(R u68 Z592 68),(R Z5011 u15 15),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1712,Z5833,Z1712,Z1712⟩,⟨(R u53 Z2759 53),Z7435,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3787⟩,⟨⟨(R Z887 u22 22),(R Z5303 u87 87),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1948 u46 46),Z6262,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2942 121),(R (R Z7783 u46 46) u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4219 u87 87)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4520,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 Z1270 121),Z5498,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2318 u46 46),(R Z6652 u64 64),(R Z2318 u46 46),(R Z2318 u46 46)⟩,(R u112 Z3293 112)⟩,⟨⟨(R u65 Z421 65),(R (R Z4935 u15 15) u87 87),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1495 u94 94),Z5703,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2665,(R Z7030 u64 64),Z2665,Z2665⟩,Z3591⟩,⟨⟨Z638,(R Z5035 u15 15),Z638,Z638⟩,⟨Z1782,Z5966,Z1782,Z1782⟩,⟨(R u53 Z2810 53),(R (R Z7478 u64 64) u104 104),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3833⟩,⟨⟨Z958,Z5334,Z958,Z958⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z6338 u111 111),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u121 Z2981 121),(R Z7821 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩,Z4281⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4361,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1008 68),Z5388,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u121 Z2128 121),Z6442,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u124 Z3087 124)⟩,⟨⟨(R (R Z249 u14 14) u22 22),(R Z4588 u106 106),(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R Z1337 u94 94),Z5540,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2418,Z6716,Z2418,Z2418⟩,Z3375⟩,⟨⟨Z517,(R Z4961 u15 15),Z517,Z517⟩,⟨Z1591,(R Z5756 u106 106),Z1591,Z1591⟩,⟨(R u53 Z2724 53),Z7191,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3707⟩,⟨⟨Z732,(R Z5223 u87 87),Z732,Z732⟩,⟨(R u4 Z1836 4),(R Z6100 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2903,Z7641,Z2903,Z2903⟩,Z3885⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4398,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R u86 Z1123 86) u94 94),Z5427,(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨Z2208,Z6514,Z2208,Z2208⟩,(R u124 Z3104 124)⟩,⟨⟨Z329,Z4686,Z329,Z329⟩,⟨Z1374,Z5561,Z1374,Z1374⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6855 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3430⟩,⟨⟨(R u4 Z563 4),(R Z4993 u15 15),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 (R u30 Z1618 30) 32),Z5795,(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨(R u117 Z2744 117),(R (R Z7387 u64 64) u104 104),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3738⟩,⟨⟨(R u112 Z791 112),(R (R Z5275 u87 87) u106 106),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R u117 Z1903 117),Z6190,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2930 121),(R Z7701 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z4104 u15 15)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4480,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u32 Z1191 32),(R Z5469 u106 106),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2264 u48 48),(R Z6606 u104 104),(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3211⟩,⟨⟨(R u68 Z365 68),Z4720,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1423,Z5662,Z1423,Z1423⟩,⟨Z2623,Z6975,Z2623,Z2623⟩,Z3540⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z5016 u15 15) u106 106),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1734,Z5856,Z1734,Z1734⟩,⟨(R u117 Z2782 117),(R Z7443 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3801⟩,⟨⟨Z899,(R Z5309 u87 87),Z899,Z899⟩,⟨(R Z1972 u104 104),Z6298,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2946,(R (R Z7791 u46 46) u111 111),Z2946,Z2946⟩,(R Z4248 u87 87)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4532,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 Z1279 121),Z5505,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2342 u111 111),(R Z6666 u104 104),(R Z2342 u111 111),(R Z2342 u111 111)⟩,(R u124 Z3301 124)⟩,⟨⟨(R u65 Z428 65),(R Z4940 u15 15),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1499,(R Z5715 u106 106),Z1499,Z1499⟩,⟨Z2679,(R Z7036 u64 64),Z2679,Z2679⟩,Z3619⟩,⟨⟨Z651,(R Z5052 u15 15),Z651,Z651⟩,⟨Z1797,Z5998,Z1797,Z1797⟩,⟨(R u53 Z2820 53),(R Z7511 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3854⟩,⟨⟨(R Z968 u87 87),Z5339,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R (R Z2028 u104 104) u111 111),Z6350,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u57 Z3013 57),(R (R Z7831 u64 64) u111 111),(R u57 Z3013 57),(R u57 Z3013 57)⟩,Z4293⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4368,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1015 68),Z5406,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2158 u46 46),Z6462,(R Z2158 u46 46),(R Z2158 u46 46)⟩,(R u124 Z3092 124)⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z4616,(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨Z1341,(R Z5545 u106 106),Z1341,Z1341⟩,⟨(R u112 Z2499 112),(R Z6742 u104 104),(R u112 Z2499 112),(R u112 Z2499 112)⟩,Z3384⟩,⟨⟨Z538,(R Z4967 u15 15),Z538,Z538⟩,⟨(R (R Z1600 u87 87) u96 96),(R Z5764 u106 106),(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨(R u53 Z2729 53),(R Z7234 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3716⟩,⟨⟨Z737,(R Z5227 u87 87),Z737,Z737⟩,⟨(R u68 Z1853 68),Z6126,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2909 u104 104),(R Z7663 u46 46),(R Z2909 u104 104),(R Z2909 u104 104)⟩,Z3942⟩⟩,⟨⟨⟨Z88,Z4406,Z88,Z88⟩,⟨(R (R u86 Z1127 86) u94 94),(R Z5444 u106 106),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨Z2215,(R Z6532 u64 64),Z2215,Z2215⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z334,Z4693,Z334,Z334⟩,⟨Z1384,Z5572,Z1384,Z1384⟩,⟨Z2576,(R (R Z6880 u46 46) u64 64),Z2576,Z2576⟩,Z3469⟩,⟨⟨(R u68 Z577 68),(R Z5000 u15 15),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u1 Z1663 1),Z5809,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2749 117),Z7423,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3763⟩,⟨⟨(R u1 Z817 1),(R Z5280 u87 87),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u117 Z1911 117),Z6214,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2934 121),(R (R Z7719 u46 46) u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4114 u15 15)⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4493,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R (R Z1233 u87 87) u96 96),Z5475,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R u124 (R u112 Z2274 112) 124),(R Z6626 u64 64),(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u68 Z377 68),(R (R Z4922 u15 15) u87 87),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u124 Z1435 124),Z5678,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2645,(R Z6991 u64 64),Z2645,Z2645⟩,Z3566⟩,⟨⟨(R u78 Z628 78),(R Z5021 u15 15),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1744,Z5864,Z1744,Z1744⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z7458 u111 111),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,Z3809⟩,⟨⟨Z914,Z5322,Z914,Z914⟩,⟨Z1977,Z6313,Z1977,Z1977⟩,⟨(R u57 Z2954 57),(R Z7797 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z4257⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4545,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u30 Z1300 30),Z5523,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R Z2347 u111 111),(R Z6678 u111 111),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3317⟩,⟨⟨Z440,(R Z4944 u15 15),Z440,Z440⟩,⟨(R u32 (R u30 Z1513 30) 32),Z5728,(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨(R u124 Z2697 124),(R Z7052 u64 64),(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3647⟩,⟨⟨(R u78 Z683 78),(R (R Z5198 u87 87) u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1808,(R Z6014 u46 46),Z1808,Z1808⟩,⟨(R u117 Z2834 117),Z7567,(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3873⟩,⟨⟨(R u4 Z976 4),Z5355,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z2052 u48 48),Z6382,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R (R (R Z7841 u64 64) u104 104) u111 111),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩,Z4305⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4311,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z987 4),(R Z5373 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u57 Z2086 57),Z6406,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3038 121),(R (R Z7852 u64 64) u111 111),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4565 u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1317,Z5530,Z1317,Z1317⟩,⟨(R u78 Z2384 78),(R Z6694 u46 46),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3339⟩,⟨⟨(R Z466 u14 14),(R Z4951 u15 15),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u32 Z1558 32),Z5742,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u124 Z2706 124),(R Z7117 u64 64),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3675⟩,⟨⟨(R u78 Z693 78),(R Z5211 u87 87),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1818,Z6042,Z1818,Z1818⟩,⟨Z2859,(R (R Z7629 u46 46) u64 64),Z2859,Z2859⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4381 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z5417,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2189,(R Z6490 u64 64),Z2189,Z2189⟩,(R u124 Z3097 124)⟩,⟨⟨Z281,Z4643,Z281,Z281⟩,⟨Z1366,Z5551,Z1366,Z1366⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),(R Z6789 u46 46),(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,Z3415⟩,⟨⟨(R u4 Z548 4),(R Z4973 u15 15),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 (R u30 Z1607 30) 32),(R Z5781 u106 106),(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨(R u117 Z2737 117),(R (R Z7279 u46 46) u104 104),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3727⟩,⟨⟨Z748,(R Z5256 u87 87),Z748,Z748⟩,⟨(R Z1865 u104 104),(R Z6154 u46 46),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u57 Z2917 57),(R (R Z7674 u46 46) u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4058 u15 15)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4416,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1146,Z5452,Z1146,Z1146⟩,⟨(R Z2236 u111 111),Z6582,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3158⟩,⟨⟨(R u4 Z345 4),Z4706,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1393,Z5579,Z1393,Z1393⟩,⟨Z2585,Z6934,Z2585,Z2585⟩,Z3489⟩,⟨⟨(R u68 Z587 68),(R Z5006 u15 15),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u65 Z1700 65),Z5826,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2755 53),(R Z7431 u111 111),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3782⟩,⟨⟨Z859,(R Z5291 u87 87),Z859,Z859⟩,⟨Z1937,Z6234,Z1937,Z1937⟩,⟨(R u121 Z2939 121),(R Z7772 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R Z4197 u87 87)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4509,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u57 Z1250 57),Z5483,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2295,(R Z6642 u111 111),Z2295,Z2295⟩,(R Z3261 u111 111)⟩,⟨⟨(R u1 Z404 1),(R (R Z4928 u15 15) u87 87),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u30 Z1455 30),Z5696,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2660,(R Z7021 u64 64),Z2660,Z2660⟩,Z3579⟩,⟨⟨(R u78 Z634 78),(R Z5031 u15 15),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1763 u106 106),Z5954,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2807 53),(R Z7468 u104 104),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3829⟩,⟨⟨Z935,(R Z5330 u106 106),Z935,Z935⟩,⟨Z1986,(R Z6326 u104 104),Z1986,Z1986⟩,⟨(R u124 (R u121 Z2976 121) 124),(R (R Z7816 u64 64) u111 111),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩,(R Z4273 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4328,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1002 68),(R Z5378 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u121 Z2123 121),Z6422,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u124 Z3083 124)⟩,⟨⟨(R u65 Z214 65),(R Z4574 u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1330,Z5534,Z1330,Z1330⟩,⟨Z2412,(R (R Z6706 u64 64) u111 111),Z2412,Z2412⟩,Z3355⟩,⟨⟨Z493,(R Z4957 u15 15),Z493,Z493⟩,⟨Z1566,Z5749,Z1566,Z1566⟩,⟨Z2715,(R (R Z7167 u46 46) u111 111),Z2715,Z2715⟩,Z3689⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z5218 u87 87),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u4 Z1831 4),(R Z6086 u46 46),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2881 u64 64),(R Z7637 u104 104),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3882⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4390,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z1103 86),Z5422,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2198,Z6502,Z2198,Z2198⟩,(R u124 Z3101 124)⟩,⟨⟨Z316,Z4673,Z316,Z316⟩,⟨Z1370,Z5557,Z1370,Z1370⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6828 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3424⟩,⟨⟨(R u4 Z557 4),(R Z4978 u15 15),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1612 32),(R Z5788 u106 106),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u117 Z2741 117),(R Z7342 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3733⟩,⟨⟨Z758,(R Z5266 u87 87),Z758,Z758⟩,⟨(R u53 Z1885 53),Z6174,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2922 57),(R (R Z7684 u46 46) u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R Z4088 u15 15)⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4420,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1154,Z5462,Z1154,Z1154⟩,⟨(R Z2240 u111 111),(R Z6598 u64 64),(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R Z3207 u94 94)⟩,⟨⟨(R u4 Z352 4),Z4715,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u32 Z1399 32),Z5586,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2609,(R Z6958 u64 64),Z2609,Z2609⟩,Z3500⟩,⟨⟨Z599,(R (R Z5012 u15 15) u106 106),Z599,Z599⟩,⟨Z1717,Z5834,Z1717,Z1717⟩,⟨(R u53 Z2761 53),(R Z7438 u104 104),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3789⟩,⟨⟨(R Z890 u22 22),(R Z5305 u87 87),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R Z1949 u46 46),(R Z6270 u104 104),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2943 121),(R (R Z7786 u64 64) u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4238 u87 87)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4521,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 Z1271 121),Z5499,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2320 u46 46),(R Z6654 u104 104),(R Z2320 u46 46),(R Z2320 u46 46)⟩,(R u124 Z3295 124)⟩,⟨⟨(R u65 Z422 65),(R (R Z4936 u15 15) u87 87),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1496 u94 94),Z5704,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2666,(R (R Z7031 u46 46) u111 111),Z2666,Z2666⟩,Z3595⟩,⟨⟨Z639,(R Z5045 u15 15),Z639,Z639⟩,⟨Z1787,Z5970,Z1787,Z1787⟩,⟨(R u53 Z2817 53),(R (R Z7485 u46 46) u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3835⟩,⟨⟨(R Z964 u87 87),Z5335,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R (R Z2025 u104 104) u111 111),Z6342,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u57 Z3010 57),(R (R Z7822 u64 64) u104 104),(R u57 Z3010 57),(R u57 Z3010 57)⟩,Z4282⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4362,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1010 68),Z5395,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2131 u106 106),(R Z6446 u64 64),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u124 Z3088 124)⟩,⟨⟨(R Z250 u14 14),Z4600,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1338,Z5541,Z1338,Z1338⟩,⟨(R u112 Z2492 112),(R Z6725 u104 104),(R u112 Z2492 112),(R u112 Z2492 112)⟩,Z3376⟩,⟨⟨Z526,(R Z4962 u15 15),Z526,Z526⟩,⟨Z1592,(R Z5757 u106 106),Z1592,Z1592⟩,⟨(R u53 Z2725 53),Z7193,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3710⟩,⟨⟨Z733,(R Z5224 u87 87),Z733,Z733⟩,⟨(R u4 Z1837 4),Z6110,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2906 u104 104),(R Z7642 u64 64),(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z3886⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4400,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R u86 Z1124 86) u94 94),Z5429,(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨Z2210,(R Z6518 u46 46),Z2210,Z2210⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R Z330 u87 87),Z4688,(R Z330 u87 87),(R Z330 u87 87)⟩,⟨Z1375,Z5562,Z1375,Z1375⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6859 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3441⟩,⟨⟨(R u4 Z564 4),(R Z4994 u15 15),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 (R u30 Z1620 30) 32),Z5805,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨(R u117 Z2745 117),(R Z7397 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3739⟩,⟨⟨(R u112 (R u78 Z797 78) 112),(R (R Z5276 u87 87) u106 106),(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨(R u117 Z1905 117),Z6202,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2931 121),(R Z7704 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R Z4106 u15 15)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4481,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1205 u22 22),(R Z5471 u106 106),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R (R Z2267 u48 48) u60 60),Z6610,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u68 Z366 68),Z4729,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u124 Z1424 124),(R Z5668 u106 106),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2634,(R Z6976 u104 104),Z2634,Z2634⟩,Z3543⟩,⟨⟨(R Z624 u14 14),(R (R Z5017 u15 15) u106 106),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1735,Z5858,Z1735,Z1735⟩,⟨(R u117 (R u86 Z2783 86) 117),(R Z7455 u104 104),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩,Z3803⟩,⟨⟨(R u86 Z901 86),(R Z5312 u87 87),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R Z1973 u104 104),Z6302,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z2951 57),(R (R Z7793 u46 46) u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4250 u87 87)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4533,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1280 121),Z5508,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2344 u111 111),(R (R Z6670 u64 64) u104 104),(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R u124 (R u112 Z3302 112) 124)⟩,⟨⟨(R u65 Z430 65),(R Z4941 u15 15),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 (R u30 Z1501 30) 32),(R Z5716 u106 106),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨(R Z2691 u60 60),Z7038,(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3620⟩,⟨⟨(R u78 Z679 78),(R Z5053 u15 15),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1799,Z6002,Z1799,Z1799⟩,⟨(R u53 Z2821 53),(R Z7538 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3861⟩,⟨⟨(R Z969 u87 87),Z5352,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2033,Z6358,Z2033,Z2033⟩,⟨(R u57 Z3014 57),(R Z7832 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩,Z4296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4373,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1016 68),Z5407,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2159 u46 46),(R Z6470 u104 104),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u124 Z3093 124)⟩,⟨⟨(R u78 Z263 78),Z4619,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1349,(R Z5546 u106 106),Z1349,Z1349⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),(R Z6744 u46 46),(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,Z3385⟩,⟨⟨Z540,(R Z4968 u15 15),Z540,Z540⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z5766 u106 106),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R u53 Z2732 53),(R Z7237 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3719⟩,⟨⟨Z739,(R Z5230 u87 87),Z739,Z739⟩,⟨(R u68 Z1854 68),Z6134,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2910 u104 104),(R Z7666 u64 64),(R Z2910 u104 104),(R Z2910 u104 104)⟩,Z3954⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4408,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R (R u86 Z1128 86) u94 94),Z5445,(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨Z2219,Z6570,Z2219,Z2219⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u4 Z335 4),Z4701,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1387,Z5573,Z1387,Z1387⟩,⟨Z2581,(R Z6883 u64 64),Z2581,Z2581⟩,Z3470⟩,⟨⟨(R u68 Z580 68),(R Z5001 u15 15),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u65 Z1689 65),Z5812,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2751 117),Z7425,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3775⟩,⟨⟨(R u1 Z828 1),(R Z5283 u87 87),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u117 Z1913 117),(R Z6218 u46 46),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u121 Z2935 121),(R (R Z7720 u104 104) u111 111),(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R Z4115 u15 15)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4494,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1235,Z5476,Z1235,Z1235⟩,⟨(R u124 Z2276 124),(R Z6628 u64 64),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3237⟩,⟨⟨Z387,(R (R Z4923 u15 15) u87 87),Z387,Z387⟩,⟨(R u124 Z1436 124),Z5679,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2646,(R Z7005 u46 46),Z2646,Z2646⟩,Z3568⟩,⟨⟨(R u78 Z629 78),(R Z5023 u15 15),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1750,Z5865,Z1750,Z1750⟩,⟨(R u117 Z2787 117),Z7459,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3823⟩,⟨⟨Z917,Z5325,Z917,Z917⟩,⟨Z1981,Z6314,Z1981,Z1981⟩,⟨(R u57 Z2955 57),Z7801,(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z4258⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4548,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1302,Z5524,Z1302,Z1302⟩,⟨(R u112 Z2376 112),Z6682,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3318⟩,⟨⟨Z450,(R Z4946 u15 15),Z450,Z450⟩,⟨Z1553,Z5730,Z1553,Z1553⟩,⟨Z2698,Z7070,Z2698,Z2698⟩,Z3651⟩,⟨⟨(R u78 Z685 78),(R Z5206 u87 87),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1813,(R Z6018 u111 111),Z1813,Z1813⟩,⟨(R u117 Z2835 117),Z7576,(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3874⟩,⟨⟨(R u4 Z978 4),Z5361,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2053,Z6394,Z2053,Z2053⟩,⟨(R u124 (R u121 Z3028 121) 124),(R (R Z7842 u64 64) u104 104),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩,Z4306⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4312,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z989 4),(R Z5374 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u57 Z2089 57),Z6414,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u65 Z206 65),(R Z4567 u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1322,Z5531,Z1322,Z1322⟩,⟨(R u112 (R u78 Z2389 78) 112),(R (R Z6698 u46 46) u64 64),(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩,Z3341⟩,⟨⟨(R u78 Z472 78),(R Z4952 u15 15),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u32 Z1560 32),Z5745,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u124 Z2707 124),(R Z7127 u64 64),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3677⟩,⟨⟨(R u78 Z696 78),(R Z5213 u87 87),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u4 Z1822 4),Z6050,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2865,(R (R Z7631 u64 64) u111 111),Z2865,Z2865⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4382 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z5419,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2194,(R Z6491 u64 64),Z2194,Z2194⟩,(R u124 Z3098 124)⟩,⟨⟨(R Z302 u15 15),Z4644,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1367,Z5553,Z1367,Z1367⟩,⟨(R u112 (R Z2506 u104 104) 112),(R Z6792 u64 64),(R u112 (R Z2506 u104 104) 112),(R u112 (R Z2506 u104 104) 112)⟩,Z3417⟩,⟨⟨(R u4 Z551 4),(R Z4974 u15 15),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 (R u30 Z1608 30) 32),(R Z5782 u106 106),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨(R u117 Z2738 117),(R (R Z7282 u64 64) u104 104),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3729⟩,⟨⟨(R Z753 u111 111),(R Z5257 u87 87),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1871,Z6162,Z1871,Z1871⟩,⟨(R u57 Z2918 57),(R (R Z7675 u104 104) u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4059 u15 15)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4417,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1150,Z5453,Z1150,Z1150⟩,⟨(R Z2237 u111 111),(R Z6586 u46 46),(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u4 Z346 4),Z4708,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1394,Z5580,Z1394,Z1394⟩,⟨Z2602,Z6937,Z2602,Z2602⟩,Z3491⟩,⟨⟨(R u68 Z589 68),(R Z5008 u15 15),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u65 Z1703 65),Z5827,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2756 53),Z7432,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3784⟩,⟨⟨Z864,(R Z5301 u87 87),Z864,Z864⟩,⟨(R Z1945 u46 46),Z6250,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2940 121),(R Z7775 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R Z4198 u87 87)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4512,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u121 Z1265 121),Z5484,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2310,Z6646,Z2310,Z2310⟩,(R Z3263 u111 111)⟩,⟨⟨(R u65 Z415 65),(R (R Z4929 u15 15) u87 87),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1464,Z5700,Z1464,Z1464⟩,⟨Z2661,(R (R Z7023 u46 46) u104 104),Z2661,Z2661⟩,Z3586⟩,⟨⟨(R u78 Z635 78),(R Z5032 u15 15),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1764 u106 106),Z5958,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2808 53),(R (R Z7475 u46 46) u104 104),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3830⟩,⟨⟨Z938,Z5331,Z938,Z938⟩,⟨Z1995,Z6330,Z1995,Z1995⟩,⟨(R u121 Z2977 121),(R Z7817 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩,(R Z4275 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4340,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1004 68),(R Z5380 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u121 Z2125 121),(R Z6426 u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u124 Z3085 124)⟩,⟨⟨Z225,(R Z4581 u106 106),Z225,Z225⟩,⟨(R Z1335 u94 94),Z5537,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2413,(R (R Z6708 u64 64) u111 111),Z2413,Z2413⟩,Z3357⟩,⟨⟨(R Z514 u15 15),(R Z4958 u15 15),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1568,Z5752,Z1568,Z1568⟩,⟨(R u53 Z2721 53),(R Z7172 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3690⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z5220 u87 87),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u4 Z1833 4),(R Z6090 u111 111),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2883 u64 64),(R Z7639 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3883⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4392,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1114 86),Z5423,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2202,Z6506,Z2202,Z2202⟩,(R u124 Z3102 124)⟩,⟨⟨Z322,Z4677,Z322,Z322⟩,⟨Z1372,Z5558,Z1372,Z1372⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6838 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3425⟩,⟨⟨(R u4 Z560 4),(R Z4991 u15 15),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1614 32),Z5792,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u117 Z2742 117),(R Z7366 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3735⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R Z5267 u87 87),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R u53 Z1891 53),Z6178,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u57 Z2927 57),(R (R Z7686 u64 64) u111 111),(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R Z4092 u15 15)⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4472,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1155,(R Z5464 u106 106),Z1155,Z1155⟩,⟨(R Z2241 u111 111),(R Z6600 u64 64),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R Z3208 u94 94)⟩,⟨⟨(R u4 Z353 4),Z4716,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 Z1400 32),Z5659,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2610,Z6964,Z2610,Z2610⟩,Z3538⟩,⟨⟨Z618,(R (R Z5013 u15 15) u106 106),Z618,Z618⟩,⟨Z1723,Z5837,Z1723,Z1723⟩,⟨(R u117 Z2780 117),(R Z7440 u46 46),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3792⟩,⟨⟨(R u86 Z895 86),(R Z5306 u87 87),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1968,(R Z6290 u64 64),Z1968,Z1968⟩,⟨(R u121 Z2944 121),(R Z7787 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4245 u87 87)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4524,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u121 Z1274 121),Z5501,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2321,(R (R Z6658 u46 46) u104 104),Z2321,Z2321⟩,(R u124 (R u112 Z3296 112) 124)⟩,⟨⟨(R u65 Z424 65),(R Z4937 u15 15),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1497 u94 94),Z5707,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2667,(R (R Z7033 u46 46) u64 64),Z2667,Z2667⟩,Z3596⟩,⟨⟨Z640,(R Z5047 u15 15),Z640,Z640⟩,⟨Z1788,Z5978,Z1788,Z1788⟩,⟨(R u53 Z2818 53),(R (R Z7487 u64 64) u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3837⟩,⟨⟨(R Z966 u87 87),Z5336,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R Z2026 u104 104),(R Z6346 u64 64),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u57 Z3011 57),(R (R Z7827 u46 46) u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩,Z4291⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4364,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1012 68),Z5396,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2151,(R Z6448 u64 64),Z2151,Z2151⟩,(R u124 Z3089 124)⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z4601,(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨(R Z1339 u94 94),(R Z5542 u106 106),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u112 Z2493 112),(R Z6730 u64 64),(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3380⟩,⟨⟨Z532,(R Z4964 u15 15),Z532,Z532⟩,⟨Z1595,(R Z5759 u106 106),Z1595,Z1595⟩,⟨(R u53 Z2726 53),(R Z7211 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3712⟩,⟨⟨Z734,(R (R Z5225 u87 87) u106 106),Z734,Z734⟩,⟨(R u4 Z1838 4),Z6114,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2907,(R Z7656 u46 46),Z2907,Z2907⟩,Z3910⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4402,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1125 86),Z5430,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2212,Z6526,Z2212,Z2212⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R Z332 u87 87),Z4690,(R Z332 u87 87),(R Z332 u87 87)⟩,⟨Z1377,Z5564,Z1377,Z1377⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6873 u64 64) u104 104),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3445⟩,⟨⟨(R u4 Z566 4),(R Z4997 u15 15),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1623 32),Z5806,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u117 Z2747 117),Z7411,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3741⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R Z5277 u87 87),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨(R u117 Z1907 117),Z6206,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u121 Z2932 121),(R Z7711 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4108 u15 15)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4489,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u86 Z1221 86),(R Z5472 u106 106),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R (R Z2268 u48 48) u60 60),(R Z6614 u46 46),(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u68 Z371 68),Z4730,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u124 Z1429 124),(R Z5670 u106 106),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2635,(R Z6979 u111 111),Z2635,Z2635⟩,Z3550⟩,⟨⟨(R u78 Z626 78),(R (R Z5019 u15 15) u106 106),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1736,Z5859,Z1736,Z1736⟩,⟨(R u117 Z2784 117),Z7456,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3806⟩,⟨⟨(R u86 Z903 86),Z5316,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R Z1974 u104 104),Z6304,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z2952 57),(R (R Z7795 u64 64) u111 111),(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R Z4252 u87 87)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4536,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1288,Z5521,Z1288,Z1288⟩,⟨(R Z2345 u111 111),(R (R Z6672 u64 64) u104 104),(R Z2345 u111 111),(R Z2345 u111 111)⟩,(R u112 Z3304 112)⟩,⟨⟨(R u65 Z431 65),(R (R Z4942 u15 15) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 (R u30 Z1504 30) 32),Z5721,(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨Z2693,Z7042,Z2693,Z2693⟩,Z3637⟩,⟨⟨(R u78 Z680 78),(R Z5056 u15 15),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1802,(R Z6006 u104 104),Z1802,Z1802⟩,⟨(R u53 Z2822 53),(R (R Z7561 u46 46) u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3866⟩,⟨⟨Z970,(R Z5353 u106 106),Z970,Z970⟩,⟨Z2042,Z6370,Z2042,Z2042⟩,⟨(R u57 Z3015 57),(R (R (R Z7837 u46 46) u104 104) u111 111),(R u57 Z3015 57),(R u57 Z3015 57)⟩,Z4297⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4374,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,Z5410,Z1023,Z1023⟩,⟨Z2160,Z6474,Z2160,Z2160⟩,(R u124 Z3094 124)⟩,⟨⟨(R u86 Z264 86),Z4620,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1358,(R Z5547 u106 106),Z1358,Z1358⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),Z6781,(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,Z3386⟩,⟨⟨Z541,(R (R Z4969 u15 15) u106 106),Z541,Z541⟩,⟨(R Z1602 u96 96),(R Z5767 u106 106),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u53 Z2734 53),(R Z7247 u64 64),(R u53 Z2734 53),(R u53 Z2734 53)⟩,Z3721⟩,⟨⟨Z742,(R Z5231 u87 87),Z742,Z742⟩,⟨(R u68 Z1859 68),Z6138,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2911 u104 104),(R Z7667 u104 104),(R Z2911 u104 104),(R Z2911 u104 104)⟩,Z3958⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4413,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1134,Z5446,Z1134,Z1134⟩,⟨Z2224,(R Z6577 u104 104),Z2224,Z2224⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u4 Z339 4),Z4702,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1389,Z5575,Z1389,Z1389⟩,⟨Z2582,(R Z6900 u64 64),Z2582,Z2582⟩,Z3471⟩,⟨⟨(R u68 Z581 68),(R (R Z5002 u15 15) u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u65 Z1692 65),Z5813,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2752 117),(R Z7428 u104 104),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3776⟩,⟨⟨(R u65 Z840 65),(R Z5284 u87 87),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1914 117),(R Z6222 u111 111),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2936 121),(R (R Z7727 u46 46) u111 111),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R Z4116 u15 15)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4497,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u57 Z1239 57),Z5477,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u124 Z2278 124),(R Z6630 u104 104),(R u124 Z2278 124),(R u124 Z2278 124)⟩,(R Z3258 u111 111)⟩,⟨⟨(R u1 Z389 1),(R (R Z4925 u15 15) u87 87),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1441 u96 96),Z5683,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2649,(R Z7008 u64 64),Z2649,Z2649⟩,Z3574⟩,⟨⟨(R u78 Z631 78),(R Z5025 u15 15),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1760 u106 106),Z5868,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z7460 u64 64),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩,Z3826⟩,⟨⟨Z922,Z5326,Z922,Z922⟩,⟨Z1982,Z6316,Z1982,Z1982⟩,⟨(R u57 Z2956 57),(R Z7806 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z4265⟩⟩,⟨⟨⟨(R u1 Z181 1),Z4552,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u30 Z1305 30),Z5526,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u112 Z2377 112),(R Z6686 u64 64),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3323⟩,⟨⟨(R Z461 u14 14),(R Z4947 u15 15),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u32 Z1554 32),Z5731,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u124 Z2700 124),Z7071,(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3671⟩,⟨⟨(R u78 Z687 78),(R Z5207 u87 87),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1814,Z6022,Z1814,Z1814⟩,⟨(R u117 Z2843 117),Z7586,(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3875⟩,⟨⟨(R u4 Z980 4),Z5362,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2055 u48 48),(R Z6398 u64 64),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u124 (R u121 Z3029 121) 124),(R (R Z7849 u46 46) u111 111),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩,Z4308⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24230 ok24230)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s31927 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375437) (lf 990906279042613296) (lf 90117)) (node (lf 15637881001) (lf 113254932594716) (lf 15637881001) (lf 15637881001)) (node (lf 12249124497688531337228) (lf 131955757547606) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16980517101) (lf 140754334449752) (lf 16980517101) (lf 16980517101))) (node (node (lf 9597722763) (lf 3506547) (lf 9597722763) (lf 9597722763)) (node (lf 97318524510351) (lf 11543543852) (lf 97318524510351) (lf 97318524510351)) (node (lf 5839167571) (lf 8855446081551400173658) (lf 5839167571) (lf 5839167571)) (node (lf 111830139851395718072385586) (lf 7010609502809062080526) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7748434236364146507923) (lf 8926167092) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1405154423310975000) (lf 688180) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 123160135155916) (lf 15235514516) (lf 123160135155916) (lf 123160135155916)) (node (lf 2056411) (lf 140750240251966) (lf 2056411) (lf 2056411))) (node (node (lf 855771900466610318) (lf 963882479369502796) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 109964384813188) (lf 1135030259721961526) (lf 109964384813188) (lf 109964384813188)) (node (lf 108203214782563847118798918) (lf 1022435873809694758) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3277079) (lf 990895282852429856) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1204363) (lf 3473749) (lf 990896384243122236) (lf 1204363)) (node (lf 12550758563) (lf 15435874332) (lf 12550758563) (lf 12550758563)) (node (lf 8707854107422429315212) (lf 16912449636) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449731119) (lf 855765302456598540) (lf 7449731119) (lf 7449731119))) (node (node (lf 112711552868493) (lf 3441023) (lf 112711552868493) (lf 112711552868493)) (node (lf 8781505959783715618958) (lf 1008901980485500974) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 48934106488855) (lf 124804503011340) (lf 48934106488855) (lf 48934106488855)) (node (lf 9224480056518695862450) (lf 846761402273595418) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214797335) (lf 12483354682) (lf 2214797335) (lf 2214797335)) (node (lf 9224227824150620029098) (lf 6711574580) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1794263) (lf 140754333909014) (lf 1794263) (lf 1794263)) (node (lf 9445872513900345000124) (lf 990882088041611286) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12013887651) (lf 1144027563976278094) (lf 12013887651) (lf 12013887651)) (node (lf 8486466157489772093574) (lf 139650460008506) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129454227529) (lf 140754334122032) (lf 62129454227529) (lf 62129454227529)) (node (lf 3195173) (lf 1153012775078117412) (lf 3195173) (lf 3195173)))) (node (node (node (lf 188423) (lf 3539291) (lf 990906280384790596) (lf 188423)) (node (lf 90673421238059478307602444) (lf 6711574556) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13893197967) (lf 1144027563506171982) (lf 13893197967) (lf 13893197967)) (node (lf 13577312605488510992464) (lf 7231916387398939181068) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1140973581) (lf 9060384796) (lf 1140973581) (lf 1140973581)) (node (lf 1080961229026328744) (lf 139649654702126) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 48934106603545) (lf 140754333827084) (lf 48934106603545) (lf 48934106603545)) (node (lf 2089207) (lf 828752501322219556) (lf 2089207) (lf 2089207))) (node (node (lf 1269787) (lf 14362001413) (lf 1269787) (lf 1269787)) (node (lf 139100906021037) (lf 1144046255204073524) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101305041) (lf 1022413883174158368) (lf 15101305041) (lf 15101305041)) (node (lf 17249067233) (lf 990906277297782806) (lf 17249067233) (lf 17249067233))) (node (node (lf 56628003266595) (lf 126452897726564) (lf 56628003266595) (lf 56628003266595)) (node (lf 15638012103) (lf 1144016568390025274) (lf 15638012103) (lf 15638012103)) (node (lf 909387) (lf 138003474776124) (lf 909387) (lf 909387)) (node (lf 3244337) (lf 6936768496512700645414) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1646727) (lf 3228009) (lf 1646727) (lf 1646727)) (node (lf 8707709976289488486564) (lf 1135039055815114780) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 101553901350691461298454544) (lf 1144034160575987796) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 9445818464107210014928) (lf 855765302590816270) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14026940557) (lf 95666571755566) (lf 14026940557) (lf 14026940557)) (node (lf 33538930286629) (lf 9298167915131978907694) (lf 33538930286629) (lf 33538930286629)) (node (lf 1558312547386998810) (lf 140754333843470) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 17248886969) (lf 846777894948012088) (lf 17248886969) (lf 17248886969))) (node (node (lf 1279055281468424204) (lf 15436128358) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 17114325167) (lf 16912449590) (lf 17114325167) (lf 17114325167)) (node (lf 123709622460577) (lf 1022424878559035428) (lf 123709622460577) (lf 123709622460577)) (node (lf 3211529) (lf 990906277566218266) (lf 3211529) (lf 3211529))) (node (node (lf 7046766631) (lf 927837185984806940) (lf 7046766631) (lf 7046766631)) (node (lf 13758980291) (lf 126457662455886) (lf 13758980291) (lf 13758980291)) (node (lf 1859755) (lf 140754334285892) (lf 1859755) (lf 1859755)) (node (lf 3440955) (lf 990893084902883376) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 548875) (lf 3490125) (lf 140752253747248) (lf 548875)) (node (lf 3154468899) (lf 126450682740764) (lf 3154468899) (lf 3154468899)) (node (lf 121509793849485) (lf 14630551642) (lf 121509793849485) (lf 121509793849485)) (node (lf 16980484269) (lf 17181925596) (lf 16980484269) (lf 16980484269))) (node (node (lf 10403045515) (lf 3187075) (lf 10403045515) (lf 10403045515)) (node (lf 105015240155279) (lf 139649520484396) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134467) (lf 1144034160576069722) (lf 14430134467) (lf 14430134467)) (node (lf 2007251) (lf 990900779202691086) (lf 2007251) (lf 2007251))) (node (node (lf 10201768068) (lf 6711312391) (lf 10201768068) (lf 10201768068)) (node (lf 34638710399003) (lf 819252) (lf 34638710399003) (lf 34638710399003)) (node (lf 138553499295948) (lf 1022401787874983958) (lf 138553499295948) (lf 138553499295948)) (node (lf 1711436586065756220) (lf 140750777122886) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1297054836503805968) (lf 1080976069681348684) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 47834058006599) (lf 1135039055815114806) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108608413863) (lf 140754334040102) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244315) (lf 7674728328156437577760) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597587) (lf 3424599) (lf 990906279847919676) (lf 1597587)) (node (lf 33538393350187) (lf 927853678659469340) (lf 33538393350187) (lf 33538393350187)) (node (lf 43435743043599) (lf 139653412798566) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194287) (lf 1044916486806503436) (lf 16175194287) (lf 16175194287))) (node (node (lf 918828891447050372) (lf 8925904903) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11215841098488869093392) (lf 7600896323561772761134) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14564384979) (lf 1022407284762116108) (lf 14564384979) (lf 14564384979)) (node (lf 8389566517) (lf 140747824332826) (lf 8389566517) (lf 8389566517))) (node (node (lf 5972959257) (lf 102261292744709) (lf 5972959257) (lf 5972959257)) (node (lf 9224227823600260169882) (lf 1144031961552699444) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17114521807) (lf 1022413882771505178) (lf 17114521807) (lf 17114521807)) (node (lf 1720444884832141422) (lf 6936768487716607623190) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 55528894308389) (lf 131950321729620) (lf 55528894308389) (lf 55528894308389)) (node (lf 5436416071) (lf 7896134307331279798330) (lf 5436416071) (lf 5436416071)) (node (lf 13282160193960214593576) (lf 1022435875017654328) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3227943) (lf 990888686051000356) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1237127) (lf 3440993) (lf 8560226107782356140102) (lf 1237127)) (node (lf 95119232770189) (lf 1008923970718318620) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781587041621250719886) (lf 8265123242996786741326) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507192074417) (lf 990895281510252556) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 2214731789) (lf 139646903238684) (lf 2214731789) (lf 2214731789)) (node (lf 1080961228892078224) (lf 8265069182209072152622) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 103971162662587912732344344) (lf 1022405085873045518) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16577781975) (lf 120957286121508) (lf 16577781975) (lf 16577781975))) (node (node (lf 10404224881745549475850) (lf 14630469637) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 138551150198956) (lf 1008908577555300406) (lf 138551150198956) (lf 138551150198956)) (node (lf 17248821465) (lf 1022424878290599968) (lf 17248821465) (lf 17248821465)) (node (lf 1157564759124345056) (lf 990879889286758426) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 88859811120682653817520134) (lf 1135033558995271782) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14564335817) (lf 119860458373196) (lf 14564335817) (lf 14564335817)) (node (lf 614443) (lf 1022431477373730878) (lf 614443) (lf 614443)) (node (lf 3424565) (lf 7674674288259443916838) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1646725) (lf 3391851) (lf 1646725) (lf 1646725)) (node (lf 8707709976289488437388) (lf 1008900880973856812) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 132506252353743) (lf 1144040757645852756) (lf 132506252353743) (lf 132506252353743)) (node (lf 9445818464106941382832) (lf 6124994650483552600078) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 7674638256168252850316) (lf 918829990421299246) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11363716799950764785700) (lf 9371981913024715604014) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 14832853195) (lf 124805711036454) (lf 14832853195) (lf 14832853195)) (node (lf 1153056760913526968) (lf 1044936278552674360) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 1319063) (lf 16107217008) (lf 1319063) (lf 1319063)) (node (lf 13356277955) (lf 1008919572671742006) (lf 13356277955) (lf 13356277955)) (node (lf 827491) (lf 124809335046180) (lf 827491) (lf 827491)) (node (lf 3326217) (lf 140752253567002) (lf 3326217) (lf 3326217))) (node (node (lf 3825606697) (lf 1035923578652311580) (lf 3825606697) (lf 3825606697)) (node (lf 14698537163) (lf 14362001492) (lf 14698537163) (lf 14698537163)) (node (lf 9224444023323630321834) (lf 140752723689542) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3309887) (lf 7231970450385677025328) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440975) (lf 990895284463042616) (lf 77978150488493595035746308)) (node (lf 3959775243) (lf 102261292744732) (lf 3959775243) (lf 3959775243)) (node (lf 121510062301325) (lf 139652607492186) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523751535) (lf 6493893502061884063756) (lf 8523751535) (lf 8523751535))) (node (node (lf 13624369291) (lf 3416479) (lf 13624369291) (lf 13624369291)) (node (lf 96218744414351) (lf 9298122878036193493036) (lf 96218744414351) (lf 96218744414351)) (node (lf 981902380672499858) (lf 1144037459110953056) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023635) (lf 720658413683736598) (lf 2023635) (lf 2023635))) (node (node (lf 10256632912558071889926) (lf 1105974) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 94905178115550791936065562) (lf 17046683700) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101255887) (lf 1022420479572934678) (lf 15101255887) (lf 15101255887)) (node (lf 141304224719037) (lf 140751985082456) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 123156108083344) (lf 963883579015348302) (lf 123156108083344) (lf 123156108083344)) (node (lf 98531217785703672605851654) (lf 12482936890) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076843046387410583718) (lf 1022424879364341808) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3490077) (lf 990900780410650656) (lf 3490077) (lf 3490077)))) (node (node (node (lf 106501) (lf 3227993) (lf 1153040264479834172) (lf 106501)) (node (lf 33538393350157) (lf 1080976068271767580) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912858300615) (lf 927853680135880780) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114718415) (lf 6493974566855176880140) (lf 17114718415) (lf 17114718415))) (node (node (lf 9961448974183116652550) (lf 9060122652) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11216124826914660876304) (lf 11677630510) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 119311441649815) (lf 1022420478901846028) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072821) (lf 846764700808478752) (lf 2072821) (lf 2072821))) (node (node (lf 14563877015) (lf 13691297868) (lf 14563877015) (lf 14563877015)) (node (lf 68723570860085) (lf 1144034160575987764) (lf 68723570860085) (lf 68723570860085)) (node (lf 1144037465285902542) (lf 1022425977399590938) (lf 1144037465285902542) (lf 1144037465285902542)) (node (lf 14093884496544902529086) (lf 7010609507207108591638) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88255274414894044227608580) (lf 1144031962022789206) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 5973286981) (lf 1144016568389894202) (lf 5973286981) (lf 5973286981)) (node (lf 16175145161) (lf 1022421581634715708) (lf 16175145161) (lf 16175145161)) (node (lf 3440941) (lf 8560118002699601379364) (lf 3440941) (lf 3440941)))) (node (node (node (lf 204817) (lf 3391845) (lf 1153040265822011472) (lf 204817)) (node (lf 103915728511117) (lf 1035951066443415580) (lf 103915728511117) (lf 103915728511117)) (node (lf 62127843434569) (lf 8855446074954330406990) (lf 62127843434569) (lf 62127843434569)) (node (lf 141303419347177) (lf 1153029266142167052) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5436088337) (lf 11543085063) (lf 5436088337) (lf 5436088337)) (node (lf 3557187619) (lf 8043744282121173909550) (lf 3557187619) (lf 3557187619)) (node (lf 14564384969) (lf 1022418280012775438) (lf 14564384969) (lf 14564384969)) (node (lf 16577798361) (lf 855775198598119462) (lf 16577798361) (lf 16577798361))) (node (node (lf 12550627467) (lf 15033171973) (lf 12550627467) (lf 12550627467)) (node (lf 34638576148527) (lf 13825065014) (lf 34638576148527) (lf 34638576148527)) (node (lf 17248821409) (lf 124809335013408) (lf 17248821409) (lf 17248821409)) (node (lf 3326211) (lf 990888685379911706) (lf 3326211) (lf 3326211))) (node (node (lf 8486285992611741450374) (lf 1144052852743716988) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663051) (lf 131955086458956) (lf 1663051) (lf 1663051)) (node (lf 2056429) (lf 140754334236734) (lf 2056429) (lf 2056429)) (node (lf 3424567) (lf 990895283255083046) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1384601) (lf 3285391) (lf 1384601) (lf 1384601)) (node (lf 26941189316623) (lf 8264979109117012951084) (lf 26941189316623) (lf 26941189316623)) (node (lf 132506252353681) (lf 9298140915524447191126) (lf 132506252353681) (lf 132506252353681)) (node (lf 958547) (lf 7674566188674247294990) (lf 958547) (lf 958547))) (node (node (lf 10403094675) (lf 1135002772669693998) (lf 10403094675) (lf 10403094675)) (node (lf 31339772698647) (lf 119852807667764) (lf 31339772698647) (lf 31339772698647)) (node (lf 14698569883) (lf 124807187431484) (lf 14698569883) (lf 14698569883)) (node (lf 1153055660596461752) (lf 936852086518841404) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 12819062935) (lf 16912523388) (lf 12819062935) (lf 12819062935)) (node (lf 8338874188302428700867) (lf 981902372551442486) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859747) (lf 1022413883576811558) (lf 1859747) (lf 1859747)) (node (lf 3211535) (lf 6789194540624220913696) (lf 3211535) (lf 3211535))) (node (node (lf 11879653543) (lf 5637570588) (lf 11879653543) (lf 11879653543)) (node (lf 8043708269824413548682) (lf 15435874388) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584194637) (lf 124809335406672) (lf 7584194637) (lf 7584194637)) (node (lf 3195205) (lf 990895283926171696) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597573) (lf 3342673) (lf 140752253812792) (lf 1597573)) (node (lf 11611234443) (lf 14362001436) (lf 11611234443) (lf 11611234443)) (node (lf 8707854109071898132676) (lf 138553498501216) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449927759) (lf 720657313635237900) (lf 7449927759) (lf 7449927759))) (node (node (lf 80999653353768227677749252) (lf 3539325) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7010555477762724118670) (lf 11677368366) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1531287650685304900) (lf 1135033558256894052) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2056371) (lf 120956346597398) (lf 2056371) (lf 2056371))) (node (node (lf 14429659287) (lf 139646903238710) (lf 14429659287) (lf 14429659287)) (node (lf 105016045559963) (lf 1008919572671742004) (lf 105016045559963) (lf 105016045559963)) (node (lf 1843407) (lf 1022435872735952918) (lf 1843407) (lf 1843407)) (node (lf 139104664395965) (lf 990876590483390486) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 11208532131) (lf 1080977169192976462) (lf 11208532131) (lf 11208532131)) (node (lf 127008023109831) (lf 12483067962) (lf 127008023109831) (lf 127008023109831)) (node (lf 57731273498697) (lf 1044959919931719728) (lf 57731273498697) (lf 57731273498697)) (node (lf 3277089) (lf 990910676015448096) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1220741) (lf 3391835) (lf 7674737355146901635140) (lf 1220741)) (node (lf 90673421238059478307651620) (lf 113256409186332) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16040730831) (lf 1008918473428697164) (lf 16040730831) (lf 16040730831)) (node (lf 1974385) (lf 6493992581253686394892) (lf 1974385) (lf 1974385))) (node (node (lf 13892706443) (lf 229383) (lf 13892706443) (lf 13892706443)) (node (lf 132503030849681) (lf 11677761582) (lf 132503030849681) (lf 132503030849681)) (node (lf 14430036119) (lf 1022435872064864268) (lf 14430036119) (lf 14430036119)) (node (lf 8523800631) (lf 120957017686048) (lf 8523800631) (lf 8523800631))) (node (node (lf 12416458905) (lf 688133) (lf 12416458905) (lf 12416458905)) (node (lf 33538661785629) (lf 1135030259721961524) (lf 33538661785629) (lf 33538661785629)) (node (lf 1585320401054597152) (lf 1044959918455324698) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 9445881521099734106302) (lf 7674701301061115166742) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 94569074278532) (lf 1144034161046044762) (lf 94569074278532) (lf 94569074278532)) (node (lf 7047159881) (lf 9371927876426256826426) (lf 7047159881) (lf 7047159881)) (node (lf 893027) (lf 1022431477239513148) (lf 893027) (lf 893027)) (node (lf 3457327) (lf 1153025969217847332) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1106053) (lf 3408231) (lf 140752254074968) (lf 1106053)) (node (lf 130304812884133) (lf 131948912345116) (lf 130304812884133) (lf 130304812884133)) (node (lf 62128917192777) (lf 981902372551442516) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419314385) (lf 1044956069225103372) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 11879456911) (lf 94566926155820) (lf 11879456911) (lf 11879456911)) (node (lf 3959840787) (lf 9298140893534214635566) (lf 3959840787) (lf 3959840787)) (node (lf 1008925627905540248) (lf 1022431474152505358) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17248985273) (lf 846773496901500976) (lf 17248985273) (lf 17248985273))) (node (node (lf 18143888236557) (lf 819205) (lf 18143888236557) (lf 18143888236557)) (node (lf 1432179320012849198) (lf 15033172022) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 141302345474257) (lf 1022408385884373028) (lf 141302345474257) (lf 141302345474257)) (node (lf 3514795) (lf 7674692296060883664922) (lf 3514795) (lf 3514795))) (node (node (lf 1384489) (lf 918828887084204060) (lf 1384489) (lf 1384489)) (node (lf 5167996939) (lf 117661569302606) (lf 5167996939) (lf 5167996939)) (node (lf 2056431) (lf 124809335308356) (lf 2056431) (lf 2056431)) (node (lf 3277113) (lf 1153035864956862502) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1138699) (lf 3482023) (lf 1138699) (lf 1138699)) (node (lf 91277957943850287122169894) (lf 11543412780) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8855446076609906966672) (lf 9371954913417183887446) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 974899) (lf 6936768483318561112078) (lf 974899) (lf 974899))) (node (node (lf 12013723795) (lf 1089588) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 1080966172666970164) (lf 1515577) (lf 1515577)) (node (lf 139103322218715) (lf 124807858520134) (lf 139103322218715) (lf 139103322218715)) (node (lf 1007707) (lf 140750106034236) (lf 1007707) (lf 1007707))) (node (node (lf 12819030159) (lf 17046683655) (lf 12819030159) (lf 12819030159)) (node (lf 97926090784102505085681668) (lf 1008926169741606966) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598382910851810972958756) (lf 1130507971215212582) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3326223) (lf 1153018272367902752) (lf 3326223) (lf 3326223))) (node (node (lf 12416524453) (lf 131948911951900) (lf 12416524453) (lf 12416524453)) (node (lf 12249124497688531386436) (lf 119861129461846) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7315693613) (lf 120960775381080) (lf 7315693613) (lf 7315693613)) (node (lf 3211591) (lf 1153025970023153712) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 548869) (lf 3391821) (lf 1153035865627951152) (lf 548869)) (node (lf 1400875) (lf 117653515976732) (lf 1400875) (lf 1400875)) (node (lf 121510062301387) (lf 138552827412566) (lf 121510062301387) (lf 121510062301387)) (node (lf 16175177933) (lf 127558584336488) (lf 16175177933) (lf 16175177933))) (node (node (lf 10403029131) (lf 3539315) (lf 10403029131) (lf 10403029131)) (node (lf 105015240155303) (lf 126455380754476) (lf 105015240155303) (lf 105015240155303)) (node (lf 6107603027) (lf 9298167939321234718810) (lf 6107603027) (lf 6107603027)) (node (lf 2023669) (lf 7674692289463813898254) (lf 2023669) (lf 2023669))) (node (node (lf 83572884127876) (lf 119855693643828) (lf 83572884127876) (lf 83572884127876)) (node (lf 12416516248) (lf 14362001460) (lf 12416516248) (lf 12416516248)) (node (lf 138553499295962) (lf 127558583746664) (lf 138553499295962) (lf 138553499295962)) (node (lf 2056379) (lf 120959433605188) (lf 2056379) (lf 2056379))) (node (node (lf 1318945) (lf 981896877879017548) (lf 1318945) (lf 1318945)) (node (lf 112163408068740) (lf 1144037459110920246) (lf 112163408068740) (lf 112163408068740)) (node (lf 108203214782563847118798886) (lf 124809335062566) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3293463) (lf 1153024869437767712) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335435) (lf 3490133) (lf 7674728343549600366652) (lf 1335435)) (node (lf 12550758539) (lf 16107044892) (lf 12550758539) (lf 12550758539)) (node (lf 8707854109071898083468) (lf 17046683748) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175194343) (lf 882786900220870668) (lf 16175194343) (lf 16175194343))) (node (node (lf 774698310208405636) (lf 3473791) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8781505959233624260750) (lf 1080959575597170734) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 47834326425623) (lf 1022399588180606988) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007157) (lf 855768601528352794) (lf 2007157) (lf 2007157))) (node (node (lf 3825410071) (lf 918836583665713157) (lf 3825410071) (lf 3825410071)) (node (lf 9224227824150620029082) (lf 131948912214068) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17114554575) (lf 1022405086678351898) (lf 17114554575) (lf 17114554575)) (node (lf 9445872513899808129212) (lf 7305658333195195957270) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8338730055520019054755) (lf 117656670355540) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466157489704943750) (lf 7600977394952135344186) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129454227497) (lf 1022420481854636088) (lf 62129454227497) (lf 62129454227497)) (node (lf 3309861) (lf 6789194542823244169252) (lf 3309861) (lf 3309861)))) (node (node (node (lf 319495) (lf 3318163) (lf 8560226106682844512324) (lf 319495)) (node (lf 103915728511147) (lf 126450682986524) (lf 103915728511147) (lf 103915728511147)) (node (lf 16040714439) (lf 8043744299713359953998) (lf 16040714439) (lf 16040714439)) (node (lf 13577312605488510992432) (lf 7674638245168773726220) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 2214731791) (lf 9060515868) (lf 2214731791) (lf 2214731791)) (node (lf 8855234388183685070992) (lf 7600977388355065577518) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 53332287348809) (lf 124804503027726) (lf 53332287348809) (lf 53332287348809)) (node (lf 2023655) (lf 846766899831734308) (lf 2023655) (lf 2023655))) (node (node (lf 32437539397651) (lf 14362386518) (lf 32437539397651) (lf 32437539397651)) (node (lf 12685099180) (lf 12482723894) (lf 12685099180) (lf 12685099180)) (node (lf 17248821469) (lf 1022418281220735008) (lf 17248821469) (lf 17248821469)) (node (lf 17249050865) (lf 8560226081394077073430) (lf 17249050865) (lf 17249050865))) (node (node (lf 56628540203047) (lf 139646903238756) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027399365) (lf 113263388508236) (lf 14027399365) (lf 14027399365)) (node (lf 909355) (lf 1044959920737026108) (lf 909355) (lf 909355)) (node (lf 3260721) (lf 990888686185218086) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1187973) (lf 3309929) (lf 1187973) (lf 1187973)) (node (lf 8707655931444491223180) (lf 95669054717996) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 101553901350691461164236816) (lf 123152013983828) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 9445818464107210014896) (lf 120956212330510) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 11879587985) (lf 11677319173) (lf 11879587985) (lf 11879587985)) (node (lf 64325255864357) (lf 9371954891426951331886) (lf 64325255864357) (lf 64325255864357)) (node (lf 12765696388194831515674) (lf 124804905730074) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17248755897) (lf 936849887495585848) (lf 17248755897) (lf 17248755897))) (node (node (lf 12819112091) (lf 15435874311) (lf 12819112091) (lf 12819112091)) (node (lf 139650796044462) (lf 17046683702) (lf 139650796044462) (lf 139650796044462)) (node (lf 141302345441441) (lf 1022425978070679588) (lf 141302345441441) (lf 141302345441441)) (node (lf 3227913) (lf 1153035864151556122) (lf 3227913) (lf 3227913))) (node (node (lf 3288670245) (lf 963865983540641820) (lf 3288670245) (lf 3288670245)) (node (lf 14698520779) (lf 131955220676686) (lf 14698520779) (lf 14698520779)) (node (lf 2056395) (lf 1022435875957178438) (lf 2056395) (lf 2056395)) (node (lf 3473723) (lf 8560118009296671146032) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 286739) (lf 3539277) (lf 1153049059767681072) (lf 286739)) (node (lf 3959808043) (lf 131948911968284) (lf 3959808043) (lf 3959808043)) (node (lf 121510062301381) (lf 126458467762266) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906480301) (lf 140753059471464) (lf 15906480301) (lf 15906480301))) (node (node (lf 11476787339) (lf 3219847) (lf 11476787339) (lf 11476787339)) (node (lf 131404458762415) (lf 8265060173910305767468) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430134419) (lf 9371981937213971415130) (lf 14430134419) (lf 14430134419)) (node (lf 2007219) (lf 990906276760911886) (lf 2007219) (lf 2007219))) (node (node (lf 1237015) (lf 126452763508788) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665770) (lf 15435874356) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101288655) (lf 1022405086409916438) (lf 15101288655) (lf 15101288655)) (node (lf 1711436586065690684) (lf 120960238911568) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 10625756950164750401552) (lf 1135019265209892940) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 56630151012419) (lf 1144052852273938486) (lf 56630151012419) (lf 56630151012419)) (node (lf 131407143297191) (lf 1022418282294476848) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277083) (lf 990899680899006496) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597603) (lf 3473751) (lf 8560226102284798001212) (lf 1597603)) (node (lf 26941055131661) (lf 1008918473160097820) (lf 26941055131661) (lf 26941055131661)) (node (lf 12322920481182758551622) (lf 138554572243056) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 17114718439) (lf 140747421614092) (lf 17114718439) (lf 17114718439))) (node (node (lf 918828891648401540) (lf 3489890309) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 91882494582086001678942224) (lf 8264979110216524578862) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14564384967) (lf 1022408384273760268) (lf 14564384967) (lf 14564384967)) (node (lf 7852564565) (lf 738678309751390240) (lf 7852564565) (lf 7852564565))) (node (node (lf 5973155865) (lf 1135009369605242938) (lf 5973155865) (lf 5973155865)) (node (lf 1548349) (lf 1008926169741606964) (lf 1548349) (lf 1548349)) (node (lf 1761487) (lf 1022420479841370138) (lf 1761487) (lf 1761487)) (node (lf 14093884496544902529086) (lf 1153018271696814102) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 55528894341157) (lf 138547391594580) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973286983) (lf 8855364999165921312826) (lf 5973286983) (lf 5973286983)) (node (lf 16175145191) (lf 124809335210040) (lf 16175145191) (lf 16175145191)) (node (lf 3260711) (lf 8560081973902582349860) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1368199) (lf 3490145) (lf 990910678565584966) (lf 1368199)) (node (lf 103915460059277) (lf 1035945568885194780) (lf 103915460059277) (lf 103915460059277)) (node (lf 1712209) (lf 9371927887421373104206) (lf 1712209) (lf 1712209)) (node (lf 141303419363537) (lf 1153024868095590412) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 3288473613) (lf 139647037456412) (lf 3288473613) (lf 3288473613)) (node (lf 1466419) (lf 8855364992568851546158) (lf 1466419) (lf 1466419)) (node (lf 12691760790363645214744) (lf 1022407284896333838) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17249001705) (lf 1044925283436396580) (lf 17249001705) (lf 17249001705))) (node (node (lf 10404368996933625331722) (lf 14630821978) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 138551150198956) (lf 1080966172666970166) (lf 138551150198956) (lf 138551150198956)) (node (lf 15101272225) (lf 1022425977802244128) (lf 15101272225) (lf 15101272225)) (node (lf 3162371) (lf 1153009475872096282) (lf 3162371) (lf 3162371))) (node (node (lf 88859811120685952419553286) (lf 1144040758115811430) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15638077641) (lf 123158993305676) (lf 15638077641) (lf 15638077641)) (node (lf 109412288176133264657432618) (lf 124809335259198) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3473717) (lf 990893084231794726) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1253521) (lf 3457387) (lf 1253521) (lf 1253521)) (node (lf 1433647) (lf 1080958476085526572) (lf 1433647) (lf 1433647)) (node (lf 132505178595473) (lf 1144046255204073556) (lf 132505178595473) (lf 132505178595473)) (node (lf 9445818463007429755056) (lf 7305586271203111387150) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1204243) (lf 963865986829303854) (lf 1204243) (lf 1204243)) (node (lf 11363716799950966136868) (lf 9372080992216517935150) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14832853147) (lf 124806382125104) (lf 14832853147) (lf 14832853147)) (node (lf 1153056760913395896) (lf 140749837598776) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 12819112079) (lf 16107044871) (lf 12819112079) (lf 12819112079)) (node (lf 14161584323) (lf 1035941170838618166) (lf 14161584323) (lf 14161584323)) (node (lf 843875) (lf 1044959919126413348) (lf 843875) (lf 843875)) (node (lf 3195149) (lf 6493992592248802672672) (lf 3195149) (lf 3195149))) (node (node (lf 7046832169) (lf 3624304668) (lf 7046832169) (lf 7046832169)) (node (lf 13893197963) (lf 14630469716) (lf 13893197963) (lf 13893197963)) (node (lf 1941613) (lf 140754334302278) (lf 1941613) (lf 1941613)) (node (lf 3350935) (lf 7305757426680649449520) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3457359) (lf 7674701319752812838968) (lf 1138821)) (node (lf 11745468587) (lf 13690830876) (lf 11745468587) (lf 11745468587)) (node (lf 130306155323533) (lf 15033204832) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584211023) (lf 7674485122781442850828) (lf 7584211023) (lf 7584211023))) (node (node (lf 7453250302387237781643) (lf 3441021) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015105872015) (lf 8265123224305089069100) (lf 105015105872015) (lf 105015105872015)) (node (lf 12544308436063486623812) (lf 9298194964217533874272) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2023603) (lf 828744804740825110) (lf 2023603) (lf 2023603))) (node (node (lf 10256777027746147745798) (lf 113258757996598) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 94905178124557991190806554) (lf 927853678659469364) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 17114603735) (lf 1022424877619511318) (lf 17114603735) (lf 17114603735)) (node (lf 141304224653533) (lf 127558113984616) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1335331) (lf 981897977390645326) (lf 1335331) (lf 1335331)) (node (lf 98531217821732469624815622) (lf 117660227125306) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870067985174806694) (lf 1022431476434206768) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178785) (lf 1153030366995988512) (lf 3178785) (lf 3178785)))) (node (node (node (lf 303109) (lf 3277145) (lf 1044956072446328892) (lf 303109)) (node (lf 33538124849165) (lf 1144026463994478620) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027448523) (lf 9371873843126332932172) (lf 14027448523) (lf 14027448523)) (node (lf 17114718383) (lf 7674566187574735667212) (lf 17114718383) (lf 17114718383))) (node (node (lf 9961593089371192508422) (lf 102258473926661) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 97318524526761) (lf 117659421818926) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430134471) (lf 1022424876948422668) (lf 14430134471) (lf 14430134471)) (node (lf 2023543) (lf 855771900063236128) (lf 2023543) (lf 2023543))) (node (node (lf 10805780629) (lf 13825064965) (lf 10805780629) (lf 10805780629)) (node (lf 33539064438813) (lf 123152013983796) (lf 33539064438813) (lf 33539064438813)) (node (lf 1843297) (lf 1022431474957811738) (lf 1843297) (lf 1843297)) (node (lf 17249067247) (lf 7674692293861860409366) (lf 17249067247) (lf 17249067247))) (node (node (lf 774711505958748292) (lf 1035947769988956250) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 7047028805) (lf 8043744288718243676218) (lf 7047028805) (lf 7047028805)) (node (lf 16175145129) (lf 1022424880169648188) (lf 16175145129) (lf 16175145129)) (node (lf 3457325) (lf 1153022670682914852) (lf 3457325) (lf 3457325)))) (node (node (node (lf 335889) (lf 3424613) (lf 1044956073788506192) (lf 335889)) (node (lf 130304812916909) (lf 1080987063388209180) (lf 130304812916909) (lf 130304812916909)) (node (lf 62128917192783) (lf 9298167932724164952142) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303419347153) (lf 990906276626694156) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 5436219409) (lf 11543830572) (lf 5436219409) (lf 5436219409)) (node (lf 3557187603) (lf 8265105211006091182126) (lf 3557187603) (lf 3557187603)) (node (lf 14564384921) (lf 1022420479036063758) (lf 14564384921) (lf 14564384921)) (node (lf 16577667257) (lf 120957420339238) (lf 16577667257) (lf 16577667257))) (node (node (lf 14698111115) (lf 15033475168) (lf 14698111115) (lf 14698111115)) (node (lf 69823216705591) (lf 688182) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709890961617) (lf 1044959918857977888) (lf 123709890961617) (lf 123709890961617)) (node (lf 3416479) (lf 1153018271965249562) (lf 3416479) (lf 3416479))) (node (node (lf 1035920284480454790) (lf 1144052852877934716) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5302231115) (lf 138552156323916) (lf 5302231115) (lf 5302231115)) (node (lf 1941707) (lf 1022425980218163268) (lf 1941707) (lf 1941707)) (node (lf 3522871) (lf 7674701309857208188966) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1646745) (lf 3375473) (lf 1646745) (lf 1646745)) (node (lf 34637904994319) (lf 8855274919476792344620) (lf 34637904994319) (lf 34637904994319)) (node (lf 8855446076609906966728) (lf 9371927891819419615318) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 958515) (lf 990879888481452046) (lf 958515) (lf 958515))) (node (node (lf 12013707411) (lf 1144009971319816197) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 123151745204276) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698504347) (lf 124807321649214) (lf 14698504347) (lf 14698504347)) (node (lf 2056315) (lf 972880883537870908) (lf 2056315) (lf 2056315))) (node (node (lf 1269911) (lf 16912539772) (lf 1269911) (lf 1269911)) (node (lf 1613893) (lf 1008923970718318646) (lf 1613893) (lf 1613893)) (node (lf 57731139018789) (lf 1022418281623388198) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244303) (lf 6936768493214165762080) (lf 3244303) (lf 3244303))) (node (node (lf 12416524455) (lf 123151745187868) (lf 12416524455) (lf 12416524455)) (node (lf 1679437) (lf 16107044948) (lf 1679437) (lf 1679437)) (node (lf 7584194605) (lf 1044959922079203408) (lf 7584194605) (lf 7584194605)) (node (lf 3293509) (lf 8560136023695180660784) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138823) (lf 3375445) (lf 7231979464182001549372) (lf 1138823)) (node (lf 11745452195) (lf 14630469660) (lf 11745452195) (lf 11745452195)) (node (lf 8117504253868195217548) (lf 139653010145376) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449927727) (lf 738671712144752652) (lf 7449927727) (lf 7449927727))) (node (node (lf 81000833945388945089052676) (lf 3359103) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8781505959783715651750) (lf 1144009971319865390) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1531287650886656068) (lf 1144040757645852772) (lf 1531287650886656068) (lf 1531287650886656068)) (node (lf 1859795) (lf 140747555897366) (lf 1859795) (lf 1859795))) (node (node (lf 14429642899) (lf 139647037456438) (lf 14429642899) (lf 14429642899)) (node (lf 103916399648939) (lf 1135020364117164084) (lf 103916399648939) (lf 103916399648939)) (node (lf 2089185) (lf 124809334931478) (lf 2089185) (lf 2089185)) (node (lf 139104127525053) (lf 7305631311597431685142) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12013838499) (lf 1080977169327194190) (lf 12013838499) (lf 12013838499)) (node (lf 7896134315035445444742) (lf 126456320278586) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 57731273498665) (lf 140749300326448) (lf 57731273498665) (lf 57731273498665)) (node (lf 3326241) (lf 1044956070567280672) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1351813) (lf 3440987) (lf 990900782826569796) (lf 1351813)) (node (lf 90673421184014633310388236) (lf 1035941170838618140) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14027448463) (lf 9298167931624653324364) (lf 14027448463) (lf 14027448463)) (node (lf 62129856716849) (lf 1153011673955860492) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 13892968591) (lf 1105948) (lf 13892968591) (lf 13892968591)) (node (lf 132503030833321) (lf 126455514972206) (lf 132503030833321) (lf 132503030833321)) (node (lf 9076770979996205891734) (lf 124809334849548) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986798679) (lf 1044923084413141024) (lf 7986798679) (lf 7986798679))) (node (node (lf 14563942553) (lf 1089620) (lf 14563942553) (lf 14563942553)) (node (lf 68723570810925) (lf 139646433263668) (lf 68723570810925) (lf 68723570810925)) (node (lf 193520556769312) (lf 140752723329050) (lf 193520556769312) (lf 193520556769312)) (node (lf 17249067261) (lf 990896381692985366) (lf 17249067261) (lf 17249067261))) (node (node (lf 94569275629700) (lf 123154362826848) (lf 94569275629700) (lf 94569275629700)) (node (lf 13490512069) (lf 1008908577824047162) (lf 13490512069) (lf 13490512069)) (node (lf 893003) (lf 1022435875286089788) (lf 893003) (lf 893003)) (node (lf 3522863) (lf 7674728330355460833316) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1187975) (lf 3424615) (lf 140753059414120) (lf 1187975)) (node (lf 130303739076749) (lf 138546787418140) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192721) (lf 1008923970718318676) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303419314353) (lf 140752253452300) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14026940559) (lf 981879285692973100) (lf 14026940559) (lf 14026940559)) (node (lf 12550824099) (lf 9371927869829187059758) (lf 12550824099) (lf 12550824099)) (node (lf 1794139) (lf 124809334865934) (lf 1794139) (lf 1794139)) (node (lf 16443580633) (lf 972874286468104240) (lf 16443580633) (lf 16443580633))) (node (node (lf 33537319477275) (lf 1089636) (lf 33537319477275) (lf 33537319477275)) (node (lf 12819325103) (lf 819254) (lf 12819325103) (lf 12819325103)) (node (lf 123709890896033) (lf 1022413883442593828) (lf 123709890896033) (lf 123709890896033)) (node (lf 3547567) (lf 990895282449776666) (lf 3547567) (lf 3547567))) (node (node (lf 2751782949) (lf 1080958476085461020) (lf 2751782949) (lf 2751782949)) (node (lf 6107553867) (lf 119860592590926) (lf 6107553867) (lf 6107553867)) (node (lf 1958091) (lf 138003474841668) (lf 1958091) (lf 1958091)) (node (lf 3309881) (lf 140752253665318) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1006739467) (lf 3359091) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943850287122137102) (lf 117659287601196) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8855446076609906933904) (lf 1035945568885309526) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 811091) (lf 7674638246268285353998) (lf 811091) (lf 811091))) (node (node (lf 14161207443) (lf 1105972) (lf 14161207443) (lf 14161207443)) (node (lf 31339772813353) (lf 1144016568389681204) (lf 31339772813353) (lf 31339772813353)) (node (lf 139103053766861) (lf 114359142211664) (lf 139103053766861) (lf 139103053766861)) (node (lf 1007675) (lf 936853186030469182) (lf 1007675) (lf 1007675))) (node (node (lf 1237135) (lf 17046757502) (lf 1237135) (lf 1237135)) (node (lf 97926681079912863791333380) (lf 1144034160575987766) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076771388835266596) (lf 1022424878693253158) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162391) (lf 7969822190140798730272) (lf 3162391) (lf 3162391))) (node (node (lf 15637749925) (lf 139646432870428) (lf 15637749925) (lf 15637749925)) (node (lf 12248998395249496195084) (lf 123159664394326) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8389501005) (lf 124809335472216) (lf 8389501005) (lf 8389501005)) (node (lf 3227975) (lf 990899681972748336) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 155659) (lf 3440973) (lf 990910677089189936) (lf 155659)) (node (lf 3154485291) (lf 119852807667740) (lf 3154485291) (lf 3154485291)) (node (lf 114912724082829) (lf 139652339056726) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175177901) (lf 17181671523) (lf 16175177901) (lf 16175177901))) (node (node (lf 11476770955) (lf 3252619) (lf 11476770955) (lf 11476770955)) (node (lf 97318524477583) (lf 131952938975276) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107619411) (lf 9371954915616207143002) (lf 6107619411) (lf 6107619411)) (node (lf 2056437) (lf 990895281644470286) (lf 2056437) (lf 2056437))) (node (node (lf 83572884127876) (lf 123151745187847) (lf 83572884127876) (lf 83572884127876)) (node (lf 1531963) (lf 14630469684) (lf 1531963) (lf 1531963)) (node (lf 1135030266232520908) (lf 17181728916) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1711436586065756268) (lf 140750642905156) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 53328528777241) (lf 1008918475777507404) (lf 53328528777241) (lf 53328528777241)) (node (lf 112163609419908) (lf 126450683117622) (lf 112163609419908) (lf 112163609419908)) (node (lf 108203214782563297027211302) (lf 1044959919260631078) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3326231) (lf 990896382364074016) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597579) (lf 3539285) (lf 990900782289698876) (lf 1597579)) (node (lf 6862972516324592599178) (lf 16912449564) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1695823) (lf 131956831289446) (lf 1695823) (lf 1695823)) (node (lf 17114734831) (lf 936830095749414924) (lf 17114734831) (lf 17114734831))) (node (node (lf 918813498284261508) (lf 3506559) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1450033) (lf 1135002771930923054) (lf 1450033) (lf 1450033)) (node (lf 12618104419557713788998) (lf 1022401787203895308) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8389566565) (lf 936833394821169178) (lf 8389566565) (lf 8389566565))) (node (node (lf 5972893719) (lf 918836587491065914) (lf 5972893719) (lf 5972893719)) (node (lf 9224227824150619963546) (lf 139646433132596) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1794255) (lf 1022407285701640218) (lf 1794255) (lf 1794255)) (node (lf 9335178535360133824700) (lf 7674593214670058078230) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1351717) (lf 119855693643860) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 8265060181606887161914) (lf 1646665) (lf 1646665)) (node (lf 13282128667113555558440) (lf 1022424879901212728) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3162407) (lf 6936768495413189017636) (lf 3162407) (lf 3162407)))) (node (node (node (lf 581639) (lf 3375457) (lf 990910678431367236) (lf 581639)) (node (lf 97318390292621) (lf 131948912214044) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893165199) (lf 8855401038958056620110) (lf 13893165199) (lf 13893165199)) (node (lf 13577312605488510795824) (lf 990888684440387596) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3288473615) (lf 126452897726492) (lf 3288473615) (lf 3288473615)) (node (lf 1080961229026328720) (lf 8265060175009817395246) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 53332287348761) (lf 1022399588314824718) (lf 53332287348761) (lf 53332287348761)) (node (lf 2023639) (lf 882795696850763812) (lf 2023639) (lf 2023639))) (node (node (lf 50031738724379) (lf 14362001415) (lf 50031738724379) (lf 50031738724379)) (node (lf 138551150198956) (lf 927843783054671926) (lf 138551150198956) (lf 138551150198956)) (node (lf 15101304993) (lf 1022420480244023328) (lf 15101304993) (lf 15101304993)) (node (lf 17249050849) (lf 1044956069896192022) (lf 17249050849) (lf 17249050849))) (node (node (lf 88858040197222780681601030) (lf 139647037456484) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564270277) (lf 13690896460) (lf 14564270277) (lf 14564270277)) (node (lf 811083) (lf 140752723607612) (lf 811083) (lf 811083)) (node (lf 3309873) (lf 8560081975002093977638) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1253509) (lf 3342697) (lf 1253509) (lf 1253509)) (node (lf 8707709976289488486540) (lf 11543150636) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 132505178595533) (lf 1135030259721961556) (lf 132505178595533) (lf 132505178595533)) (node (lf 8892402629997261095088) (lf 140747421630478) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14027071633) (lf 11678031918) (lf 14027071633) (lf 14027071633)) (node (lf 93091568025198314593337380) (lf 8855473078959908634670) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12765696388194831515674) (lf 124805308383264) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 15638143161) (lf 972878684514615352) (lf 15638143161) (lf 15638143161))) (node (node (lf 1319067) (lf 15436144742) (lf 1319067) (lf 1319067)) (node (lf 4765294659) (lf 1008918473160097846) (lf 4765294659) (lf 4765294659)) (node (lf 141302345375905) (lf 1022431475628900388) (lf 141302345375905) (lf 141302345375905)) (node (lf 3260681) (lf 990910675612794906) (lf 3260681) (lf 3260681))) (node (node (lf 3825541157) (lf 981880382318559260) (lf 3825541157) (lf 3825541157)) (node (lf 13758980235) (lf 138552290541646) (lf 13758980235) (lf 13758980235)) (node (lf 2056363) (lf 124809335324742) (lf 2056363) (lf 2056363)) (node (lf 3506491) (lf 1153022671488221232) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 548883) (lf 3359055) (lf 7010609525898806263864) (lf 548883)) (node (lf 3154468875) (lf 139646432886812) (lf 3154468875) (lf 3154468875)) (node (lf 114912724033677) (lf 131956025983066) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 140754334580840) (lf 1957999) (lf 1957999))) (node (node (lf 13624270987) (lf 3375485) (lf 13624270987) (lf 13624270987)) (node (lf 131403519221903) (lf 8265069181109560524844) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698569923) (lf 9372026973210245202010) (lf 14698569923) (lf 14698569923)) (node (lf 2056439) (lf 990910674807488526) (lf 2056439) (lf 2056439))) (node (node (lf 47832447000599) (lf 139646432870405) (lf 47832447000599) (lf 47832447000599)) (node (lf 94905178124558541550665754) (lf 16107044916) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17114603739) (lf 1022407285433204758) (lf 17114603739) (lf 17114603739)) (node (lf 14020088513050675347516) (lf 140751448211536) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1297089471455625232) (lf 1144026464464650316) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 56630687948871) (lf 112162668904506) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870068535266394310) (lf 1022420481317765168) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3375389) (lf 1153029267484344352) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7158066364012550996100) (lf 3490135) (lf 1153035866433257532) (lf 7158066364012550996100)) (node (lf 33538393350181) (lf 112156897542172) (lf 33538393350181) (lf 33538393350181)) (node (lf 12322920481182758551566) (lf 139654083887216) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16040911055) (lf 990876589812301836) (lf 16040911055) (lf 16040911055))) (node (node (lf 1171471) (lf 8925904924) (lf 1171471) (lf 1171471)) (node (lf 11216124826914795126800) (lf 112161863598126) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16577667287) (lf 1022413881831981068) (lf 16577667287) (lf 16577667287)) (node (lf 7852564533) (lf 792721505279934496) (lf 7852564533) (lf 7852564533))) (node (node (lf 10268893333) (lf 1144016568860000314) (lf 10268893333) (lf 10268893333)) (node (lf 33539064504365) (lf 1080983764853276724) (lf 33539064504365) (lf 33539064504365)) (node (lf 2089175) (lf 1022421579353014298) (lf 2089175) (lf 2089175)) (node (lf 1720444884832141374) (lf 7674674279463350894614) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 88253503491431971867082756) (lf 139646903238740) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047028807) (lf 9371873833230728282170) (lf 7047028807) (lf 7047028807)) (node (lf 132506789404873) (lf 1044959920468590648) (lf 132506789404873) (lf 132506789404873)) (node (lf 3309863) (lf 1153018272636338212) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1630343) (lf 3514795) (lf 140752253927494) (lf 1630343)) (node (lf 103915728511141) (lf 1080981565829988380) (lf 103915728511141) (lf 103915728511141)) (node (lf 53331750412365) (lf 1008919572940324942) (lf 53331750412365) (lf 53331750412365)) (node (lf 141303419363505) (lf 990896381021896716) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 5435957261) (lf 11543085061) (lf 5435957261) (lf 5435957261)) (node (lf 3691421747) (lf 9371873826633658515502) (lf 3691421747) (lf 3691421747)) (node (lf 12691792317210438467608) (lf 1022408384407977998) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17249001689) (lf 140748495421476) (lf 17249001689) (lf 17249001689))) (node (node (lf 12550627475) (lf 14630469639) (lf 12550627475) (lf 12550627475)) (node (lf 16912982188) (lf 1135009369000722486) (lf 16912982188) (lf 16912982188)) (node (lf 17248821457) (lf 1022431475360464928) (lf 17248821457) (lf 17248821457)) (node (lf 3195139) (lf 990883187821690906) (lf 3195139) (lf 3195139))) (node (node (lf 127005338427555) (lf 1144040758250029158) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638143177) (lf 13691027532) (lf 15638143177) (lf 15638143177)) (node (lf 1958125) (lf 1044959920871243838) (lf 1958125) (lf 1958125)) (node (lf 3506485) (lf 8560118003799113007142) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1384593) (lf 3506539) (lf 1384593) (lf 1384593)) (node (lf 26941189349391) (lf 11543167020) (lf 26941189349391) (lf 26941189349391)) (node (lf 132505178579145) (lf 8265123247394833252438) (lf 132505178579145) (lf 132505178579145)) (node (lf 974965) (lf 990876589946519566) (lf 974965) (lf 974965))) (node (node (lf 1812127763) (lf 981880385204600878) (lf 1812127763) (lf 1812127763)) (node (lf 34638441930791) (lf 102258474139700) (lf 34638441930791) (lf 34638441930791)) (node (lf 121510733439131) (lf 124806918996024) (lf 121510733439131) (lf 121510733439131)) (node (lf 1108019664322756792) (lf 855787293226025020) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 1319055) (lf 16107233392) (lf 1319055) (lf 1319055)) (node (lf 13624729795) (lf 1135020364117164086) (lf 13624729795) (lf 13624729795)) (node (lf 1892579) (lf 140752723410980) (lf 1892579) (lf 1892579)) (node (lf 3244301) (lf 6789140497428692369440) (lf 3244301) (lf 3244301))) (node (node (lf 7046897705) (lf 426012) (lf 7046897705) (lf 7046897705)) (node (lf 14698504387) (lf 15033172052) (lf 14698504387) (lf 14698504387)) (node (lf 7584194661) (lf 1022435876628267088) (lf 7584194661) (lf 7584194661)) (node (lf 3547567) (lf 7674692308155511570480) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3178833) (lf 990896383974686776) (lf 1204357)) (node (lf 11611234467) (lf 13825064988) (lf 11611234467) (lf 11611234467)) (node (lf 121509793800333) (lf 126458870415456) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584210991) (lf 990869992742436876) (lf 7584210991) (lf 7584210991))) (node (node (lf 1155085) (lf 3473789) (lf 1155085) (lf 1155085)) (node (lf 131403384938639) (lf 8486511174787770613804) (lf 131403384938639) (lf 131403384938639)) (node (lf 1531272257522516036) (lf 9371981940512506298464) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2056419) (lf 846759203250339862) (lf 2056419) (lf 2056419))) (node (node (lf 10256777044238889312262) (lf 119855827861558) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 105016045559987) (lf 981896874993221684) (lf 105016045559987) (lf 105016045559987)) (node (lf 1843415) (lf 1022425977131155478) (lf 1843415) (lf 1843415)) (node (lf 141304224653501) (lf 17181671572) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 2617548835) (lf 113258758176846) (lf 2617548835) (lf 2617548835)) (node (lf 127007486173379) (lf 119859250413626) (lf 127007486173379) (lf 127007486173379)) (node (lf 1908841) (lf 1022435874480783408) (lf 1908841) (lf 1908841)) (node (lf 3211553) (lf 990906277968871456) (lf 3211553) (lf 3211553)))) (node (node (node (lf 565253) (lf 3342681) (lf 140752253845564) (lf 565253)) (node (lf 59927477723173) (lf 963883575726948380) (lf 59927477723173) (lf 59927477723173)) (node (lf 14027448519) (lf 8486466156383682871372) (lf 14027448519) (lf 14027448519)) (node (lf 16040714415) (lf 990879888347234316) (lf 16040714415) (lf 16040714415))) (node (node (lf 9961593105863934074886) (lf 229381) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 97318524526737) (lf 119858445107246) (lf 97318524526737) (lf 97318524526737)) (node (lf 14430134423) (lf 1022425976460066828) (lf 14430134423) (lf 14430134423)) (node (lf 8523800679) (lf 936836693356052512) (lf 8523800679) (lf 8523800679))) (node (node (lf 12416393365) (lf 13825515598) (lf 12416393365) (lf 12416393365)) (node (lf 68723570860077) (lf 1035951066443415604) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332287299617) (lf 1022435873004388378) (lf 53332287299617) (lf 53332287299617)) (node (lf 17249067199) (lf 990895282181341206) (lf 17249067199) (lf 17249067199))) (node (node (lf 774711505958748292) (lf 1080983766262743130) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 5973352521) (lf 8855401027962940342330) (lf 5973352521) (lf 5973352521)) (node (lf 1080992019110232232) (lf 1022425979681292348) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3522861) (lf 7674692301558441803812) (lf 3522861) (lf 3522861)))) (node (node (node (lf 598033) (lf 3457381) (lf 140752254009424) (lf 598033)) (node (lf 130304007577741) (lf 1135030259721961500) (lf 130304007577741) (lf 130304007577741)) (node (lf 62127843434513) (lf 9371954909019137376334) (lf 62127843434513) (lf 62127843434513)) (node (lf 141303419347121) (lf 1153035863212032012) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 9731956877) (lf 918828890909671468) (lf 9731956877) (lf 9731956877)) (node (lf 3959873587) (lf 9371909855430677545006) (lf 3959873587) (lf 3959873587)) (node (lf 15101272265) (lf 1022424877082640398) (lf 15101272265) (lf 15101272265)) (node (lf 17248985321) (lf 140748629639206) (lf 17248985321) (lf 17248985321))) (node (node (lf 14698373275) (lf 15033171975) (lf 14698373275) (lf 14698373275)) (node (lf 69823216705583) (lf 14362001462) (lf 69823216705583) (lf 69823216705583)) (node (lf 141302345474265) (lf 140752723378208) (lf 141302345474265) (lf 141302345474265)) (node (lf 3449251) (lf 990893083426488346) (lf 3449251) (lf 3449251))) (node (node (lf 1035923583082487942) (lf 94561490010140) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5167996995) (lf 139651667968076) (lf 5167996995) (lf 5167996995)) (node (lf 1941675) (lf 1022431477776384068) (lf 1941675) (lf 1941675)) (node (lf 3178809) (lf 990896382766727206) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1646761) (lf 3408241) (lf 1646761) (lf 1646761)) (node (lf 34637770743823) (lf 112161729380396) (lf 34637770743823) (lf 34637770743823)) (node (lf 8265082710607389065360) (lf 8486511197877514797142) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 974947) (lf 1153009475066789902) (lf 974947) (lf 974947))) (node (node (lf 14161191059) (lf 1144009971790233646) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 12482723892) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224362949183415074970) (lf 124807724302404) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1024123) (lf 120958896734268) (lf 1024123) (lf 1024123))) (node (node (lf 1269903) (lf 17046683653) (lf 1269903) (lf 1269903)) (node (lf 55531042054213) (lf 1035945568885194806) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678076773038304280644) (lf 1022420480646676518) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260687) (lf 7674638256163890004000) (lf 3260687) (lf 3260687))) (node (node (lf 15637749927) (lf 6711312412) (lf 15637749927) (lf 15637749927)) (node (lf 42336231399437) (lf 16912449620) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389501029) (lf 140752723771472) (lf 8389501029) (lf 8389501029)) (node (lf 3342661) (lf 1153024870511509552) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204359) (lf 3391829) (lf 7305766440476973973564) (lf 1204359)) (node (lf 12550791339) (lf 15033171996) (lf 12550791339) (lf 12550791339)) (node (lf 8707800064226900869260) (lf 15435874404) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735119) (lf 792714907673296908) (lf 8523735119) (lf 8523735119))) (node (node (lf 81000834017446539126980612) (lf 3383707) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8781442908838841073806) (lf 11677384750) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1761367) (lf 124805710831654) (lf 1761367) (lf 1761367)) (node (lf 1859763) (lf 720660612706992154) (lf 1859763) (lf 1859763))) (node (node (lf 963853893275631750) (lf 12482723845) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 103916399648923) (lf 1144027563506122804) (lf 103916399648923) (lf 103916399648923)) (node (lf 14698602703) (lf 1044959918186889238) (lf 14698602703) (lf 14698602703)) (node (lf 9445872513900345131228) (lf 990879889018322966) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 11476983971) (lf 1135020364721520718) (lf 11476983971) (lf 11476983971)) (node (lf 8486430125394151096454) (lf 131953878499386) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454243913) (lf 140752723509296) (lf 62129454243913) (lf 62129454243913)) (node (lf 3522851) (lf 140752253616160) (lf 3522851) (lf 3522851)))) (node (node (node (lf 1613957) (lf 3473755) (lf 8560181070686570725444) (lf 1613957)) (node (lf 90673421238059478307651596) (lf 1080977167783411740) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 131405666967695) (lf 9371954907919625748556) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129722695761) (lf 6936723446222775697420) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7600842263877932630150) (lf 112159246352412) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 132503030833297) (lf 131953073193006) (lf 132503030833297) (lf 132503030833297)) (node (lf 1777753) (lf 1044959917515800588) (lf 1777753) (lf 1777753)) (node (lf 7986798647) (lf 140748226986016) (lf 7986798647) (lf 7986798647))) (node (node (lf 14564139161) (lf 688135) (lf 14564139161) (lf 14564139161)) (node (lf 68723570810909) (lf 1135033558256894004) (lf 68723570810909) (lf 68723570810909)) (node (lf 193520556703776) (lf 1022407286104293408) (lf 193520556703776) (lf 193520556703776)) (node (lf 141304359002353) (lf 990899680227917846) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1368103) (lf 1035951068658057312) (lf 1368103) (lf 1368103)) (node (lf 14027399367) (lf 9298167921729048674362) (lf 14027399367) (lf 14027399367)) (node (lf 892971) (lf 120958896332860) (lf 892971) (lf 892971)) (node (lf 3178801) (lf 1153029267752779812) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1253511) (lf 3457383) (lf 1253511) (lf 1253511)) (node (lf 130304812884109) (lf 1135033558256893980) (lf 130304812884109) (lf 130304812884109)) (node (lf 101553310987325458780586000) (lf 1080981565829988436) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132506789224625) (lf 747678911533727758) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10805715085) (lf 1135001673023848492) (lf 10805715085) (lf 10805715085)) (node (lf 12550824083) (lf 8486511175887282241582) (lf 12550824083) (lf 12550824083)) (node (lf 1558312547387064394) (lf 1044959917650018318) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 16443449529) (lf 120958091427888) (lf 16443449529) (lf 16443449529))) (node (node (lf 33537051025421) (lf 819207) (lf 33537051025421) (lf 33537051025421)) (node (lf 140200551866543) (lf 15435874358) (lf 140200551866543) (lf 140200551866543)) (node (lf 141302345474209) (lf 1022418281489170468) (lf 141302345474209) (lf 141302345474209)) (node (lf 3383707) (lf 1153024869035114522) (lf 3383707) (lf 3383707))) (node (node (lf 3288670247) (lf 11677319196) (lf 3288670247) (lf 3288670247)) (node (lf 6107521091) (lf 123159127523406) (lf 6107521091) (lf 6107521091)) (node (lf 1958059) (lf 1044959921273897028) (lf 1958059) (lf 1958059)) (node (lf 3359035) (lf 1153049059096592422) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1812045835) (lf 3391859) (lf 1812045835) (lf 1812045835)) (node (lf 91277957943849737030778894) (lf 119858310889516) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8855446076609772716176) (lf 9372081014206750490710) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 811059) (lf 990888684574605326) (lf 811059) (lf 811059))) (node (node (lf 12013756563) (lf 112159112134708) (lf 12013756563) (lf 12013756563)) (node (lf 31339772813337) (lf 13690830900) (lf 31339772813337) (lf 31339772813337)) (node (lf 139103322218701) (lf 124808529608784) (lf 139103322218701) (lf 139103322218701)) (node (lf 2072827) (lf 972881983049498686) (lf 2072827) (lf 2072827))) (node (node (lf 1564823) (lf 927853682350473292) (lf 1564823) (lf 1564823)) (node (lf 918844288368394372) (lf 1035951066443415606) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892455) (lf 1022425978204897318) (lf 1892455) (lf 1892455)) (node (lf 3211543) (lf 990893083829141536) (lf 3211543) (lf 3211543))) (node (node (lf 12416589993) (lf 102258474139676) (lf 12416589993) (lf 12416589993)) (node (lf 12249124497688531386380) (lf 14362116182) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8389500973) (lf 1044959922616074328) (lf 8389500973) (lf 8389500973)) (node (lf 3260743) (lf 1153029268558086192) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 286731) (lf 3457357) (lf 1153040263674527792) (lf 286731)) (node (lf 3959791659) (lf 123151745204252) (lf 3959791659) (lf 3959791659)) (node (lf 121509793849541) (lf 123159932829786) (lf 121509793849541) (lf 121509793849541)) (node (lf 16980484301) (lf 17181728988) (lf 16980484301) (lf 16980484301))) (node (node (lf 13624254603) (lf 3449251) (lf 13624254603) (lf 13624254603)) (node (lf 131403519221927) (lf 138550008840236) (lf 131403519221927) (lf 131403519221927)) (node (lf 14698602707) (lf 1035947767908565082) (lf 14698602707) (lf 14698602707)) (node (lf 2007267) (lf 990896381156114446) (lf 2007267) (lf 2007267))) (node (node (lf 10000416900) (lf 8926298164) (lf 10000416900) (lf 10000416900)) (node (lf 34638710399019) (lf 15033172020) (lf 34638710399019) (lf 34638710399019)) (node (lf 138553297944780) (lf 17181925524) (lf 138553297944780) (lf 138553297944780)) (node (lf 14020088513050675347516) (lf 120959567822918) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 53328528777233) (lf 1035940073407561804) (lf 53328528777233) (lf 53328528777233)) (node (lf 1630279) (lf 1135033558256894006) (lf 1630279) (lf 1630279)) (node (lf 131407277777095) (lf 140752723427366) (lf 131407277777095) (lf 131407277777095)) (node (lf 3195163) (lf 7305793446681575456800) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335443) (lf 3408215) (lf 1153030368875036732) (lf 1335443)) (node (lf 1417261) (lf 17046683676) (lf 1417261) (lf 1417261)) (node (lf 44535523106831) (lf 138553901154406) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175194319) (lf 120956212314124) (lf 16175194319) (lf 16175194319))) (node (node (lf 7527046280383705464964) (lf 3539327) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62125695688749) (lf 102266258800686) (lf 62125695688749) (lf 62125695688749)) (node (lf 12618104419007622332438) (lf 1022405085738827788) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389566549) (lf 120956615032858) (lf 8389566549) (lf 8389566549))) (node (node (lf 3825475609) (lf 102263507550266) (lf 3825475609) (lf 3825475609)) (node (lf 9224218816401005428890) (lf 1135024762163740724) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2089179) (lf 1022408385213284378) (lf 2089179) (lf 2089179)) (node (lf 2089087) (lf 990883187553255446) (lf 2089087) (lf 2089087))) (node (node (lf 55528894275619) (lf 126452763508820) (lf 55528894275619) (lf 55528894275619)) (node (lf 4899528773) (lf 9371864826031473524794) (lf 4899528773) (lf 4899528773)) (node (lf 13282160193960348811304) (lf 1022431476971077688) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3211559) (lf 7231916400593078714404) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1171591) (lf 3408225) (lf 8560262135479863541828) (lf 1171591)) (node (lf 103915460059301) (lf 139646433132572) (lf 103915460059301) (lf 103915460059301)) (node (lf 16040714383) (lf 9371909873022863589454) (lf 16040714383) (lf 16040714383)) (node (lf 141303419363561) (lf 1153018271025725452) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 5435957263) (lf 138547525812252) (lf 5435957263) (lf 5435957263)) (node (lf 1080961229026295952) (lf 9371864819434403758126) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 53332287332425) (lf 1022401787338113038) (lf 53332287332425) (lf 53332287332425)) (node (lf 17114783975) (lf 936838892379308068) (lf 17114783975) (lf 17114783975))) (node (node (lf 50031738707979) (lf 14362402902) (lf 50031738707979) (lf 50031738707979)) (node (lf 16912982202) (lf 963872580610506806) (lf 16912982202) (lf 16912982202)) (node (lf 15101272273) (lf 1022421579755667488) (lf 15101272273) (lf 15101272273)) (node (lf 17248952545) (lf 140752253534230) (lf 17248952545) (lf 17248952545))) (node (node (lf 88859811084653856798556166) (lf 1135033558861054054) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012101) (lf 117661435084876) (lf 15638012101) (lf 15638012101)) (node (lf 811051) (lf 140754334220348) (lf 811051) (lf 811051)) (node (lf 3375413) (lf 1153018272770555942) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1384581) (lf 3359083) (lf 1384581) (lf 1384581)) (node (lf 8707709974640019669132) (lf 963864884029063212) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912858316945) (lf 1144037459110920276) (lf 114912858316945) (lf 114912858316945)) (node (lf 9445818464107209818288) (lf 5903633721598635327502) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14027202705) (lf 11678048302) (lf 14027202705) (lf 14027202705)) (node (lf 11363716799950966136882) (lf 9298194936729743179822) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14832853203) (lf 124805576818724) (lf 14832853203) (lf 14832853203)) (node (lf 1153056760913527000) (lf 120958628298808) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 12819112087) (lf 16107044869) (lf 12819112087) (lf 12819112087)) (node (lf 5570617411) (lf 963883575726948406) (lf 5570617411) (lf 5570617411)) (node (lf 1859683) (lf 1022435873675477028) (lf 1859683) (lf 1859683)) (node (lf 3293449) (lf 1153040262198132762) (lf 3293449) (lf 3293449))) (node (node (lf 7046766629) (lf 1008901980485435420) (lf 7046766629) (lf 7046766629)) (node (lf 13893198019) (lf 139651802185806) (lf 13893198019) (lf 13893198019)) (node (lf 1663147) (lf 1044959921408114758) (lf 1663147) (lf 1663147)) (node (lf 3522875) (lf 7010609521500759752752) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548899) (lf 3408207) (lf 7674692312553558081592) (lf 548899)) (node (lf 3959775267) (lf 12482723868) (lf 3959775267) (lf 3959775267)) (node (lf 130306960662733) (lf 138553095848026) (lf 130306960662733) (lf 130306960662733)) (node (lf 7584211047) (lf 5903597691702104670220) (lf 7584211047) (lf 7584211047))) (node (node (lf 11476885643) (lf 3391869) (lf 11476885643) (lf 11476885643)) (node (lf 105015105904807) (lf 8265105209906579554348) (lf 105015105904807) (lf 105015105904807)) (node (lf 14698569875) (lf 9372081016405773746266) (lf 14698569875) (lf 14698569875)) (node (lf 2023651) (lf 140752253468686) (lf 2023651) (lf 2023651))) (node (node (lf 47832446984211) (lf 1089590) (lf 47832446984211) (lf 47832446984211)) (node (lf 94905178124558541550600218) (lf 16912449588) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843419) (lf 1022408384944848918) (lf 1843419) (lf 1843419)) (node (lf 141304224719069) (lf 120960775782488) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10625756950164750401552) (lf 113258623828046) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 98530627489893313900199942) (lf 113262180548666) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266394278) (lf 1130506872374657072) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440925) (lf 7674737335355692335136) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1089541) (lf 3178841) (lf 990910677894496316) (lf 1089541)) (node (lf 26941055082509) (lf 1035940071326973980) (lf 26941055082509) (lf 26941055082509)) (node (lf 12322920480632667160590) (lf 139654889193596) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16040911023) (lf 1153006176397639692) (lf 16040911023) (lf 16040911023))) (node (node (lf 43433863553039) (lf 3489890311) (lf 43433863553039) (lf 43433863553039)) (node (lf 11216124826914795094032) (lf 113261375242286) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14564384919) (lf 1022418279878557708) (lf 14564384919) (lf 14564384919)) (node (lf 7852433461) (lf 828750302298964000) (lf 7852433461) (lf 7852433461))) (node (node (lf 12416393367) (lf 13690830853) (lf 12416393367) (lf 12416393367)) (node (lf 33539064504349) (lf 1135026961187029044) (lf 33539064504349) (lf 33539064504349)) (node (lf 2089167) (lf 1022424877887946778) (lf 2089167) (lf 2089167)) (node (lf 1720444884832075838) (lf 990893083158052886) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 88255274378863047984037892) (lf 1135024762902249558) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436416069) (lf 1008908577555513402) (lf 5436416069) (lf 5436416069)) (node (lf 15638257865) (lf 140754334187576) (lf 15638257865) (lf 15638257865)) (node (lf 3375405) (lf 990893084097576996) (lf 3375405) (lf 3375405)))) (node (node (node (lf 139271) (lf 3375461) (lf 8560262142076933308496) (lf 139271)) (node (lf 97318390243469) (lf 123152013983772) (lf 97318390243469) (lf 97318390243469)) (node (lf 62127843434573) (lf 8486511193479468286030) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507191877809) (lf 990899679556829196) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3288604689) (lf 11543814188) (lf 3288604689) (lf 3288604689)) (node (lf 3959857203) (lf 1144009971320127534) (lf 3959857203) (lf 3959857203)) (node (lf 15101272279) (lf 1022413881966198798) (lf 15101272279) (lf 15101272279)) (node (lf 17249001657) (lf 846767999343362086) (lf 17249001657) (lf 17249001657))) (node (node (lf 14698111123) (lf 14630838362) (lf 14698111123) (lf 14698111123)) (node (lf 1564735) (lf 13690830902) (lf 1564735) (lf 1564735)) (node (lf 15101206689) (lf 1022435873407041568) (lf 15101206689) (lf 15101206689)) (node (lf 3260675) (lf 6936768489915630878746) (lf 3260675) (lf 3260675))) (node (node (lf 783718705347707014) (lf 1144046255673950320) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8560262142083443769540) (lf 126457528238156) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1941731) (lf 140752723623998) (lf 1941731) (lf 1941731)) (node (lf 3522869) (lf 7010609516003201613862) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1646737) (lf 3539307) (lf 1646737) (lf 1646737)) (node (lf 34637904994343) (lf 102266124582956) (lf 34637904994343) (lf 34637904994343)) (node (lf 132505178579089) (lf 8855419057754612645974) (lf 132505178579089) (lf 132505178579089)) (node (lf 958563) (lf 6493974567954688507918) (lf 958563) (lf 958563))) (node (node (lf 10134659219) (lf 1135002772535476270) (lf 10134659219) (lf 10134659219)) (node (lf 34638441930775) (lf 442420) (lf 34638441930775) (lf 34638441930775)) (node (lf 14698569931) (lf 103364025933884) (lf 14698569931) (lf 14698569931)) (node (lf 1153056760108089528) (lf 891816090245054524) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 1564833) (lf 16912449541) (lf 1564833) (lf 1564833)) (node (lf 14161633475) (lf 131948912214070) (lf 14161633475) (lf 14161633475)) (node (lf 1859779) (lf 140754334023716) (lf 1859779) (lf 1859779)) (node (lf 3162383) (lf 990883188224344096) (lf 3162383) (lf 3162383))) (node (node (lf 11342766245) (lf 112155286732828) (lf 11342766245) (lf 11342766245)) (node (lf 14698504331) (lf 819284) (lf 14698504331) (lf 14698504331)) (node (lf 8389533805) (lf 120960238510160) (lf 8389533805) (lf 8389533805)) (node (lf 3178821) (lf 7969840213335401267248) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335429) (lf 3244369) (lf 990906279579484216) (lf 1335429)) (node (lf 12550774955) (lf 688156) (lf 12550774955) (lf 12550774955)) (node (lf 130306960629901) (lf 131956428636256) (lf 130306960629901) (lf 130306960629901)) (node (lf 8523735143) (lf 693635715870965772) (lf 8523735143) (lf 8523735143))) (node (node (lf 42334217805837) (lf 3506557) (lf 42334217805837) (lf 42334217805837)) (node (lf 131404458745999) (lf 9298167914032467279916) (lf 131404458745999) (lf 131404458745999)) (node (lf 1531287650886656082) (lf 9372081019704308629600) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 2056403) (lf 972859992816943126) (lf 2056403) (lf 2056403))) (node (node (lf 118207768879251) (lf 138547525812278) (lf 118207768879251) (lf 118207768879251)) (node (lf 105016045559979) (lf 1008918473160097844) (lf 105016045559979) (lf 105016045559979)) (node (lf 17114603727) (lf 1022431474689376278) (lf 17114603727) (lf 17114603727)) (node (lf 141304224522429) (lf 140753058824296) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 87650737709102135901454371) (lf 1035941173053407310) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 127008023044291) (lf 123157785346106) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454243941) (lf 124809335144496) (lf 62129454243941) (lf 62129454243941)) (node (lf 3244321) (lf 1153035864554209312) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1155205) (lf 3359067) (lf 140752253861950) (lf 1155205)) (node (lf 90671650296583557193433100) (lf 1008919572671741980) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912858267791) (lf 9371927886321861476428) (lf 114912858267791) (lf 114912858267791)) (node (lf 9372026984762097385646) (lf 1153009474932572172) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 11745239183) (lf 1089564) (lf 11745239183) (lf 11745239183)) (node (lf 132503030849709) (lf 123156980039726) (lf 132503030849709) (lf 132503030849709)) (node (lf 16577650887) (lf 1022431474018287628) (lf 16577650887) (lf 16577650887)) (node (lf 8523800663) (lf 972865490375082016) (lf 8523800663) (lf 8523800663))) (node (node (lf 14563877013) (lf 13825531982) (lf 14563877013) (lf 14563877013)) (node (lf 68723570860061) (lf 1080987063388209204) (lf 68723570860061) (lf 68723570860061)) (node (lf 193520556769360) (lf 124809334964250) (lf 193520556769360) (lf 193520556769360)) (node (lf 17114718399) (lf 1153024868766679062) (lf 17114718399) (lf 17114718399))) (node (node (lf 92370051022980) (lf 1135026961791287386) (lf 92370051022980) (lf 92370051022980)) (node (lf 7047094345) (lf 9371909862027747311674) (lf 7047094345) (lf 7047094345)) (node (lf 909421) (lf 1130512370738184252) (lf 909421) (lf 909421)) (node (lf 3408175) (lf 1153024869706203172) (lf 3408175) (lf 3408175)))) (node (node (node (lf 79791760605869320014184452) (lf 3506533) (lf 1044956074325377112) (lf 79791760605869320014184452)) (node (lf 103915460010125) (lf 126450683117596) (lf 103915460010125) (lf 103915460010125)) (node (lf 62128917192781) (lf 9372081009808703979598) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057660081) (lf 990910674673270796) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10805715087) (lf 927836090164428844) (lf 10805715087) (lf 10805715087)) (node (lf 3959840803) (lf 8265123225404600696878) (lf 3959840803) (lf 3959840803)) (node (lf 15101272217) (lf 1022425976594284558) (lf 15101272217) (lf 15101272217)) (node (lf 17248985305) (lf 828759098391986224) (lf 17248985305) (lf 17248985305))) (node (node (lf 981886983751221386) (lf 15033491552) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 69823216672815) (lf 14630469686) (lf 69823216672815) (lf 69823216672815)) (node (lf 123709890961569) (lf 140754333990944) (lf 123709890961569) (lf 123709890961569)) (node (lf 3482023) (lf 7010609509406131847194) (lf 3482023) (lf 3482023))) (node (node (lf 1035923583015338118) (lf 11543085084) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107537483) (lf 13825114190) (lf 6107537483) (lf 6107537483)) (node (lf 1958115) (lf 1022435875822960708) (lf 1958115) (lf 1958115)) (node (lf 3227961) (lf 990906278371524646) (lf 3227961) (lf 3227961)))) (node (node (node (lf 7379454317793767374980) (lf 3457393) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 34637770711055) (lf 113261241024556) (lf 34637770711055) (lf 34637770711055)) (node (lf 8855378520966094717072) (lf 9298167937122211463254) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 974931) (lf 990883187016384526) (lf 974931) (lf 974931))) (node (node (lf 10403111059) (lf 425989) (lf 10403111059) (lf 10403111059)) (node (lf 93696104730988573316399126) (lf 1008908577555300404) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123709890977997) (lf 138001863835716) (lf 123709890977997) (lf 123709890977997)) (node (lf 1040507) (lf 1044938477575929916) (lf 1040507) (lf 1040507))) (node (node (lf 1564827) (lf 17046741118) (lf 1564827) (lf 1564827)) (node (lf 55531042086981) (lf 1135024762163740726) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076773038304280612) (lf 1022421580158320678) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3293455) (lf 990888685782564896) (lf 3293455) (lf 3293455))) (node (node (lf 11879653541) (lf 126450682724380) (lf 11879653541) (lf 11879653541)) (node (lf 44535388872717) (lf 17046683732) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693645) (lf 140754334384208) (lf 7315693645) (lf 7315693645)) (node (lf 3162439) (lf 990896383437815856) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335431) (lf 3424597) (lf 7674701321951836094524) (lf 1335431)) (node (lf 11745452171) (lf 819228) (lf 11745452171) (lf 11745452171)) (node (lf 8707854109071898132620) (lf 16107044964) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523735087) (lf 846758103201841164) (lf 8523735087) (lf 8523735087))) (node (node (lf 112711552835723) (lf 3408255) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781505959783715651726) (lf 981880382318624814) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 65426915254343) (lf 1022395190134030348) (lf 65426915254343) (lf 65426915254343)) (node (lf 1728691) (lf 792718206745051162) (lf 1728691) (lf 1728691))) (node (node (lf 1253401) (lf 12483338298) (lf 1253401) (lf 1253401)) (node (lf 103916399583387) (lf 123151745450036) (lf 103916399583387) (lf 103916399583387)) (node (lf 17114554583) (lf 140752723296278) (lf 17114554583) (lf 17114554583)) (node (lf 9445872513900345131196) (lf 1153009475603660822) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12013854883) (lf 1135020364855738446) (lf 12013854883) (lf 12013854883)) (node (lf 8486466154191170060422) (lf 138550948364346) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454243881) (lf 140749300523056) (lf 62129454243881) (lf 62129454243881)) (node (lf 3178789) (lf 8560036937906308562980) (lf 3178789) (lf 3178789)))) (node (node (node (lf 122887) (lf 3490139) (lf 7969930296323065118788) (lf 122887)) (node (lf 90673421238057828838834188) (lf 123151745450012) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13893198023) (lf 1135019264605716556) (lf 13893198023) (lf 13893198023)) (node (lf 62129454063665) (lf 6936768482219049484300) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1187857) (lf 113258757996572) (lf 1187857) (lf 1187857)) (node (lf 797232803100295312) (lf 138550143057966) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 53332287348821) (lf 140752723214348) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986667575) (lf 792723704303190052) (lf 7986667575) (lf 7986667575))) (node (node (lf 7969822190145161576596) (lf 1106004) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 68723570745373) (lf 1144040757645852724) (lf 68723570745373) (lf 68723570745373)) (node (lf 15101305049) (lf 1022408385615937568) (lf 15101305049) (lf 15101305049)) (node (lf 17249067249) (lf 990900779739562006) (lf 17249067249) (lf 17249067249))) (node (node (lf 56628003282983) (lf 126452763508836) (lf 56628003282983) (lf 56628003282983)) (node (lf 14564270279) (lf 9371954898024021098554) (lf 14564270279) (lf 14564270279)) (node (lf 909411) (lf 124809335242812) (lf 909411) (lf 909411)) (node (lf 3211569) (lf 6789194543922755797030) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1384583) (lf 3211625) (lf 1384583) (lf 1384583)) (node (lf 6936768500368374268044) (lf 1144040757645852700) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 101553901283135817486237712) (lf 1144031961552699476) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 141303419117745) (lf 846758103336058894) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 11879456909) (lf 1144008872278605868) (lf 11879456909) (lf 11879456909)) (node (lf 102266595197074) (lf 8855446057362144362542) (lf 102266595197074) (lf 102266595197074)) (node (lf 1558312547387064346) (lf 140752723230734) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 17248887001) (lf 140749300727856) (lf 17248887001) (lf 17248887001))) (node (node (lf 33537319477261) (lf 15435874309) (lf 33537319477261) (lf 33537319477261)) (node (lf 17114325179) (lf 16107044918) (lf 17114325179) (lf 17114325179)) (node (lf 141302345441489) (lf 1022420480512458788) (lf 141302345441489) (lf 141302345441489)) (node (lf 3178761) (lf 1153025968546758682) (lf 3178761) (lf 3178761))) (node (node (lf 3825541159) (lf 918829986595848220) (lf 3825541159) (lf 3825541159)) (node (lf 13893214411) (lf 13825245262) (lf 13893214411) (lf 13893214411)) (node (lf 1859787) (lf 140752723673156) (lf 1859787) (lf 1859787)) (node (lf 3391803) (lf 6936804530807277813808) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1812062219) (lf 3424627) (lf 1812062219) (lf 1812062219)) (node (lf 97318524510375) (lf 123156845821996) (lf 97318524510375) (lf 97318524510375)) (node (lf 1728595) (lf 8486511200076538052698) (lf 1728595) (lf 1728595)) (node (lf 679987) (lf 1153018271159943182) (lf 679987) (lf 679987))) (node (node (lf 14161240211) (lf 113258623778868) (lf 14161240211) (lf 14161240211)) (node (lf 1405154423445192728) (lf 13825065012) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1135030266232520908) (lf 124809066479704) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2089211) (lf 120959030951998) (lf 2089211) (lf 2089211))) (node (node (lf 1564815) (lf 112159112200268) (lf 1564815) (lf 1564815)) (node (lf 918844288368394372) (lf 1080987063388209206) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 57731273252903) (lf 1022431475763118118) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227927) (lf 7674692299359418548256) (lf 3227927) (lf 3227927))) (node (node (lf 15637815465) (lf 442396) (lf 15637815465) (lf 15637815465)) (node (lf 12249124496039062568972) (lf 126458199326806) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7315497005) (lf 140752723837016) (lf 7315497005) (lf 7315497005)) (node (lf 3342663) (lf 1153030368069730352) (lf 3342663) (lf 3342663)))))))
set_option maxRecDepth 524288 in
private def p31927 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a3434291af8dce04f437451ad96120cc45cc4e098a7e38228d5c533234946a627f8e08a34f1c0437f8530a34b38243808502a343070c37f870306c646828d1c057035e1e843b051a183aa35e28cfc55b032146763818346a3371d8c4428816a3331b9c8cbc1fd232b04f418151938bca17648678077138b011c15149c39386271403b519181b601da8c7c8a322ee45a28c6c13d00ed20fe35b848509be20fc42687e5114a0c3c2e18730a31711942985189840e0cd41875187856e4616314829ea30741b435385bb0e091396187917d09c946068b584f50bd2123c2468219042a00b28bfc2dd05b644ca8a5c6ff0c66452a8bec7e70fda21028bdc6ff0d8e18ac39c4829910e20a28b1c613089e172c8b1842aa28f184435b9146a15b1bec0a290aca2f31fb43f3517790f22172881c6fb06a6440a8bac3990b191cae37b872b0cf20c2a8b9d09f111945c624284dc9007200c8b7c891108d203644e880ca21715ac885516d8d6a185c394516b8bbe1a6c27a5169871a1602896c84b2259459e2ff80972131451604b837707fd21a62328448907320e44349144a26b112c2ca8660a0cb1c0c831832720ca0b6c16e9134a2cb1e643b2c76500ad418e38185e70442088c83147d7910a1f5a8b1c8691122203a3edc8430fb5458630186608ebb1d74394515f8c221ca28aec86b0b951d4e3a9888ea20b113c322475d8df2226c44f875d0ea6223441c91050b761c2a88cc6f907ae17ec88c515b843a17a28acc89d106d44b637c84e109be1704896472f8dee1cba8abc61d0e5d42463819090a2ab1ae4396484b8dea226c44f875d0ea6223441c91548eb31d6442550eb80ae43ac180515589c2137c2dd86710e09453630886b90e510b162fe914d0e510b06162806d0581454e30f86f70d720d5c39543eb8c4e17a21f3c3eb07ce00b28a8c6f70d6a185c39545858ad616128a7c3df223945363dd870aa2970d7439c51498ada15c40e85147a0e61ca28a2c4dd0cf6172a433c75d10ce172a8a1c70d2283172c446889d10cd44fe3ac883ea27b1bdc89c8705227722343ae88371136422a89cc3db0c3a1bdc33686710e5211e426e5137912220e289ac3ef07da00b2899c3e507c200b2898c72908f311e441c512f86821824130510fa21e2282896c6770e5144ae2b78571005944a635b8728a24f2254403c879100d1c8e27e86070e4544962f9844f07a6025c1fe51238c864486447889110e9447e8338872a23b182c86a511b87ae1bdc88cc89f0ea620e444d875d111a1c1433884dca22f184488ac6f70e55444e0cf81d6a1eb02ec10e835b053d1f7e10e829e8f7743d444d47578ad61f7c3f187530eae1edc42c886b04fa161421485ca8eb71d6c3dd511186823e22887c88710b544361058278a0e341c42e5510b871a1612415c85d10f220aa884c0df058d43ce39890f304f1441e2e5883d10f221aa84ad0950e61441637c84dd0ce21c22881c2d5061544062de85c90c8a09b421650ff84160b5418950fd89021292394c6f70e5143ee26e83fd21f320dc44e8800a1ef20dc87ac89d11191ee643c87b8a1e71ee443c88a2a1e3073c31781d2a1df012c0e7862f216d43b617f805721d71f643b2c8710ec943a61b4839ca1cf00ec0f78199036d43960718190a1c7012c0f88283039d028e01b8251014543860648188a1bf03d407986a0a1bb18a405580a30c06021c10f85e8821300e408450db895212b435050d981fe13c424850d7807204d403b458b8ada162c2f441b5833206d27c7c04d06da0f7c1cd4f8983e207bc1304f879f0e0ea41d38f889f0f3e3c1d78f86887f10fc1b6839aa0c3418486b83a1073e10d41b48418a1af0eec1de8418a0c310fc83050d58e06085c2f450d38c5a43461ef85e8a19f012c0f98076a19b03c4081c1350205432e109860b21930f8c2f450c7896e12cc35050c5877a10d423d50c38cb211f2860c04d078201da85fc251059142f60788102a17742e4052860b04c142e601b80a28f43222c3d050b5809642d285bc1ef009606640e950b3850642ca85ac1d3002e01da859c04b03e207523fbc8890fed42c63ae888d0e1942be37a87dd0fca1d743ac888d107e137c27086710b761c32856c3110cfe138a855c0df014942a60d583390ea9429e1e580768fc31f84386888d0eba1f7443d830b0b8e1a023f0c5b90b7a1a04185887f110e1f82402c0ef020d1d561bb86ab012e15a42bd88530eaa1ec4402823f0b920ffa852c06b09b1428e40485cb0eb221b2850c481097e129284fc89d0fb9427683f872aa137421429b44798ea6227a239c47300de11e284cc44d07a60ff211fc5ff047d425e37b83550c3e082c3979095a0fe0c3a83cc5690d5a17e483c5093897e14da848c323064a1a2c2ea8724a11f1dfc4428772a11b1c041f184f4a1171bdc30e83db0e5219dc26e50898dfa181c1f187250d1213d2843c3c50dcd42168338844a1071aa42fe833b0e0d420637b872d0e5e19b42db8706a0ff227c83ec8910fbd08fe04b823ea0f70b3c1855079835615ea83bc44d0a6d41d637b883710721d743a9888d113e1c142db8728a0e7172c44f9071912221a2837c2db03a541b637c906b89061372834c36907760e02833c89d1135419627a869f064d418e27a848d091e00b2830c36d0745417e1e9838d0855417603580710591) (ReplayFast.packedGroup 6 0x234e4b9805690d70a04144832888d3189c234866090b7189439c4839806e00ec33185dd04c520de311858e906320dc44e88450a6d1e6e87c83f88ec71b1426786e68de71adc87e45e590b6221c4084103820600dc01d88d30b5616548d687010dfe1bcc2f285d90e061d8c225865d04c61e6c23288311072236446f48398bea1c0446c88d7227a236a418c569136e274449589c711ba267410386b50c2e17e41ed88391122203c42c889f085a160c39880ad04ee06f414e88ee8f3716ac2b487010dfe1bcc38188d50bee1e6c4db89d11256271c46e83d7040e185c2e5886b10f220f483589aa8f3717dc2b487010dfe1bcc38186a50f3620c246cc03700762362475c87910a923666d08d6f045e330246ac98d130e24944c588d50d6a185c19a82c48ec7040c01b803d0bc610743b14831924e23644bf89ad134e269419a82070c2e0f5c8a1479b807200f41bb8cf68ec700dc01e89311bee37841fb8cc08d2f2d8c54e83551685135e30b858088e322143b1805688c320640c587eb0f350dfe230919b00ad040e26b86850d1a46dc46985b30bb211c433391ad06fe23ac4c885ab0c72355c08186e50d2e01dc09b8d068edf214c44388928d2f36bc0938df701a2037c06c8cc119c201ec01f80b30ede22243c991ab0319040e6fb86850d1a26446ab80d10dd638041da81290a6a118440b8815110a2224418876f099a127434b839f0052040c68346979bd601142508d21025e01dc06f80d91982338403d80b289af1a1434691b711a616cc2ec84710cce46b41bf88eb132216ac31c84251bee355c06884d70dd6380409485350d2e0e8448d80d918911a5e6fb8e01076a109434b868d093a13344188885102e118c6c4891b0976036409780769b130fcc1ce90e9004a37841fb90ab1981135e26b84d300ee0364255891a89af109438086ff0742246c06c807709ae14c26bcc28303a131b60c691930999264684e89130dd52456417877b91121dea489c1391c1923ae2ec85f50bc6011c026844911d61b94489891b122921f6448887d0d01246e6fb8deb084e338248ac6970092013434684bb132238042508dea9227012469048eb8bc6011c2ec804d0892012438086ff11d6348448982f11b5d244e0258d8891d72454489913d123511c646991b708e223aa478c8f114de0cc453248f1866a0cec57a48eb8d1a1a1447886eb0cba16cc4758c49a1ae341a552c0570ec622143e082ae93a7062c4e4ce090efd23ae7008da10d2e1a342f285d90092011c025804d1a4233846c4829d1bd612ec13884a111d511c623889d292e71dac3b0418f8f2e063a478c65d0b5616cc31c86e511e2016c05f80e108e2036c23591a712e612ac6f54973808a36bc6d08cc119c207a403d897304d609c40ea8d8892e70abc05889178f8a210c3bb48f18dca19742d985470e0246a423288f10bb2011c2f2804b053a01246d78da11a4233846c482f104e22382478c7010dfe01dc269853090bb31fc624838d18d90dfe46985ab0b6616548d691b70e021bfc379868d0bca1764342885d0cce0dfc375897311e2245c4e9807709a6462c4e449d388de272638091a8922f135c238807691e315a4023804b13a6272414e86170d6a23c448b81c32342160a1bfc97306fd267e552918f15d525ce37f8703135e30ba3e8c8870fa10dfe46986e50bb2217433385ab0b6646b48db91c11ba225cc02e812f133e35e40e9802b1b6e1c04234846506fe13fc6ed4db7933e35e40e9802b184e1a5c346839d0976300c3818345173e2a1c5f28b0f071a0cb46db4dd18bb22174333846b01b611c402d88d30dca16ac2d991b71ba217942ec899f053a074c015839d0e021bfc34b868d02fa12ec29851c191a621742d585b323820c0a4b9c97300ed470e356887f910e21fc34051c18bca1c0c02e899f1af2074c0cc834704c146fe4428830a37b1e4c8d8c8890edd46960c591939062382644287969af317942ec829d02fe0a6a4cfc6ff0e0635e242ec8d30b5616cc2ca91ad236e1bfc34687030d0a197470486eb234a267c035812f135e217415b8d7986c6374242ec703135e0afc42e8c26935f35e45cf485d9ba20a242b486f30d2e1a342f185d9135e464c42e8c02935f1ad430b89af097546868878730a3271ad430b8449135f0e1c398910f0b01217635a86170e62228c43c885d22d22f924cfc5b30b561a3434286eb234a19742ca85690de61a5c2f185d923420ae48c9807721820d3c1448049139212ec22486170d6a267c4d751a18b6616ac8d28703173e25cc8d88c2716c20d548d051bba2ee1f8a8d2c6ff185d382670491a4a31f0d445c5482b8d7612944158580933f1cc48c7899e8ed7222c3b54ddb97ea2f4c1bb8ddaa36301dc15c8abea13b04ec706c0e300ed35e61a98b60954b0d4c1aa8aa491a746b48db86950d1a176434286630cc21ba48d881fd01ce234c7068077219e01342c78d791391234e4698e0d807600f47068d6f0ae63782469c0e70d0a1a3437491b111a535e67068d890afe37aa469c5d90d2a1a34867858f03fa01dc37f86f30e0625ec49089650c2e1ad46bc82b72326234c1a78207066a244484e91029af31bfc4bd87031242239c1aa83631222070c6bc51b98b66198a8dbc68d0bb21a142d88661236b0f2437351b381ca01da8d6d19d0e06371c8d68c20a363)) (q (ReplayFast.packedGroup 6 0x20ae2b5882a858b1bd41624d7987ae42b241fc6fb107d312637a918293a300dc86e41b5807606d24cec0372175246e35d9168922717bc88d489d809a41823aac5ff0ea9224630c905e911715ac6d747318dee1cc208bc117189121ae381886a91131bec4ce44d78ad6135a443c04b1af122160fe891291071bdc48d48818d8a274243dc6fb231121e637c917090ef04bc18148718c124442437c35121fd21b637b915490c312a486c485181be42fa187c6fb061d15d62b485748b0315ac2c041af806606ba0d6c03303590dee01a837a86f300d41bc409d8062027204cc0310131026e018809a82270104089411580820452088c041022102c601f80b0816700fc05940b5807e02d20e3c043038d072602181c8838b010c0e241b1806606c20e5c04303950e460228390872701141c9438f808a0e3a396c6f70e59160e2b58582903b224440e484d912221423b4c89d0ed11d3e438874e8f5721c43d547c390e21f0a3bac8710ee91ff643887fc8ff7221443047a9910a1ea23bfc8850efd1fb644287fa832f1fb40cb47d38fda1f4a3e7c7ed0f9d1ed63f687b4905b21344164823909a208a404c84d10111e46426879090cb21e48ae481f90f221da3e4c8870f911fd6443881e8fd71fac3fa48638fd6219241ac7eb106920663f588188fff1fac3ff48439086218a3f4c8430fd11f1642187c48f5b210c3d647a390861e8a3a6c88b0e991fc644587f08f0f222c3c3474b91121d2a3d2c8890f491a0644186808f3b2204340476990f61a022e5c86f0b951d9e43685ca832f1e740cb40578ed2015a3b0c76700ad1d7e3b080568ea31d7c02b40118ea200423a7c74f00211d363a68010a12b0d5430f86f7028a082c84a47e78fce1fb44539114a19b1bdc8ab430b8df60c2a189c6fb06250c3637d830c86231bec18847058dea1c12385c6f50e15138637c84e089bb1be426e44df8df2137a271c6f909c515de2b485768af315a42bc457b8ad215ea854c5ff215135be0268d6e88d7181423543458dfe0d1242dc6ff10b520de2b688369357180c4d541038dfa040a85ec213230d42d60259112a16307bc87750ab809643c2051c0df0145422602690e8a107085c897507b8c6a43d2391c6fd0e4541be30e9128887f013421f506b80724332834c0392179073e02581ce83a3012c0e841d38096074a0ebc04b03ad0e7e026839e874701341d1439d809a0e721cdc04d07350e8602683a08e731bfc39c41d5809607527eec04b20dd0ca6381832889eb1c0427a4fd989f64222390c6fd0e4102a601b80a8814b00dc05241a38ae2068a1b8c56f06e1041e01c8106817b011c05e45938ada164a402c03910090476024811c814f00dc05340ab806e02aa082c039020916462b685908b1f15b42c7458d8ada16320d9c03b036506ee01d81ba836f00ec0db41b9807606e21bec03d06f90e0e01e8382870300f41c04385807a0e12190c70306410c8e3818322864b1c0c19243278e060c9a7dcc6f521051c9637e87248e3f1bf438f471d8dfa1c72683c6f51a0d007e01d801e91af181446b4fb38e0245aa7d0c04b2291383601e90689c1308c41168e3a8e971d2c008437f81a60ea41bf408d811a17a2700cfdd0c7e3f626fbcc2b157e0a9c5434dd18d4204046e84deb8bc2088c11086a11bc31224245802c9bb73e0c8168535206137462f085df012644aa6dbcfc11fbe0bc47944daf8c2e160a6c4c21301b6038414e90b704c535be1b6839c9aaf1a1c34786e69a43011c025829c847317e40d582389a0f1be437b8c8e99ef1b14313856d0b5645d2398c61b0d6a1cc2670c5710bc206dc1314ae787a61134216446b857a11aa378cf5302b2391a377c61f0c2e2b9a341c6ef0d061bc2660c13b0321312624589d189a612ea4e3c6930d1626de37391950dd1007e02f801f036d26ae31384650ccd11ae313846b0ccd21563f387ed10a91f7637a87dc934b45b4833884e931715ac30d86bd1315223e8b7888e9317070c2c142e58ad2213c3e3857705ca165417c86e892e71a942fa87078dea1c1a3abc56d12e5016602c88f8868b1b0442d405980b2235c4b8803b12b6233c19d81ab0eae0d1246cc2a50cc5226e360914a8eaf016410e88d70206226c3ab889b00ca019c081805912b6235c46781ab0606243c10e8063007601a47dc8fb305da3e8446c90b50d1616ac374489b86b601623d9c8790f651d5e34988d88e1b0f6c83640598e1a15b44b088e500b2019c8a48039121e070c674470d91f225c402c801700ce073c4b987570e1a1c9c0338059002e073c01c836311ca247c487896106aa070c768470d92b6243c4728961038617d402c8067002e073c354803b0e1a233c0d58fa08e1b0d5c35c861f0dea00dc01d821704ce0cac386888d113a226c398475780b2019c00b81cf12e625c4081898b12ee1bd4360885b069e14bc4ad88e5123e243c4b089350bea0cc4105899d0c361af40e187568e131bd4384499d841641ea4c5c10312ee1b041af885a92e716ac36188369257090c2f44927924a06f41528278924b16ac31186629237121426f481390f2204a3eed0b10fb923be210893091bb0b7c35048db8df6082c1a8830a90ab229c8a847cb90aa21e43e54345868a3eda46cc34d0641235e01b803b056e084c131485390a6221c3d848d58f721f8a0edc1db1b09) (ReplayFast.packedGroup 6 0x246a831c69f09ce13c48318328a61f1c1487b9100a593079c964530d8d621cec8b5530b912a207c320418f88e2063a984c3d308554c1e2ca8640a60b020c19250d38ada434a981d06722d91efe06582a901321dac3df530181ce0afa97fd1150b860c2a97ec8eb107915d62ba83f925f7202442b5087870a0f1c84352f983f606ea97bc3c707094bd61c6906f11464bce409842aa5e34404977d13f112e1c2a976c2f9097a1baa975c6110be2115c32052e9840e0c2a973c6910dd94b9619b89dca5c71aa41988706a23f447c39452e1a23e190296fc6a70e094b7636d86d10d4103ee13b81c481f303ec07c86a0a5b70f7c31a92b8a5b31ffc3bc52118b9a176c20e4423a42216d220dc4230ba6106a96bc417081217a2230c0d108c2117296ac2db04420c9a969c29525714b462bf81c6a59f1dec08852cd806203343a852cb8baa179c20f47858ffe1e12155c7610f8a0aaa964c043006606548d181c70f4a1e7c3a885a1035d4b1e03a807306054b16208847ca587038423d524780e2491a960c1110016071295fc13903214af60378190a57717342ed841ea573182c91351a3806616742cb91a2a56f01d4036847aa56b038c16380710321448e06e8cc0a1b317bc891427b875a11c2106c3b70c7e09e413d8209041a031c86c52b38ba6179c1304413880a104c2f452b183ca00cc02081230ec94abe36186a0a55b10dc05e40fd81fa020c18e8156a55703f435052a9833606da953c1ef039d4a96258811ca547127426c52a1810602920e4c2f1032a07223b8c76b0ee14a7e10981b2a53b03b40a581130efe1e2294dc4ab07351cae833909f0e554a6637d9295252f21943f188a30e554a5633a867d2527445483f830aa523021407080a4a51f07dc0db5123a2461c12316c3e70c594a360fc81b2a517048494080ed0ee61dfc0895289961e2a1c1968b9ea50f19e4185528581da0442941c0c501863dd2940c07f016549fe06880c71cdd49f601a80331d8949ee1da8df2a4f315cc52747a38f461d8293bc5250a05210e3b088430b5149d6242848118c140168028535200143761dd90dca4e7093c0d95271866627b2537ca6f065a0cbc4eb4a6f94de0ce4507526f8e1e0e0420c526d867a275a935c503083149a62b7852b073d499e39790850a7949965e8844d17c5498e2fe870aa4c31eec904525f826e042292ec2170649496e3458326a4b31eec3855231890248c292bc2dd064d495625f8481092d494e06e80aa8c5b18b42f4525181aa02aa927c61f22294936166920a912311348b38891101a2002925c1e70ec9462619f86a7231149262fb9222a48f01ac16343ff87ae0ffa265c765099549168ac878c899720cc26552438d621b9a6f5cdeb0641490630483410e3d48fe35b872ca47b17ec385523b914a225c397872d0b6e48e63368704a46f182438f51e3897a478a91ac6b916bd417e30f905e873318b436483990b1948ce0d586ad0aed48c6166887ea45f1cb42e1867906252eae8668baaa45b1a9c384522b84260992914c213053d489e10985e8a44b120c26f522386ee15ea910c3db0c4210ba90fc31d0d4148761f385e88faf1f043eb8300a4371c143dd872ca433207444f5217866e0514901473186ae1cc290ac5c509b9209e40e8826a427020401652118d86164a591c6a90d4e2c8a572c61f15c9483e0a2883e8fd71aa43f54acb8c3e2b2a8c5c5fb231541d635490752259483635c8c48a41715ac35e887ea1d318848745209867a1aa438445b98b721c12903c769111945968b28188a40b179c1324c5d890a120c62e5203a15e0c32900c0dd083947fe0f981d4a3fb01ac23e425984b217a28fdc2cf062147e631a85e8a3ef120424951f5842e0c828f9c89f0ea61c128f8c5f50d4a1c128f7c0e123db021485c4c49890631228f5d07509ba16ec2e087050f761ca28f2c6af10fd31263538c4920ea137444f91e4a3d3211c422875320ce1c142db8728a3cf419c26e91e58b821ca28f1c5950dcd478601182dea3bf16541c3858ca3bb44fc26f51db8f761c1a8ecc62f0b19475e0cd81b2a3ab0da41cd51d38bee12fc355848106ee124c1fc91d1900e20828e7c4fd22e916be31586c7077e0f342c644d589aa16bc37347f98ff21fc41bd51cd83ea073a8e5c1350605472689b84dc8fd70cf4383437986f21fac02b51c7843a0a8a8e2d13f0f3943fe1bb90fea3831ac488983cd0dd546de10085b4a35b41748d5c1fd060546a614f82a10436074a8d3c7c50ec1468609a8104a337087419042e583560b928c9d0df020943ce2fb90f2a1ff43fc836518f913e44dc836518ba1ee1c1a8c4c5fd0e0d461e0f681df1115312689b87531891460e3a68770a3031dec3a851758c0e1c728b8c4931046215a8b7c5fb0e0945ae30384fb0e3945a687b8708a2c71134448515d8bf6450c8abd0f70e094556409883ca293181c38f51478eb214da8a1c485225f0f5c26e511b83d243b2889c6b10dd144460ff85b4a2030f6c26e50ff892643ee3fa883aa1eb1d843e282b0a1e70ddc2ba50f184160c4a877c4811023204441484a4a1d3081443250dd86d20e7a86cc74b0ea141b61eb906c85cb1ab4172437f808a0dfa85fc7012301139637d84e4a1771bdc8a350ad87a6458a830c6212201417e37b90f29b5f1be487d47e18dea1f826c4c2b51b11))) (q (q (ReplayFast.packedGroup 6 0x82438b8c7f12ba3804343868f1bfe1baa8dcc571236b07ec0db51a7a1f6125a8d1c45706ee3752700ce01003a01740828d049c03080486b8d0492bb1824104871718fe0b440d4868f0bae17842b68687044e1ba437391a700ea017c03381d903e607f40fc8a411b9e34ec9628d551ada377c705857312ba307c60e8a1f030a061c8d181951c0235c28d7c48509bd469e10487170d1e1a1c4db5097857a199a63fc1a904121c5c3048c7f00c64cfc6e68dffa4be34126e7c56f070131fe031806d01c2039c6704c5598aa0f346e648b18ada15bc255839e85a30b4463f48ad915a22c403b4dcd9bfe37d429a8d549977102c521c3c306f9290615d82010cc5082634386090e3a1d0c10449f785e2342a4b1c039268d0b4603180650321082634386090e3a06a42b6873b05a200dc0318065032225a445b897712b6258410485ed0b2e258a168c6870c121c7439d81a906820b424b5c135021116862b68a451486165c520459d8ada27e44fb859713e9166e1e180e1081a11f2168c56d05a2308c6148dcf18590b460e0856d05a228845118cbb143d0b460e0856d0b3a30944b58967183e0b4470185990b3616826cad07d061916861138d51030a061c87a8d9704a216846e642d192ce25ac0e082270b2a1b7c168825704a235446fd8d691b2e06140c3853503c643d46f883a50762038423e840d1bb116760e0856d0b3a2e645cd8cbb8bda165c70186df12c718446a88dfb0a6a4b848b6459d838236542ce485d8ada018402f85b48b3b1a3c3438e030b3a082437685a19aa232ec0ac8d0120d634da2cec32b0ada089c12885a112b225745848c1d0b3a167c6a88d97030a061c23887c1055221561aa8855111116862cb85a10b46354442e81410ada258c4af8185030e11c43e090970552365a42ec5df0d3615b427a8c0b028a34da0d4c56d10ba06a438b87431826305460b8dcf8b2e365470142d19c061b846e641c183820b426e6c68f0d0e08243768d95a68632460848d0085a31a3c343933f05a20644211d3430dd90b4699f8cc08413354465d81591a024c8c69b41c1838204e403181908353108c12882d104121a1c304871d0d1e175c2f0856d0352444c8e08c910b6a07d414d91b49923175c2b685710cce038420880a5010248a40eb8c9083532c1c128825712a6175c2f0856d0ae2089c0e081a90cc616cc37291af03a60a6a0d4c56d182a304c4aa8951182e165c0d48c5518cf038496241a98ada382c37291b7074a319c6a08d5b1b26365406881a902523256238933098cf32546a68d651b9237b40678c66992b034c6aa8dcf1ada37fc633c355035204a44abd1a70551108e3478c6705a2082430484231b9a255c64a4dcd92a615b40368ce1057a44446098c15182e2adc2cb83551b993256211820905a2254c2f0856d0ae218248d78d3b192a46d6347911305a208240fa8c909a7704f403b81fd1a7546be347856d0ae21a1c6ab86eb040232560e88c918ada305455b8b5906aa070c6bb4c7f8d1e1a1c0e08cc10dd5108e168868f0ada1a1c304842305663252211c5d70bc2098c873829a85a31a3c2f0856d0ae21a1c3048c7f0846324416881b704c6325615b9111136d108e393834106c609442118c7f0d0e182438e85d70bbe17842b68571192a02ec224829d01c24b148dc81d2992b15b4934442398fe1a1c304871d0e4e1a3c2eb869b0bc21a742b6856f073a3244211853102fa05dc25d925f0a02040464a803704a2027c690912a992b108c34386090e3a1a3c2b68c7f0ade14041c08c910bae177c2f08571083a0b446c481b7136e11ec32e8262884732442b68c7f0ade0e7434386090e3a13ec64a82d1084534ee0fc826288471a3c2eb85e10ada15c434381b704c6221c15b8423136d32566488c7f0d1e175c2f086870c1200dc1288d21190a199c64a8d3b268646ba69dcc7f05a201da64ac68f0ada1a1c03685b5136d3246393834106c53216070847498ff1a3c633c07300ea0c0c8e04c558d1e1a1c1e591b4987b054c0a7912a96f307e40db42d180e20424682420986822e5a0e0d33f257d069e15b8662832f08240e081a705a2065a42ec341172e28742ef869b0c1234ec0a0814510ba1c5c39d84f51909217634785d70ada15c42b786870e3a217461e873906c2149c297852d16f2075c56b8c7f0746070c6be4c3d90ba1a3c2b6856f0d0e324464285210a4a13ec1d18c3d210e319c1bb8dd290bb15b442e8c95190a14842928c79071a315242ec56d0a4e14bc296885c9a771a3c2eb8c1b0e761ce40bb8d3a86ff109c1bf534984020c0a9a3c0f1268b020c89553438ada4d0603980710b694cfe03680e301ba338299ec06d03214cee420917906194ce61ed84e0a66f0f2c32e933581ce11ea999c5cd0baa0a7a952c13125494cc63cb818ca65f07cc0e9532d81de04b408e532b81be42e2994c1f103fe1642993c2db04420c828e6c593239a1632561c45708a62b0a992c60b04cd4c8e09b9068a643037c073841c8d9f1b3c36c86a0a4030394900531f81ba107a32bc6570c9e17a298ec0e3198115d61bb8574a6371ae488a41bb83f206ea980c757124a4c5c0f89300a6331ac492053178c4616ac330531582ee0c9a8f5c6b7090a47aa989d13f114a41ba8c5d18b22854c468ed87288cd7121498746698cd61734334491b8ad6) (ReplayFast.packedGroup 6 0x4429f1d3e31fbe07947d2802703b206da9f4c57d03a54f9e7f884151c7d4f8e9f186e11fe94f962c481d2a7c707640138ff303ce06dc7d253e18a6a3fb41de843507354f7e2758502a7bb4e747f453db87820e7a9ecc41501494b3e9678188a367007400a83c323654f5e06e90b8a7ab074c7e053d386d20eec1be53d1881a11d29e7c3c509b14f3603e809aa7970ea41c749d38242274c08953c9824607b408882ff0fb71f6c3c153c783e60c0a9e2c07b018202ca1a2c73f06894f0e1df839aa783020406a80a4a77f0d6c9af53bd83f643029ddc0ef25494ee62b18ff4a76f020c4ce427b808a09ea9dac015003a01da9d9c19b05bd4ec6009801b00ed4ebe0209164a75b21f442c8584a5370f2421a929aa757001404d4379808a0d941bc50c38796156486153a9810a021c2f451a3879204c48d1539d878e0e029c8c277016106d60f781b494b7109c0594a11942227d41988a5aa6cf0d942bf8390a12f181484b536181aa42e22afc03701ba01da146c3c90abe11f2140c281051a17a29a2c4a102254b860708405010e029a120c22f013908de11b85bd048149e6037806d070200ac0db524b8066049402083b92495429e09b8104a14b11141cd4d8180de429264ac0cf192933ae0458281017933a61dd844523a9116e07390a6860300d41d887648363102c1be41a980fe02c2097ce1702b6387a00fc6090352007c010812f03610706130826701be02920d8c5e10ae24e74052806d01be4e42097c01f0382182434381a90e3e1d0c3a287251b0204bc0d886e10dc64d2c2f08267082a10446818cf5269e4d8467341b181ee00742f089090ada4e7420a80a108224d9c674826126f206c436f9343222207fc86093a1074a4b846768cfd19ce079418041b188b606c46784ce9a6ce15c4113824f036e439c8dc81d908b6340c6768ce919fa33ac09380430c7e3802097c68f0d36178434e85710d0e04040978261269606dc8dc807500e21bb48d1c4af09b104be9b7939d082a028409789ec9b03182434381a90e3e1d0c456c8ad24be27ce347868712d61bb2456d3430211007e30481a90d0e1c9438f8743038227cc27d88ad0bc224249ce801f013e44aa456c5e11212175c130826701be105404f912b00c2017c025805d274a0b1c08288ad06b6055a456c0df26de04bc45649f38ade0e0c0e086090d0e06a438f87430e8a1a3c9d589f31b02468c083934b0dda22c467c51a38bc224241339345020e4dbc68185a119ea287c1bb8a1293e71784484856d0dc24d0c08291b9273a09849bc934522224dbc1e589ef13f227cc4f891a313e9360634785710d0e36049a581b70dda01d4038852109b136062f0856d0ae209841338f8901be029404092a1275a041c9b793790dc607f443b8d031b0211cc67a8ce7269e49e26c0c56d084a4ea46c053ad81be4a84083936f13d94eae304868703521c7c3a285010e4936066938d0f199a3604250928b81864a2a9d4c57f14414d969bc89eca68b4d949a253a7884e2f729d2c04700b60a8c16353a3972e4e161a98b58825f093c2b6857126f207f437081d3025d4de69c08cec825f116c127938126ce089c0ed8d0319ea33a46768ce70ae6010c0ca81fd0dc606bc16393a10f3e1e8413587a50ebe4b440688cf9025e33f23ecc0c319b1116e1d293790f450706304868703521c7c3a1874508b6178448481c088b7182434381a90bc21c942b7938504ce116c9b48d4888b74e140d486090d0e1c7c2f089090e8a1d0c130826701be116c3ec896b19c91f666a98d3d0ae635146a182e11611116e69e80331a8a15b437091110dbe4d0c0ff90c11a860e941e58d4f1a960b840f28d4d02560114180c301161a2c1c3ec845b0ec94e169c28ce4a6e3201468547a3a6e237741d78df283b71e8c0ed8d6aa74304a467f539f8f2a06229c2c57127094e762f0826727260992484c03b006e099a0d8c227049e4a844b18ce7082a10449b38d0319da33f467a81e505c215cc09380d1121206c29cbc5e1272d4e6e0398c7ea73301cc08453978ae24e429cad1b904c14e4e2b8928ea72306dc13052bd80e64af29c7c0d3018a33629c6c3c507014e2e2b79368a713038c9c3c13303214e169bd81b6a70705b4151538199e20b84673537f8aba04cc9bec0dd03214dee0388108a6f3156463353779b7214d46dd5375882202923d1c1e703c235620d8c7a303614dce01a80331ac14dc61db83b31ba94dbe678815b19c54db62b78382a6d703240688cb6a6d310541c15367806a33d29b2c01b00b602929b1cdf30a6a37f29b0c573182504be02685e10ada15bc2ac83bd073e319c1338265007607e40738d3b025e01da9afc08101793e267c481d2a6bb4d746cc81dd1b094d760f581e11ae122c61df88b0a69f33fc29a8cfc83534d3c0d4896b1a094d6e40383fc83531d140d453599be218fc6cb5357826604229aac0f1020d4d4e5098a1706ee287a9a8d1b101614b3e9678792a69f06a43a281a90d0e182438e868f0d0e14fc375534d8786373a9a5c57116f14d1e2b98d48a67f04840895331817a0d8c0c052e1808a010468a4e01819e43d263fc021020904be0978c558d1e1a6c2b6856f097610d41ce495d8ada15c40e942d19aa208266f885351bf506a630481a904121c5c63f82d112ba315470052c5862249a62e484e29c03)) (q (ReplayFast.packedGroup 6 0x2902968c1e125a149c61969270a4db0cec93644d58d8613529dfc0df27f13d3e1f28f4ea6a303549df51a38a8e468a941c1f527c9246e30c891aa4e707dc939527f818e4a0a8c3c0d324fd222e35a9186910f1ad444541178d8a045a26bc6b509ad21c60f8888690df085c43848618df621ba428c36b10c11ef60fe8850855f031415793510f793fce3a28ff2a6c302049b04ceb81b233aa9afc0d526bd50361e28dcea3ab0eec8ea41038ba2040a858c199216142261dd9088a8170d4c3f39102a63715ac8399150a3e747cc98d5409856e48aaa03d09f061550160a284e0a8071d0c98c5401a2fa0c429fec47922294fee2db85bd252546360fe918ca7f307dc12782c8a7eb07dc0d953f381c202aa9f8c3bd086a0e829f7c6c90b214fb6020812508e106be0f08573032a06ba046c0d9017a33ac04653eb83da04ac23853e78c0a19929f1c0df1f814f860728190a7bb038420892a0a7ab04dc3f68104a79717342ee82608f871f0c3cc53b981ca330222dc1ff08b54e66048808f0bd14a6e1b4929aa54f0664953537b88764cf606d8474a557189c1ef86030bd1481e31983610e71473e1e983f8a24344843224ff38d62473a7f7c7eb059a481a7f6c6890d221baa7f5c3bd07390a8694080ed27d50a6615085dd05313fa6453872e9e533ca420c4fe7912a23ac2bd4fdf865e0c327e0c08321713dce2f792e29e9f027c10c80929e53182c85c841a90570e342cb882a9cf3059427a4e3fa0ce41ba07fc0ff255515962b28190882f01c499e400380064dec76c43c7849217a2007c00f035d0c061b293ca84d306540e241b188260292001d3e301d600a476c80ef1e5201041e38f730242000c7f684171cf2030c1348fef0fda038471f803106023fac7a7933f0f021d941d381b11fd13d3e24e85471b010c060018fed04d24fec7f742699f820f1c7b984171cf2030c0018fed1db203bc794812101e23d3c02093e301d600a41348feb1fe232ec7f4803507620c043a8878123624ee2134c3c71ee6105c73c80c31db203bc794812100824f8c07593450f020c041348fe89f830f1c7b984171cf2030c0018fed1db203bc794812100824f8c07583bd07920f0c7f58fef1fd24d141808780882f000c7f680db082e38fc9f693c0882f3b640018fed0fda3fbc1348fe901de3ca41e38f73024203c47a7804127c603ac01480c902b2105c0c583010f02044c9a2849d27c23faa3f6c01d002a04dc1e48076882f09a47f480351db203bc79483c71ee6048402093e30f2e1e642388301074a3fbc09b93b484d3000c7f680290361000e1e38f731db203bc79480f11e9e4f8c010802927de4ebc71f8417006a3fa400180d52801000e20b800304d23fcc0148ed927de0f1c7b980d101e23d3c0138e791f823fac6db84270ee61fb49ea83909f83105c01a8fe900520eec1be8417006a3fa49f18ed901e23d3c0778f29078e3dcc01493ef275e4f9a20bc0291db24fbc1e38f7301a203bc794812101e23d3c02093e301d61d448d8877b022612747e08feb082e39e4940842527320e6a6c7c3bf00ed105e07593e31db203c47a780ef1e520f1c7b9802927de4ebc71f80d50242010406887511f823fac3bd8113093a00846c68d8f088a029485c8ff107464d7c20b8213081218bc2f44fc19db203bc79480eb078e3dcc09080f11e9e1dec08891b104d203440138387268a3fbc6db8e7902fe3f9c17782f31fbe3f0485581d30da616326dbc07f14b509a60148ed901e603d49f783c71ee603440778f29024201049f180eb1b1a363c9ee87510ef636dc7f5934504d14f76014803527b936de1e080eb27c63b640788f4f01de3ca41e38f7300524fbc9d78e3f01a2048400e802723621dec0888113093a4f941cd8db7084a435c94080d51cf14fbe1d293f0a75f056401880d1236704849d743c79db20074014813323663fb41e393b50abe38fc9f793f1875e4fca9f7c0f11e9e03bc79480d71cf201f401880bf00824f8c9f78feb14b61dcc238812312d63f7a9f7c0f11e9e03bc794803100824f8c075802927f23fbc092875123621dec9dcd2810226109424e839a878f0f1c03793871db1429636986dd21bd0f1e1e393b91fdd0f1e1d291b31fda3b640778f29008203c47a793e3004e00a409283c71fd60eec7f4803527de12748528751236205b40b78e791fce06a413581cf00fe4e447e053ef806a03bc794812500824f8c07581130f024fd43b243c79db203bc794812523663fb407583c700064fbc0778f29024a0e949f843c79db246cc7f693fd1fd20f1c7f980ef1e52128409283a500de01049f1802128064b34a008e3ea7fb03bc7948125074a03ac9f7803501de3ca409293f180824f8c9fa8750a3673b6409980ef1e5203ac00e8015004e4fc407291b31fde01dc7f48125074a0f2c1de8ff31fd612841b293450f021ff49fe5403804e1fdc9fed3d50725429685283bd27fa3fb2419c76510661332a00d3d91fe14ffe361858ca7ab15f42bf93d483630f0c0d88ff0a7fb03447b993f5818e4fd2852c39b086a42947f680c71cf14fee014929aa6eb03849ba40f98dae1b3407c53f9877e04ec255854b09b14fde13d877325014fc61e493f0a7eb05b473c53f387023fa2134d2dd1fdd097e12f85d504d14fc609d80e527694fbe3bd9344a7db10447f853eba11e) (q (ReplayFast.packedGroup 6 0x54ae19889ecaa5305149125527890612046394803900614da8e7c377239d54960358474a1470f4c85151cf889a473aa91c8470a6d548630984530c81547e8bc831091b70b5446d551d84160c2a882c5f12209546e10a81cea4d341f489b9268a70705bc9c141a78c0a18a40d355198c4e1122a8bc4530c89545622b85f10c89544e3088640a88b1874a2255118e0215b431790caa6131134984521d8c4e487222ac45508553f7e0a28fdeaa1f15a42fb9294a9eb176c21052958df6187c10588649863114c22b8c309627115c589518f8dfa53d2535d18f222927e694a950293b727e4535832f13b527e6196833313f1542ea858a24aa1b0ee4238550b828a303aa84c2130c520adc14d5507a2f2229c3f2913f090a44542e084e2a8770514a1d5147914a114c8a355058b864452a7fc20729fd540e30e9114a9ef0b541a993fb0e0e53dca7c550184260a72a7fc61127f153f60ae8e36892715a41bb8492a9f70cdc50e54f9a7f6476aa7bc88d0b86427c88154f58c6a489a11dc205054e08eaa79c32f05cd2bde3ee830a94e329c47dc8af6a9df1734a7754f18bde1c12a77d2bb08420f0c23d4c518c22187462854ed8092011c0c054eba95e1ca2a74c20727f1477e1e9864123be10aa416c6191059539e14d90b704c1539619b87e0a3e718448f95269a4d20c4aa71d355020e0b74191544587a65112a70c61d222a227c89b870ca9bf220ca6ec4792251536e3089128a9b34e640ab52158df21ca44509215113d512e19982070be6512a429c5ed054e48cc42982388f9706ac91987cb05d152e630394b8a5270d5430f820b2525535e30f8728a9ab21fca69c83b09b943ee24b90fb09b951d61ed9474a9a3272408a54cf8bba0992a66c44b0859532e3028262a993224c3fa8496a98f187439454638ad6518aa62c6170b09530e44b9208a983082c1885437866e1c22a14c5ed10c9293e5278b16a2630adca144a4f966e113c58c479fa7e650d4333474ba836396a16cca2b06ee293a16bd13120d906b616c82d70e961e7c0d652238bee50dc91152f7a5ee0e141e18660a97f44fc83654bd81ba4afaa13c2130c0a0adca1354bb82aa35e2a5cc4fb0e49485643f9137242952de31384650cc91a0637b8680a96b2284837548588ca5214a2654af8c3e52ba52aca5523e2293aa59c7010c52432a97fcecd0e2e3b2294ac47922011a0694a868110fe45e445092fea52b171c94a54b1a2fa138aa57c61d159152b6314915aa60b18a49824af3859e2bcaa55c6ff0c66432aa54d1570e1913960a284e4a8ff41f4a3f5481a9020ca2a53c31f0bd1513630184652899529623294a387be1072a50c3c30709527e39a8180a93b4604089549ba732516aa4cc3972399525e1a091f4a92b0d748cd54938c561632913c609003e489aa48c3c50709428e85191ce8e9f1d3c0894831889a20c483650ff890643faa47c05b005952361f1841ea917201c1fc54898ad618641ed8864a90f1f3c44c5485a6c21122a41d3a901511f8616a86a70fc1520610b834ca897512c188547f8b8e19f418547e189021f82a3ec34d06494b9e2b9837a8d131a24973547b82aa0c92a3cc21d06b60c92a3bc68b0d261bb2a3ac62110c91f8635f87e0a8a30514a285473809601342c954718bce098aa37c1c50f571eac3c0546d806a1262a29c56b28a5437e86f810691bb00a401588dc8f9b208c3e6546b889e473a074d177123502de05b80e88e9f1d3c3c05469a5f60ffa249c49328cf208c3ce54658ad6186443254638c32219aa30c63507d217a2a2fc08302ad51761c0841aa87b0514a1e52c5a2b2427c962545b81fe055a922d43d248a05823f4c7e90f055166a00943ca8af4f040c05429842650a4a139455a1620982a29c6bb10fd163e31586c70b1d51462419440a89f00ec01b825e987f17c42f68c3ea89b0f7c20f544b8cfa2192864c60321911e463e6879102c1512604b85ff0479511e038806b057d51162ff8864a88707f415f544187b6138a882c613220950fe1ae821d064950f6241943a9c53057c714543b87ae138aa1cd3a9014950de3b4884ea86b037c05554338b9a176c20c543180ae206422e4397809a0e5c016542f81c23f029d6c1b505360a8c0fb93aca85b07fc16452f98c5e07340d192f90b1d50ae1b786a0a85309949e08298a84f09949e09228a84b039c164436f86de1242a11c69f063a13d2a10c41b083e00f489953ad81b20b22416c6bf0ad60e349d6879d05e620b4253541f856e41ea6bcc21d06b60ca22e5c3d70b9621948bc883d1af1472689484852392227aa0ed13f09c1506e04180a8a833181433354178bea1a942bb541587c64472a09c21704c150461028238a81f17dc2b481ab040a0ce443387af047d502e3148213056e181414d90e704c1501e44685c3280d249e4938756a60b084c30285e8a51f182c992928f04c9021605480852609476e8ed9114a5d30b3c19692e8a75b15ac9d6462d8ada18b26f5c7031bd54c6e37b931aa3e717bc8f94379874e0de29d2c05f27494e5e2e79396a4df181c93750ad8be242b26d7c3d71b5d4fe635c940aa7d701ac83453e587724faa4e9c0ed13a54bd630e92f4a52b16fc94a50ff8d5643fa670c5cf19c136de0638db68483032c1204a5b818e296a9b3c3b326cd4d160929344832f15a40cb4a418c0a) (ReplayFast.packedGroup 6 0x164b0f96212c22175c2e7856d0ae2198433192c703fa039caef81d31ac604f44e195f1185215fc67389771b1d358eb088d5699cf374c2b98d6280b35844347868700b21b9cb0f96210bc21a742e7874319ce04d49a5830303fa41ac13083272c2e36ccb0d8d5e99cf587c9a58c2319ea27362b98ce680b31b8c09e961f2c4258442eb85cf0ada15c42b786870cc2198c38f92c703fa039c0e993b5276201640168d8f139a361e6c3857f1bd15896b0c8d78ac4707f4a125621985a5794b0fd61112d6340a6b6ce0b1bbe15cc6b6561da68e354ab0dc573184558660a681512255585e4788c2eac2b552c560559d9742567461753158bc21a7498a8362aa97552c5b1561397420d445b149918dc20804347856d0d0e46dc4c89604ac23080418181352c1f1b84682560da76242e2b05cce52c13056467156078ae24fd2b02c5d70b9e19943708666ac0732c46d983f71b71523e2b8856f00c6523ab00c1f503a157fe6928d29045e3292afecd3d1a860b846a255fb80ce018c15f55f983ca07a46ad55f78d1e1a1c37686590dd557d60f480cf056157ce206837cabe335642b98d7aa68f4d1c69e5377a6ee3512af6c56d2bd957be093818721d957b659d8597167d57ae0d58a889b3b35b46ce822f197d058e347869b0d3a1a54343816702c63742af4c56d2bcf01bc03685b4ab4715b42b795a2abcb15b461185971851578e56082a71511578631f8d9cabbf15c412693f4a6b34d6470155dd8ac63302aedcd690ae63762aecc5df0b9e15bc1e1841f0705575e37595d5879a16d2ae9c3c908f54ef631493bc90a7081442955d1899e490aae7c5d50bba198aae6c3d707b62f0aae4c4bb070e57228c8c3c92321572e2f7913cab9345b488794c4ab8f2ad41538a7cab8b3e7482c853520a9570e0d58ecca903520419145b38b6216cc03b5523aa4644dc3a9912f0ce245ba434c627009a011c1ef8868a5eb0f4c97a51758d6245d2ae0c3db239110ce31385d308661982adfc5ab27fd533619e95b0a90f0cf4904948705d14ef630282b7217a199c05694cc933700ec9de49999336266401655bd868e099a49dc93b127e01daaddc0a5015618149d44d8f809a363aadcc6090e49124e35584929fbf0b3c7ef55b791421f24167832d0d5a06ac17442798c3609e298dc617040e17fc98d525b8c120d0410b925b0e494c0e981888caa0f0f6caa09155085d49a6354915c86271214a8392690626227ca825441890a51026c4cd8908e956d61de839eab6719cc383510b8d76442a340c4810d6e1a028f2c48323c947ee0a291faa85315a4a1451418ad217d48a089728fbb1f74188440181c2430a1fdc4010b760feaac8d591111956c62f7870691ab0cd42fe82070fca225c0a287070ce60c4213cc35111b6070c46a8278ab5f07ec0d9422185b6088419455ada752028a885c619221556ae35a9310ab531abc1745257820e4d5492b54f98bf61faa878c08300591f9e33f867706aa1f9c8784af78cfe19c42e185b715ed501e9fd94f9280e1c1aad3c3e3092156962938bea90f70cd443d917312e5568e1e0839cab1b15a4ac651cf8bee473c87954098c0a5022ad0c03f1d19567e20186608edf1dbc879559d866e289aacdc6610cc6039c23a55998bce1062acbcffd0ae63eb2ac9c3552b254a5694a88a28edf1dbca9d5595a2a62d5aac9c357168556468339152a98f055484651e7a2b2479a23cc70d08f2531aac7c8eb21e556362fc90e89553187430f8aa8aa1f0f4ca87512d828a44b28e7d2fb239d562e10b8264ab13151427a52878e5e1cb42e19286ab0f082ca3a481d903a211aac2c48306ee126294bc6f70c3a0f4c94b558389060ddc836883b0fea1262a34c37728d24922893c5ed06ee449ca9d479b8bda0ddc1eb906d08ae1e6aac0c6b7189155fe35c89f8aafb1844397557b88a64b7c4479092aaf3165c82147bf81ce11da2d1c5a30f7d449e893946aaaef12fc80354f78d7253daabac41d0a1143de87b953aaae7180ca5653fda7fa220aab8c3db2ac918563098615159955be03980710b6a1a0a8e9c44d07a6474aab6d06d25fa4922ab5c3bf073d455e2fd86770cda455c8975569a23248ec396913f0cee44baab3c0e30591559630e91c89b5f17fc04b8daeaac7113484955618d5e125aaafc4530bde14dc4478704a34f1c3424191a6aabb112c1528666aab70b34357887c968f008c0138156968b2d1c5a2427f83e2067413f81ce968f0e645a352c18efe1ea4960555980f602c2aabc25127c513b635080ff09da055aaaac6b10e39554e05480ab286a008403581051db9554606f82c899130ddc644554f87be119420c554d8152506c1118326aa97070c61455498df2450c24291c4aa8f19349d455458c0635e434e917f29594586232862722c147e610e91f8aa870db41f85541890a4402a0bd4170ede47c299cc145267154fe2878c10a95b1c0ca5654378d4e50da973c3b325cd432e38090caa8c31c04a3050c98e024322a9ec6b72a0549263559248a98b1ad4a62553b8d4e45baa52c6032949489e37e9226a1e71aac8794c3f8bde30fa919c5f9246554e62b1931c8337066c5bc420d8c2a08327f7c6a91fdd54de1eb83fcaa6b180c33155338bee473aa98c32f1621524e1e484748d8f1b1ca49552f9076210443f91790b8e0c42a96c19d03ad))))) (q (q (q (ReplayFast.packedGroup 6 0x27ce4f98cf49af7497c67a4d719baa33d429a925f1bad358613982ae85fb1044284408981120bf439d8dde95ef03bc895497998fe42e2044cddf1bb20224320c7430a0502266ef80890c820162321c30905e627f2320c56d143a288450f8a230c2e45b42f685971146377440f95e926861b7c32081911bae14d46a4408999ea02244b5868f0d0e1bb437482fd1bb233d499187170a0234bc6d98d7102b6352217ec5031bb102266ef885d0bae177c2b686df0dc2375c6d2812b12f237541da86431b2244441e092bd1ba6352429a808919aa11249d340899baa034457b8cf50112361469782fd02b607946d995df1ac1190e6ea856d0ade07a40698d7b19aa361417e80450082374c3218d129b0b177c2e7857100624dcc65995af2782007c9354d7b9baa034c0f4803f05fa46e49b942fd99ea43b417e8d851af525e609593432bd2217467a80390ada0f2c862845b12f211ec2da8dd31b2210ec0fa81fb008a0eac66a8d7b26e603148768d8585e235de4028d129ae335c467a4d7388224fca6b8c5df0b9e04cc90081909ab33524696c13327c13446023808899e706946734cd38ada15bcada4c9d8a86377a57bc043007e2bda59dc5710ade00dc8784af799aa35ec4fbc1f1050a3e824e2c07d019602624bcc56d03b207b40f48ddd1b2219741e585b48f971c5c6ef474f81825562321c44509720e8a307c081014516660ef82f10389159e151884d053d128e1a98aa682e330240d58a7c8217030c0678cce80b3183c085834f158201642eb85e10ada42dc9c9829a80b316642518b63021617842e7856d0ae2016417685671abe35d47c481708acf159c2cc834680b31664251856700b20d1c6d145678c1e159c560460f96c6042c1a785e10d3a0d445d0897b12ee586419445998ae2007c085859903721a1c5b180590d1e05c437485950c851666307859902160d3c2f0869d06422e82321cd5d1ad60bb417e8d588c1f007c2b881b915122c440b8832d1abe166638b85988217042c5b145858cb61d3a096c60f21b1042e0858ac1025a159e4bb87ea825b15b461486bd1846161461786a50bea1bd43e582a5025a0cac2b38ba105aa25cc44a8893111a207c43f909f15ee0c2c1038a89056e30b4af28642921b177c2e79321083a4ec4051484d8ada15c40f881d28fd71fac025884c832f065c6a1484d8bae17841ad89c50fd71a74b1247cb8b0a04b43e587eb109a05042c2812d1133178434e885986520d1a426c5e10bae1f2c6908585025a1fac14f8d2d011233ca3f5c35b068d022601c85710ade0224078802c8f97042c560474fabd250b230dc13b0aae43922c2c5850b3315c400f81b902e235a22c2c01f025a0cac02c868f0e2e2c441668c2315121ab42fc91130b2a1f2a17ec56d0ae20a4e0fa81d2825b042cb0b8585025a36c20b8cb112bd6308a096c12d02fa34420b3c793031104b609680591b4615b42b8804105e2048c6ba81d303ae0a4c85981d903ea334c6c68dc3018a243459d95ed0b322a92096c0591b4615b42b882fb025a35d40e981d7052642cc85b807103ea334c6c693791b86059c8348d2a82cf01fcaf282ae825b01646d182fd0ae20bc4688817102ce01c409681b7270105c602c8da30ada15c42b780ef270246e40db8dc300ea15fc6da811b073d059e0b8816702f234ac6a28cd3018606a48d88793031204149b745858946007c5888a890672289a251cb11185e0cf451344299a1e34742bf8d1486cf165ca0b419793ee34fa085c56d0ae209ac0eb810b06c658546bb410b84d6178434e83670652042c193856d0ae2075c02c868f0d0e308c4bd89772a96349c51384291a7e038c0b58ccd00fe065ca2382c10b66064437485630dd910a6aef856f02b2360c655936901be0944af89447058216cc6c2436792f625dcb0c410b84d615b4b0a897712f615b42b8826b03ae35dc6b8961b06320cac2eb85cf0ade308c085802d00f2065c54495e30852198cad78d5903562c420cbc56d18521af430d897512f2308c2b8826b03ae349c64e80591ae6007c3f58c2f1622225444988990d4a0b340cb82fd22ee1f4417b920b0b0a03b425183670e9d042e2b68c290d7a15c413581d71aee586c18c832b00b21a3c34d869d0d0e213421487eb1622225444982cd22ee1f4417b898b02161654080925f0dd910a62b68c290d7a186c611826b0ae2075c6b88c9d0bae173c54495e3040a1d0c6178973228222543dc917704fa262c2c28595085219945f3852508ca30441eb8bd4909b15b46148c2300b21a3c34386e90b2a262c42c884d0ea61fac544923316211fae611801f185e289c58885f50fd5586e2f0869d0ae215bc1938151029a25ec4bb802ca2bb1a948ae55e3abc630b2997c139060601b495f527ba65e352a02cc059258e373a6fecdfd07720edc6f64dfda4f637f2b0bc56d185132ee2b78cbaa88704e4872532f9a7e15fc6a94fe787e60e0a6c3cd871c1537a60398dce99cf17d43528fe723e101669a58c232c3e270caf8856d00b2339c2bf8c28938715b42b8932e80b358844e18747138637a402c53b58ada15bc1cf851d07390166b10961f0ada15bcaed850900b20ef4232839c80b35844b1093b500b2175c2ef869d0b9e199420e82512aae0d246bc9442a76b175c2ef85cf08de4c843324de980b2587c38b95da9387) (ReplayFast.packedGroup 6 0x1241898cd700f2042c3e18cdd0ae249cc6658573006e02fc2b683c9234633144268ccd0afe27048c68cd105e22e12189c43510690a2621b8834809305d402440eb8d720b541894049808e00dc040912b021627dc3e1857124e6013c05f869d051210ec05e826b10d6012441a817b01d601e42ef869b0ada34246868d0f1a2a10a49ba819506ca4b445cd84f50f961e9a41ac56d0ade3faa024c10b01020a2401b87c31a3a012468147cb80f200d42b681950ae61d340a38c868f870f2c52d477f86ca0e3a144c571021649cc0408047006e44ac0759375021627dc0288053017e35a46c18195087602f413582891b960bcc1c1d46f0221042e06780d102161dfc6c9808126ea365a0edc77b022903be32c847a80f301e4a0680790ade4e7407740f193864d72077c0ef14764d2c4e181da81df28ec03c87c3197637f4077856f01e237b41c19369026a32e48348d35275e201468c438399fe03c603c87c3197603bc64e80ef01e214d451d80790f8632ec6fe8a390ee204a417c856f269e4da409a838315ee1f2c65b83f308c71d7c3b58ca881e301e42b78fe700f21f0c65d80ef193a1f0c03c8cbb1bfa28ec0788a39195e1dc4077812905f232fc3e588350ebe015c3b588191952118c67c906b1a61118e65d8863269604d46e78af720d201bc03a8463084e349466386390c7e34a416489f7058e089c693826b2591218e67e8ce3084e05d466148358ee203bc09482f90f96015c40c883510c632ca65fd38b00f132ce077812900f232ec2b68cb7196a118c21386390c7e327c65f8cad0a8603640fe82c913ee0b1c2668227003e32ac135838d259216946738c92995f1dc4077812905f201e465d856f1b9e0e0c039841526d61f2c3af80570ed6206422e8cb715ee32a60ac93cc8f9700cc01887ca8ee3270c3b84c9d817e07249b5808127b103c603c8e0d01de01e43e18cbb1be603449b181291bfa379c0228c9d197a00c4078818e993b01e49c587c281e303bc03c81591a0603c469c4af799fa41a46994a3b8d1e1a1c3764a399c1a01e23ecc56d2bee16d23e5cca9269632ba3e1cd010f860422024c04915ed1f0e6f480788f171f0c154477f819e03246564771808a010c6be437d824e36a20e4c0d10fb103be03c877f01de07242ae878a83930df46f481c886fb15bc037837c839315440c840ef8ee201e42b78cc9273a4d346a987cb1a7a079c0198d4d076e3394a068d4f01de350406981c927da4dc20e4cd111a461db46a8856f26d20e0c65383f300fa0902077d40d0d1e1a1c3768ce5008e15bc2b8803d1a9a07240668ca7010200b40778d0b281a353c4fb80d90d1e1a6c2b681fd21ae0eec6a5927b097612845ff41c98f9627dc6728d3f0086354c6a683b71a7a079c0198a390ec21eb451d8d431a7e354c0f38e0d100a49ec0e48d0a947707f48e54a39a81a353c09293708f974d2c3478687281a1bb23bfc7710efe35521bec37d0bbe173c072931e8eff05b466f477180f215bc3b8877f273a50343e585511aad1f2e03c878ba57a373a3bfc56d084a42246a5842719391dc63b880790efe1e2c7068d4a8f1701e49a6856f00f24e7405685d70bbe173c2b6878b026638342248de7147628e42cb8a3d0cc21f2c332478b9c1a33e23bfc771015a01e401e868f0bae177c2e7856d0d0e0e1c3bf8c9d0f164d342248df3281a28ec51c88bf0b2e28f433086ed0e8e199495e888494b715b452d4c9da69a353252dc65d222127ce24084988f97038c3a381908eff1dc42ef83870bae02b4225844914291dc603c87710efe1f2c9c58d508f971a3c2b78687194e582ca06896b273a1bb23bfc77100f21dfc3e589f31b9e151403793869493382caf08df493e701e405687cb0bbe1784049803d0d1e1a6c34e86950d0e15140b481011ba2523c40ac05d03211f2eaec8dce8eff01e42b6877f211214ac86e477f80f227cc3b8807901ba1dfc2a58cc08eff1f2c06e936d07e632cc06383a902d237a40c8853308ba205c40a877f236236dc52d8d351a1200149a247cb8f9615bc5248cb306fa01cc64e4cb38f9610546f84c9da6fa2cee2a88df4949315b42129089084e27ce9b684151bc9238617793c88f9715bc1e195f28ac315849dc40f7809203dc59d477182ca1dc23c5c56f27391dc6672807901e303c46e78073020902663b8809880f3376464e8078879f0bcc4704089808e484a03cccf50ada15bc04484db0f9637642758d2f00f2352409983cf0a4a05b40b483a319aa344c6e9807f01da052c3c4878b0efe1dd49a28db71bae37541e484d8879f148404440798112148467a8079265a344a03ccd7b1bae04a40448dd909d634bc3e584db0a420f3c9da8dd30942292494e853500f201f46ea937519650f3e6bd8dd70f960f3c1de8dd3094228621e7c3a51af6375c0448dd909d634bc2b6856f1baa14d46c2852507460f3a3e5cdd90f96022467a868f0d0e13ac69789f3214e34b46a481591966104407091a10dd6430c37649f3811213ac69787cb19ea00849ba8cb302b235623e5ccf513e63524099937d011235c42758d2f0bbe173c659841d02ba36cc3e585089aef098c1a64d7193e6352404485df0d3639e24f9cdd9011213ac6978d711baa33d46bd8dd7076a27cc6bb8d85825203b46c284cd122a4cfa6c2c56d0ade127425093db1ba5)) (q (ReplayFast.packedGroup 6 0x188cadf45758aea243c00a88d711c924c600a88e491af454c44f875325be17d44ad47bb8eae26fa3d5c2cd10c51e1687b906c8edf1eeca78455b9146207ca894399835655b21c9c6010a210cee2aa8748802b23e400a895b119e06ac19d89710732181c1c943998aea018c01d803d00d224c41bb8fbd0e8a1d0c4a9847d0f0a25a219dc8cf035615d419d897311261f2448786af059a0ba21c9cff3073214441c94399835600e401d88b72b860ce438b8ec28727018c01b803d00d2190c20d401591f21eac0318039006e00540098017007601a410988d712d2256c1c989310c164a3c131832b054a0e644b886fd0ab6007c4388ff3116e247c0ab92db1296254c49a847b028a114c75243998bda184401b803d12e6225440f8645089610741ef83e3126a44f44a5439391ae25a42ba8039007a0ddc1cc897107263c0c38b8f04873315a42ba86af0f561bdc893953b0ede24d444985950b2e25841cc890f12861ae49184a5b8bfe451251cc6ab2b0527de35682cd2a9127ae152907a93931b0c2d586e692771a948b7492d8bde4c42484c03900764bfa438c607006e00f41f184fb084121ae1eb91c88c87190c21048638ad2470a42fc9430cd6252a41ac48525e11ffe2f7870a8f571eac4bb47cba676137a3d5c06500c6019c034893b0a361b042968361240e14bc1a2873b12a6250c49a896912e21e9e2f7957a8f1724b44648039002a004c26d814502ae3a9c38b8ea88f0b115c7dd474d86ee025c720464387be11ea307ce1f1d62056475045a5824e3b922bac06500c6019c034893a8ab70d041c9409980f6030404c95588ab315a443387af047114463a195548993113cabc44298e8a55521c9c2130c122422189c04b008e179c2ed82a280af0d9402b87ff25460e3a007c573001e4b9a184c78b03190a260a682dd1af109a631f83b715490726036807112f1065e8559229039d053e09092ce811327240c440558dfa4672029c24523d9013e2fb85748023013c02480111a16015405f807906e6177c2e780891a2e031c66293c126c210640c8813300a5022602780490022342c02a80890822494c085c01f0a1102260088d1a809f01240088d0b00aa01e41b985df0b9e153c68b80c7198a4f0420c855d1a3d0046008804f0a9e004405f8cc1009e02fc0448011032201cc03887d9147502be2ad92be81130044027854f017e4afa027c055009e01e41b985df0b9e10649e08df1018e336a027c01100aa02fc2ef869b009e494c950801f0a125624283404f80221514027405184a20d32027c011017e0644027884d00aa014400880530bae17849c1944680a7017434e80370d36007c04f85032256053c080404f80a2004402a869b0d3a013c04493610202007c2a293de80a34d5c008404fa71e333c0638d9280230154024869b0bc21a742b88051021600446a680c701a633246a089f7011249cc3078101064e25ac6a295fd032e2bb419b89ea802301240858d2301da015414480491a4601542b880891992031403f8d4124e61f0c69e884d062601e40248d4b06ca354c0278053006a34fc93d819500221d343ff87a726ce02bc0e3410b809207246a6810b00a90726024826880a3012402881c91a9a09a60638cc91a2233920e4c05500a20124085d3dd1aa1014602a804900a2014c05f807906e6173c2b886871a4603b40e48309011233240628d4124e61f0c69e961d0216007c9f984110e4a1c7432f87bd05820b2413581f11a7e065c08887ab04d1042e3e1831302150c260e4804900aa0a2601093751aa107260248d2300aa178434e8d4d018e034c6648d4113ee4d843078d3f003e3514193817f1a8e0bcc1848b4c821715b42b88c99030221c493d4089806e15c42b7808880ab042c02a80cb0182333c024816d1a8101560e48055035e334c02480bf00f20dcc2b687c3051221341c98d0b1a9e354c93d8d4b094231ec9a5934687271f0c6ab81fd0bae178432f9383058d0a260e487c300aa28ea0d7c68f0d3606bc25d41c98216030406680491a9a05b466c40558216033402a8df5019a01246a680cb2a72364a02ac0bf00aa33041e480550216032c0608049017e33246a0843b08f6197c6aa4055821601542a380cd009235342b18df480ab042c06680490d1e1a6c02a84bb0a2220d41444055821601240e484290726132402a854f1a1513262a78d4e872701e41b985df0b9e10842ad85591aa9015629980cb01820124028805500f215b42a78cc91a82352c3e189f706ca128493d8393186a31ec3fb8377105e1322214c10b019a0124144cb3b1a99072608580c1019a15b42b78cd30746111466c41af877a3152085c049194e042c0b68c9e8217012465380bf018e031465b8cad0a9e06443e1868f0d0e04e409d86ec8093015403c80c90186042c024936b193e1f0c4fb8cbd19560a2465a83650afe06bc6518175194a03b40e4842907261e1499f4429851232d424e84a11972151c1e4813709b1072602480c9194106be02480c9018605ec64f404981a201240e48047085205ec0d7442992c633f20d7c0d10092345c08581c913ee35fc3078db90bc21a74699832702b605fc3218dc88093042c42680c3009210a41898cd700f2042c3e18cdd0ae249cc665857300aa014c3478687199a15fc51d85a50dce217c32f87a12c46089c0d744298186) (ReplayFast.packedGroup 6 0x4c6e84885802622124c9c01322fd263e00990be931b004c83243e780260f9a4c4c0132265261e009912a9307004c867498180264302016c013005901de009807692ff187c4984971838625c23ebc1230fae0ac24bece4b045e3eda048c09107e125de009869905ba0b6c10b921c92e3442c887953c92d307548ff81f50d0525868b484de890f123424383a292b7187435b8729210a558a4a5c1230221250e37c91e48e571cac953414f81da053a007c1e7001d24d64e680788deb1bd48a049318d6e4ff248fc6f92b0d246635394a891ff189c47f4575a81a15d2264c44f0991243e38191f88fb30f2c3ec490b8d5253323f3c61f0fcd17de2fb946891eb1abc47a477f874e1dfa034c3bf00d1242606181a88c2b184430a49078df6512a481c6f51fdd24062ed94ee91ff0f7ca4248fd84364be222ac61308a923e637b944491eb0b3ca7942e78d5e0b9a477c6f928e90de601a837891db012c9d248e98be251aa46fc013079a07fc84e48cf83d23252464c36b27390fde1fb85128b5b16b419f833d14c922de3a9907d059e4b8c2de830a915356448b748778b92171c37c848323ca534a438c6af24a9217e358872490730ddc820482b87ee3e2a3f4c4271ce51f6e83692fd21e51eee8a1915522c51e2e15b93608e9b45844d581ff08ca180c31383df289a106406f837300f2453ca5682be8e5742dc2d581a70369111e22384410bd118968d284cc8bcb108420f83c301b611ea2e5c60311ae1d5c2b68103124a4c5c033827f1f1e195a231c03108c516b693689ec871f1dd43fe80b300120e3a2c1c1f310ed16061d7803501a2049c3af4577806203043a84575a14a46821acc1110fd20d622acc5810bca10aa28bc0bb0c6a0d6c8e34513819232a2288c3af076e40f2286c0311c311396309881f1026113c8ef44c987a6184c21544b183be0bc424dc2ff0fb6045224ac27304e23f5223bce7d1cee09bc743446d80261a648bf915a88d30094014815688b7036c95643d9916a45921cfc12502250b0e24d8671092909e60098077231a07fc37441ad8026039c22d918d0dd101a625892a500520e7a033c6030c4611b42d6866080cb17342ee826680c7179c20e403d854e5042017c6a929e1004e47c802f12ee004c4ad85f50d5214b4293852f10be24d2009c01312e100de7fa8e4704663eb200cc71d0c120d0a00ac20b04f1004e00a873b0d821ac4033806506061bac00980690a5a136200bc9431dd10056017897680271bf40178015002600643588ff30e8a256c2b480170c02555427c8037007a016447a898d035a26e42fb86f9058611a44d083f10c42018c22590a30406081432b83d880c74c5c03142c392b63fcc017803d131a1d1400b86012aaa13e44dc80370d561654879885710465612031c02f1396005447a89a100c641b4362883d136224648bb81d18386442a031c53f20da1b9c41e85952b1d00f63a280170c02555427c81bf1fe61bf400a80130032189428b854107e2199cafd801f125500de017851b1359005e4ad87451fe600bc031801900ce01a401b89ad12fe26a43608517002e263c23b89a7073a16d422785972ba241241c689a2806f256c7f9802f002a018c033803d11ea26344e788c903a2237c16182a7006d0746017803d03a213e44dc87450d62182498c878b0e3d07460178015007a23d44e7895b1fe626343a286b100c6019c38e860911be0b0c1538037119100f64ad87451fe61ac400a806700d214343608517002e16d437384bd03a200f447490ff11d907464be90ff132500f603380690a1a1b0400b85b500c63fcc28b847712b600f431084e5130626d44d983770991005e28b8015002e0064034862b03a1139624186c112b61d147f986b100ce01a42da86e72ba212f487f8989130220ac4c34037806e00f43a643f58df2172a1ecc02f0cc620e431288de83a3144c1cd91cc835b00bc4c68377135900ee1aa803984161392017c931005e06b44b4861f0dee00e44678205054e256c00a806300ce0b1c01d88f903563eb40e88fa5067222da0e8c32b0e2a074201cc931005e06b400a806300ce0b1c30f803700761824a27908304c60cac48f820327f2243a017c57512e200bc19581be805f256c01788f90356242401d80391d850f56167929283a3089c00a8037007600f4afd88f912b617e40d585591f4a3eb471c8fa707a21c5c1fa88ee805f00bc2ba8971037f1804358894a805f15d40178970835b15d44b8402f919e0d0448f80690dfa180446786b10a221d0c218832b006e00ec01e88ff04c6573c2ca802f294a21c2017c93106aa187c105872b109e005c033801503a2240401786b50f76261c87989a6805f24c41aa861f04164a64395884f005e493c94988a30ce60b3c8bb88fd1152241c48583d907aa15dc2c181bf035923fe498820b06aa01a437e86010d6214443a18431003e0cac30f8037007a090c47f8627294a17a448083d1253123fe498820b06aa187c43889012532240c94982cf11fa0f4c47f49038d6a2582480c01700ce00540e8893112020b3c94986b50f7617dc4c3490191fa17dc483487192620d5430f88710e5e227c89b907d1112240447f870d1205254eacf959a8863188c2d589250d861d5cadf931704861b9c2c585530862100cacd494b8e861c7a4a1c2e11ded239635391f291af))) (q (q (ReplayFast.packedGroup 6 0x24541cf4857864e4b5434e82dd1371213e29e81592a6d20de2b5838d21591f9619888b68b8348cc54c45bf8b8216fca6a44a3ab26128c54e414b81da052a3e3cbd1054e2ab23c6d1dd00cd1c16a5f80668cdb19b433b896087071f6c8f190fe84d307ac134400783ba4b043b980b1000a001c1c146ef826e4f3a08ac2ef022915e61aa924e89bb1ae4033913f0dee120c26e85c10b8a4454aad889e80cf229439688a52afa48ec033923488630ef421b933c862f12ac2984067914a1cbc2188067114a1874396886d0d6e0c5a218c067114a45444368b868637204c9de406780ce0e4a15fc1450861019e18d82bf0e2e1c6c2bc80670d86188c33c406780ce22948a88bf08cf31ac42d58925262e51cc88986e7079204f40d64579914a019c2bc42bf86362294abe81bf057d15e6abe886d16dd10c645287e5061a19fc33c431b914a55f444b831b086215e4866872d0e5e19b42db8705062e2e222bcc8a5247d10c6452886c8637229443688a50e5e229444b85b7063648e4396431b914a45445c340678a66136c0338502862f2ddc67b8b6c80cf0c5c03381be862f2294abe82bf90da2d7a13fc6c30b5624943c689b680cf019c2128897065648b415f8141114a45443f292870e5a1cbc43686b704fe0c6c29984db0a0221a44df85010c060c5c37787190e2e01ba18bc5010c0618342b68503229e1c5c980427f8c3e55f48a88c25169609fc5514067912e0cac91688a52afa1f940338317250e2eaa18bd1512afa309413f857880cf225c195922d114a45443f284db250e4334396886d0d6e0c5c18d8b6b09b614cc280871704fe019a18dc43117350c5e2998502857f14cc26d8503114a20dc44b832b245a136c3e3884f10ae14cc28087030e321c5c38d82bf0636434c18b831f1ebd0c6e4528837112e0cac91687c7109e215cabe831b0af34334565872e863720dc26d87c7109e14cc28088a5112e0cac91688570e321c5c38d8067057f2294abe9151184a43345f0806f86821c0c31383df08ca45844d581ff057e01bc06c93210af211246e792ab0636431a42bc4db0a661404381957d22a2087413f8c2510ae1fac955485784fe45448668be084ff087426d85330a021c0c2b688572556180c13f8743219a21b45b64857aafa14cc26d862f0d8651cc2b6821d0e06433439686b70a061c6438d83410bd214041f2899307c2434c35088fd1332122c622484f914a45445cd957d219a1cb443686b7169610c62d58b4480cf019c218427f8c5e235c2d5875700ce24948b0895304fe162a41bc8a52afa21b429984db0a0606fc5af47c7914a1f9491788a50e5d19e63e5830f0cf2541224bc81b0f8e1abc47a92ed092d10c630086fd0d621d0c0df843107251ec69d480a6886310c4980478d83fe07c441b4671879611f22bdd143028a50022bcc3df2642036486e84488a530f841b843ff85e2053a1fdc031006600d47648e1b082a3b12174c6a9290d08ee43886af04750b0e2f7925929b508ee240946682c30ba44af8031006619c4161896f07f6252411d8967037e1d0c1958501116a24e40b0891d2806233447b86af07fe1ec441d82370e1a0a944d5893284770fec4a482c312de19c44a885290e2e0cac0188033116a24e40b0891d2632233447b85f30d5e0ffc3d8883b047608dc38688e3054a41ec49945298d6215ec38f89590c0e15e449742c3858625042908949058614a44a04671858625044a883fb12921e344b785298a5225d435a8c49127114a64ac8671109e456429489330e1a24e23c6c39312ce1e34497857912b11e3630395550af71cec4ba916d11421fd45c2893887f70b0c2908940858725444ac8033058624bc2bc896718aa25bc0df874307f6492449c43fb92b224bc2bc89670c021bf401a80790062213c42b880d1012458c1fd89330896189c33392f72b5a39422bcc57925f61d52161c2c318aa25bc30383932aaa259c39d8579134a25d2161c033006a0b0c673896e858700cc01a84fb129224e424284bf0d560b0c410881b11d645642bd85bb09b91d56018803518790ba61748c5512b119c601980350bea27122fbc61722510ffe0198af685d325bc3588ff30e8a0ffc49c88cd0c124c64aaa871f09f2252419580330bee22cc17488aa8bef0cac018803302c2248c2fb892882c300c40a286710f1a05821ffc939193a1d147f986b10066259c49783ff129213e4390895906561d5445a43ff8be60ffa5c2cc99170932767f9839309f224e449789490bfe0ffe1ff8c998d5e23da2bcc5ed0af10ffe018803507fe47445c24c878d82481a63dc91b221e41ba4b8c35712e13156019803519cd0ba616782e88af300cc01a85970af130f622b83fa85d3120c357946d0f9a0ba261ad2fb20f11e3e33f83108f1b1e3c24187f528d919c63398671006205140b092c50f192e16241946c969b1ecc11b4b3b8d6e27e257bc7f50f9251b433f82e8938b1a942bd423b806200cc11d48d38196077446989c495db07540eb807500560e724e7c6bb071a18641ed8485102210aa009c01323211fae00987ea939b004cb0c41638026058a4c8c013132116ce00985b29397004c6c749bf802655124dcc013243926d60099498872f004c1cb49b3802630f24d8c0131a7526b600990628c5b004c31649a9802637aa4d3c0131bc1268e0098ce09343) (ReplayFast.packedGroup 6 0x2626c9ceab1d5e0b847584b3d9de23b8c1708ec6965f17bc9858e0e96372c6c59e8b2f139e2c9a589c56d26f22c4c6b28db91b4e364c6f94e0f8d5256c26d9c0350062388a6adc1b7255236ca6aacd551ab534ce0228d329c173a440918eae962718e452784531625369695b94249b3336d46d24d55819e35526adcd5501a6032c7194cad8792190a119c07904be32b46c68d990466356a704c45308ae2f0a288c3a90a2137f66fe90131e720bc47e94dfd9bfa3cb41768f249bfb0bbc1798fc89be33cf47a285731e4137ae17782f31f9537a6297935e9bcf23741ce4de18baa56626efc07f02cd3776080898691bb15bc46e4dd99eee18fc7cd4d8f8082363a6c8c0411b2134fe0678d3e99ff034467f4dd78c6646a26eac281058134e669c8d3e9ba70484a6881889ba30c543504dc983c607a47b64d3981a634e26dac1eb03c607a46d48fb09b4b36a46d24db38ae21a826d4d0e703bd36960f281ed1f55368e1168a8086db0db41cd4d9385c22c242cb8b0a9b2301140218f229b1f010c01f8e689af701046bd404b809607c403b4d859b0a3ba40f38ec09b0b07940f68eca9aff05cc25d4d7d84364a7a6bdc03f1ccd169666e85a49953011c65443f79ea6391c1fb8ffc9ae3012c03b443f887e1b1a6acc52f0e9135566aa80c901a2390a6aace31019a3dd269ecd3d1cde03047184d4b9a96355406680c71c1d355671980c11ce1352e06480d10186384a500c97d1401352609381211d25351e02380d500ed34fe93f91871cf534f606480c31c21190e321847c9a7718bca394b7794ea29f447e8a7a958b113c5ee4ac38c722b0c5bb8ac49a73031473847c78f8e29d42278a768f8f18e415387c7089e2aba69ad0530a6a415a699c03f1cd52db61178b6c9a6303140658e0e82cf02cc8d881669a5f04840948e96823b1bfc07cc0f9023926f653f82a7156d26ee4dd8597137909be13782731cb934a6098811c953b0d3c17682991539349e2518ac09a4b180caa74d1f82764f3a2ecc6ff0bb2174437e87490dbe199268ec35306aa2a7a68ac5cf0bbe10723b6c4271b6e4b643bf409b819a1d4423891b10eda4f14226809a83c307847f081e31f5d07860f281e91f51077e0ef81e103d607747e641e183be3efc0f08fe283bf077c0f681e91f89344e0c491bd0161344609889ca96ff18fc2e4905e8f1b120c3c6412f8c1e057c0974adf96fe0d5c56f4d0f94de27b2686c15d1c31001e13880069a13056471544b1824612c2652cd811981282e0b78738941339fc2138ffe940f068c4d3497d9cca109c7844037806e38244be4a058a421402500ceeb1cca3aa474d8ed5024632924f4ca192286286a4f3c52d143116fe24185bf2429279607095ba93c728545118a1d1432285c3d38a2493c328045038a0b140628145048453139d277e4f289e713be27844f187bb13d133fe0618e8299fb04740c04cf993120dc40164cf5866a081c2fe95b30615338e3f5890e89331abc24c46798d8619e2670c989223911b634e846c8deb0f6c30986f499bf18bc9134013808e004a436c0ed076a21b266ec12902563aba66cc5df0bae112266bc4271b6e4b641c843c381c20f0c9e840ef879603ba66ac4b90301334609d84d8844b08942f44ccf889e36ba666c6b7059e21dc65f4ccb834600b2663d4db24324952431c863114133162b481ab24452eae25f909b29b5208e92f8baa8f3b208c3ce4c3d8c6a30f2661c6ab0d5e27d265fc145062245f444140e98b2a03a2411c82310e132f62418c98997706ac7644c9d8046327265cc19f03a532de1a88a0c996b173c38e4cb390c620ea2bdc20b0af52dd635c86b50d6e2dd2657c4571b5d32ae0ac8eb29953036403b42a182460bbc1504ca585e20a82651ceeb1d7a3aa47158ed51d3605641ff4c9f840e15ea112c1a1044a327601082de920f082c9fc463b812e17cc10383d7287a051441e8841100e1ecc8bc83fd289218ec4834c99859a1ae490a4c55809607d403b4c3d817646a22c1c2990b06060261ac2cf090605149628496984b1e3c44f916c919f049c46749f38902519c4f94bbf914655f215fc145065e507415f484f900e44dc3ac884e9757437c4b581090d8655ba5c4d09b2af92e1e07f86a123c2055a5c2d1490a012e0ea998377186924a64948eec96ef2b7c2278ac8946f115c2268a3c9457294c515844f146d2dbe1ab89dc846708cc5b6c57315012daeadb94da969318444354aab8d564852550caa1177e2e0c1a88ae295432a84555835716912a861aa835315412d2e0a294de85cb17e41724b458aa6524a57bc07500e21362572c61d222a54f48a886b916e92b2e2b983b310852a8e3d5883a8f1f41f489b8145280a137c2e4878e938b1aa419894f6934b0cbc1ea49998d5e469a4bacf1524be4162427c3d70be2115c42784e092cf250c41d496184160d54187495f8a7a223c3854959871a4bcc41e49538d621cec8a4493380d60c0a497c2dd029a0c8a494ceb302be3882491ceed1dc20bb47674809839e07cc0fa86e887f320241fc491d86ee45c4924467d812e49121fac3f50cfa516242dc6c110b645ecaeb86e8922b01cc8fe48fd8bf64bbc8a1476f8ede536a47bc2cf10c522de21a8530916b185c3088ae49167084ca8d424981c209240d8d3a9036122ae09283ab09421332436c125099a)) (q (ReplayFast.packedGroup 6 0x48da562cac51795356602f8278892b146c24a4d338d621c8224ac52701ea497c24a4d299f3a313681a815b1ed10576399815d1f0124ae495900081e704140798c4c9a1b05647294cd98a4e1412660cedf1e2e18fc7864cada0aa402431f905a987f0944a1a4c39ab2e402a60ec3c908f92c6e16482c70c66489a569c6390ada575452444958a023c5206cc0d904f111de569838d1591097624a847704ba3fda589ce8502b639b20f8c41d03e110fe21f8f76953b3ab470e815f1db103d629780f492ab0d24515492b9e82405c7eb8e8b1133048c17840a78106029a031c5d500c5152631c8898866b50342c540f5866a4c8c19a85490e7603d49ef834d1b023f040b286391456278a476c02b092121364aa818e81270f9404943358a921cec36f873501ea213492f833526c239a46c08cc10c72574c965947d11330d2409789e2866b39a46c08cc10c722bdc16495d3097a149c0c081311a22136436383c51e2638e46f0947d0669213607a85491b0218e457b82c90e761b7c92f80ab0a12330431c95d3097a38e429385091cba389c6ec47419a520602399c7331c9205647ad473382b6336237ace291d7516be0208f3e8b1f3a7c0ac8e1c8b17173c2ef8418866b30742cb8b9b15062f8461383351815159e50e8453142911067ca902902be394a21fc15f1c890fc62f08566850b275c15389dc84bb09dc7e141f189d6141207ad25f03e203d212ac69d0d3637720f8c7410e7618e46ac40f581ea1cd431c825d04aa1b8c36686d70e822bdc1468733050a0284660873b0dbe1bfc4f183d903e21b1c21f8d11257237a4a4f428582ea0a142f0895d272e0a8c88442858c161bfc2c580ff264e33820f8cda70c72278c0508cc10c161bfc1ec81f11bd205ec10994ab25ae3bfc1f8828508810fc610994e683e3028466086392ba62bdc25e8e6903e10f669b78ce483e318e437f83d9048a4424151884d03e2074c95c90cb12561a821eccdd90c72278c71c8da70dfe4dbc1ec852716350f660db92a904b600ac01395a70d4109563a08d8104aa04dc39a825d198241a44029456851b018402e84d884ab1d046c08af70dbe097466092a1278209543638d11293d095612e87411b02029404393c10c720a34012956b0e66112439d86df187e008c2848af70dc603d437f84bd036e2c4c9d482550a4e38e458d42f185e2001a1b6c8b907b1097692f85490e7639a42a480f50e76360466084bd0a5e390a07ac63901ea0974128940d0a921cd46c08af70dc60db439a854907924b0c14684110876257466d8d831b9636ac13b8a9c86db007c2ef869d1872020c9ef8e0a84bb03d42a48af70e6a007c2eb85e10b9e18e444c89a3049a23b44e695bc81eb152407a4253808234ca07cc04500823c6a07acd810d9a1b5c07a80f90496097412992a086d70f141b5838084a71bfc07f87330b1617a4a0a831d285503e637f80f50dae1b3407f86df0c721cd439980f9042614bc0ba825324520a8ca5592b911da26241b786f484a71bfc1098af702ea48a41518253273217a41b684f307e200ac0e940f98e661b5c36680f515ee360431c82c70b1e14bc3058af71b021bfcae985af01f210722d7c60b0dfe2144350831d0b15163e297925f01ea1b8c0b9873b0dbe30fc57b87350b1e149c656458f8b5e163c3634cad8a12075477f84419d3237ac65640f981fe13cc709836f1ab503d639986ff01f21cd407a424784da414a07acd8101ea092c37f825d0bd2330436f825115ee1cec21f8247053632e461c42479bd2060207cc13101f103d63998d0d0e76360431c80f50c16091c2208502995b2d4c5a88b5712322d82495c02706dd11061f185232ba61072123ccad083503d639d850901e9090e129892a823b36646da8fa303ce3f8a07ac6ff0dbe1b8c36686d70e761cd46c08639051a03d457b84bd24be330461c869f048e094c12182c70bd2047421f8527088110fe2d7843e888311044f0ce271d710476098811c888307c44f084410545091e70984f51ccd03d657b8d81049a091c6ad84ef06de03d46608e679bb2389c7334dd99bb23e52713cea702b2389a686c73b078a52441c083e10c723434734c5270a0534366c08e1b0c1f14bcae9412f825e183c6868e9c9c5338a477b4367944a287c1b38a209c5b582c6539609194133660af8e2c82bb38d40ae8f48892b125423b48b191623362733ca1f14362864512915d1425397650d8a1d144a548c5094e59865e0cf45cf4b1b967a307458d8aff16062c14352866a9ca3027c0508f289c8728ac50e8a15144a287c352955e9c830bbc8764e399dba18fc7894e33824e43aa0f8c1f1197131368348c39a9020d1a133c5cf0bc2099a4f0c63913c1163e2c7839b0056073a4f0c3a11bfa2782618cc31189a30c42278c389c63173c2f082649c473e6c72c815f2065382e79480a49a93174c9024a378b9a533a515ceb91dea057c713436d8b5e0db2514cd491c15162e37f80ff0a4e53621d0c639145628dc2298a2884b30efc1d04247848e09621b6c6ff0b1e1b1c1b6858a9c37182c20f4c9b8ad215ac64d46f5833e1a8219ac207066a1bd270cc8f1065a2a1a1e3c2dd0059096e12d83c69c27174ca384e119f6a40ac2b990229be72bfc2298b069b4f17bc2f68c20983b30745fe8bdf139e3022136c3b3075a40e204cc22b04da) (q (ReplayFast.packedGroup 6 0x2765148edf019e09040c08a0103ea02740cf90ab25ad09060678d4726c24d7c0ec81f5044e09ac6c882a906121f0422c8470816f090414d925f0c7202dc2c6850101ea147456240b78536001436d925f04821b9436f86390a42140c37e80b7080614ac4bb90db256e2c6c0c08ca3013a067c8558db4816f1b6c37286df09a61b141e68d551946315405b90db033e2022120c29b140a0a6c002925f0dca1b7c12084110a56159a3bdcf8d0eda3e4a3b0c1fb04ae475a2b3c6df0ace3c32120c3f31452127475e82411e56391c7a980c9195909060678e9b04820622147c11301da3a72120c7930ef6044c69f80ed1c2d0276147819c801b1c5c2844005800a15846f5400b8a42140a002c4af136a497c75e8deb053618e44da8c1d24be386476f84d124be127478b80cf0242010431c8c67081636cc1f981eb1c563c141d987610ebe1d443d6876b0fe21dec08980050016003404e824106f6089c1538ecd0b2e06d40e38ed4983b1b146f08c1c9c33497c74d4deb936a497c6604de18a1201b435889b69a7f1e4c3ca877b0ed64eac0894cb582420622656c12101da0224089469981da4cfa112c6990449215664b8bbd1672215464949b58536264e38b85030c72147c3a44977887636a22bfc57f08351f5634e897682c705ac0b1460f8d1e183a3ddc14d0f751b4e37c94888cf3180433c4115824204522bbc03f0aed0fc62eb83f084db0edc13641ad879206b22acc6190ab1118e064846284d3034c13446c98d9226d214dc6d305361b8c3728cac8da70a6c31c86dd0dca1b4c371852b0fa90a6e92f829b1e292386022803f1d1120c606780d120010a6e92f8e190c720a6c1e4852b258516be02285ae8bcb1a1c65a429ba4be0a6a2ecc70b0d4e53222c6c52b08e50a6e14d8f14866b03b4470429b85361b7c6f042ff81ca11ea14dcdeb1a7e1484296852b02fe18e46d486d7095e12ac2568047097a1d242ec87150dbe0bfc2f2833521b6264c14d834285ff27845098a17143a286c4188a148537278431c85e525964aec709858d216e0a6c0ef856705fd37ae69f8917069e278425e852d0a5637aa712c52d0e91245e2578180816b031405a8917055138763818151063e0c744e68a0725b9386e7fc8f2b05de3f92576c58915d934fe69f93231e2934fe0ba8d3e9b53036cae946ff8dfa0d0437f4d3fa64634fa37fc6ff02ad04766d4811c9a7f34fc70cc6df1bad3826381921e9a7f14ac69f4dfd8e060c744e686a09a7f18e4ae9805b0dae14b425581771bfa18e423983c925864adc69f8edc9bfb1c0c18e89cd21b534fe36686df07923bfc73182731a7e349a6e5c6392bc6372c2518b889a7f0a648ec91a9215634fc01583809bd7159c6f5414b80fe052a6f9c2ef05da3c9a6f5ca1d1712289a2bfc3c50afe52426f4c0c3019e39f26e4cdc91ed607947b842b5856a0acc03b4de1aa7215846eb4ddd9dea3ae40ad8ea685bf049c0908f2e83434ecc16f81a104c1376653a8a7b228629f2562ce09158920ae4158e349baf38e47854dcb983634f653f8b9729fe2d6234bd11f0c890bfe6fe86971bfa3ce417f90129a633e7472d81591ed123c647892889a3f1ac438f4017802e3b2a063c0c701a639fa066c0cb019a400a684cebd1a123aa200cc019068d2c6e6988d3c95a73604ae94a0b82be38aa4fbc44f142903d67528eb502b23892031c0f52646018a4ddc1fb2551265e6e58ed881eb146c07a4995a3724d92307c68726861ba207ac63901ea360430748b38d7e27da42dc8f11c322c3a3ead2b7136d04f62ee85cd2766098a07ac13d00c603d40bb917b079a18e457b85b48f77054416d802c8dff007c07f44079376114c4ca8597132d04f607a806302ee1b049038527027a020c36080f50e72175c37f8d81080e42e4358924128b513fe03693b6880f18e457b9109080d04f627f806301ea05dc3608739240e149c31c9211078a136409e92472226101a27fc6c101ea018c0bb87390bb61734293863915ee36043dd8b1b09fe3c523ddc5012aaa101a39bc7bb1719163e8bd8dd680c7146c031457f8836181c20f83e10701018e31c8d810c1e018a0cec19d039d15262c78eac892b15fc805406395ee465403144078a0632b2031c6c101ea2bdc31c92071b020b1c56986ff24be12540318ca51bd2149c29784070e6e0d7c2a490b923da4ea496b860706921f522a4c0f515ee2b4c37f860b0a92254caaa824b25ad152607a86390a060d1c69489e2880f1b0439c8181026213641e291c10a0650ca031c063092a14bc29385490a06101c4a9835f0685101e36080f515ee18e49038d81058e497c5058d5522f61ce490883c509b204c409e81d51945018e24a860b0a5e149c2a480f515ee18e436092071b020b1c505828d0a06497c4a9871910b61cdc0be89b70dca101c0318263254e347a203c9530e321b0407a89b70dca182c56986ff080e17a44598d1f9aaa328a42dc60b0d821ce42ee9211078a26c442d45498c721b0407a92071b022bdc1638a0b1202106c39c86ef06be347c8ba85489a3f106c70d83e1273a32b2505c6c11a3e48445054dcb9dae0b8475f4db59c5a17a420789e09a63033c698457f9f8e15fc7ff4d3f8b9a53d269ccd3f1a711f567858df314de3be217fc12305fe1f543bd811101da3a92495d001125603147454d998d62) (ReplayFast.packedGroup 6 0x1cec44d404781f20054154931d06820b04362870324be1ac426984d1000a0a6c30d87170e2a288c172804719524d846ea89e11bfa122405d92b70afe0242172c70305c9186e38184d30d8a134406c82e5922e0c7486d42b9897a1d24281897485370d6c16040158a5a00520d6c2e51729005629084d109a603e440483430e0a24841a387430dfa0e4c35882bd0576005430d86c501b20a6c48b834f136e192412183d1117623ec15f894e802b03e440483470c021d0c36286b1054a134c268832b12f62e8413c81ad05724c5c5608c29002a2d8a382c2bb057a01da2fcc35316bd03e629680f88acf2f2c50e8bdd156e2c1c53f8c1307a6503a172cb8d21fe2e6207cc52101f2159c26986c514021c1439883930a0225dc5eb83930a020d0437b832b0c3a18043a189250d622d4c5f5893f160229e45f88bef07b612b4166856b0bf20b944338629040a2ac2398c73116a62fac5eb8bf520f625dc5588bc506ae55a2398c32b17d623145fa4705940203e42b384d30d8a0cac25e870507261ac43a183410a0225dc39886f715fe2d445ed8bdf14ee1abc16686b9090615a43b482e48e6318043a189250e622d646038b07182a1ae438682cd0ad6259a398c6010e8624943588785129e302c5ab8b0514fa302425682cd05ca18a4833873115691e1637b83db0e1a20f489f8067069e22a43c2835714da56345ad48a98c5255cc18984ac8f0b266454c4705940203e42b38943183a1c145ac8bdd1796306483d86a711522ada382c56701f228044a18c1d065626d467b907b0e0a1a9c916888d20ce1e145e48b5711522ad23c2c78522da2f3a382cb61181e2f4c55f83570e0930764bb89b596a22f949068bda928728042b3832b136a250c6078c0b260648b24a1c70d107644fc44b922d16c2309c58786b90ad60b344a14a0197ee159c5008c31072630742804c319a0e28042b384bd17ce33dc4bb8b6318222c445ea8c2918460b3424186bd092530764bb8be6941b49345064a01897a30444cc8b1093831b5c6fe49b58956235a256c7430c0212b24c9c4030ccd25de4d586df121b180ca5b428392e617d448f889481f3159c269832b121a0d1c30083930e8603e45c88521124a2fc435a8a17127e14045f59095156218a425640f98ace0d1c48680f90a4218043a18925182a1ad45cb83930a02301c4d5848317ba4e144fc40f98a42159c1a383930e86243428089ab050628545c780f908df0d4c5a8428387261d0c36286b10c02134c268832b097a0d0c4bb8993129e0a0c33495cf0dd2104423789b085071d0c30085b308de028414190969327187438683db107a44fc4098067069e0d549de89dd186a2a624bbcaf513322e52486c56717420d1c29087430d622fdc51386c50656304461a8b10918b44e489d8708917f419c84548558a421d8461648098a4202de00280b71859159e2908567000a12f42c6876197e6303460b8b0d16be266426e8be306ae41ec55e458d800a02de5f98b9d181a288c60b8b5f06a602da2b3c005185913b616a82cf15e112b6a9a866708de16ca207d18912e62a021d0c8bf1186231430e85f52b550a3e42a8ae0850748442ee927904c50016141828f000a1344269840f095a577c1d08717192112b603c83730d1e177c2e7868708324c8448687171ab10e866fa807906e61a3c2b686870c72134426980d9222222c46b68c3080271f0c2b68687002606b40268d8713810a0e295852d0506103c1478005074209442bf925f0b190e8620786fd24be0a0c147800509a23c5438a8567187e103c002828f095a0a0c37e925f09a23c5435887150ace12a41d08e0906850e8698e925f13c20e8478542838a4200143b0840f0682094428087170e361c6430d84ad0dfa0a3c26884d301b20a0c48b949b08d24e349084283800a1d84256840f0e2e1c641a084ab09da134431c81ff06c60a0c2da4761881e1bf438c90db0e2e001430d84ad095e12a431c905d09a203641a185d19c120c540c0458d958a3c2a2b3c28b265656b4012938d2865107e9d18c1a85170a2c20f40d9808e0362276d1992225119e1f280bc887b01546e88346881f18e4154ce2500160a8692f8f1485170f84a2e428385160a0c2c9429b8dfa1b1426986b101fe09e400d8156835b1b1426981ac851f18e400283c90a564cd205fc5ef22421ffa002c29b132637fc00240138d1e1a1c4e186e8800b001436f801302ca02fa120d08f0e9d02fe00980050276064406b80bf0ac21b9492f84af048212ac7868f011d523a6c7758e6512fa0a82120c16f0025067e1d48cd6827b17442f1841c802712bc00940fd8946584c69340f997ae2e3c5ed8bdd17ce02de0a2878c813b0ea48b24013800a1b6c362829b013a004c25485211c12020c28180fd0dfa13b2009c29b140a02dc22580050536027499186db0dbe1b1431c84bd081e004c254852d0a4214ac0bb93df1c124adc37e80ff21b6526c0ab80231dbe42ac1958299027a372a009cda9079a134c2338c55081e1b6c36280470016004c21e86fd0a4207ec70e949a816f0a6c502829b013a001436d86c5095214849ef8e0908d21bf438d949b273a484204ec29b140a18e400283cd053602dc63386db24be1b9436f84d3093a148428186fd095614ac86d876107f610545148f0d013a3de478f80f91f0e37240699181051d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40920a3c009042a0fa41f783e30bb6179c1e881472b8a181438084f32b3a0704124940902ba07245128a19142a283c509906f0bf6381494a424f83ce2b2a10ac0090e024c140a395c5089656740e482151f3a3da40ad82f0842b00240ba81770e024c14ae2844b042a195c32e82450d0641ac51582f0842b1814492896904b9072655392e5157d051e00481c907d20fbc1f185db0bce181438084f32b3a0704220815d049e09240a341c980121c0498286050a4a0854ace825f04b642344c7848d0c46192c32681c9146e0e8c7ca8ddd26be3e443f48a1484b71c04982825a84bf149438093050c0a110412d898f0392377212dc177087508563028009057a567410a898f05ca19340e493cb06e637740d28a25141e339c19889f4842b149430282270c7205cc0ba8177042a188c32586470c9a22740b09005106234d447081eb05621f049aa8d2f1c0209ec1dc904a842b181438090c9042a096c32f82452919096e98286051bd20b7c697825f04b60fec22380a127ce16cc370813e888f18e432c83c31e263a6476e8ec91e0607ac0208aca85e3285c5128a190d4e424c35b91e884bf1084515825f06e628946798a1e85bf37a4835906905be01c40e784a31e763a1c7fb901505e23f5215ec0090a4a181415e898f03923774220959c857b002429286050e025674220815f088e197c32682bd2872395c29a8e52888f111c3258a3725424fac221c4431e1d111e30285e926aa28ac7879291088714d47854441942e284c50c895b142910ee2518f848393192c32681470bb6191c27a848f23421a220a3c6050e02263c9f384ef25661b2c36a89bb0d4100260a381c90e923e7481a800904621d2421d8bfb180e306c60c8c1717964464a6d443fa48e46aa21dc21720b204a438183f30c1614c42238425229e3a3c21c84430186415482683b508c21174626881702e646fc4558f4680133e7482c90350a6a41542988439001231340af81511cb6038485c914f254107260e484ae872b1c142984231983229fc19f8a1c839317440a38703039240bc7c081290a6a40a481a865f0cb2192c329853108761c147f890330462109474281eb077239249e291b10aed002650d8a2700122892156c0c31bbd08c607087b0839317440a385310e0a1d840e48f9d189a057c3a541c9828e174429887050ec2189c2128639087e3e640e4941b02ea05dc0a681511c6a39cc9938f8507ce00b49e287770ef21f1440c83950182197c7bb823104e60ab21cac4251f2a0ed46a58449072a4374415845e83931c0c6ee815d290656ec0e4954d0ca201ac1819476887f1d8421f94350cbe057c22085351cad1d862d68a24887f14c431c907b0ec2057c0ad81850f0a061c29a87690cb222dc21d93f31c46235c470843f02ba38540f583b902c22a940bb82731c991e1672b941b1ec91da6220941b1ec11d865098a1b1432289c4ee87318c3e21aa382c703042e18143ea885702ee47d22e8c5d1028d1a8e89c91ea8ba3180c38185310c4e4aaca26914f044623fc995889d0b5624320a3c5d1028e2e7a30dd13f00cd051e25785d10bee40bc7c085350a6240d4814842508761d2432f88b71d0a37a48128c0f0252051c79a84a11805051e0b98f5b028a051c0b345f7981e300cace950b01d517b62b485ed217503ae4d780eb16c11746257857f8afe2e4c5ca8ba12b022e422bfc57f205e3e0429a8129205240d429888b708761d24212902511c2235c74286390cb2197c1d58161018640cc7f881eb154a43d4238884304e61dcc940887a8aff0cdc51383370afe286a2c6c6b916a915fe1988b0307235604580438f86a62bba004cf9d20b214c40948535084a415445b843b209a3a3c1d580c302ce0624004807f0f261e6442587f7071e17dc1c844af97f6301c60d8c192b022fb2256cc1929f62e5a1f5c60507d50e862e985db0ccd04f609e9211293507760f581e303ba3e7a137c26f1da209c473042e58c9650ca154d2e10ca617a214dc3ad076640ea123c72d113e41f43a9824705361f9467a8a6885372ce49748a96848f29c45de41d7879a0f2433240b78a22091a00ac3cd079219a2009c52100260aa414d4013802a02dc00d805b03ae007c85c84d11b9e177c2e787170a02107402d857100be06cc36285d70b9e1344296852b00b211ec17286e50cc613446e78d6d00250b962eb85e10ada1a1c374865d1a42239c4b2894f127e24dc48883570d6a538205bc521016d09e65f98c1f06ee2f4205bc01503ae09e41c985e50e7602dc154c1d7002a179439d8393003e001425e87eb0582215214dc1d7002a179439d8393016d09e60eb84d1002a373c2eb85df0b9e1a1c26986c50e2e140414d827909590a6e00a852d00b2075c00f8005097a0a6c3f582c10ec10a6e00a852d0b1a016207cc079006a004468d804101f1075e29081d684f34c8413c41d7802a140c70386e31b5615b42b8849d068e1fac0eb8d83095e12c468d40f9824603b4a4e40d98e92381a023d1791fd1005607c84d30d8a1344023829b0e861ac406c8015263a1c0c25484af0ba2436a14dc52105350a8624190fa8537011c00a80f909a61b14268852d24be140c98e834d0576094415e87051952012c3ab84a90a560a6c15086d705c90a8628182a085370cac18c843d13c21a8c46583a1118d011e29080468123) (ReplayFast.packedGroup 6 0xb2477f907b09e63b72278c89b0d6210ee1a095b888730c3c9918177083e3bfa187c1530a624c8c57b8d81051a05d40bb8ca527be140437e860707be0c3c0a68ce3139a0b1c21d8fc1087213c45fd443995ee36041ef8ce3058e0a344e6817710a2107421c85e9063e2062278c4f110332a7449484f3937a2b7a278c3df0c0e1bf40a08717063a0c7c96e90d30bd222d421c8cc119022b7c498443b8d6249041a0914f0d9a207451b430f8a622bdc6c0843b0592050460b8bed180e2fec5cb8a7f0c224894498833310822a848bc8635061d10ee23493df0d621bf400f843b01fe055c2488c9d0d4110ee35886cd0f8248da0a9d3231b020a340a08ca50e0213ac292815502a613cc27889b308760e4c43188191835218e98289d112a920665cb8819066e306240ccbfb156e1adc40c443b98362b4c38093231b022274454843b21721ac430495550d9a1a8416586f717da2f745fd8b071826120483786b710c522a62ed8f0a913b4c8c44dc7491e2922666038bfb1832220c89f8897049121ee6038bfb183229fc441913f11a920fe1828c0717f62a8441f486798320cdc5cb430f82820a7c1019385061d215e5ee91051795215619583332b7229fa40cc8190af1212e7518cab1c410826104807890630b2c5fd8c1b180e305c5f68c1309021adc3088aaa9057020c37f8fc0903b1bf40418fc102ae420c0db88ed1ab5206683f89609013142478a47e997f6306c6038c19160e1adc83a47c186562fec60d8c07172e107c907440f881e25cc63147b18ad621fca2986b518f11e6e16a92168f33031444c45ad83d216b23c2c063182d176e5628c16866b40cc8108f5b20220cd479a45d38e02174c2ed83e328711de66978eb68eef2b14932476980f20dcc68a4761935a13d2329cc010ca630aa3a5c0311c3d1cce5e98c0f2286300a36acbf5097e300a365cd930a6a2cf2346c65708a61742342c07300d611ea338d4252c4619760ff86ec8caf2fcc25f8c008ca72f445869269181919466018b9306622c0a2fbce370a6a39522f6c93d097e25122e8cbd7097e2f622d6c07f1ac1024e10f80928b4f1194521457f87720ed4829457790be1d222adc65f0e9113be38084e90a4a4c149af44af85de252a230cc510e5111764358c3a889303849f991ed08250cb62ca832c888f1a1434686ec8877181ca4643fb93b629cc19c8af8872b1adc35c8a0286db1b5436586a0865b156cabe42b196ea1ca20b3c0c302cd070635386a50d522c820d6d547265503660e6829c8003000434385cf0e4a03640e080010d0e173c39281ad046236fa0d6c1ad0382000434385cf0e4a36fc1ca84ac849f01e41b982091a4a14c2104cc1317da0ddc5e541c180021a1c2e787250382036431c8079006a15c46a88dfb009208240948cd32bee381c3b886e11c06093c0dc8d688383000434385cf0e4a03640d68dbf072a15fc2fb8b9e835b00044d98fb2800300040d681c105610b5e35b86b916e50ac65fd8c0718362fb435b885f037e181c60b8bcb0c220b5a0e0c1c1035a00040df8bfb172e306c60b8c1317da120435b82b1083e445a158c6ab0ad21bec450887f05aa2d620d6c00106da00040d681c105622fe45fe8be9178e1e6c0df8c00856300040d681c1065a070415881bf07f610ec25f8a7887f710ec1fd825b06723e0429a9029122a4fcc51590690e65096e12d8b0d227e2294a6d43fb943e15a41fd443b9f3240bc6fc83fb02b6057c3c243fb943e27fc4f68a1b1166284a16fca7915020ddc53a41ad80020b7c0d642bd8df623da0d6c2bd17262e4425f836d03590af615e836d8c0e217a15ec2bd180a0cb66118c1117aa2fdc25f90fe857b0ac415e8bf917fa29ec5e38b0307322fa215ec2b10d6e0fec19685ff057a06fc21d42bd8d6e1bec15e8b05161228e4580432d978a0cb41b644418c22537a21dc43b14f63004a7f8b5488771adc22083fb040e111c2248b0508762c32224c5690d6e0b3c356954916d63032223cc09183e0f5c6de90ba87f71bec5328a7d1bb22a0416783fa88832f3453a8afd16d62f4221dc3d70bd90fee2428cb2865b29d41968afc85bf0b7c6028ba105622a24588832d17ee0db625f902e85bf0b7c35894b885e329bc9388a6485bf0ac416f8bfd14f62f1c581852517b22e0c5f442df85620bc457a81bf14de0b7a178c2b1037e0b7c35b86f7057a2c0457e8b0d08ae2eaa15ec2cf065a0af216fc52508e6085215eca79150229d425f848109250ac635895b884f70cbc57f425b960a450c57e4147abce19c2004c81d0a6d000600481c104b6051c0008749001209ec292903520b2278c19b82af972612fc5c842a986a627fa13dc001001230bc6018c2b0a4a2f942298bab17e9000600481c1000109ce60c8a1d067a2c1a12fc61d189d0006000825b801230642568c1b0a4a107c5ee8bfb2a7a227c3a9824992e6304a000c001028f070400440cf8b5a28945438339161d00060a380090e0218e4478902f1f0204a429a9029206a197c32c864b1fe240cc06781eb07720db4000873323de0aa2000c17702e605d48108f351d0a09cc02082af00022a9210ad02f1f0214d481441c980e654920a3c009028e07060aa898c828f089c31c8147205e3e040948535205240d432f86591fe240cc06783b903d60ac43e087fb0b4e15f49f8816104f6)) (q (ReplayFast.packedGroup 6 0x3d65cb8c1b04be03d414787c1037d0a3e2ec825f84be306a027c6ab009d097e07a828f04be0a3627d839284bf2fec147801501ea0a3415c86010d621d0c0df89c90656107c314852506de0e24a74861704bd0e265b28b7d16d20f4c98d436f95162a545468c7b226a4bd215cc6b10e86272455b8c1516b225c42928bdc851b0a3c07a86fd002a007c146930507d204c615b801f0dfa4c1431486010d621d0c4e481a702620e82147cbfb051e03d435882b909f6215421986fd003e544496d8bdd296a1bec5f68b07182a120416786af0f610ae615c8a7f066610ca15cc28f01ea107c304801f0426518415c436b96b2556c58342b998a21adc88a82b911461b0c3178c1717962f742f884e485932cd458b8a4f25ea2c6215ccc1717962f7460a8ac525e90a3e5fd828d956e1adc4d28b0684b30e342ac424fa376442a123c145197e170ca6f42318df654ba0f0c1452881077e242943a82a71cac7094019803234ca098c5b11b1103d65cb80f518ee325c6328b8106a60b5443386810d5e2ce207ac0f5183504be0de910a81eb0b5c19b841f107e53dc5799406816f0a240824015802a018c36080b70e76481c60b8345037e0d3c1af832b143a149c297803997ba301c5fd8b97156e0f6c2428038816f005429380b7068a0d3c1af8a1d180e30645cb879b16b102de3c28015802a2872043c6bf05aa21fa00acc1b02a6329437b80f5048e00543588743037e0e4c300940304fe497c1468d81010e1404055852509d238b4a5694af0acd021e30084fb137e01bc2984015848e03d40a98ca5002a02dc230815301ea091c00a80b71b02329405590b90c06021c20c834d1bb902de65285030a1213a4301812f016e2bdc6c086ef27aa1072097c5030a4a0a3428489bf295e360425e90b9004a4f0c16b88d7025e0d3c88a8231059104be8f6947c816f0d340974015848e1c0c07a8153194a360492f80b7002a14c428186270e9a093c4f04015a4be2bdc1468217194a20241f189bf0b96075400a898d13c2423412b9423013e123c2468cca802b1494652925f1012172c12c828d137e52bc1f18af705ae181425e84e703c238b488e80150c9e192420e89c706e652041a7911511421fd45f68bfb160e1abc8fb4015a4be329414685251012085c2e5825909ce07847168af71b0218141138703002a098c4d8836f0b962bdc14689bf03aa096400a84d90262364408f8ca524be1524a5782d70c7212f44e3866903be5204205834f02fe36cc88a8b1b114220a45f68bdd17f643d41c490fc83c3085c30284150822027c29481e104a24b541e3832683c3199c33486db0da2078205bc24724be360414681530e0603d465280b70a62140c313870513c209444bb824f849e56ea05bc6d70d9a1b7c6c0828d0c0a329429280b707c626fc147908d131e0dac172428f85ae53ac45087c907c6497c1468273042e181438184e7051e38b488e86a10c9a0b2c13181a517da56a4583428f842e1054208809f03c244749f3869d04a20c9a0f0c7030bae188c350825905ba0b6c67c40b78a4a1b7c371925f0c0a089c38186390a12524c7d9898d13c23c2c12b93c104a2174ca1c918703c23b7427a87610c465244243817d016e49f42d78a2921e9091e14780f5037e091c3e0428f848e140c0a98ca5081d091e07a8247037e0d0c07a82470e8614946c086b122d60e4c5a28601262e0a3c27481bf06561c040a98ca5003e497c98284ad057214942748701260a52bc6c08b4509ce0cac12884ef002a19a426c859525ba04c41658181069e4454451889f11d645dc83e84d708ee54745d78ba521e62eea256cb9b15ba0f5459a4247994a054c123840fa4be0d1c6ee4349a6de3512164c8a1113e20a43a9840f18ee314c649838d0de5095631482b72831091e29280f502a609541a48d81194a497c09793612172009401093c311ae0a3c123834f0e810a3e35b86b518e9095607a850915ee3604146852502a63294256925f068e04bc12a817d1a22502c46b94af051e0704164870884ab027c292825529664cc21b7d2a925b90b26446906715421cba15cc36306dd03d607a881902a6329415c925f15ee360429887d5059241ec4258edd10623b7a425c9bd182d20c665281530572360457b87d524be1c5c27991ed10620c9a40cc0f50bb3305c3088c0717f62d2c5cb4461a4be278220ccaf71b021bbc9ea841881eb054c2928ad301ea0f8c4258525097a09cc60b881908c219dc35b8c5b18ee17bc2ec484b89f6181c846836b083120fe3538bec903b008c855829e8de731dc3798c649033227c3a988a10fea1ffc63b8c6516721204ab047d5a4be4c641a084f325aa51e488481b7210503d60a980f489e7278438b812e81eb14945698ca524be305c5ee8bfb158a2f2c83780f50be20f4c451809526b513c63788f7888d30d0492e4439980e2fec4358bca886734f460b436f9542212a187c75d1655054e50e8c1b051a054c298830f0c4e10e438189cd06de10cc0df83930c02140418f90d088670504118889886df27340a687030c4e181438287d521aa0dbc96e84330d9a270221cc1530a620c3c313817508d210e43a183930cf21404ab583df08ca546221cc153028210e443d8b96887305dc187815302ea050485e8273107e2e5a187cc1b02a614c49918af71b0205dc187843909e2) (ReplayFast.packedGroup 6 0x1b0c24b8a9888731ac430a835508720cac199923714ea29e453e848714f510e61aa820b085e115435b953d0872227c2f8947f252d10be2178bd887db2ad455783ed1565123610583552531121e35b8a6a881f3e0c72581591eb9036610d80d88547267c617950b18062afc4bf8c0e849f146401c409180721464048412f8d6e1aec61440918072146c04840eb956a2d5c60581c3049e236a048c0eb0072143c048840f185e121c5cf4061871a15ac24291012a0e018441e80ad040645dc09782a2890f303c6018be508bb4c4c0f0440f8a1e11742078b95172655c45c7445d88ba121c602833717ce550489f889712e6308a243d53f08bb0cdc2438145091a11745aa448d866e05149078883069e0d4c41e913f102623545a88a6d0c3a0f6c3a393bc890f143c5ed8bf905ae54f444f875320fa0cdc276830b0b7a1c2a16bc35316ad024604882d7173d0f1e24286b713f20e3424283c7225d0b5e04880390a1e0b5c5758c7d18ae323c0f08145108245e44308b8a85af0b5c60186b717ca078489f88a50af22afa16bcc7115b21adc16b8578851b442c13b9220812300e42878091051a103e5dc8bb7175a550489f88972b3a25cc5e0428d81222e4c0488aa90a1e0a32048c50f081e301419b8091028a42bc5608145298211de1678b1081230cdc0488b7a881f0cdc287840f17b2187423b858d066e4254559447795a2241c5b8440f88ee34742074477866e1186251920e88bb0b541a9920288ab2fe45598be907b6120c01d4451934a4254582443997924254556442f8d6e2f6c84a8aae883325bc6078c2707de2f92075c0390a3603aa207cb5729ca2faa1f7c38d0c321aec2b5848507b6078441e883b102645dc414842f0856115448d84a5094e18f4228859f27da247c3698773042202c21f6d4dd03c10f1e41e950722ee09dc885436b89020b34357882c850717e490740eb807203ac2878c0518060a0c6378bb5188a0cdc46242838bde0a0c5d9913d17510a0e19b8283118a31645b8835311c90a0e19b8b6718860d4c35c814505050706a7b8b5481d700e40758c2f2b3a30b45f385ef0a1e20d460840eb807207040758b9e839b18bc0e6859281d7143ca8580eb181d0b5e44f913705732f940f08c0e838300e40e0850f173a1844146d129113e44dc5c7954117290a0e2f78611222e476c44f86731b2907061418337038253da141c33716a241bc44f8753038250dcad88bf284e715a4141409198c20ae456d4039943a0006000827306be0d14000803904e6149c1af873b012214bc98c917b180e1be460b8bdd182a2adc53f828d07b617cc1029465107909ce139852f000109ce5fd800100720b5c39d86c1240e2e5c6038bdd16b22adc0a2848507b652c44304039800209cc01c831386be0d1201cc00104e60b5c43383450a5e0d3c1b08038851b2fecaa08bdc81eb121407a910084e7305c60c82730bde0004297852705190c3e383888d22b2051427084df0b9219fc3ee42d78a4e000215cc3510fc10a365fd8c07106a2f72000c0011439097e35f890281eb44fca6140018002306a030c3db220e550200ac56b1205000603080f50e0600043008015051a097c3f5821d06b655cc9558313137e05045fd8bdd26260ae2164c6010d621d0c0df930100dd097e0308001002a0a345838ab717f6187c164401581ea005416b825f160e2fec53f8439180e2f2c35b84850672170c30e91e717ba1ebc1b542d780c2000430080f506820b5c1ad913085af005412fcab70c3e10e200ac0610002180407a8155002a1fac144835b083252b200ac525002a52bc37b8566802b03d4000940300c1000603080f504be0d34000801504931fac144835b2ae64c9c1898988802b097c07a8249183209cc187400184be03d412483ed069a09cc00a850505ae0d6ca3c80851c92059404b898500010b5e07a825f04920fb413982d718ee2b8430f83c685af097c07a824904e6103a124c34d04e60554a3c82d70a4a092212fc25f08ba018407a827307de0c3c60c43ef8c0a085c1ad8629056e3484236948102821fa2187cbfb0d6e0fbc446870b241216dc187425f88ba03d4139806108ee103c63b8ae119061adc30f825e881f103c230888c88ef507c298446187de2fea22ec0f504e6018416b852508660926a75889f0ea6092460c443382aa1c0c3f5828906b64c1420cc22106dd103e91e9209162d0fbe35b90670e52187c56b848523cd0fb654b8a93151e0a3c53443c78d6e1ca412f889f19061d4c931406197f6018460b438987be338a1b5c9eb289101860308b070c220b26603848517da2d643578c988573301c24284e307a20f6c6718bdc80c3305c07a81550d6e0ae438180150c220dac5f680610fd60874144835b297651e411082cb0d26149439488a10f920dbca1184fb05910dbe1f783ed07110b2619586b109d21c5c38d85e90dd618bc17c82e70591018607a82b90d620b044258061069e445c451881f074214941b743a182aa1c0c27d94c71f661a4486f8edc80c303d415c81550c22149439488a3103e0dbc30384fb07c61d84030805f00b60174b06847b05150e26189802c86df212c42b436b82aa1adc37b8341042e11a47ec9257069e445c292889f08e62fb4240836b158a33ea15ccbfb182e1adc1398c190c2220fc496428f8d5247aa12fc75d08b9))) (q (q (ReplayFast.packedGroup 6 0x1214551954085bf167c53641df8a1e1bdc19581df02820c6418f93551fe655541fa863b0b9a0784ae68567107a201c16f8a7515fa2f3465d958d275a2ab20f0c1e117910b4e242848317d1077e2f286f70a1e1c0c3588ff32aaa208c1fa85d503be2f1457e8bc717922f345a7870d09061adc55141df87ea077c929955307de4fcc1a7835b1e161f1c2fc41df93c205bc2a783291e161a4c227908703bd02f612784e7063600e42e3850f0b5e174c27e871b0e32124405e81410a1e1bdc182827f078e2f145e18afd178e2f245e7870d0906187435786b7126257342b5838d06d620f441d82a110fe204c8bb882909820b4c1468359094d0f1e0a0850f03c2159c89f88a507ea187415840bd80721514273831b0e321c6c13f803909fa143c05e8d0907de1e7c1a7835b0c1a2dd41fa83c7222902f64028109020e01ac0108289017a06041fa834f15ca0f1e44f9137078e2f143868bc8878f078425283c683c329f458281e117d5129630e85ff069e12945ba8a6b15610f1e53b8a7b14c62a0c30e83c689231c6427e850f0b5e174c381860f09220504287832b09fa18ec30a85d28c7730345428bd10cfa2fca30ac6110a823c3430a94df17b2113c5e3461597b6113c5e442dfa24a0b7c47445d994da0d5c53144918a8a1c0c307849106b60fbc68444918e06183c16085d907de02a405593f3069e0c5401280210bf2124466095e72bd24aba307c10912d6183c41145f9980230345f18c5d16751766160854909e1174e5888a89184606ac6088ff317aa55b45fb4567ab9a13822a4c5490acd02de160905d016d172e2e590b900d604222e5c021020d152630f85488b8f00e43a284e68b5f4c642d783410a8605dcadc868b292d16be2a1925a8a9316bcae382a70a9116be60085af181916de4f083191dfd16be4358bd08b3f1ae437c8a6514f629d454082cd090a15a435691c5225d16365ea8357169d159e5608abd15662ad45a48aac8a932a2453d886b14e914a61a682c12bc63fd2272c6a9241247ac27244ef981a13a62748c00802b30a400a8b1089db13b48a98ab489db565454f44e9964647aa273c24f01e91396446906709c72d548a98ab289bf1afc3d5442f96c61afc21744d7867a2c42217cb110f56308a07ac0390a3603d461780f5180610bc07a957117c912b65b087ab1841129610283db0df2129433b867b20e6540a252c3db0df244044fc883d0cea43a223bcabf06ae2d8219fc33d067e299a07ac42f01ea10bc23b8bd9118a125e19e8b0288ef55c48f586a915fd0a361c6828c885f00e423b842f2a7e00e2217c42f0071121e44f8753090e125a217c50f17f210bc2878b0524c241ba24bd23d1629121ea7c8bc8851f0a3c07acbe7162203d4602428f918a2bfc1478bd888ef143c60744558c5e4ffa21cd2090ffe2cb2217c50f17b50fbe05480ab26c200840358cfc87db2c9c19c8a90871f18bc14f4333973a2e545a48b8c863700e428c806084f32ac44d28b0083bf2f4413c81df150909ee53e833329d22d5a0f0d0a91811024658289a51569018601c851b00c2024401c81e1175a2edc5d884810a1e2ee4386883b0fea3fcc5d38bc106ee126457d41e180c2024401c81e117263fcc13d9565171d09ee1ed83d7174508c62f982a7040a08f20f0c50f1729018601c851b0122018401c41df812e393a030c3ed071e143c03040e9840e547a030c7450d623fcc03080e9188e317c639831b165103a603081df164a2d0458e8b310c5206fc33c945106862cfc41e80e9034d077e03092752a621ac437d82cf03c2077c3578231191a30dc3148679191615ac35d8c8913e5078693a953118c2310463581e1028a0f6c31481bf0cf220f43e5834318d2204c1a7861927790186030827b16061ac45ec8bf906370cbc241823084f7018435b848107de09ec30e8b0d160a06fca2883db13f20d0c41e834f06350fbe03084810d620cbc13d861d046210e42b58c0d181618a433c406197d22c0419782cf17ae187437d8bf317d618a433c920f197e2fc41a785bd00c10e3e1c783ef0e8a1ac47f99531085e311c62f8c731652549c118442f97ee2c44358953124ea077c60882318d5e0b3c0a2842f28a1077e6258b1d1866051461a82cf0d5e08c40ef43ef89f20fba1c7c50f0e8a3fcc358838f17d22c0c5fc8bc70d5e0cbc1678145090650f4217cc3504631acc118438f84f61ac431c86fd071e0d0c1788d1f0b9e208c2178b0114ca2c1431d8afc885f18442178cef08710e3e13d86b1246e0cac22a8b05071e483a22ac6b1246e0cac30882cf085e10e42b485c7197e302221cc6af09020b3c35b86fb10fa21fc44f883b222a078416b442f97d6483c1a98b5284f709ec5eb8aff17b633345ec43f597ae2bfc53b8bc321522f7a1f7c74500331ac400c40b1a30602c21f6c50f07de2b04557861d07d90fbe28783ef1fe62fdc105953117aa30440a2847728b10fbe7f983ef0a1e0fd4195832f15fe10bc58183550d6e1204a9e89f911462f24a878c08885f06fc5f943f5885e11541aa820b0d6e54f490789a5113e41f48818af087df3fcc28786150e8a1ac421c953107ea2b3456a8ac711e62b6c5679275287a0fbc8ac8ae90d86125c54d43f584162f542f88c1117ee05141fa443988721ac455a8aad11c62abc5598ab1090650f41f791591576) (ReplayFast.packedGroup 6 0x189c1ef9403229e01e44e6876906e602e405085031c1502160428015180214945fc861116062fa416986af19322d52086c61f05890216042824f002a149401d810d0c0e0f7c0878ce302a630345868b9d07f60a0a0a9c61129b6054c5828b4b15e9054e45087f5113e29bc4388b910f1e2faa087c6b7021e3034586848523ce206c4388bf2821f536c45188a50f661d640878a65160a2a6422081710462056c0a9417182b2054e29d84bf1601043ea6d88a10fea228c3d9887114f20ce401ecab114f200f45f7410d8a661d24067834d021a303c61584410282043c0a29479173d043e1608df71fe9043616184ee810b093c00a8525007602141ef918f0d6e04341b583c7160a2c3435b848523ce206c1ef918f0c222d2c57a887106d504361ef918f003e1bf4305821721aa434c30681610562228c45088a50f7245dc3fa87d10eb204345f988711619043635b810d160a2a645858aef160247240e1835713162dfc5d5410d8d6e21c45f5893d15622d4c5f891c9059a070c1ab898b05ee0bd4087810d05f60f74a62820d094214da042c24f002a1adc292808502a6303c61584850882479c0ad88450daa14ea0a9c33d07222c12042c24f0a661d2400a86b70a4a00ec0a983471b8e371496d827b090a479c446808505462e7a0a9c60b0d6e0f7c381821719c6434c45a87291142227c3fa8753010a2c3c074c87117e9021616184e9087100ee00a86f7049e08e429280e90076021435886010e8606fc5fc8b03178e29ec4a3827f06560d0c1eb809717fe185c0a98ab30fd60d6c144907b121e0f9c152822102822ff427081ab169a20f20a9c3d7281e2ff2042c03b0a4a096c299850518062fe45818bc714f60d3435495690bf6025c1a7830f1c9202145c9403b8a4a05c40df940302a62fe45e3832b17262acc1eb81450fce00ea0b8c52518062fe45818bc7092e1aa42fd91570eba0c3c30f8b93283e2aca074c24f002a08e429286270dee1adc07486010e8606fc19582d7068605c424281b5040a1fac83d890f054a0f4443c883d10760b7c3d9823d179a2d3c3d58afc847b51242e1886a840b12145318aad1b5e450c225883d0cc223ac2ca85c1157106d63a186790c0206d453a8bcf040a163430f86b7222a228c8bb8b4f1316070c2ca88d920bd06d624281bf06561d0c3009143107a44fc3d9806706ae29b42ff80971b5e0814aae823c82e306fc29282d7068618043a186270f3e0cac33c8b05179229f4605809702e208fc55a8517036a38ea11fc205047e1ebc833915106ae2d5a16bc1bf06561adca01815304f611845c69143227e128c033427b972a114455a4153803e189c37e874308d656ec05d918f056e054ca8040e9849e0054292827b019e0ccc1f680cf05ae1ccc5cf8a871082542c16780e885af1adc3548b7723d617f45ca82d724350fb6067834d0a66141421783ed160a23f457e442f8a6614146078bd30e662a1c04b913f1c92019c1a7808487db1adc3548b7723d617f45e4921b012e0d3c0428e48816b09c405a427b849e005411c852504f60fb41f7ce5915ea0cdc58743ed86660246048833f981e2e7c141c2cf048d024635b92090d5222348f59067172a1cb4048834f017642f213dc525283e09ec141833d160a2bf43988a9884f7149413d8333960a2bf447e8b0e84f7507c292827a8507303c39984770c3509ee13d8c0f17a61cc455f427b89ca121c276425b867e0fb211cc015049e149411c8bf9178e300412d914d16a9096e451889f109e229211cc525002a093c12d8239050629bc13d8b9d181a2a142178bd084f718441998b4b04f50a0e11383ef173a3034197828287df1adc30894db0666228c45289a51696207c3ac8949129a2f24975951508ae07ac29b853d098613140c38956847300541f7852504b6113c11c8c0d150a2f4419c9143012e0f5c41e87b309222af483d82a5046e06ac60f44918dee187ca078c1e8473093c30894db1146227c3d9881f226e376419c84912a2a2f248e485c904722f32248c2a520f61522227c24f0a661ac41a085012b7110be1678c9e87df149400a83ef17f2300c5e38c011226455c8af43ef8a4a005412d865329b6227c89b875312161cca1e3c6b710e21abc40d8cc720ce2e742bc8abc86d709e45c840158a4a005402c8b11180a2a24608836b0c4e0f1c35886010e8606fc33c834307de2f541ef957300dd0fbe2428daf2286112c41e866111d616549198c22878f121437c8a89162230bc7dc842f11250dae1278c050a4a3044242801515122c4419c8059185a32bc5ea83df06d6181c5fb84bf10e2208440d87f50f6645644249529235e14ec5d08159121e08c4560436b951230b42f98b11067214cc1a68c2f0e921ffc3548529111a0c3c8ac8ba1235e0504a3c4015802a2e8437d8c050a4a30442428145235e10bc41d43599e6a40447f887991fa102e605c8f4e802b093c3818217002a0d043048b1112f630145b186bf059a149460886f9090a0d6419392d505ba18b4614856b17ee1abc3ce43598a4a30445888141235e20ec18cc7f510e22fda00ac01503bf135c61740158a4a085c3818059185e2c446028c110d5212148c58bd50c164aac8698c2d025e17bc00a8b62817b139c05e839309ce171c05e824f063600e428785af03be174a182c6f715fa2f1c5e68b4f0d6e)) (q (ReplayFast.packedGroup 6 0x2e345ce85f107fa018c0ac8f6683832e6c5e78abb065e0b3c2bd41b5972a30345e48ab50df60cbc30983d3041620dc605917b18120d3ca1487e31111054e360873b240e0d140df8131069e0cac0759541108245e47ef8153173503ae0758b94830f2f3c541844d1b5d0616293800981220024588861d030a5704582418580122c4404880e9017e2c0435b84bf02e22c341c9813109f62c2c57e838d21de458a0b8c4531755054e39b8b9482631d0c3118678825f2f2453e88911815002609780e90122002409884bf10e2266440d8e3f182104c65fb8beb08ba2e42004c0bf01d2024409888711036419c0a984fb072641bc00484531859054e438881b20ce41bc43887f51092558c5ea413182a602fc09780e901222fdc5c886b7134a04c427d839317e6451c8374131972203a404886b704f214cc05f8015178a04c40b88d8129262fcc30081bf0e8618a41a182b70ccd054e05f86b1025e03a40488015097a12fc2f682af17ee24e4167832f0d6e09e44d2813109f652e41c983430cae1a3483795111146227c5f88813103e41f40588b52826314cc5e2817117e606fc0988342825f03a4048812f2a8220ec89f87f5114a21c48378bf6825f03a404880bf002a06140978c1117d61adc3578153198e0e1c1c68c0d11ae302a097c6b1036a18043a1940304fe45ac097818710e2054c410838d100e2a0c8b38bce836b05540da83e309f652e492d942329760b040ef8c2d17e6070483741df87c613eca5c94232976055492d8453001229e455882a7074106d6299877703be00245e281b514f1077e234834f00122fdc5c48bf2830b1ac425e84bf17ee2fac0c28743280627248b5818794f22fc44488bc4830b055430e84bf0cae1a34a6d88a3100e1ecc40f8185178a0f8c27d94b924b60caca1194bb007906161e991670be254541fe8a79054a025430483412b15043e9aa8107091e4232048c10f002a2bfc074852717b61be42e88bd70d5e0a842e28b510d7e0242087c01501d22bfc5f386b717ae1abc43881531036331c1c3906717c6235c08740e9817e005401c831b030a171c05e85af01d2143c3918aff14ca2c145808afd1612573438690f914b5061628d803881d303a40c284850b8e02fc05e80390e460c6c28785af0ba61adc05f81bf1a3e17544fc834f060a0b7c1928ccf0672050431d41858b8e02fc05e80390e460c6c28785af03c103a62e380bf017a00e4391831b002a16bc1fa40bf817e2c0c05f8b0f030a02fc0748527160a550489f889703bd061600a80bf15fd05160a2933922fa530207ac9670e1902fe1028c03067a005407a8945128203a45ec820f17f202fc600834506be0d845fe8b9304e62aca05fc33d0d52184c2f784532abe246405f8b2f12be0ee40f58187030a132a004c4bf0011083610591fa840b083400a80f5040a03a411883471cb22e7c167823918560d1439f852702ee542c7ae423981ea184c2298527181e0ae4a85841907b61e3c420880f10ea45e42158311070e16f498386c68463149c6079541107a20ec8ac8813108a149c60783db090a1be41af83451856184c229842b0a6e127c256420f8a4e03a2106c205002a03d4074920911261fd4438888d22b25504ad24205802a2f9400a80e9241222348ac852717b6121443c85bb0b8a097c5a840e981d22c0c0748b0f01d200545888aff20de227c3a981dfa3e22c220e0d21910e106d6226880322cd050e47a85370a7a222c26395ee81631874023835327f24fec18685c90422083c3228143085610b41c580c50161011e1aa80472a3905c6a6d88a50eb2228c40f8813100e18743aa92eb11d21324573910520ee459c1d9804503d60314262895680130024438415390e2209c850410fa2da41bc5f040e9821e39640748c0518062e4c35481c081d3005408780f502a605c40748be482e31adc904888d20ce41bc396846f171d054e00a80f5185e482418c8892821f043c1ad821d002a03d40b894bb02aa51ec0ef868b0d2651f419581b5086608140a986a924121dbc4468e3f17c50816299874917ce30bc6148c2d0d521864229955f23c62cba0b8c171040a2fe46018497051d08161028be52ae2303a102c6a9241247ac4468e3f17b505c60b88c1083bf1b0c69d862f06b60a2410e87eb0e0614cca5d8155135a0b6ca3e836f2572142427a41b5980a300c5ff9303241105c60ef828f185d043e00a810f01e903a683788a10fea03a2087c10f02a64824449888d0fea419c4388bf70d6e41bc394861f155d054e6178b6118421bdc35b82cd0ad208ec5fa410f980a300c93084e2821b11dc61740b9a58e1bb2048c2cd047500562978014810b29bc1788af48077571c6064015849e005401d80850122149405c810d06862e4c5fc8b03037e216c0a28153180504361a181bf021a29945828af5161e235489f912c821b033c19f92090d52224c8f587f510e22faa05cc5250c060f7c67182c901722fe458184e5180502e635b860307be338c16480cf01722994587810d153102e635b80b9181e12148f3881b01d102e635b92090d5222348f5906729ae2ad2048c03b010a0054127810f0a66149405c809117f22c0c5c98c030ca205140a9c66d20e9043e31383df0dfa1d0c0df801f048626aa048c091160a2bd45878337048e19cc8f540919cb2024205cc46510d2) (q (ReplayFast.packedGroup 6 0xc94004947904464c9c49785dd0d9254b41918515082e05b49eb92a91db2387c761826f045e298a001c0090a2a14040ef87490e1e1c4c38b852b000601941978b91171e2e845ca8b430d5e187465e406582ea00240ef85150d8a1d2437e80650106055c07f805907e2128c6d84065968e05d4004851502ca077c36287490dfa14ac494806501fa107c1f88b87293612a4344862f05260a6499b91b5017f1b2c7794065801214540b28929168e05d40ef86c50e921bf429582f9258e03f41f880bf170e18bc23f8015053246ac82e933500ca04f40d28373039a1abc24c87cd05d500560f990aa8007002428a850103be1d2438787130e2e14ac00a84f3082a1044204800301270cbc0a98b8f173a114c5cb400383be002428a874909e61bf4295849d0692024c08d817b26c20354040935f050228a411392d30426337c1358205133a0c5c86d86df1b224ecc08e800302c23bc428880d312ad046e770834900121b1424e891703021bb408d84b503820db49d98d931de6049c67f86cb041b0ed463640938692077c00485150e9213cc36286fd093a1b8c3708093040a06042c18119235508160bd81a0839b2fac5fb8bf1184a2e420d0cef11d423a547798eb1030714d443640938a564d7c21f81810236046425c84b5060607cc2c886370d4206841124015801214ac28a81df030600540b4816d0012145495e8417265e14040ef86c50e921c3c38987170dfa14ac049912308121bb40e682052ace337c2da42058532081410994552451081614c80dd27ae47b440e41cd801214548918169265e14ac24e81cd09762bb407e8f31201a12c47e741cd8012104420a816d093a12cc07e8f571d02406c80f876d2039024e95e841700c24cbc28086c50406024c102931d2ace1bb41099325039a4aa44d041cd8966269c0e685b4840b4cbc1018093257a105c03086c50532081446e89a119720e3c2f38381240211ec20e42059db20a64770847f134e086c0cc829f04ca387c761860d045e0b8c5448a6d193229f2101c0fd1dd900561978b8f17422e745ca8015172d07862c3863682a7054c75a41df8a5a00220edc0830642055a0e8c7770bb5070659e93b30d424dbc6a641b5a3fe281c36741a7876a13320c3c3c11bcd06161de847a828b140c0a1cf351fa212c4808412f842e182451b8d490bd103a6a7680e880a7037c02992d6821f01b449940ebabce4d040c840e9868e0d34a4082210d3a0b7467040bfa93605d430591ad266502f63149426816305947c2409782ca05bc234406180b62052023c629244e0adc30083930e86264a01ec60707110056229853d108e211489b88be80130024000851b017e00f400480bd037d002601e8009017e0054023873d16062f643588345037e0d841af852706862acc0588bf8808f14cc01e8009017e00545ec8c05072606fc098874306562ffc35a8047263201845e384fb17d211e45fc406194f61ad437b861d16060f4c22691670bfe025c400880b20ce2034a3187b5222a10b41018275069e02b45599185054a08dc0d58bfc808f04c45ff86b5037e0cac3a18393160618045c9834307aa2acc31482b7244e069c33385b10806362201ec009017e005401e8bf917b23004023800100c21d147f9931905a62f1c6678a7a808f02fc00486b1180200545ec803d17f22c0c023873b0d82018c90386e7156616540588a7b0672214c5fe40b1a48248dc5c9832b059e0512023c015007a14cc298403d8a4e00245f4803d002a2f646008453017e1ac44a38533180a03a41f184fb021e52e478592b715a61a14023834102aa531c3b08a7b06061a241a785f30659011e19584530c262504581894517260d0c1678047156654445ff86b522da228c450889f114a204c8bb881f0f9241f43ac80b1028503a601e80091802301400a8bd908a6184c29980bf08e603ac097871701d2497c786412f80122c0c01e80bf0d621bf4097832f06722e4c53d815508d2085c1a7925724ce054e0ad8ea4825f36e4778880512d64d5c9aa81070212437c799900f1efe3d64013802100e201ac36184b102b2074c0528e3c81d73c2c9ab9355020e04247ca8f61004201ac0528d0c81d314cc239905120aa3c342759357020e04247b18f97004201ac0ac80a50bed02460ed882e807b143c000400981d2024405f8009007a061458283db2a8220f441d881322ee1f44358873b0d82481c54c862101d62c34229806308561bac1c3838d05f22c2c315917b0b260d3c1af8aef037a2bd435f82d505e903ae360873b240e2a640988b0b03a22bba01ec00901d2024405f86fd002a0614358873b0d82481c0978953065603ac1af9241068a1ce42eb90df02a6550441e883b0f661fd4438803d17e5054e1608c0d17d600ec03184bf1db503ae360873b240e1ac407581532a8220ec42087f522f221c4558820d1721054e3608b95181a2fac03188710dd6209417c87cf11e903ae360873b240e0d14098834f01d6550441d88410fea45e44388fdf172104be360873b0d6214cc0a9835f24820d1439c917b0eee1834097848507b655044ac818682a71b0439d92070d6214cc0a98777036a1be42429541107a20ec420917722f2077c25e86e70b2a246c0e0917b069e3f7c5a184df1731077eaa09159108a21048bc883d100e0f6c4e78539038245ec1a781771fbe) (ReplayFast.packedGroup 6 0xc0a048c1770012061400980031e163bfc0b9800303ee002424e811b1dce3c3c74c81a705de0242035c2510f7a1974aa8405b8006016c0358a2b26aa0572035c0090d8a01ac0c281df00aa1d24358801680d70614004801300b6000c0c28edd1e163c3c03586e11e2618fc60b85351d7101ae7858f0f076a3b744f08d551dce046c0f4806b0a6a05dc0ba81730a1a02c46bd813c80d7002424e806a827b390474c406b9e163c3c1da811b1aaa31b475c405b830a077c00181f300b637743a48107021200a4013802100e601c403580a5217256e40db813c83e706140048013030a077c00480550e921ac43628017030a000c0f986e11e16375c0fb8c1683ff07dc78541f380b6000c0ef81850e923c2c0fb8ee702363b7478580d3031a4d84113925b02fe3b7477381e91dfe306c5cb8eb906aa0c220c6c1e90236034c004849d1d7225440c683b51e1d068676e8f0b01a612740c084b9034207cc0fbc1cd1d7107ce08d8eb918da3c3a02dc1850006077c02d81c18e9215dc30486072835016e00486c50106061400181df00261d240b086b11056016c0358dfd021211fc2958eb9005a110c0e041cd8a6a3c3a0e0cc1b16b2301c5ee8c51227232620d0c3b50752412a0c6c18d0f2e31b4ad0847083370a6412e8ae115922b5c4628ae2830b145400441618e221bfc1a1413da56649ba092ce731ede3c747be87991eed036e06d813c822b1de40928e9081ab045406a904f076640fa08ac3b50229055e91490b10531046e2d28cdd0235054ea518467083904f621b81848237046c7bd412fa58e260a08dc1271d6d04561d783b7208d03d695390b10fbd03561d883b9208502fe5ac8c1b180e55fc5ee40a189a6134403b4093810a024a04bcb6116ae2d444628b6280cb2c1c20f8c1b17ba301c0328b9681270d8c101403b8a6a0832001c00303be0024295802d96222bfc5828aef16021ae423c40038012077c28a86c50e921c3c38987170dfa14ac280801700060d3c0bf817d02ee05bc279841508221024049835b262a025c0168339017e085c86a9413064e18dc0cd80a1007502fe5368a8914fa29fc26e8a78805b4b540ef80090a2a1d2437e86c5002e13cc29580d51dc200b410b80a121aa504c0b0832680771a7c08d402d945234e40dc8997167a212c01d95e3017e0c5c36f82530a2207cc26e802c81ab127437181a0812f4b5416090e3221209140298f4f03fe0c9c31b82dd0381024e00485150a02077c3a486fd0e1e1b1400b800302de05dc27984110a56024c00485150a02077c3a486fd0e1e1b1400b800302de05dc279841102fa05fc38b852b093a06847508e951cbe3bc475883172516109c777406587b60afa016d27d2236265a00bc96b0212497c21190de8007002428a850103be1b143a4870f0e261c5c37e852b000624bc016833900ca025c0a0817502e6054409793dd081203543f5919b043a0b2c34f92d70c1a18bc10280df277e4f8c159820f022a03d426986e309a201dc59e8017080e25b207ac0f51d663bf429a8efa822b305460d8bdd180e2fb435a91390906485207ac4bb070e045435780f50dee04f40a984830b7e326435a8b5c82a7302c6068b5718125724229859705e63d0a09ec6f717b62d4435c85be81eb30a45f38c1116c6326c35e80f4822b2fac5a98bd717ee2fcc5f88bef0d720f6c22985970ab1035699386c50e92045406a801f292e028486a869f0c6e046c1cb90832652442208dc1572162046a06aca79151229f453f80d50f1904be0ef80090a2a1d243628065125e4c9c2958929027a1fac8cd821d02a628a4097928f27ea369453b8a8514fe114c59e412f843a09ac99386fd0fbe0a6454e812f071e42ac873829311a2233495b8b3d04d21bd209ec13d01ab176454440978012077c28a87490e2e14aca3c846909e62a2453b8a8514fe10442ec84531df5019699380090a2a4cbc030841702ca05b404b89a923ae559ca3c8a63132e073c137402d83be002428a87490e2e000c49785010d8a1c3c38986fd0a5601940a0816502ea05cc0a880d5012a4f7420a8409005a1fac8cd821d05961a7c96b862f03ee28a410280df277e4f8c1438d930566363c67f81cd041f1b1436f9341130212ea0e6d27d0dda07cc18b8017039a09b46c2892321d9081610e919b05323f7487384fe83ef0b2c04a82f90dc2066c0e681f397ae2fcc5f68bef08a638420e6c79105cd00b69938749005a0b04884801f21aa21bc0ff863703830e5c9f7402d8e9204540b29327005a007ca4b9413014243540b0c69f254e055c31b811b862e1b7c9f7402d82ca3f040dc805b132e00b44d3884b06e21b2c2558ef2822b10fc08790b9292e066ca0940d5925e4c9c00481df0a2a1d24295849d1252046c13587eb2336054c51480d5022a07dc95441578d8a1bb409f899b097504567708d931c3e3a5472f824102290356770821d233609ac3a586fd05322a7458d812f071e3f7487381e9256e364c06a8b3d06122344542845912ad054e34f86c50dc64b1c25d804d1c1a2624236841d002a4cd414c411b8012077c28a874902360b0409ec217251d046e37e8a9d0236007c097411babc617640dc80d59c3e08bc761406583be002428a87490e2e24bc993852b28f20c9423483230bce088c160869f00ca13cca76841526be00b466a837080cb))))) (q (q (q (ReplayFast.packedGroup 6 0x1442239477147652040d6940b0235012e0128003000e0024295808f01be020c32d81df012205cc9f1955726aa42f415d8ee71dfe025c26880a109a6012c6f98910812f51dc8fa80fc8123000c00386550cb6193400489170302111c51d88052b5a3772047c78b26bd0096004852b0a2a000c003864d01224af498e816900761bf404780530ade15b434d868f0049024600485150a42000c003864d0a061bf438b808f00a6007c2e593e307b1023e37e80df286a007cadd4083800605bc0418177001203740ae89e10e8614ac08b8346810705dc003816f0006002404191ab0e8604d401d80511bb9020e00380030caa197c32680dd01060154ad68c3f00f20dcc2c5408381ba05f40bb800702de0024295800303be377492f80df0caa196c3268a3b088e51dc0d693a9048a0adc193933080771454005402d8b125802012c39d0975001e00187430012148401280dd0006002428a817302ea05dc0b2802d16364d545158edd1dfe0d341a3831f00263a643028263012203d476982f3000d00b600486c5004a05cc29580dd000600b437186e10db24b1c0878fc12542181401d8703042e04fc332862305ca42246bf8489070100ee1f7834728be122c09e402d801214540ef80dd004a4d540b2817702ea05cc2958003093a28a404b8703005a0c7c009813f1d723c3c69c803b1e1500b60ef80dd001214ac012817302ee4d5404b802d0106000c04780a9017a1814a0991f5034a0b2c174810d1dfd023e0ef80dd001214ac012817302ee145404b802d02ea000c24e86030492035407a808f028a0cf408640d5a826033c77a409787de0d1c80880971e6a0bbc81040b581c206c2012c0090a2a1b14295811f01ba000c073834d00261814012816d02de05a420b92bd265e5204110819728ee1a7434f87570c8e12ec6b790d4804b00240ef851501ba047c0738013069a14ac00180b5004a20140bd817d097242f4a4088d7216a035496381570c9603a464240d583421964a3b40b5869a085c302800913c2098c08b948101e601c4954402581ba002428a80e7069a085c11380130d8a14ac3818003093a095c092831506b605fc08b81011dba0244012813f1a723c2c06a86e10db24b1c087812f2c0a03bc6c781dd087a431c75c84891e0e07341c080b524fa109c4198e8c827f192c0d7841313c903567738edd1e163ae40e6818c804b024476e8639093a01cc038805d027e1b8478981eb028600940118f4f0702073c0e4927d1b1e1d5c69c8f0b01aa0e7475c876510863c1c0e687811be20dfc34c8e6c82871b644c381b5218e235a092d4ed03024f044df935e822f0d6c08381090052009c08b807300e2073c3ab839c81cf002428a849d28f24b54073816f02d2105c997925d039e033c0a140e7801214ac0ae8ddd26be20140848071026a073c0928b1301ce056c1ac40e781ce3d5208fc34707de0374001863900123fc47ad811f0a2a05b40b7932f1d0a40842d69010823f0d1c1f78f5b001212740ae8ddd1f02201479a86990f061f141a383ef1f0236fc6e080030c72077c00485150a5604242698135202257d40328227023e08520abcddd0656245c0ff819a823f192c22441158e86000a06ec0090a2a1484320800281271c0ca5340919a5e0452001c0090a42000a02dc1230121000e001935700b5000e0c2805b0006077c0b2816d02de1d2420b86b101ba42442bb95b90b9a1754ab3829f012503760ef81850006016c004852b02ca05b40b4816f0e921c5499786b10d8a004c37680dd0686055c7738eff00c24ad495e82b5023e093424e8e991d920794048415783be06143a4800300b60024295816502da05a40b78715265e1ac436280130dda03741a192bd082e01840ab821301720e3c9a0855e82af077c001805b030a0024295816502da05a40b787490e2a4cbc35886c500261bb408d80dd8dfa4cbc20b800924b6559c08080dd1af2087414c838f1971037620b956704424af417f8061039e09744958abd1586508406e91ed0abe4f5c194934327521a7c0f088808203122c16e8100827b37046df8b86823703f477f40ef8afe0edc82b40e79e3239b47a887991e9902e6109815704c5023e7fb8e87202a3cec3cc8fd480b7002402d8185011e14ac3428108811f0614047800300123774009818500b6000c04789e103be002429586c50e921ac407092c301de02e205ad27d11c2039c3708f13053602d464a81291e1d02d673980b51edd039e470927d1dce3ae478388cf074e0eac822408f80b6000c0ef8009030a1d2437e86b10d8a023c2bb81c10b9e181c51589152325023e9aa800903be061400987490e2a1b1435886fd00b6000c08d834302c2007c0478083273214ac5a380090d8a11cc48080e704c646d408786ec8237002400986c50d6212741a0942f0ce216dc76e817302364b1c087852b08f5046e08d8ee703d2024474c40079d32398c0038ed281230bbc24d405b8006077c00481850122016c6ee87490dfa1ac4362801680b7024402d81850006077c00487490aee070437e86b10d8a173c3048a2b20ba464a08cc69f0916076a048c05b030a077c00487490dfa1c44362801300d6024400b84f2812300240c281df0d8a1d2438886fd002e002402d809103be061400187490e221b14009806b1e1614ac3a48715258e0a2c0e840b18232) (ReplayFast.packedGroup 6 0x1a1c34786eb0e8e22b2041c083013e02f651d8003132902e619388f0816f099c03c83730bbe173c20e96031abe28b44f781ab13b102c62878506814335140948dba813f25acb0780a11aad025e054800300f200d40c78ce48107025c3a3809f010628ec9a19069013e020c51d91b9012e150c058405580aa57e40f18d5c8163201400840838162027c04b8745010502c604f80970e8e25ac51d93432bd2150c03c83730bbe31fc705405b80b60df46a740ab80f20ebc1d88dec81534e8467240a18a86340204fcd010a86025e34786871ac61baa049c7db143502462938748811f095cad740838bc2173c09a934b010502363a1934320d1007600e89628023004403c856d0ade37ec69b8d691b56346c1d881e5256203b43c080f9268a12749ed8de4811710442004083869a46ac131403b8d1e1a1c01d40738bc21a740b7885880cb0bf400f8d7280bb178434e873510b1016e09581291a850156afc8d8a80a7268c1a6400f8f421fc4007404d84ae4a3201dc13526921b9a00ec01d00ba0412016c43508e9009e0389068804b35b46ce8a8080472d442298b5e8037039486240198046006c01082191371002e2088c8480130e9c1d88de2800b00140314007805a103a001c025000600242908515000e00648358165021e3f0400586b100a6004c01d8019000e00240268025021e3f040ba81650d8a000c00586b10dce14542958027266e148483580530e064d2402e89cd063a431c786897d17b900ee00486c50006002c35886e70a2a009c2959337003200940b2800320d63af40418f0c804f002400c802520d6013400185210a2a0594003810f1f82002c35880530d8a1b9c9a4805d02a2273470489a7063a0c7c963817502ee14ac013847b0032001c004804d004a043c7e0817502ca002c35887030d8a000c373934900ba2734290851520d6014c18e90c70a563c3475e897d01062f72013c0270075014e5c28a2a809b001c1a1801902ca009483580030122011e0878fc0803300640048003004a25ac28a932f1a1100ee09889690376068a00cc0090a2a0094a5e80190012145401280030076004c36e808f012500ee004852b00761c0c00586b10d8a000c3738025269208040588007021e02ac8a4936103020c5402384b308fe0d3c8ba84151ae6006428a85210a5a12747868055010602fa023c6c51102568c350403b8012001c28a800300761ac41a1808e8077006400380090a2a0d2c049401992d60092003c0030076001c0b28177004a41ac004852100324c6428a852d0a56182468f80130d8a1ac43738175008e4cdc786806501063af2023cf01011a03f201dc0090d8a001c290800300321bf498c801f0d6203fca2f4019800e009483580090a2a14840018052800f002428a8025265e002429585150a4214b4012800300161bf498c8609003e25ac963810f0d8a1ac468f801900261b9c10080b10a02001c684824b013e4b5c998862f236d001e36286b10a2a182468f80130dce08040589349021e007c98c86fd0a5614b40988047000e0d8c99888810302008c04583e5013e23245bc85e904c6193c0a9400b80120094001896b0a2a002a012c0090a2a000c01285210d8a1ac43758013170a34ca016c02d29fa3d2a016c15b02be38ba013c21d2309009601380250006002428a802d068e00ec95a931d02ca35e434586930dd500ee0168025069a09440048515000600ec68493df1e2900ee0168025069a0944001803b26aa34c2016c0090a2a14840018053004e009401d804d26aa00b2026c00307de40d2016c0b7042e51e4193924705ba0412013c0090a2a0024001852b004e002a012c0090a2a0092005c00b1e29009e402810724be04240148683009a01cc2d5839c804b000c00485210a0600949ab8f14804b000c00485210a06406480481e90a56127404b8013068e0d3410b802502ee05cc81b805b1e8d009600180090d8a1bac34586831e2a34c41948d79100a041c9a8804d004e00b401240978a063c549aa8d288127002c6ee40919df2282c75e408fa2922814390404b8096400a046d3330171020e29a8f1080ab3d2c3bd8e7480a7140c78a404d8d8a3fb425d404b9ffe39fc7fe876d1ea500967a38fdb203240243cc8e8e800f12dc25981868007000c00380090106009406e804b02ca0134515805300aa05d48d5874300ba0d1c1a6814d02a20c7418f90bd049a050a029c025009a002428a804b02ca03745158013004a0134004804b02ca037451580550a56148400180070caa196c32f864d0d8a1d0c3448a3b1afe0d1c9cc8e0d0126106caa1404da6aa012e06e80250106002428a8003000e196c02689e12886014c3a1804a80a7000c3a180090a2a009406e804d13c2001c001944302d24c74041865b28ee52041f78334809b03740128083001214ac28a8003000e196c402938902ba060402680f3026a012a026cceb00aa19543268711009a0d0c19486930d3a437a026c2b7003e0232025c347002651dca40403b80760022012c083001214ac28a85210006001c06f808f004a07f405892bf03024f8caab824502321934290851527c6037c950804b0caa197c37186c50db235fc0268e0d0b1639442f183e10d421eeca4d404b8a061bf400f8052804b045402580090a2a001c06f81910266059498e80250106000c32a865b03be)) (q (ReplayFast.packedGroup 6 0x1784130806326f20172031c5cb0ed101760018079006a16744578dad1c66354a02dc01100b2003c3b480030d1e17842e786870dd246e413085cb26c901669a580090dca1b8c52496050006014a02ac32711e23712029c07906e635b452c40518bc2173c130807906e636fc6cb8e031ad2576c6d1404da6b2005a024c0dd0039011e05f8078802300442b6856f0012004cab5800300f200d46a88de5009201141d380470dc61b7c6d58e0303da049c8b240478022381a012c00300f20dcc2c58064802f01e45228a5906ee28c2008c009002601e41b9868f0bbe173c3438017026e25ac0828021004a028c0088d8115ee13643f683cd083a00343744013899e004a012c017001225ac09b868f0bae173c343853f09b20f340eb80d30dd1005e68287170012005c2a9801308960cac25e8003004a0164031873f14a629645308537111e25ca012c0250ada45b452b8a511496297429b86b70d4a47a2012c89f114a1d4c3ac853714a9005e00b80470d1e1a1c01286e90012155438b8050808f173c2eb80250cca00243478687002e1ba42aa80130006011c0318a22808f1a3c3438017004a1ba438b85cf0bae199419d80088077049c676402580121b7c682401d8bc2173c131807906e6009200bc0110ada15bc00480132ad61b94371934b000601e41b989c31b0e35b452b40118a7e0026001807906e6020c0048a3b0022005c01387d90152005c008800914761a1c34786eb011a020c03c83730bbe173c00e81f0802f002405e801100121a1c34786eb0106340438b93de8023002451d801700761f640fd8011100a340201dc0170106000c03c83730151005e0048a3b0d0e1a3c37580030bc21a742e78047064e005c3ec87c3011607d40fd8265010a028200bc00900760134343868f0dd628ec32d8695002d013602380e726ee178434e83270006343c0048047147617842e79394808f020c343868f00121bac51d8717008e57dc3ec9277256d011e343868f00121bac38b8a3b0106011c32d934310ba01ac28440478d0e1a3c00486eb0e2e0d34055809f0076002451d91b900aa17842e7826301ce089c0238d4d1a4635046a78079006a201468593ed102e1e2402086870d1e0024375871700b6020c00186950a12140c00b83f309b618e40a582ab08be3324135842526bd011e40280ab000601e401a91b31a2e14d468c403b8012016c51d86870d1e1bac041800300f217842e7856d007646e49bc80470fb257dc3e1808b03b2051c13083f319ca27544fa89f1115e57fc1ba84631941011e023800914761a1c34786eb0b0a1a1c34780090dd628ec32d82a523724de42ca8083003e01349a78ce4809b15b45998b35163e2cdc59c86ab0259011e0558009147646e49bc8083013e0154672934f120a025a01dc00914761a1c34786eb0bc2173c38b803b0fb21f0c04581fb1aed00ee343868f00121bac38b808300f20dcc2ef85cf2aea1a1c34780090dd61c5c0418a3b0ae20174023808f0075011e32d8748807700246728049015601549a7800900b6020c0018079006a21346724009801204d4834803b008e000c370934b00f235a40298e02808f381c01dc04700124d2c026803b04ce024437080df046603d437085e10d3a0c9c9a580030ada23c40df8a1f1442275c5118597045a35aa048c009008e270c9a5868f0d0e1b9c3e18003009a00ec05085cf0e3e099c2f0869d017100ee026813500761c5c8d5809081bf07f432f9424814301e401a8dbb1a5602846588d5f1b1a35d41d8822f0086234a026d37500424682023c04d2696000c03c8373008e1b84b0e8a1e8153162c16880de809b011c370934b000601e40739363009a014e2b98a1e809b359c29a8d64808f00ec004c0e91aa203a4001807906e6177c2e7800908420192004c0e9010602a4023805301de03842e7800910be1b84001868f0d361a54343942f01e2178434e85cf04c233c40fe855b0cbe0b1c7019495126a2842004c6e100120132078c1f91ab5013603c83730bbe173c210800f80060192004c0490ae2038407b9557009a50bc95081af044e0fcc66987710012380c03c803501e21d7c0078d6881df381c074c00301d21b84077801f01ba03ca07ac0791962357c5b68dc281e7287c49a8d0281d3173c07780e91a3d03be029808327bd014e0298d00819701246a080cb194d014e02380030d1e178434e868700a6007c0748327037e19c467880dd01a903a638b8d0480cb4d4c03c40538106140c02380650bc21a74029832719e223c471887c301d2355a029c0830a06011c0328053012203a6293855a812317842e7934b1aed014e34786870dce1f0c1008052808f011c168804700f20dcc2c580830411011e048808309d64f7c280801f008e1da2048c0910106000c0738dcd0dc203a403c83730bbe173c2b880ef24e6581c20e810a81df4ddc2f0869d064e01e41b98d0f003e28449a7961c81d3020c0738dcd0e2e0244028c50900a21da2073c0830006287206fc07905b228fa035c07906e61a3c2ef85cf0d0e1da499085b300d503762b8928c8123581468280830006178434e857101a60c9c67880d503f206cc00f809081ab17842e782611a1d034e38b80918122140a04fc0491a9a034c6a0408381061a3c343809f0a9a1baa05fc8c311820ddc45e4009801201e2041c09f0106) (q (ReplayFast.packedGroup 6 0xec036900b03b218e44d586271482029c05a92511ea639fc94087730ff616a2034c0b10786166c31380728077402c05883b707660eb48018ffd1ffe0f0c2cd8369007500fe7f280b71ef207e47d6803300da01d403889831f8e010c100900b1c8e00fc034817d02ee05fc7958f531cfe02e41db83b907660eb480190071ffa4a6c7ff40b981920764036807501621d449d784632362400c1f993c5084a11d2034cf79024205f4795403f816e3de472381f91f5a00cc036807500e2260c7e38195040207647fc80691cfe00fc0bd8f2a807f0764036807500e2260c10081f91f5a3f1c0ca8033016e3de47238ff900d239fc064900b024202e4803924b0f0200fc05ec1751ea502e60908ff91c8e0324100900b00da01d403889831f8e07e40ec8edf1f5a00cc0218da10aea3ff41d987650f0200fc8358f5280d303247e38043201601ec13b93910ee61ea407d81c705e615f424a8f2b00d2401c094950c816f02c420b40b58192030c72392511cfd02c600c9008815f05b406340aba78239fa054c331141d028e1da83a9075e401c7ff8ffd088a12ac8ea40739b420384206807280134dd46b98c670016181400440a1aa56289204fc355196d00fe07682f30221007e03d803f019200c400f818e812f14b401c40918e764c6202ec00313b9015e5138a1b00ae285a026ca2700ba286a00cc04d003213e4029c0031435013628d801909fa000c04b804d0122146450b848300a502465198a47012227ea029ca0f13fe285435c8052812f150c04b409b8706287a04bc019000613f45138a130032000c98c8a1709061be466189ff13da275c50f86b9059a3312026c003003213f45098a270a2a1464026839507ae1be45118a1713fe27b483682cd10ee20f4a148a1e812304c452f86af09061be48368a0d1075023e50a8a1912e22882029c35313f100662a080528013002400c408d801202d2045c00907d5020e004824280f300246704073801256ea037c009229d01ae00494aa80cb0024982406380125052030c00925a5016e00492b880ab002420940538162014c02a84f71435015628d8053144a014c0588055142e150c62486b500b6180c98b8a2080b7560428c851500b5017651195cb1429016e52695cb146901665b789fe80af560450c4055944e014e299851509cd01463538a16809b184430e8a3c809327741aa8a0e808f187c246403b8b4e19a201bc62f01b1009601a8056803f00fc04d401d8c0601ba00bc1290c4900460618d12801f1aac48e400d800627b2004c00d0012000c03c8373001e15142a7858b008d003e0068061001100360048017003a004400685cf0012003c072807906e6178495f8a3b0fb257dc3e183cb03f601c4321826112f2340200ec00f0a9e0022008c0090022005e2b0800e802300440078a3b0fb201c400480e5233d0046004800f01ca02ba007c025001e0034004868f0d0e155c00880172a72237c3744017801a003c0048557000617842e785712246105c13281b3016e497c00e40118012510c37285d70b9e1b8c3308a490b9e002400185e10ae2448c20b82650366014a007c02500121a1c347800f0dd6157451d800d002200242b681bf01d5004600486870d1e003c3758a3b001a000c03c83730bbe173c008841d26fe2652008c6870d1e1bac004855d0a11003e00780110dc2002403c83730b16000c2b68049110a4af43a380171c06287c2d0859706ee28ba008ce07001f0044004855d00f20dcc2ef85cf257e4804007401d801a002400185e10d3a058c19080d48023004434786870dce002495e899080231514004400d801200342b08010801b0044004868f0d0e007c00e86e90ac6448c3b4800d00121a3c34386e90ac6448c3b4856d0026000c2eb85df0d361784aee931d082e035c73c895d11620a7401b89de801b158c006401d803e0044371934b001200ec891931d0039007e00880090bae173c2b686df11be199caea801f1c0d00ee2a58008803f00242ab8416802300243478687003e039400886ed1aae04e42b2401f80761a3c34380110dda355c00480e3003e4afa01dc5cf00221a3c34386ed1aae00242eb86650076012603c83730b16173c2eb86650006013201dc55d0e2e52f43a4876919b100de6cb8d8304e2336a00fc55100110046343868f2c221bac004801126ae3402008c68f0d361a1c38b83471bfa01ca004c0370012007c008800327264d92004c01f232e002200fc01f006f497c004401f803e354400f8009009215c402881b9044e069401b86df023a00442e7885f000600ec03c80351172287c50b83751b2e018c70040518006004401b93648093004401b800900061a3c34386e92372497c9b2403780220024372801f2696014200fc00924be003c00f8411002217842e78265001200dc36f8571037208cc07a80490e86033a024c0490ae200442f085cf001e007c208826503724de400480370dbe0474065800300f201744fa837513e100de00880490bc2173c007801f08220994004868f0d3a15c4343871f0dd256bc01b932300a900de2e785e104ca4de401b8a64809300442f085cf001e007c208826500121b8c3728048803f002400185d70b9e15c402d86df0cca01640d281b9003e288c00180638ada0d9a02cc07906e60164004805b0dbe04743d185cf0bae1994008809f001e) (ReplayFast.packedGroup 6 0x400c9ee8e4700f63fe40b98f2b200e04a400180c30022374c1ab8a26801700847a980151ef2402400b900327ba391c03d90070252000c0b380211ea640240bb8ff909d6000c056800b01621094298858f13ba45ec13b81d51f8d005e00a8f79200e000c06180b10a6a0ed400b8025893a00e2010c0151ef2009c79580030242030c015800b1dbe00547bc8025004e3cac00191cb1fca0084016862101da0d3c03f80c3029605241ed820b000609ac00a8f790016367c6cd814f07fe3f1c886819d254e1edc7d6907d20e2236c2f5823506560b841308a64805b00547bc80271e56000c09082ac80571e1c9cf402782fa009600a8edf028202b40c080211ff209dc7e3826b00164cb429681cf044203f2010c0151ef224240538f2b024246c43c980c30006062200fccb51e55006e0909284802b05b40b78e7f1ff200547e3829904ee017200ac01f093a05a479581651ea603b40b7816d1cfe010400580b1004200540158193006e066461e8fad074600cc7ff84a1200e00946684015803e1274058801500363344803401b803e05a479584a11ffe02c4005816f02da0084999826b1cfe01040e9819721564a0c1c786632016087c00d93d72006391c06380310e9e1dcc9f28fe502724f1a00ac02104d6007c0b48f2b02ca3d4c0b68e7f02de010400583a5004e401c2508fff077a0f041dd900320163ff4063803503521dcc9f293ed1fca079c00a8fad1afa0a7a013c16d001605947a98e7f07920f141df90031ffa3ffc1b293e9033d008600581cf02ca05bc1108020804b01fc1e483c520063ff46db8365230500860b78ff9001607548bd80fc803f05947a9816d1cfe01fc0b48f2b01da05bc7fc8021200e0e7c3c08775003e400c0638db7272206a40598fff1f8e09ac2128aed02ca3d4c0b48f2b01da0084803839f0f021dd40b68e7f003e400c063816f1ff201fc9c88fc7035209ac805924b254e3eb2010c1691e5605940b78ff902da39fc005813b004e00940728020804b04ec00580b1004a272c2558d80804b05b480181691e5605947a980ed02de3fe473f8da11ffe012c01f80250f023b7c25785751fc9009e1e483c5077e012a012c7750ffa4f146db877f1c8e400c0348ffc804335c403b8fc7053209dc1e7401f816234b476f400b9dbe002c0138f52801700ec010801f0016008e2089008801700940059003016214d480384ab15ed002e0058e7f004a02c401c8003093a030c4e980728017008400f8025016236849b0802d0046002c222935e8017400c12a800a80471024804400b8176002c0588da100b6018414b8fc71ff20bb40118b58805b020420280db00ca116a010c01f07e605040058e47016e3de427881270a261dac3ca90e0803f0094005806d00ea02c40228e7f016e00b47bc812702820764038806d2006017c00f80a50042041476f401f9ef2391c278801e80e712e4795405f875e4f4c7fe404580e201b4058804503223de2022c025016210c480193c11c8e07640bd8f2b01464eba012c025007702dc7bc402580e63ffc022800b03b2049c01d8e470de200c40648025013a400a012c07500be01b403881d900163ffc01280731ea600ec72386f1015639fc058937a815703240188127016202bc8018475015610949fb900a815f0ea400f40ab816216cc23e403ba01202ac03a80b11b4200242909003007214d401d40ab804a02c4280407382e600947ff806d254201cc0b28f7880e7391c79580b1019205dc039800b1e560be470d80031ba50096012900880e71274250803b95ee401a012cfff008a002c0ec80251c8e00c401d8f7902d23cac0918073200603341d487650ea205943c091b11ea636dc0768e7f095e05ac7fc4073801600ec7bc81691e56048c0128e4700623ffc2058ffd02ca3d4c0768073018205b473f4073874e01140ec80b10eca1e049a28113200e127457b403b804a391c1f98fff008a002c0ec8071024e00ec801840b1ffa0e9c2318f5320d23b7a01dcfff008a0ea423192cd1ea646c401d93c5008705d473f403b82ea2822012c3f31ffe011400582f903b2104420a90031ffa0ebc01a80431ef2049c068803b004a1d447d6842514121e940fd81ef26be3f1c24a826b02fe05ec70d81ca80873ffc00581691e56048c01f80af004900fe0b68a0880773ffc1b28035075e011400581d900e201b403a812701a216043a887f10f4a4b9c8058c551f8e0654012842514124d7c135803a804b01141d7803503b21d443fb837900e201d4058830128620094abb403b801607642cc81c51e560bb40bc8ff8801701c403680751fca260c0fc82011f8e3eb48058195016e3de401f803b0016400c0398fff00860fcc80484151ffa30e41b2837b0fe61fbc3d687f725a24d9c135842526be2822021d003040200ec0fc8fad00da01d403889831f8e076403692a11ea6010c0908f2b014f201476f404381a200cc0218751236236dc05540739fca080401f803b03f23eb4019806d00ea01c44c18fc7008602dc7bc800b200603440ec807300064592039c12102523cac80393bb1dbd002e01f8075016201cc005900880e73f940fc8201007e01a461c8ffd007602dc7bc900b00da01d403889831f8e02c4212807308fa0fcc0538fff06ca1fe49b340a79fca00fc034806d016202dc7bc90c500e710940fc82011872)))) (q (q (ReplayFast.packedGroup 6 0x1ae48a9861f138a228c45387b90016249c0e18a20804b040c314802b056e0094395950102fe5422016c7e5113e0cc49439173210100963148605042609540468034800b00140124027800a033a010c0051b4d00760028748803300145124015800a0284067925d141d001e0028006802700141a6400fa9e2225440f88130bde114c98790610cf623ba000c00500060d1c00a800080170d4416a820b0eb61f4c13e910d05ea0bdc06281e90fad00160068005000600840058a27001e1d0c5118a1d002628542908a1902e2285a009c525001f0014001800b144e286c3a18a230c22285c35784830059001600180210d6200748b58a130016289c50e8a17001e285400283d3089a288c0df813114421ad400c8a190d8a004c3738595009e287a007c0210d6200748b58a171426002c51386f7143a147450c84810d6e12fc50f8493001e0b3c0d58a0f2632275a00ec6b11436007450980270d8a026c50b4027803a284c0058a2714361bdc50c89e9090a1adc41d89ff0f56287a00ec027142a286c3589149006204c400e4031942e120c357800b144e288c308802d993227fa013ca1b004e1c3450b40278042002c5138a1d107a44fc4759177114a019c8378a19004e2884098803b1445009e362834f0016289c35886b522be288c0df80130dce165450f8887246606f44eb950926320122005c00b005a1cec0018a0f14360b3c2978027142a27741058031006620f4420881322ee45e4185834f22f614b4510828d143100ce2978a152a82279a018c32b1b320212016c0030a464c340108a1d142a284c50b851f1432474c50f400b80060d7c36083450e760244005402b8686021400040219fe600840018a128043000c50b8003143e008400186b10e8a00ac92089ed0732275a015c0210e8a003424186b10df241b41c1883b0d661eac15e89fc8053001451140218a1e014a008c01113fd007e01f8a268037016451340198902458c1c684bf102100160028a128023289c04789dc8017452c16080110015002637d8086800f00649ef40019df24d5c0008019206900069aa8f5d0002497c8188f8300363cdc6e39035143a376c0048e4b000e12742509027086a0ef41cd8029020d001e34c877d0ed6048403e8513253a0fcc26d850080034d5492f8dc71eba001c81a801900123e0c81a801900363cdc818902d1bb600040c1401b900a3be2000c49d000100461428a22800b00145128a15142e449c50f4005942a184c4fb83f30c721ac401880050e3a1c94214873b08e6287451386f700424c241c3801f143600446f7801a8043204c020401f8be2007c2ca952110e6419c01d401f86561ac41e985f10a42286435b92f50042007c22a8a20803f0a144ee843b008e283a00dc3d30c2617c44038813103e21941fe8ae70132007a002c00500322872002ca1f0a6600c43588a1500561cec38f8005003616548e78a16805700c450a83d30c2627dc513802b141e00b4103820b042200f40198307177d00b637b85f1005900f651383d30be2283c023820704220104019c3d30be2201c40f83fd25d6168c00f402b8dee15a41e986130be20104403881f285200ac1fe801f068208ac4eb402b8066275c1e986131026207c015906113b900ce2f8804313fe1ae48a68021114608ac4039098806328544fb85f107e618e430489d7143e15a401e8a27006611cc02180450e261c6c8168229006227fa022c033143a0fcc31c8473143e173450a89f7142e473c41c85950b2e4f4c9ff8a20808723e4020c8a3007745344ff4033803200cc358874513ee287c1f98a1706ee00ec1c290408077135451085970a1e024a019c745143e1ac450a83d313ee151c01983cb09aa1d8c3738a2114321acc01d4033943e285c1f994a10c721efc019850f143500ce1bb85f100663fea01fc2a9141d00f639d86090c7200f40138285001500b60168a16807b009c160403b8b2e096201cc7531c1d00de318806e803b1bf41ef8627135600740418342806b0adc10994ca803b00f400e403386ee0f5c83687db107a18fca4540318d720082016c56906ee0fe43b3402b903e201c2f883fd0c8a0254152922a804f1cec6434025809a2892011c079000622ea010c6110d2d007e309951680371b0439d9242802f000c5114015944a0fbc05483ef13d9004641e88a3211500269ba939b0011002e0058e7f017a002c73f801b200600547bc801f1c8e0324008876b002e401c0538f2b024202c407681590a260fcc2188fff01124d1200dc01f00221dac00b9007014e3cac0058e7f002a3de400d8f5307ee060c24e84a119d23ffa00fc017200e00547bc801f200614d4010401f801639fc00f8017200e029c79584a11ffe02c40118430804302c4012801f801639fc9e08017200e00547bc80a71e56006c7a981830046400a00dc00b008500460538f2b001639fc00a8f790efa004434c80bc80231df40088ff9014e3cac00d82f31f8e007c3ca8017200e00547bc8121001639fc0588da1093a12847ff844526be0a4414a80212006034429a80010315008602a8430803700547bc80a71e56002c73f801b0179007e3ca80151ef2002c73f8e470192007c0ba84f0803f00547bc80a7003d005e92f8ede8023002c0bf8e7e801700847a9800b26463b7a005c0211ea605dc005852d093a00547bc9009002e) (ReplayFast.packedGroup 4 0x2401c400b800a002c0004005803e14b400240219892285a00fc0190a3e289c2f7803b003b227c3a992df142d001629580048017001c005400d801a018a00bc313002d001e31c8006800b18e400240158866005a009c08b002d003ea0f8016801b188c00b4007801e00541ae80070026005400b835d000e0cac0068037004214b40018019142a286c41a8a18801b0d740358013000f0034003943f00b9001e00680070c660172003c00f003e001c00e401fa64e47d416e8022803b009ca718ef4802b003402e400f80060092006c0170a3614bc29380970006003400c8a1b0d52003c50a400b80ae0062004c32b0029000650c801900a200640008a270d6e002c4ee8a0f0af2227c3a980090cde16e2004c00b13ba283c0008a270d6e15e44508a1709020022005c001003212740058056801300244ff400b80160004513801900521c0400e8a23003e00aca6d863507d2016c44f8a13143e1d4c49d40298016142c00fca230002289c00c8a0f142a41bc44f87531ee627b2000c01f000100962978028803f1cfc2978a150a36287400c8a230f4e285a005c02500161cfc00c801f141e00b44f6402580161cfc513400b8056002c00c8a1f0bea1a942978a150a5a149c50c866b1435002e3028227141e00944ee820b0c72027c00c89ff144e)) (q (ReplayFast.packedGroup 2 0x2c50a8013001e0f444ee861f2392286a005c0070d46286a004c0090a42286a004c0070042001c35c89fe800f001c513852d0001001e0028017144d00160028001000e289c002800100120d3c1ad89dd072a493c44f8753003200bc4f640098032001400080071432289c30886b713da002c3948155113e) (q (ReplayFast.packedGroup 1 0x275c50a85fd003a41ba000c0070d6e00240008727000a002c2928015003627b439686a9113e1d4c8b78a13001a0042005c0090002085c0038703000a) (ReplayFast.packedGroup 0 0x600640048a19000e1adc0008021143500062928001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31927 : (runProg 6 (evenMask 217) (s31927,get4 s31927 0) p31927).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h10 h32 h46 h64 h78 h79 h90 h91 h96 h106 h111 h114 h124
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s31927 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3671,(R Z7674 u46 46),(R u1 Z4 1)⟩,⟨(R u68 Z1016 68),(R (R Z4802 u78 78) u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1950 u46 46),(R (R Z5621 u32 32) u96 96),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2781 117),(R Z6688 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3840,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1158,(R (R (R Z5121 u32 32) u96 96) u114 114),Z1158,Z1158⟩,⟨(R u57 Z2086 57),Z5819,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2929 57),Z6992,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z436,(R (R Z4274 u90 90) u106 106),Z436,Z436⟩,⟨(R (R Z1420 u32 32) u60 60),(R (R (R (R Z5342 u32 32) u90 90) u96 96) u106 106),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R (R Z2396 u78 78) u106 106),(R (R Z6154 u10 10) u46 46),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7144 u10 10) u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u79 Z752 79),Z4478,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z5492 u91 91),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2634,Z6430,Z2634,Z2634⟩,⟨Z3427,(R Z7449 u46 46),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3712,(R Z7737 u46 46),(R u65 Z28 65)⟩,⟨(R u117 Z1067 117),(R (R (R Z4833 u32 32) u78 78) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1975,(R (R (R Z5641 u32 32) u96 96) u114 114),Z1975,Z1975⟩,⟨(R u53 Z2822 53),(R Z6739 u10 10),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z270,Z3883,Z270,Z270⟩,⟨Z1180,(R Z5215 u91 91),Z1180,Z1180⟩,⟨Z2198,(R Z5958 u10 10),Z2198,Z2198⟩,⟨(R u121 Z2945 121),(R Z7058 u10 10),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4372 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1495,(R (R (R Z5376 u90 90) u106 106) u114 114),Z1495,Z1495⟩,⟨(R u111 (R u79 Z2440 79) 111),(R Z6232 u64 64),(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,⟨Z3207,(R Z7211 u46 46),Z3207,Z3207⟩⟩,⟨⟨(R u65 Z854 65),Z4550,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1816,(R (R Z5520 u32 32) u96 96),Z1816,Z1816⟩,⟨Z2678,(R Z6492 u64 64),Z2678,Z2678⟩,⟨Z3489,(R Z7500 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3741,(R Z7804 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1102,(R (R (R Z4862 u78 78) u106 106) u114 114),Z1102,Z1102⟩,⟨(R u111 Z2018 111),(R Z5716 u106 106),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R Z2880 u64 64),Z6821,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4012 u78 78) u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1230 u96 96),(R (R Z5246 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2246,(R Z6028 u64 64),Z2246,Z2246⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7084 u10 10),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z599,(R (R Z4433 u32 32) u96 96),Z599,Z599⟩,⟨Z1535,(R Z5414 u90 90),Z1535,Z1535⟩,⟨(R u111 Z2482 111),Z6302,(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨(R u124 Z3296 124),(R Z7279 u46 46),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z930,(R Z4676 u114 114),Z930,Z930⟩,⟨(R u68 Z1854 68),(R Z5576 u114 114),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2728 53),(R Z6556 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3547,Z7568,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3795,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1124,(R Z4899 u78 78),Z1124,Z1124⟩,⟨Z2055,(R Z5767 u106 106),Z2055,Z2055⟩,⟨Z2906,(R Z6892 u10 10),Z2906,Z2906⟩⟩,⟨⟨(R u68 Z373 68),(R Z4196 u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1299,Z5296,Z1299,Z1299⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z6100 u64 64),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R u124 Z3096 124),(R Z7118 u10 10),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R (R Z677 u10 10) u46 46),(R (R Z4450 u32 32) u96 96),(R (R Z677 u10 10) u46 46),(R (R Z677 u10 10) u46 46)⟩,⟨(R u79 Z1599 79),(R (R (R Z5441 u32 32) u91 91) u96 96),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2498,Z6370,Z2498,Z2498⟩,⟨Z3352,(R Z7384 u46 46),Z3352,Z3352⟩⟩,⟨⟨(R u4 Z980 4),(R Z4773 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1903 117),(R (R Z5603 u32 32) u96 96),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2748 117),(R Z6628 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3593,(R Z7639 u46 46),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3677,(R (R Z7684 u46 46) u64 64),(R u1 Z14 1)⟩,⟨(R u53 Z1036 53),(R (R Z4808 u78 78) u91 91),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1959,(R (R (R Z5626 u32 32) u96 96) u114 114),Z1959,Z1959⟩,⟨(R u117 Z2788 117),(R (R Z6700 u46 46) u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3866,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1163,(R (R Z5126 u32 32) u96 96),Z1163,Z1163⟩,⟨(R u121 Z2123 121),(R Z5827 u114 114),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2933 121),(R Z7018 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R (R Z4291 u90 90) u114 114),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1450,(R (R (R (R Z5346 u32 32) u90 90) u96 96) u114 114),Z1450,Z1450⟩,⟨(R (R Z2400 u78 78) u106 106),Z6170,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z7157 u10 10) u64 64),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4498,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1770,(R Z5504 u91 91),Z1770,Z1770⟩,⟨Z2649,(R Z6448 u64 64),Z2649,Z2649⟩,⟨Z3445,Z7462,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,(R Z7755 u46 46),(R u65 Z32 65)⟩,⟨Z1078,(R Z4838 u78 78),Z1078,Z1078⟩,⟨Z1990,(R (R Z5646 u32 32) u96 96),Z1990,Z1990⟩,⟨(R u117 Z2836 117),(R Z6746 u10 10),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z279 u78 78),(R Z3911 u90 90),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R Z1203 u32 32),Z5224,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u111 Z2216 111),Z5974,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u57 Z2953 57),(R (R Z7067 u10 10) u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4397 u114 114),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1499,(R Z5389 u90 90),Z1499,Z1499⟩,⟨(R u111 Z2444 111),Z6246,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7228,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z879,(R Z4574 u106 106),Z879,Z879⟩,⟨(R u4 Z1825 4),Z5533,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2692 u60 60),Z6514,(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3501,(R Z7508 u46 46),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3760,Z7821,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1108,(R Z4869 u78 78),Z1108,Z1108⟩,⟨Z2026,Z5725,Z2026,Z2026⟩,⟨Z2892,(R Z6844 u46 46),Z2892,Z2892⟩⟩,⟨⟨(R u4 Z345 4),(R Z4046 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1234 u96 96),Z5261,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2264,Z6042,Z2264,Z2264⟩,⟨(R u121 Z3039 121),(R (R Z7091 u10 10) u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z620 u15 15),(R (R Z4437 u32 32) u96 96),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5424 u91 91),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u111 Z2486 111),Z6318,(R u111 Z2486 111),(R u111 Z2486 111)⟩,⟨(R Z3314 u96 96),(R Z7303 u46 46),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨Z941,Z4704,Z941,Z941⟩,⟨(R u68 Z1862 68),(R (R Z5590 u32 32) u96 96),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2735 53),Z6578,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3566,Z7582,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3803,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1128,(R Z5081 u90 90),Z1128,Z1128⟩,⟨Z2064,(R Z5782 u106 106),Z2064,Z2064⟩,⟨Z2910,Z6904,Z2910,Z2910⟩⟩,⟨⟨Z384,Z4206,Z384,Z384⟩,⟨(R Z1313 u10 10),Z5306,(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨(R u111 Z2323 111),(R Z6118 u10 10),(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨(R u124 Z3100 124),(R Z7126 u10 10),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u111 (R u79 Z738 79) 111),(R (R Z4454 u32 32) u96 96),(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨(R u65 Z1689 65),(R Z5457 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6386 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3359,(R (R Z7394 u46 46) u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u4 Z987 4),(R Z4779 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1911 117),(R (R (R Z5608 u32 32) u96 96) u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2752 117),(R Z6650 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3611,Z7644,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3683,(R Z7693 u46 46),(R u1 Z18 1)⟩,⟨(R u53 Z1043 53),(R (R Z4820 u78 78) u114 114),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1965,(R (R Z5631 u32 32) u96 96),Z1965,Z1965⟩,⟨(R u53 Z2808 53),Z6719,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3875,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1167,Z5163,Z1167,Z1167⟩,⟨(R Z2131 u106 106),(R Z5842 u114 114),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2937 121),(R Z7038 u10 10),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z514 u15 15),(R (R (R Z4320 u32 32) u91 91) u96 96),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1472,(R (R (R Z5351 u32 32) u90 90) u96 96),Z1472,Z1472⟩,⟨(R u111 Z2432 111),Z6194,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3197,(R (R Z7166 u10 10) u64 64),Z3197,Z3197⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4520,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1788,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1788,Z1788⟩,⟨Z2663,Z6462,Z2663,Z2663⟩,⟨Z3456,(R Z7470 u46 46),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3727,(R Z7762 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1090,(R Z4845 u78 78),Z1090,Z1090⟩,⟨Z2004,(R Z5657 u114 114),Z2004,Z2004⟩,⟨(R u117 Z2846 117),Z6781,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z3988 u78 78) u90 90),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R Z1208 u32 32),(R (R (R Z5237 u32 32) u96 96) u106 106),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2224,Z5990,Z2224,Z2224⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7072 u10 10),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4422 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1507,(R Z5396 u90 90),Z1507,Z1507⟩,⟨(R u111 Z2448 111),Z6266,(R u111 Z2448 111),(R u111 Z2448 111)⟩,⟨(R Z3237 u47 47),Z7248,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z890,Z4618,Z890,Z890⟩,⟨(R u4 Z1833 4),(R Z5550 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u124 Z2709 124),Z6534,(R u124 Z2709 124),(R u124 Z2709 124)⟩,⟨Z3530,Z7520,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3776,(R Z7836 u64 64),(R u4 Z152 4)⟩,⟨Z1116,(R Z4884 u78 78),Z1116,Z1116⟩,⟨Z2036,Z5734,Z2036,Z2036⟩,⟨Z2896,(R Z6862 u64 64),Z2896,Z2896⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4139 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1244 57),Z5277,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u124 Z2276 124),Z6058,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3086 124),(R Z7098 u10 10),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u79 Z639 79),(R (R Z4441 u32 32) u96 96),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1564,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1564,Z1564⟩,⟨(R u111 Z2490 111),(R Z6334 u46 46),(R u111 Z2490 111),(R u111 Z2490 111)⟩,⟨Z3327,(R Z7339 u46 46),Z3327,Z3327⟩⟩,⟨⟨Z966,Z4730,Z966,Z966⟩,⟨Z1871,(R (R Z5594 u32 32) u96 96),Z1871,Z1871⟩,⟨(R u117 Z2739 117),(R Z6600 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3575,(R Z7593 u46 46),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3823,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1135,Z5108,Z1135,Z1135⟩,⟨Z2076,Z5794,Z2076,Z2076⟩,⟨(R u57 Z2917 57),Z6940,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4248,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1349,(R (R Z5319 u90 90) u91 91),Z1349,Z1349⟩,⟨(R u111 Z2334 111),(R Z6130 u10 10),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R u124 Z3104 124),(R Z7131 u10 10),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4462 u32 32) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1706,(R Z5473 u91 91),Z1706,Z1706⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6402,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3384,Z7423,Z3384,Z3384⟩⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z4789 u78 78) u90 90) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1919,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1919,Z1919⟩,⟨(R u53 Z2756 53),(R Z6658 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3633,(R Z7648 u46 46),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3696,(R (R Z7729 u46 46) u64 64),(R u65 Z23 65)⟩,⟨(R u117 Z1059 117),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1971,(R (R Z5636 u32 32) u96 96),Z1971,Z1971⟩,⟨(R u53 Z2818 53),(R Z6733 u10 10),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z249,Z3879,Z249,Z249⟩,⟨Z1176,(R (R (R Z5195 u32 32) u90 90) u96 96),Z1176,Z1176⟩,⟨(R (R Z2161 u10 10) u46 46),(R Z5855 u114 114),(R (R Z2161 u10 10) u46 46),(R (R Z2161 u10 10) u46 46)⟩,⟨(R u121 Z2941 121),(R (R Z7049 u10 10) u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4366 u91 91),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1476,(R Z5366 u90 90),Z1476,Z1476⟩,⟨(R u111 (R u79 Z2436 79) 111),Z6214,(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩,⟨Z3203,(R Z7184 u46 46),Z3203,Z3203⟩⟩,⟨⟨(R u65 Z840 65),Z4538,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1808,(R (R (R Z5515 u32 32) u96 96) u114 114),Z1808,Z1808⟩,⟨Z2669,Z6486,Z2669,Z2669⟩,⟨Z3472,(R Z7479 u46 46),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3735,Z7797,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1098,(R (R Z4853 u78 78) u114 114),Z1098,Z1098⟩,⟨(R u111 Z2011 111),(R Z5687 u114 114),(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨Z2859,Z6794,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z322 79),(R (R (R Z3999 u32 32) u78 78) u96 96),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1218,(R (R (R Z5241 u32 32) u96 96) u114 114),Z1218,Z1218⟩,⟨(R u111 Z2233 111),Z6010,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u57 Z3012 57),(R (R Z7078 u10 10) u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1517,(R Z5401 u90 90),Z1517,Z1517⟩,⟨(R (R Z2476 u46 46) u47 47),Z6286,(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,⟨Z3259,Z7259,Z3259,Z3259⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),Z4646,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u4 Z1838 4),Z5565,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2722 53),Z6546,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3540,(R Z7538 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3786,(R (R Z7845 u46 46) u64 64),(R u68 Z159 68)⟩,⟨Z1120,(R (R Z4890 u78 78) u114 114),Z1120,Z1120⟩,⟨Z2047,(R Z5753 u106 106),Z2047,Z2047⟩,⟨Z2902,(R Z6879 u46 46),Z2902,Z2902⟩⟩,⟨⟨(R u68 Z366 68),(R Z4150 u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1254 57),Z5290,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2290 u106 106),Z6078,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u124 Z3091 124),(R Z7108 u10 10),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z654,(R (R (R Z4445 u32 32) u96 96) u114 114),Z654,Z654⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R (R Z5436 u32 32) u91 91) u96 96),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2494,Z6350,Z2494,Z2494⟩,⟨Z3337,Z7356,Z3337,Z3337⟩⟩,⟨⟨Z970,(R Z4756 u78 78),Z970,Z970⟩,⟨(R u53 Z1881 53),(R (R Z5599 u32 32) u96 96),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2743 117),(R Z6614 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3585,(R Z7622 u64 64),Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z175,Z3830,Z175,Z175⟩,⟨Z1151,(R (R (R Z5117 u32 32) u96 96) u106 106),Z1151,Z1151⟩,⟨Z2080,Z5801,Z2080,Z2080⟩,⟨(R u57 Z2922 57),Z6972,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4262 u32 32) u90 90) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1394,(R Z5336 u90 90),Z1394,Z1394⟩,⟨Z2377,(R Z6142 u10 10),Z2377,Z2377⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7136 u10 10) u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4467 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1734,(R Z5481 u91 91),Z1734,Z1734⟩,⟨Z2583,Z6416,Z2583,Z2583⟩,⟨Z3390,(R Z7433 u64 64),Z3390,Z3390⟩⟩,⟨⟨(R u68 Z1010 68),(R (R Z4795 u78 78) u90 90),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1945 u46 46),(R (R Z5617 u32 32) u96 96),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2760 53),(R Z6673 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3644,(R Z7659 u64 64),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3672,(R Z7677 u64 64),(R u1 Z7 1)⟩,⟨Z1023,(R (R Z4804 u78 78) u91 91),Z1023,Z1023⟩,⟨Z1952,(R (R Z5623 u32 32) u96 96),Z1952,Z1952⟩,⟨(R u117 Z2782 117),(R Z6694 u46 46),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3841,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1160,(R (R Z5122 u32 32) u96 96),Z1160,Z1160⟩,⟨(R u57 Z2089 57),Z5821,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2930 121),Z6995,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4282 u90 90),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R (R Z1441 u90 90) u91 91) u96 96),(R (R (R Z5343 u32 32) u90 90) u96 96),(R (R (R Z1441 u90 90) u91 91) u96 96),(R (R (R Z1441 u90 90) u91 91) u96 96)⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z6162 u10 10),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7148 u10 10) u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z758,Z4482,Z758,Z758⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z5493 u91 91),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2635,(R Z6434 u46 46),Z2635,Z2635⟩,⟨Z3428,(R Z7452 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3713,Z7742,(R u65 Z29 65)⟩,⟨(R u117 Z1069 117),(R (R (R Z4834 u32 32) u78 78) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1976,(R (R (R Z5642 u32 32) u96 96) u114 114),Z1976,Z1976⟩,⟨(R u117 Z2833 117),(R Z6740 u10 10),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z275 u78 78),Z3884,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1181,(R Z5218 u91 91),Z1181,Z1181⟩,⟨Z2204,Z5962,Z2204,Z2204⟩,⟨Z2946,(R Z7059 u10 10),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z554 4),Z4373,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1496,(R (R Z5378 u90 90) u106 106),Z1496,Z1496⟩,⟨(R u111 Z2441 111),Z6234,(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨Z3208,Z7220,Z3208,Z3208⟩⟩,⟨⟨Z859,(R Z4554 u106 106),Z859,Z859⟩,⟨Z1817,Z5521,Z1817,Z1817⟩,⟨Z2679,Z6494,Z2679,Z2679⟩,⟨Z3495,Z7501,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3756,Z7806,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1104,(R (R Z4863 u78 78) u106 106),Z1104,Z1104⟩,⟨(R u111 Z2020 111),Z5717,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R Z2881 u64 64),Z6823,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4028 u78 78) u114 114),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1231,Z5247,Z1231,Z1231⟩,⟨Z2247,(R Z6030 u10 10),Z2247,Z2247⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7085 u10 10),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z605,(R (R Z4434 u32 32) u96 96),Z605,Z605⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z5418 u32 32) u91 91) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R u111 Z2483 111),Z6306,(R u111 Z2483 111),(R u111 Z2483 111)⟩,⟨(R u124 Z3301 124),Z7281,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨Z935,(R Z4690 u114 114),Z935,Z935⟩,⟨(R u68 Z1857 68),(R (R Z5587 u32 32) u96 96),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2729 53),Z6562,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3548,(R Z7574 u46 46),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3799,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1125,(R (R Z5060 u32 32) u96 96),Z1125,Z1125⟩,⟨Z2056,(R (R Z5768 u106 106) u114 114),Z2056,Z2056⟩,⟨Z2907,(R (R Z6897 u10 10) u46 46),Z2907,Z2907⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4201 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1303,Z5297,Z1303,Z1303⟩,⟨(R Z2320 u46 46),(R Z6106 u10 10),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u124 Z3097 124),(R Z7122 u10 10),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u79 Z734 79),(R (R Z4451 u32 32) u96 96),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R (R Z5442 u32 32) u91 91) u96 96),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2499,Z6374,Z2499,Z2499⟩,⟨Z3353,(R Z7387 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u4 Z982 4),(R Z4775 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1905 117),(R (R Z5604 u32 32) u96 96),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2749 117),Z6634,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3594,Z7641,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3679,(R Z7687 u64 64),(R u1 Z15 1)⟩,⟨(R u53 Z1038 53),(R (R Z4809 u78 78) u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1961,(R (R Z5627 u32 32) u96 96),Z1961,Z1961⟩,⟨(R u117 Z2789 117),(R Z6710 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3868,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1164,Z5131,Z1164,Z1164⟩,⟨(R u121 Z2125 121),Z5831,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2934 121),(R Z7023 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z493,(R Z4294 u90 90),Z493,Z493⟩,⟨Z1469,(R (R (R Z5347 u32 32) u90 90) u96 96),Z1469,Z1469⟩,⟨(R u111 Z2429 111),Z6174,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z7159 u10 10) u46 46),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R Z780 u15 15),Z4506,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1777,(R Z5508 u91 91),Z1777,Z1777⟩,⟨Z2658,Z6450,Z2658,Z2658⟩,⟨Z3446,(R Z7464 u46 46),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3721,Z7757,(R u65 Z33 65)⟩,⟨Z1079,(R Z4842 u78 78),Z1079,Z1079⟩,⟨(R Z1998 u47 47),(R (R Z5648 u32 32) u96 96),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2843 117),(R (R Z6747 u10 10) u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z3985 u78 78) u90 90),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1205,Z5228,Z1205,Z1205⟩,⟨(R u111 Z2220 111),Z5978,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u57 Z2954 57),(R Z7068 u10 10),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4414,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1500,(R Z5390 u90 90),Z1500,Z1500⟩,⟨(R u111 (R u79 Z2445 79) 111),Z6254,(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,⟨(R Z3233 u64 64),(R Z7237 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z882,(R Z4582 u106 106),Z882,Z882⟩,⟨(R u4 Z1827 4),Z5538,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u124 Z2697 124),(R Z6518 u46 46),(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3503,Z7510,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3762,(R Z7823 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1110,(R Z4871 u78 78),Z1110,Z1110⟩,⟨Z2030,Z5731,Z2030,Z2030⟩,⟨Z2893,(R Z6847 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u4 Z346 4),(R Z4048 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1235,Z5264,Z1235,Z1235⟩,⟨(R Z2266 u60 60),Z6046,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3083 124),(R Z7093 u10 10),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z4438 u32 32) u96 96),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R (R Z1551 u78 78) u90 90),(R Z5427 u91 91),(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨(R u111 Z2487 111),Z6322,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3317,(R Z7306 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z942,Z4706,Z942,Z942⟩,⟨(R u68 Z1863 68),(R (R Z5591 u32 32) u96 96),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2736 53),(R Z6586 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3568,(R Z7584 u46 46),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3806,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1129,(R Z5084 u90 90),Z1129,Z1129⟩,⟨Z2066,(R Z5785 u106 106),Z2066,Z2066⟩,⟨Z2911,Z6910,Z2911,Z2911⟩⟩,⟨⟨Z387,Z4220,Z387,Z387⟩,⟨(R Z1314 u10 10),Z5312,(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨(R u111 Z2325 111),(R Z6122 u10 10),(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨(R u124 Z3101 124),(R (R Z7127 u10 10) u64 64),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u79 Z739 79),(R (R Z4455 u32 32) u96 96),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u65 Z1694 65),(R Z5459 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6394,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3373,Z7399,Z3373,Z3373⟩⟩,⟨⟨(R u4 Z989 4),(R (R (R Z4784 u78 78) u90 90) u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1913 117),(R (R (R Z5609 u32 32) u96 96) u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2753,(R Z6652 u64 64),Z2753,Z2753⟩,⟨Z3613,Z7645,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3684,Z7699,(R u65 Z20 65)⟩,⟨(R u117 Z1053 117),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1966,(R (R (R Z5632 u32 32) u96 96) u114 114),Z1966,Z1966⟩,⟨(R u53 Z2809 53),Z6725,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z225,Z3876,Z225,Z225⟩,⟨Z1172,Z5165,Z1172,Z1172⟩,⟨(R Z2157 u46 46),Z5845,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2938 121),(R Z7042 u10 10),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4328 u91 91),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1473,(R Z5352 u90 90),Z1473,Z1473⟩,⟨(R u111 Z2433 111),Z6202,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3198,(R (R Z7168 u10 10) u46 46),Z3198,Z3198⟩⟩,⟨⟨Z811,Z4522,Z811,Z811⟩,⟨Z1789,(R (R Z5512 u32 32) u96 96),Z1789,Z1789⟩,⟨Z2665,Z6470,Z2665,Z2665⟩,⟨Z3469,(R Z7473 u64 64),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3729,(R Z7764 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1093,(R Z4848 u78 78),Z1093,Z1093⟩,⟨(R u111 Z2005 111),Z5662,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u117 Z2847 117),Z6787,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z303 u15 15),(R Z3993 u78 78),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1209,(R (R Z5238 u32 32) u96 96),Z1209,Z1209⟩,⟨(R u111 Z2226 111),Z5998,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z2999,(R Z7073 u10 10),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4425 u32 32) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1508,(R (R Z5397 u90 90) u114 114),Z1508,Z1508⟩,⟨Z2454,Z6270,Z2454,Z2454⟩,⟨(R u111 Z3245 111),Z7251,(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩,⟨⟨(R Z911 u90 90),Z4630,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u4 Z1834 4),Z5551,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u124 Z2710 124),Z6538,(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z3531,(R Z7521 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3778,(R Z7838 u46 46),(R u4 Z153 4)⟩,⟨Z1117,(R Z4885 u78 78),Z1117,Z1117⟩,⟨Z2038,Z5736,Z2038,Z2038⟩,⟨Z2899,(R Z6870 u46 46),Z2899,Z2899⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4140 u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1245 57),Z5278,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u124 Z2278 124),Z6062,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3088 124),(R (R Z7103 u10 10) u46 46),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u79 Z640 79),(R (R Z4442 u32 32) u96 96),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1566,(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),Z1566,Z1566⟩,⟨Z2491,Z6342,Z2491,Z2491⟩,⟨Z3331,(R Z7342 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R Z967 u91 91),Z4732,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u53 Z1874 53),(R (R Z5596 u32 32) u96 96),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2740 117),Z6602,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3579,Z7599,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3826,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1137,Z5111,Z1137,Z1137⟩,⟨Z2077,Z5795,Z2077,Z2077⟩,⟨(R u57 Z2918 57),(R Z6942 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4249,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1358,(R (R Z5320 u90 90) u91 91),Z1358,Z1358⟩,⟨(R u111 Z2336 111),(R Z6134 u10 10),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3105,(R Z7132 u10 10),Z3105,Z3105⟩⟩,⟨⟨(R u111 (R u79 Z744 79) 111),(R (R Z4464 u32 32) u96 96),(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨Z1712,(R Z5474 u91 91),Z1712,Z1712⟩,⟨Z2576,Z6406,Z2576,Z2576⟩,⟨Z3385,Z7424,Z3385,Z3385⟩⟩,⟨⟨(R u68 Z1004 68),(R (R Z4792 u78 78) u90 90),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1924,(R (R (R Z5613 u32 32) u96 96) u106 106),Z1924,Z1924⟩,⟨(R u53 Z2757 53),Z6666,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3639,Z7650,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3707,Z7733,(R u65 Z24 65)⟩,⟨(R u117 Z1062 117),(R (R (R Z4830 u32 32) u78 78) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1972,(R (R Z5637 u32 32) u96 96),Z1972,Z1972⟩,⟨(R u53 Z2819 53),(R Z6734 u10 10),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z250,Z3880,Z250,Z250⟩,⟨Z1177,(R Z5207 u90 90),Z1177,Z1177⟩,⟨(R (R Z2162 u10 10) u46 46),(R Z5856 u114 114),(R (R Z2162 u10 10) u46 46),(R (R Z2162 u10 10) u46 46)⟩,⟨(R u121 Z2942 121),(R (R Z7052 u10 10) u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4368 u91 91),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1478,(R Z5371 u90 90),Z1478,Z1478⟩,⟨(R u111 (R u79 Z2437 79) 111),(R Z6218 u46 46),(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩,⟨Z3204,Z7195,Z3204,Z3204⟩⟩,⟨⟨(R u65 Z845 65),Z4540,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1813,(R (R Z5516 u32 32) u96 96),Z1813,Z1813⟩,⟨Z2670,(R Z6489 u64 64),Z2670,Z2670⟩,⟨Z3475,(R Z7484 u46 46),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3737,(R Z7799 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1099,(R Z4854 u78 78),Z1099,Z1099⟩,⟨(R u111 Z2012 111),Z5691,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨Z2869,(R Z6805 u64 64),Z2869,Z2869⟩⟩,⟨⟨(R u79 Z327 79),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1221,(R (R Z5242 u32 32) u96 96),Z1221,Z1221⟩,⟨Z2239,(R Z6014 u46 46),Z2239,Z2239⟩,⟨(R u57 Z3013 57),(R Z7080 u10 10),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1518,(R (R Z5407 u90 90) u114 114),Z1518,Z1518⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6290 u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨(R u124 Z3291 124),(R Z7261 u46 46),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R (R Z916 u90 90) u114 114),(R Z4652 u114 114),(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,⟨(R u68 Z1848 68),(R Z5566 u114 114),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2724 53),Z6550,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3543,Z7540,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3787,(R (R Z7851 u46 46) u64 64),(R u68 Z160 68)⟩,⟨Z1121,(R (R Z4892 u78 78) u114 114),Z1121,Z1121⟩,⟨Z2050,(R Z5754 u106 106),Z2050,Z2050⟩,⟨Z2903,(R (R Z6880 u46 46) u64 64),Z2903,Z2903⟩⟩,⟨⟨(R u68 Z367 68),Z4158,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1279 121),Z5291,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2295,(R Z6086 u46 46),Z2295,Z2295⟩,⟨(R u124 Z3092 124),(R Z7113 u10 10),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z655,(R (R (R Z4446 u32 32) u96 96) u114 114),Z655,Z655⟩,⟨(R u79 Z1593 79),(R (R (R (R Z5437 u32 32) u91 91) u96 96) u114 114),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2495,Z6354,Z2495,Z2495⟩,⟨Z3339,(R Z7358 u46 46),Z3339,Z3339⟩⟩,⟨⟨(R u4 Z973 4),(R Z4764 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1885 53),(R (R Z5600 u32 32) u96 96),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2744 117),(R Z6616 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3586,(R (R Z7629 u46 46) u64 64),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3833,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1154,(R (R Z5118 u32 32) u96 96),Z1154,Z1154⟩,⟨Z2081,(R Z5802 u114 114),Z2081,Z2081⟩,⟨(R u57 Z2926 57),Z6976,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4264 u32 32) u90 90) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1396,(R Z5339 u90 90),Z1396,Z1396⟩,⟨Z2382,(R Z6145 u10 10),Z2382,Z2382⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7139 u10 10),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u111 (R u79 Z749 79) 111),(R (R Z4468 u32 32) u96 96),(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨Z1735,(R Z5487 u91 91),Z1735,Z1735⟩,⟨Z2585,Z6418,Z2585,Z2585⟩,⟨Z3422,Z7439,Z3422,Z3422⟩⟩,⟨⟨(R u68 Z1012 68),(R (R Z4798 u78 78) u90 90),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1946 u46 46),(R (R Z5618 u32 32) u96 96),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2761 53),(R Z6674 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3645,(R Z7663 u46 46),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3674,(R Z7678 u46 46),(R u1 Z12 1)⟩,⟨(R u53 Z1027 53),(R (R Z4805 u78 78) u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1954,(R (R Z5624 u32 32) u96 96),Z1954,Z1954⟩,⟨(R u117 Z2783 117),(R (R Z6697 u46 46) u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3854,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1161,(R (R Z5123 u32 32) u96 96),Z1161,Z1161⟩,⟨(R u57 Z2095 57),Z5822,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2931 121),(R Z6997 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4287 u90 90),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1447,(R (R (R Z5344 u32 32) u90 90) u96 96),Z1447,Z1447⟩,⟨(R Z2398 u78 78),(R (R Z6166 u10 10) u64 64),(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7151 u10 10) u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z771,Z4488,Z771,Z771⟩,⟨(R (R Z1764 u106 106) u114 114),(R (R Z5494 u91 91) u114 114),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2639,Z6442,Z2639,Z2639⟩,⟨Z3430,(R Z7457 u46 46),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3715,(R Z7750 u46 46),(R u65 Z30 65)⟩,⟨Z1070,(R (R (R Z4836 u32 32) u78 78) u96 96),Z1070,Z1070⟩,⟨Z1977,(R (R Z5643 u32 32) u96 96),Z1977,Z1977⟩,⟨(R u117 Z2834 117),(R Z6742 u10 10),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z276 u78 78),Z3885,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1182,(R Z5220 u91 91),Z1182,Z1182⟩,⟨(R Z2210 u47 47),Z5966,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2951 57),(R Z7062 u10 10),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4374,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1497,(R (R Z5381 u90 90) u106 106),Z1497,Z1497⟩,⟨(R u111 (R u79 Z2442 79) 111),Z6238,(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,⟨Z3209,Z7221,Z3209,Z3209⟩⟩,⟨⟨Z864,(R Z4558 u106 106),Z864,Z864⟩,⟨Z1818,Z5525,Z1818,Z1818⟩,⟨(R Z2690 u60 60),Z6502,(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3498,Z7502,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3758,(R Z7808 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1105,(R (R Z4864 u78 78) u106 106),Z1105,Z1105⟩,⟨(R u111 Z2021 111),Z5721,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R Z2883 u64 64),(R Z6825 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4032 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1232 u96 96),Z5251,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2249,Z6034,Z2249,Z2249⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7087 u10 10),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z609,(R (R Z4435 u32 32) u96 96),Z609,Z609⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5420 u91 91),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u111 Z2484 111),Z6310,(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨(R u124 Z3302 124),(R Z7288 u46 46),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨Z938,(R Z4692 u114 114),Z938,Z938⟩,⟨(R u68 Z1859 68),(R (R (R Z5588 u32 32) u96 96) u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2731 53),(R Z6566 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3550,Z7576,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3800,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1126,(R (R (R Z5075 u32 32) u90 90) u96 96),Z1126,Z1126⟩,⟨Z2059,(R Z5772 u106 106),Z2059,Z2059⟩,⟨Z2908,(R (R Z6900 u10 10) u64 64),Z2908,Z2908⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4202 u32 32) u96 96),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1310,Z5303,Z1310,Z1310⟩,⟨(R Z2321 u47 47),(R Z6110 u10 10),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u124 Z3098 124),(R Z7123 u10 10),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u111 (R u79 Z735 79) 111),(R (R Z4452 u32 32) u96 96),(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨(R u1 Z1663 1),(R Z5447 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2500,Z6378,Z2500,Z2500⟩,⟨Z3355,(R Z7388 u46 46),Z3355,Z3355⟩⟩,⟨⟨(R u4 Z984 4),(R Z4776 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1907 117),(R (R Z5606 u32 32) u96 96),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2750 117),(R Z6638 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3595,(R Z7642 u64 64),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3680,Z7688,(R u1 Z16 1)⟩,⟨(R u53 Z1039 53),(R (R Z4812 u78 78) u91 91),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1963,(R (R Z5628 u32 32) u96 96),Z1963,Z1963⟩,⟨Z2806,(R Z6712 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z214 65),Z3873,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1165,Z5141,Z1165,Z1165⟩,⟨(R u121 Z2126 121),Z5834,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2935 121),(R Z7027 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z503,(R Z4309 u90 90),Z503,Z503⟩,⟨Z1470,(R (R (R Z5348 u32 32) u90 90) u96 96),Z1470,Z1470⟩,⟨(R u111 Z2430 111),Z6178,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨(R Z3183 u46 46),(R (R Z7162 u10 10) u64 64),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4510,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1782,(R (R Z5509 u32 32) u96 96),Z1782,Z1782⟩,⟨Z2660,Z6454,Z2660,Z2660⟩,⟨Z3451,(R Z7467 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3722,(R Z7758 u64 64),(R u65 Z34 65)⟩,⟨Z1087,(R (R Z4843 u78 78) u114 114),Z1087,Z1087⟩,⟨(R Z2001 u47 47),(R (R Z5649 u32 32) u96 96),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2844 117),(R Z6775 u46 46),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z281,(R (R Z3986 u78 78) u90 90),Z281,Z281⟩,⟨(R Z1206 u32 32),(R (R Z5235 u32 32) u96 96),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u111 Z2221 111),Z5982,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u57 Z2955 57),(R Z7070 u10 10),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4418,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1505,(R Z5393 u90 90),Z1505,Z1505⟩,⟨(R u111 (R u79 Z2446 79) 111),Z6258,(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7242,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z885,(R Z4586 u106 106),Z885,Z885⟩,⟨(R u4 Z1828 4),Z5541,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2698,Z6526,Z2698,Z2698⟩,⟨Z3505,(R Z7511 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3763,(R (R Z7829 u46 46) u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1113,(R Z4872 u78 78),Z1113,Z1113⟩,⟨Z2032,(R Z5732 u114 114),Z2032,Z2032⟩,⟨Z2894,(R Z6852 u46 46),Z2894,Z2894⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4137 u32 32) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1239 57),Z5267,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2267 u60 60),Z6050,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3084 124),(R (R Z7094 u10 10) u64 64),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z4439 u32 32) u96 96),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),(R Z5429 u91 91),(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨(R u111 Z2488 111),Z6326,(R u111 Z2488 111),(R u111 Z2488 111)⟩,⟨Z3319,(R Z7328 u46 46),Z3319,Z3319⟩⟩,⟨⟨Z956,Z4708,Z956,Z956⟩,⟨(R u68 Z1864 68),(R (R (R Z5592 u32 32) u96 96) u114 114),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2737 117),Z6594,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3569,Z7586,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3808,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1132,(R (R (R Z5089 u32 32) u91 91) u96 96),Z1132,Z1132⟩,⟨Z2068,Z5789,Z2068,Z2068⟩,⟨(R u57 Z2914 57),(R Z6928 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4222,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1346,(R (R Z5313 u90 90) u91 91),Z1346,Z1346⟩,⟨Z2328,(R Z6126 u10 10),Z2328,Z2328⟩,⟨(R u124 Z3102 124),(R Z7128 u10 10),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u111 (R u79 Z740 79) 111),(R (R Z4456 u32 32) u96 96),(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨(R u65 Z1698 65),(R Z5462 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6398 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3375,Z7400,Z3375,Z3375⟩⟩,⟨⟨(R u4 Z990 4),(R (R (R (R Z4786 u32 32) u78 78) u90 90) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1914 117),(R (R (R Z5610 u32 32) u96 96) u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2754 53),Z6654,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3620,Z7646,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3689,(R Z7701 u46 46),(R u65 Z21 65)⟩,⟨(R u117 Z1056 117),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1968,(R (R Z5633 u32 32) u96 96),Z1968,Z1968⟩,⟨(R u53 Z2810 53),(R Z6727 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z228,Z3877,Z228,Z228⟩,⟨Z1174,Z5173,Z1174,Z1174⟩,⟨(R (R Z2158 u10 10) u46 46),Z5846,(R (R Z2158 u10 10) u46 46),(R (R Z2158 u10 10) u46 46)⟩,⟨(R u121 Z2939 121),(R Z7043 u10 10),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4340 u91 91),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1474,(R Z5355 u90 90),Z1474,Z1474⟩,⟨(R u111 (R u79 Z2434 79) 111),Z6206,(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩,⟨Z3199,(R (R (R Z7169 u10 10) u46 46) u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u1 Z814 1),(R Z4532 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1803,(R (R Z5513 u32 32) u96 96),Z1803,Z1803⟩,⟨Z2666,Z6474,Z2666,Z2666⟩,⟨Z3470,(R Z7475 u46 46),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3732,(R (R Z7765 u46 46) u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1094,(R Z4850 u78 78),Z1094,Z1094⟩,⟨(R u111 Z2008 111),Z5675,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u117 Z2848 117),(R Z6789 u46 46),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z306 u15 15),(R (R (R Z3997 u32 32) u78 78) u96 96),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1211,(R (R Z5239 u32 32) u96 96),Z1211,Z1211⟩,⟨(R u111 Z2228 111),Z6002,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u57 Z3010 57),(R Z7076 u10 10),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4426 u32 32) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1509,(R Z5398 u90 90),Z1509,Z1509⟩,⟨Z2472,Z6274,Z2472,Z2472⟩,⟨(R u111 Z3247 111),(R Z7253 u46 46),(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨(R Z913 u114 114),Z4634,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u4 Z1836 4),Z5555,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2715 u114 114),Z6542,(R Z2715 u114 114),(R Z2715 u114 114)⟩,⟨Z3534,Z7525,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3780,(R (R Z7839 u46 46) u64 64),(R u4 Z154 4)⟩,⟨Z1118,(R Z4887 u78 78),Z1118,Z1118⟩,⟨Z2040,Z5737,Z2040,Z2040⟩,⟨Z2900,(R Z6873 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R u68 Z361 68),Z4142,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1248 57),Z5284,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u124 Z2285 124),Z6070,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z3089 124),(R (R Z7106 u10 10) u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u79 Z641 79),(R (R Z4443 u32 32) u96 96),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1568,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1568,Z1568⟩,⟨Z2492,(R Z6346 u64 64),Z2492,Z2492⟩,⟨Z3333,(R Z7349 u46 46),Z3333,Z3333⟩⟩,⟨⟨(R Z968 u91 91),(R (R Z4752 u78 78) u90 90),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u53 Z1877 53),(R (R Z5597 u32 32) u96 96),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2741 117),Z6606,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3581,(R Z7601 u46 46),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3827,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1143,(R (R Z5115 u32 32) u96 96),Z1143,Z1143⟩,⟨Z2078,Z5797,Z2078,Z2078⟩,⟨(R u57 Z2920 57),(R Z6945 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4250,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1363,(R (R (R Z5327 u32 32) u90 90) u96 96),Z1363,Z1363⟩,⟨Z2346,(R Z6138 u10 10),Z2346,Z2346⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7133 u10 10) u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u111 (R u79 Z746 79) 111),(R (R Z4465 u32 32) u96 96),(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨Z1726,(R Z5476 u91 91),Z1726,Z1726⟩,⟨Z2581,Z6410,Z2581,Z2581⟩,⟨Z3386,Z7428,Z3386,Z3386⟩⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z4793 u78 78) u90 90) u114 114),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1931,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1931,Z1931⟩,⟨(R u53 Z2758 53),(R Z6670 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3641,(R Z7651 u64 64),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3708,Z7734,(R u65 Z25 65)⟩,⟨(R u117 Z1064 117),(R (R (R Z4831 u32 32) u78 78) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1973,(R (R (R Z5638 u32 32) u96 96) u114 114),Z1973,Z1973⟩,⟨(R u53 Z2820 53),(R Z6736 u10 10),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z251,Z3881,Z251,Z251⟩,⟨Z1178,(R (R (R Z5209 u32 32) u91 91) u96 96),Z1178,Z1178⟩,⟨Z2189,Z5903,Z2189,Z2189⟩,⟨(R u121 Z2943 121),(R Z7053 u10 10),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4369 u32 32) u96 96),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1479,(R Z5372 u90 90),Z1479,Z1479⟩,⟨(R u111 Z2438 111),Z6226,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3205,(R Z7198 u46 46),Z3205,Z3205⟩⟩,⟨⟨(R u65 Z849 65),Z4546,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1814,(R (R Z5517 u32 32) u96 96),Z1814,Z1814⟩,⟨Z2672,(R Z6490 u64 64),Z2672,Z2672⟩,⟨Z3486,(R (R Z7485 u46 46) u64 64),Z3486,Z3486⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3738,Z7801,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1100,(R Z4855 u78 78),Z1100,Z1100⟩,⟨Z2013,Z5692,Z2013,Z2013⟩,⟨Z2871,Z6808,Z2871,Z2871⟩⟩,⟨⟨Z330,(R Z4004 u78 78),Z330,Z330⟩,⟨Z1224,(R (R Z5243 u32 32) u96 96),Z1224,Z1224⟩,⟨Z2242,Z6022,Z2242,Z2242⟩,⟨(R u57 Z3014 57),(R (R Z7081 u10 10) u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4431 u32 32) u96 96) u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1519,(R Z5410 u90 90),Z1519,Z1519⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6294,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3292,(R Z7268 u46 46),Z3292,Z3292⟩⟩,⟨⟨Z917,Z4656,Z917,Z917⟩,⟨(R u68 Z1851 68),Z5570,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2725 53),(R Z6553 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3545,(R Z7545 u64 64),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3789,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1122,(R Z4896 u78 78),Z1122,Z1122⟩,⟨Z2052,(R Z5757 u106 106),Z2052,Z2052⟩,⟨Z2904,(R Z6888 u10 10),Z2904,Z2904⟩⟩,⟨⟨(R u68 Z371 68),Z4182,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1280 121),Z5293,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2316 u46 46) u47 47),Z6094,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R u124 Z3094 124),(R (R Z7114 u10 10) u46 46),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z660,(R (R (R Z4447 u32 32) u96 96) u114 114),Z660,Z660⟩,⟨Z1594,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1594,Z1594⟩,⟨Z2496,Z6358,Z2496,Z2496⟩,⟨Z3341,(R Z7361 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u4 Z976 4),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1888 53),(R (R Z5601 u32 32) u96 96),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2745 117),Z6622,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3589,(R Z7632 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3835,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1155,(R (R Z5119 u32 32) u96 96),Z1155,Z1155⟩,⟨Z2082,Z5816,Z2082,Z2082⟩,⟨(R u57 Z2927 57),(R Z6978 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4266 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1397,(R (R (R Z5340 u32 32) u90 90) u96 96),Z1397,Z1397⟩,⟨Z2388,(R Z6146 u10 10),Z2388,Z2388⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7140 u10 10),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u111 (R u79 Z750 79) 111),Z4470,(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨(R Z1760 u106 106),(R Z5489 u91 91),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2613,Z6422,Z2613,Z2613⟩,⟨Z3424,(R Z7440 u46 46),Z3424,Z3424⟩⟩,⟨⟨(R u68 Z1013 68),(R (R Z4799 u78 78) u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1948 u46 46),(R (R (R Z5619 u32 32) u96 96) u114 114),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2762 53),Z6682,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3647,(R Z7666 u64 64),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3675,(R Z7681 u64 64),(R u1 Z13 1)⟩,⟨(R u53 Z1032 53),(R (R Z4806 u78 78) u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1955,(R (R Z5625 u32 32) u96 96),Z1955,Z1955⟩,⟨(R u117 Z2787 117),(R (R Z6698 u46 46) u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3861,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1162,(R (R Z5125 u32 32) u96 96),Z1162,Z1162⟩,⟨(R u121 Z2121 121),(R Z5823 u114 114),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2932 121),(R Z7005 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R (R Z4290 u90 90) u114 114),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1449,(R (R (R Z5345 u32 32) u90 90) u96 96),Z1449,Z1449⟩,⟨(R (R Z2399 u78 78) u106 106),(R (R Z6168 u10 10) u64 64),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R Z3180 u64 64),(R (R Z7154 u10 10) u46 46),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z773,Z4494,Z773,Z773⟩,⟨Z1765,(R Z5501 u91 91),Z1765,Z1765⟩,⟨Z2645,(R Z6446 u64 64),Z2645,Z2645⟩,⟨Z3443,Z7461,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3718,(R Z7753 u64 64),(R u65 Z31 65)⟩,⟨Z1076,(R (R (R Z4837 u32 32) u78 78) u96 96),Z1076,Z1076⟩,⟨Z1984,(R (R Z5645 u32 32) u96 96),Z1984,Z1984⟩,⟨(R u117 Z2835 117),(R (R Z6744 u10 10) u46 46),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z277,Z3886,Z277,Z277⟩,⟨Z1186,(R (R Z5222 u32 32) u96 96),Z1186,Z1186⟩,⟨(R Z2215 u47 47),Z5970,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2952 57),(R (R Z7064 u10 10) u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4382 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1498,(R Z5388 u90 90),Z1498,Z1498⟩,⟨(R u111 (R u79 Z2443 79) 111),Z6242,(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,⟨Z3211,(R Z7223 u46 46),Z3211,Z3211⟩⟩,⟨⟨Z873,(R Z4570 u106 106),Z873,Z873⟩,⟨(R u4 Z1822 4),Z5531,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2691 u60 60),Z6510,(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3500,Z7504,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3759,Z7810,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1107,(R (R Z4867 u78 78) u106 106),Z1107,Z1107⟩,⟨(R u111 Z2023 111),Z5724,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨Z2890,(R Z6828 u64 64),Z2890,Z2890⟩⟩,⟨⟨(R u4 Z341 4),(R Z4044 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1233 u96 96),Z5257,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2253,Z6038,Z2253,Z2253⟩,⟨(R u121 Z3036 121),(R Z7089 u10 10),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z619,(R (R Z4436 u32 32) u96 96),Z619,Z619⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R Z5422 u91 91),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨(R u111 Z2485 111),Z6314,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨(R u124 Z3307 124),(R (R Z7289 u46 46) u64 64),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨Z940,Z4702,Z940,Z940⟩,⟨(R u68 Z1860 68),(R (R Z5589 u32 32) u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2732 53),(R Z6568 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3563,(R Z7577 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3801,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1127,(R Z5079 u90 90),Z1127,Z1127⟩,⟨Z2060,(R Z5773 u106 106),Z2060,Z2060⟩,⟨Z2909,Z6902,Z2909,Z2909⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4204 u32 32) u96 96),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1311 u10 10),Z5305,(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R u111 Z2322 111),(R Z6114 u10 10),(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨(R u124 Z3099 124),(R (R Z7124 u10 10) u46 46),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u79 Z737 79),(R (R Z4453 u32 32) u96 96),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u1 Z1674 1),(R Z5455 u91 91),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2507,Z6382,Z2507,Z2507⟩,⟨Z3357,(R Z7391 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u4 Z986 4),(R Z4777 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1909 117),(R (R Z5607 u32 32) u96 96),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2751 117),Z6646,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3596,Z7643,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3682,Z7691,(R u1 Z17 1)⟩,⟨(R u53 Z1041 53),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1964,(R (R Z5630 u32 32) u96 96),Z1964,Z1964⟩,⟨(R u53 Z2807 53),Z6716,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3874,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1166,Z5158,Z1166,Z1166⟩,⟨(R u121 Z2128 121),Z5837,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2936 121),(R (R Z7033 u46 46) u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z509,(R (R (R Z4318 u32 32) u91 91) u96 96),Z509,Z509⟩,⟨Z1471,(R (R (R Z5350 u32 32) u90 90) u96 96),Z1471,Z1471⟩,⟨(R u111 (R u79 Z2431 79) 111),Z6182,(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩,⟨Z3196,(R (R Z7163 u10 10) u46 46),Z3196,Z3196⟩⟩,⟨⟨(R Z784 u32 32),(R Z4514 u106 106),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1787,(R (R Z5510 u32 32) u96 96),Z1787,Z1787⟩,⟨Z2661,Z6456,Z2661,Z2661⟩,⟨Z3454,Z7468,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z35,Z3725,(R Z7759 u46 46),Z35⟩,⟨Z1088,(R Z4844 u78 78),Z1088,Z1088⟩,⟨(R Z2003 u47 47),(R (R Z5652 u32 32) u96 96),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2845 117),(R Z6778 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z291,(R (R Z3987 u78 78) u90 90),Z291,Z291⟩,⟨(R Z1207 u32 32),(R (R Z5236 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u111 Z2222 111),Z5986,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u57 Z2956 57),(R Z7071 u10 10),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4421 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1506,(R Z5395 u90 90),Z1506,Z1506⟩,⟨(R u111 (R u79 Z2447 79) 111),Z6262,(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7244 u46 46),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z887,Z4616,Z887,Z887⟩,⟨(R u4 Z1831 4),(R Z5544 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u124 Z2700 124),(R Z6532 u64 64),(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3527,(R Z7518 u46 46),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3775,Z7835,(R u4 Z144 4)⟩,⟨Z1114,(R (R Z4883 u78 78) u114 114),Z1114,Z1114⟩,⟨Z2033,Z5733,Z2033,Z2033⟩,⟨Z2895,(R Z6859 u46 46),Z2895,Z2895⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4138 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1242 57),(R Z5276 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u124 Z2274 124),Z6054,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3085 124),(R Z7097 u10 10),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u79 Z638 79),(R (R Z4440 u32 32) u96 96),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1553,(R (R (R Z5431 u32 32) u91 91) u96 96),Z1553,Z1553⟩,⟨(R u111 Z2489 111),Z6330,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3323,Z7333,Z3323,Z3323⟩⟩,⟨⟨(R Z964 u91 91),Z4718,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1865,(R (R Z5593 u32 32) u96 96),Z1865,Z1865⟩,⟨(R u117 Z2738 117),(R Z6598 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3570,Z7588,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3809,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1134,(R (R Z5102 u32 32) u96 96),Z1134,Z1134⟩,⟨Z2072,Z5792,Z2072,Z2072⟩,⟨(R u57 Z2916 57),Z6934,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4246,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1347,(R (R (R (R Z5314 u32 32) u90 90) u91 91) u96 96),Z1347,Z1347⟩,⟨(R u111 Z2332 111),(R Z6129 u10 10),(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨(R u124 Z3103 124),(R Z7130 u10 10),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u111 (R u79 Z741 79) 111),(R (R Z4461 u32 32) u96 96),(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨(R u65 Z1703 65),(R (R Z5469 u91 91) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6400 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3382,(R Z7419 u46 46),Z3382,Z3382⟩⟩,⟨⟨(R u68 Z999 68),(R (R Z4787 u78 78) u90 90),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1917 117),(R (R (R (R Z5611 u32 32) u96 96) u106 106) u114 114),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2755 53),(R Z6657 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3632,Z7647,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3691,(R Z7719 u46 46),(R u65 Z22 65)⟩,⟨(R u117 Z1058 117),(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1970,(R (R Z5634 u32 32) u96 96),Z1970,Z1970⟩,⟨(R u53 Z2817 53),(R Z6732 u10 10),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z248,Z3878,Z248,Z248⟩,⟨Z1175,Z5176,Z1175,Z1175⟩,⟨(R (R Z2159 u10 10) u46 46),Z5852,(R (R Z2159 u10 10) u46 46),(R (R Z2159 u10 10) u46 46)⟩,⟨(R u121 Z2940 121),(R Z7048 u10 10),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z523,(R Z4364 u91 91),Z523,Z523⟩,⟨Z1475,(R Z5356 u90 90),Z1475,Z1475⟩,⟨(R u111 Z2435 111),Z6210,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3200,(R (R Z7172 u10 10) u64 64),Z3200,Z3200⟩⟩,⟨⟨Z833,Z4536,Z833,Z833⟩,⟨Z1805,(R (R Z5514 u32 32) u96 96),Z1805,Z1805⟩,⟨Z2667,(R Z6478 u46 46),Z2667,Z2667⟩,⟨Z3471,(R Z7478 u64 64),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3733,(R (R Z7793 u46 46) u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1097,(R Z4852 u78 78),Z1097,Z1097⟩,⟨Z2010,Z5686,Z2010,Z2010⟩,⟨Z2857,(R Z6792 u64 64),Z2857,Z2857⟩⟩,⟨⟨(R u79 Z315 79),(R (R (R Z3998 u32 32) u78 78) u96 96),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1212,(R (R Z5240 u32 32) u96 96),Z1212,Z1212⟩,⟨(R u111 Z2232 111),Z6006,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u57 Z3011 57),(R Z7077 u10 10),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4428 u32 32) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1510,(R Z5399 u90 90),Z1510,Z1510⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6278 u46 46),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨(R u111 Z3257 111),(R Z7256 u64 64),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R (R Z914 u90 90) u114 114),Z4642,(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨(R u4 Z1837 4),Z5558,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2721 53),Z6544,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3538,(R Z7530 u64 64),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3782,(R Z7844 u46 46),(R u4 Z158 4)⟩,⟨Z1119,(R (R Z4889 u78 78) u114 114),Z1119,Z1119⟩,⟨Z2044,Z5752,Z2044,Z2044⟩,⟨Z2901,(R Z6874 u46 46),Z2901,Z2901⟩⟩,⟨⟨(R u68 Z365 68),Z4146,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 Z1253 57),Z5285,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u124 Z2287 124),Z6074,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 Z3090 124),(R Z7107 u10 10),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4444 u32 32) u96 96),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1571,(R (R (R Z5435 u32 32) u91 91) u96 96),Z1571,Z1571⟩,⟨Z2493,(R Z6348 u64 64),Z2493,Z2493⟩,⟨Z3335,Z7353,Z3335,Z3335⟩⟩,⟨⟨(R Z969 u91 91),(R (R (R Z4755 u32 32) u78 78) u96 96),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u53 Z1879 53),(R (R (R Z5598 u32 32) u96 96) u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2742 117),Z6610,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3583,(R Z7619 u46 46),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3829,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1146,(R (R Z5116 u32 32) u96 96),Z1146,Z1146⟩,⟨Z2079,Z5800,Z2079,Z2079⟩,⟨(R u57 Z2921 57),(R Z6967 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4261 u32 32) u90 90) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1367,(R Z5333 u90 90),Z1367,Z1367⟩,⟨Z2376,(R Z6140 u10 10),Z2376,Z2376⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7135 u10 10),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u111 (R u79 Z747 79) 111),(R (R Z4466 u32 32) u96 96),(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨Z1729,(R Z5479 u91 91),Z1729,Z1729⟩,⟨Z2582,Z6414,Z2582,Z2582⟩,⟨Z3388,(R Z7430 u46 46),Z3388,Z3388⟩⟩,⟨⟨(R u68 Z1008 68),(R (R Z4794 u78 78) u90 90),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1937,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1937,Z1937⟩,⟨(R u53 Z2759 53),(R Z6672 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3642,(R Z7656 u46 46),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3710,Z7735,(R u65 Z26 65)⟩,⟨(R u117 Z1065 117),(R (R (R (R Z4832 u32 32) u78 78) u96 96) u114 114),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1974,(R (R (R Z5639 u32 32) u96 96) u114 114),Z1974,Z1974⟩,⟨(R u53 Z2821 53),(R Z6738 u10 10),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z264,Z3882,Z264,Z264⟩,⟨Z1179,(R Z5214 u91 91),Z1179,Z1179⟩,⟨Z2197,Z5954,Z2197,Z2197⟩,⟨(R u121 Z2944 121),(R Z7056 u10 10),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z546,(R (R Z4370 u32 32) u96 96),Z546,Z546⟩,⟨Z1481,(R (R Z5375 u90 90) u106 106),Z1481,Z1481⟩,⟨(R u111 Z2439 111),(R Z6230 u64 64),(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨Z3206,(R Z7201 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u65 Z851 65),Z4548,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1815,(R (R Z5519 u32 32) u96 96),Z1815,Z1815⟩,⟨Z2673,(R Z6491 u64 64),Z2673,Z2673⟩,⟨Z3488,Z7499,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3739,Z7803,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1101,(R (R Z4861 u78 78) u106 106),Z1101,Z1101⟩,⟨(R u111 Z2014 111),(R Z5696 u114 114),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨Z2878,Z6819,Z2878,Z2878⟩⟩,⟨⟨Z334,(R Z4008 u78 78),Z334,Z334⟩,⟨(R Z1229 u96 96),(R (R Z5245 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2243,(R Z6026 u64 64),Z2243,Z2243⟩,⟨(R u57 Z3015 57),(R Z7083 u10 10),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z595,(R (R (R Z4432 u32 32) u96 96) u106 106),Z595,Z595⟩,⟨Z1520,(R Z5411 u90 90),Z1520,Z1520⟩,⟨(R u111 Z2481 111),Z6298,(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨(R u124 Z3295 124),(R Z7274 u46 46),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z924,(R Z4674 u114 114),Z924,Z924⟩,⟨(R u68 Z1853 68),Z5571,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2726 53),(R Z6554 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3546,Z7567,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3794,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1123,(R Z4897 u78 78),Z1123,Z1123⟩,⟨Z2053,(R Z5760 u106 106),Z2053,Z2053⟩,⟨Z2905,(R Z6891 u10 10),Z2905,Z2905⟩⟩,⟨⟨(R u68 Z372 68),Z4186,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5294,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z6098 u64 64),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R u124 Z3095 124),(R (R Z7117 u10 10) u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z666,(R (R Z4449 u32 32) u96 96),Z666,Z666⟩,⟨(R u79 Z1595 79),(R (R (R Z5439 u32 32) u91 91) u96 96),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2497,Z6362,Z2497,Z2497⟩,⟨Z3351,(R Z7369 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u4 Z978 4),(R Z4772 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1900 117),(R (R (R Z5602 u32 32) u96 96) u114 114),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2747 117),(R Z6626 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3591,Z7633,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3837,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1156,(R (R Z5120 u32 32) u96 96),Z1156,Z1156⟩,⟨Z2083,Z5818,Z2083,Z2083⟩,⟨(R u57 Z2928 57),(R Z6981 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4270 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1419 u32 32) u60 60),(R (R (R Z5341 u32 32) u90 90) u96 96),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R Z2395 u106 106),(R Z6150 u10 10),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7141 u10 10) u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u111 (R u79 Z751 79) 111),(R Z4474 u106 106),(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨(R Z1761 u114 114),(R Z5490 u91 91),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2623,Z6426,Z2623,Z2623⟩,⟨Z3425,Z7447,Z3425,Z3425⟩⟩,⟨⟨(R u68 Z1015 68),(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1949 u46 46),(R (R Z5620 u32 32) u96 96),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2763 53),(R Z6686 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3651,(R Z7672 u64 64),Z3651,Z3651⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31927 ok31927)

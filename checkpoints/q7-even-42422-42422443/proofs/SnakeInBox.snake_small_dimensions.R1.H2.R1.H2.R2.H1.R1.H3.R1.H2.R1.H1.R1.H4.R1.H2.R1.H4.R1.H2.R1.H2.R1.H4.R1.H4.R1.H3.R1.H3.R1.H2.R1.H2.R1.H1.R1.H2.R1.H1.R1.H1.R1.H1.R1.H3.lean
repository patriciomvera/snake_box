import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s27342 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 102265185689658) (lf 140752253927494) (lf 90117)) (node (lf 1035920284480454790) (lf 1135032458745249797) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 52232238784583) (lf 837768491972378676) (lf 52232238784583) (lf 52232238784583)) (node (lf 8389566517) (lf 1022431474689376278) (lf 8389566517) (lf 8389566517))) (node (node (lf 5033287691) (lf 102263641554990) (lf 5033287691) (lf 5033287691)) (node (lf 12550824083) (lf 981884784928833590) (lf 12550824083) (lf 12550824083)) (node (lf 1777865) (lf 981884781841825846) (lf 1777865) (lf 1777865)) (node (lf 9445872513900345131196) (lf 17181311075) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 810731505810817156) (lf 1144014369366392839) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11585104749883086422042) (lf 138546786975788) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1153043564894748832) (lf 1135019264605585484) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 3408175) (lf 936845488912203788) (lf 3408175) (lf 3408175))) (node (node (lf 14832607387) (lf 8926396494) (lf 14832607387) (lf 14832607387)) (node (lf 98530627489893313900199942) (lf 98963563118638) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859755) (lf 9298194960918998990938) (lf 1859755) (lf 1859755)) (node (lf 3162463) (lf 990896382364074016) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1335435) (lf 126454441230341) (lf 1335435) (lf 1335435)) (node (lf 12416524453) (lf 138547391594608) (lf 12416524453) (lf 12416524453)) (node (lf 14027432137) (lf 98963563380788) (lf 14027432137) (lf 14027432137)) (node (lf 7986667575) (lf 96767761473568) (lf 7986667575) (lf 7986667575))) (node (node (lf 918813498284261508) (lf 138546786975751) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9002857885867424759972) (lf 112160789921868) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832853197) (lf 8486421110491804434490) (lf 14832853197) (lf 14832853197)) (node (lf 2105599) (lf 17181728956) (lf 2105599) (lf 2105599))) (node (node (lf 7896026205551422750854) (lf 1026922976333217797) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 138551150198964) (lf 102259816349740) (lf 138551150198964) (lf 138551150198964)) (node (lf 107598678058756990325784612) (lf 1144026463994773580) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3359035) (lf 990906276760911886) (lf 3359035) (lf 3359035))) (node (node (lf 990895282853150860) (lf 7516880901) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 7047028805) (lf 963872580610506798) (lf 7047028805) (lf 7047028805)) (node (lf 16980484301) (lf 1022401787203895308) (lf 16980484301) (lf 16980484301)) (node (lf 3342697) (lf 1044936280431722552) (lf 3342697) (lf 3342697)))) (node (node (node (lf 188423) (lf 100064618266668) (lf 188423) (lf 188423)) (node (lf 59926403915789) (lf 117658348077100) (lf 59926403915789) (lf 59926403915789)) (node (lf 12544308436063486623764) (lf 8412553067204515938358) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 17248985305) (lf 124807187562532) (lf 17248985305) (lf 17248985305))) (node (node (lf 9731956877) (lf 981883683739484212) (lf 9731956877) (lf 9731956877)) (node (lf 135802505339063) (lf 119857371365460) (lf 135802505339063) (lf 135802505339063)) (node (lf 14967070879) (lf 102262098264122) (lf 14967070879) (lf 14967070879)) (node (lf 3178765) (lf 1022439174492110918) (lf 3178765) (lf 3178765))) (node (node (lf 14563877013) (lf 112155823800327) (lf 14563877013) (lf 14563877013)) (node (lf 105015844192414) (lf 7516831788) (lf 105015844192414) (lf 105015844192414)) (node (lf 9076870067985174806694) (lf 138546787516494) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162439) (lf 855787293226024980) (lf 3162439) (lf 3162439))) (node (node (lf 7010483411371519295630) (lf 1026938371845161046) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 5167996995) (lf 119852807864366) (lf 5167996995) (lf 5167996995)) (node (lf 13577312605488510992464) (lf 1022398488803180558) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3424627) (lf 120959568052294) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1187973) (lf 8926396460) (lf 1187973) (lf 1187973)) (node (lf 11879645328) (lf 10604118062) (lf 11879645328) (lf 11879645328)) (node (lf 119311441748119) (lf 100063074959414) (lf 119311441748119) (lf 119311441748119)) (node (lf 1007707) (lf 124806919225400) (lf 1007707) (lf 1007707))) (node (node (lf 10403094675) (lf 100064484245558) (lf 10403094675) (lf 10403094675)) (node (lf 3825639465) (lf 1035953269224816740) (lf 3825639465) (lf 3825639465)) (node (lf 14966988961) (lf 9371972912422530613306) (lf 14966988961) (lf 14966988961)) (node (lf 3277083) (lf 1044959923018727518) (lf 3277083) (lf 3277083))) (node (node (lf 14698373275) (lf 1135019264605519879) (lf 14698373275) (lf 14698373275)) (node (lf 46734412128323) (lf 1144034160575987756) (lf 46734412128323) (lf 46734412128323)) (node (lf 893003) (lf 139646433362004) (lf 893003) (lf 893003)) (node (lf 3424597) (lf 7969822184643240591382) (lf 3424597) (lf 3424597))) (node (node (lf 29140078370853) (lf 119855693824090) (lf 29140078370853) (lf 29140078370853)) (node (lf 12249124497688531386436) (lf 1035947767908483118) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2056437) (lf 1022407285298987028) (lf 2056437) (lf 2056437)) (node (lf 3408255) (lf 990899682912272446) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 548875) (lf 10604306510) (lf 999920078051590232) (lf 548875)) (node (lf 1384489) (lf 1144039658604183652) (lf 1384489) (lf 1384489)) (node (lf 52232104534031) (lf 9371783757939645825076) (lf 52232104534031) (lf 52232104534031)) (node (lf 2072821) (lf 1044959918186889238) (lf 2072821) (lf 2072821))) (node (node (lf 10403029131) (lf 8926167086) (lf 10403029131) (lf 10403029131)) (node (lf 64324987297813) (lf 1144014371514466358) (lf 64324987297813) (lf 64324987297813)) (node (lf 12765696389844703002650) (lf 1026920778115612726) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 14093884496544902529118) (lf 124807187726392) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10256777044238889312262) (lf 102259816349701) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 105016045559963) (lf 1026919677798285356) (lf 105016045559963) (lf 105016045559963)) (node (lf 811075) (lf 8486466156383682871372) (lf 811075) (lf 811075)) (node (lf 3375413) (lf 990896381021896716) (lf 3375413) (lf 3375413))) (node (node (lf 12684894349) (lf 139646903238734) (lf 12684894349) (lf 12684894349)) (node (lf 963880284776317062) (lf 918834384642424878) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7584194661) (lf 9298194966416557129828) (lf 7584194661) (lf 7584194661)) (node (lf 3391845) (lf 882802294994272292) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1597603) (lf 10604306544) (lf 1597603) (lf 1597603)) (node (lf 15637881001) (lf 139646433361927) (lf 15637881001) (lf 15637881001)) (node (lf 5839167571) (lf 9298122882434240004148) (lf 5839167571) (lf 5839167571)) (node (lf 2023607) (lf 855771896774901792) (lf 2023607) (lf 2023607))) (node (node (lf 9961593089371192508422) (lf 139647037456430) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1499191) (lf 112160790151244) (lf 1499191) (lf 1499191)) (node (lf 16980353243) (lf 102260219166778) (lf 16980353243) (lf 16980353243)) (node (lf 3260675) (lf 1022435875420307518) (lf 3260675) (lf 3260675))) (node (node (lf 5972893719) (lf 102263641997370) (lf 5972893719) (lf 5972893719)) (node (lf 8523341883) (lf 1035930175722176556) (lf 8523341883) (lf 8523341883)) (node (lf 8707908163813707907236) (lf 139646433132622) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3506491) (lf 5903633724897170210836) (lf 3506491) (lf 3506491))) (node (node (lf 88521357582479) (lf 138547391594580) (lf 88521357582479) (lf 88521357582479)) (node (lf 13490512069) (lf 102262098051118) (lf 13490512069) (lf 13490512069)) (node (lf 7584211023) (lf 124806382059532) (lf 7584211023) (lf 7584211023)) (node (lf 3457387) (lf 14765490352) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1237127) (lf 9060335660) (lf 1237127) (lf 1237127)) (node (lf 1351139264859291660) (lf 10604118060) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 1761367) (lf 9371783759039157452854) (lf 1761367) (lf 1761367)) (node (lf 17248887001) (lf 1044959919126413348) (lf 17248887001) (lf 17248887001))) (node (node (lf 10805715085) (lf 1035926877187244037) (lf 10805715085) (lf 10805715085)) (node (lf 105015642742935) (lf 138549069316180) (lf 105015642742935) (lf 105015642742935)) (node (lf 140202699612375) (lf 8412679170193105797178) (lf 140202699612375) (lf 140202699612375)) (node (lf 3162383) (lf 124809335406672) (lf 3162383) (lf 3162383))) (node (node (lf 1269787) (lf 963882479503720524) (lf 1269787) (lf 1269787)) (node (lf 139650796011678) (lf 125351037141036) (lf 139650796011678) (lf 139650796011678)) (node (lf 62129454227497) (lf 117655261069396) (lf 62129454227497) (lf 62129454227497)) (node (lf 3375437) (lf 1153035863748902932) (lf 3375437) (lf 3375437))) (node (node (lf 8191210140627843072142) (lf 117656804786262) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13758980291) (lf 139646433083438) (lf 13758980291) (lf 13758980291)) (node (lf 974965) (lf 1022408384407977998) (lf 974965) (lf 974965)) (node (lf 3449251) (lf 140751448440912) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1253521) (lf 138546786959367) (lf 1253521) (lf 1253521)) (node (lf 3959857203) (lf 98966650339380) (lf 3959857203) (lf 3959857203)) (node (lf 9076798002144061571270) (lf 981884780365381686) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056411) (lf 124807321878590) (lf 2056411) (lf 2056411))) (node (node (lf 12013723795) (lf 100064618512438) (lf 12013723795) (lf 12013723795)) (node (lf 12416639157) (lf 1135033560538775654) (lf 12416639157) (lf 12416639157)) (node (lf 14832836769) (lf 1135009369001164858) (lf 14832836769) (lf 14832836769)) (node (lf 3277089) (lf 792711609138135052) (lf 3277089) (lf 3277089))) (node (node (lf 120407194820747) (lf 5637783557) (lf 120407194820747) (lf 120407194820747)) (node (lf 97926090784102505085681668) (lf 1144039658134208556) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 909355) (lf 9371927891819419615318) (lf 909355) (lf 909355)) (node (lf 3473751) (lf 1153043560464629782) (lf 3473751) (lf 3473751))) (node (node (lf 125906229436579) (lf 1135026961187028999) (lf 125906229436579) (lf 125906229436579)) (node (lf 121510062301381) (lf 1035953265466703918) (lf 121510062301381) (lf 121510062301381)) (node (lf 2023651) (lf 1022421578950361108) (lf 2023651) (lf 2023651)) (node (lf 3539327) (lf 140752253861950) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1204357) (lf 10604306516) (lf 1204357) (lf 1204357)) (node (lf 3825541157) (lf 126452897808486) (lf 3825541157) (lf 3825541157)) (node (lf 1712209) (lf 918833287546896436) (lf 1712209) (lf 1712209)) (node (lf 16980549813) (lf 124807187480602) (lf 16980549813) (lf 16980549813))) (node (node (lf 7453250302387237781643) (lf 125353251864622) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11363716796102272647188) (lf 963872585442574394) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122610379350227) (lf 9371981917422762115126) (lf 122610379350227) (lf 122610379350227)) (node (lf 115457101795695841518534718) (lf 1044959920468590648) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 100615985488019) (lf 102260219002885) (lf 100615985488019) (lf 100615985488019)) (node (lf 9224227824150620029082) (lf 100060793061420) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1859779) (lf 981896876469731404) (lf 1859779) (lf 1859779)) (node (lf 3359031) (lf 792721504877150222) (lf 3359031) (lf 3359031))) (node (node (lf 14832279693) (lf 117653516222471) (lf 14832279693) (lf 14832279693)) (node (lf 1035945575395639430) (lf 981884780365135918) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8389501029) (lf 9372081021903331885156) (lf 8389501029) (lf 8389501029)) (node (lf 3539301) (lf 855787294299766820) (lf 3539301) (lf 3539301)))) (node (node (node (lf 172037) (lf 138549069406332) (lf 172037) (lf 172037)) (node (lf 3959791659) (lf 1144052852273938439) (lf 3959791659) (lf 3959791659)) (node (lf 14430134467) (lf 9298194940028278063156) (lf 14430134467) (lf 14430134467)) (node (lf 16577781975) (lf 1022431475360464928) (lf 16577781975) (lf 16577781975))) (node (node (lf 86871016292486) (lf 918833288956182580) (lf 86871016292486) (lf 86871016292486)) (node (lf 34638307581975) (lf 117658348077134) (lf 34638307581975) (lf 34638307581975)) (node (lf 1826911) (lf 1035930175722340410) (lf 1826911) (lf 1826911)) (node (lf 3547567) (lf 1022431477776384068) (lf 3547567) (lf 3547567))) (node (node (lf 3825475609) (lf 1135009369739460666) (lf 3825475609) (lf 3825475609)) (node (lf 34638576148527) (lf 112155823800364) (lf 34638576148527) (lf 34638576148527)) (node (lf 57731273252903) (lf 1144031961552699470) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408193) (lf 7674566191972782178324) (lf 3408193) (lf 3408193))) (node (node (lf 105014032031895) (lf 139646903238740) (lf 105014032031895) (lf 105014032031895)) (node (lf 14027399365) (lf 112155823800366) (lf 14027399365) (lf 14027399365)) (node (lf 7449927727) (lf 1022425976460066828) (lf 7449927727) (lf 7449927727)) (node (lf 3375473) (lf 120959031181374) (lf 3375473) (lf 3375473)))) (node (node (node (lf 335889) (lf 117656804573228) (lf 335889) (lf 335889)) (node (lf 11142328850567594852390) (lf 102265185058862) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 52232641470535) (lf 8043699250522946633782) (lf 52232641470535) (lf 52232641470535)) (node (lf 1153056760913527000) (lf 124807187578918) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 14027071633) (lf 1135006070465789957) (lf 14027071633) (lf 14027071633)) (node (lf 9076626847213796245654) (lf 1035945572643422294) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14967087321) (lf 9371909862027747311674) (lf 14967087321) (lf 14967087321)) (node (lf 3195157) (lf 140754334384208) (lf 3195157) (lf 3195157))) (node (node (lf 10671579283) (lf 1026932871938015237) (lf 10671579283) (lf 10671579283)) (node (lf 21475344416) (lf 1026938369496236076) (lf 21475344416) (lf 21475344416)) (node (lf 15638257865) (lf 1135026961187029076) (lf 15638257865) (lf 15638257865)) (node (lf 3539277) (lf 6789122477532624715798) (lf 3539277) (lf 3539277))) (node (node (lf 10805829777) (lf 1144031961552699397) (lf 10805829777) (lf 10805829777)) (node (lf 14698504331) (lf 138546787287086) (lf 14698504331) (lf 14698504331)) (node (lf 974947) (lf 1022425976594284558) (lf 974947) (lf 974947)) (node (lf 3391869) (lf 17181671600) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1646745) (lf 98964972404782) (lf 1646745) (lf 1646745)) (node (lf 12282405043) (lf 1035926880945750068) (lf 12282405043) (lf 12282405043)) (node (lf 9076798002144061472918) (lf 1144014369366638646) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1711436586065756268) (lf 124808529838160) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 7748434236364146507923) (lf 1035927978779656246) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416622745) (lf 1144052854421438588) (lf 12416622745) (lf 12416622745)) (node (lf 17248755921) (lf 963882476215320652) (lf 17248755921) (lf 17248755921)) (node (lf 3227943) (lf 7231790286609372577804) (lf 3227943) (lf 3227943))) (node (node (lf 10805797005) (lf 117656804573262) (lf 10805797005) (lf 10805797005)) (node (lf 125907840344261) (lf 139646433361964) (lf 125907840344261) (lf 125907840344261)) (node (lf 1958125) (lf 1035945569556414550) (lf 1958125) (lf 1958125)) (node (lf 3277145) (lf 1153043560733065242) (lf 3277145) (lf 3277145))) (node (node (lf 8412526037914533249156) (lf 1144034160575987719) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8707854109071898132676) (lf 1135033558256893998) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056403) (lf 124809334915092) (lf 2056403) (lf 2056403)) (node (lf 126452897726469) (lf 8560226106682844512324) (lf 126452897726469) (lf 126452897726469))))) (node (node (node (node (lf 1204359) (lf 117658348478550) (lf 1204359) (lf 1204359)) (node (lf 11879653543) (lf 1144040757645852677) (lf 11879653543) (lf 11879653543)) (node (lf 62127843418185) (lf 981883680853704756) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523800663) (lf 124809334964250) (lf 8523800663) (lf 8523800663))) (node (node (lf 9887797105876965343236) (lf 7516569607) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 103916265447573) (lf 102265185501242) (lf 103916265447573) (lf 103916265447573)) (node (lf 9224371956933029675162) (lf 918836583800078394) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445881521099733975230) (lf 124808529936464) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 6715326495144419672198) (lf 963872580610506757) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12685107381) (lf 1026920777309929516) (lf 12685107381) (lf 12685107381)) (node (lf 57731139018789) (lf 1035940071998275660) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522871) (lf 140749300678670) (lf 3522871) (lf 3522871))) (node (node (lf 990879889287708812) (lf 125353251864660) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 5973286983) (lf 1144014369366392878) (lf 5973286983) (lf 5973286983)) (node (lf 8389500973) (lf 1144052852273938544) (lf 8389500973) (lf 8389500973)) (node (lf 3457383) (lf 140749300875302) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1220741) (lf 98964972404780) (lf 1220741) (lf 1220741)) (node (lf 3959775243) (lf 102265185058860) (lf 3959775243) (lf 3959775243)) (node (lf 981902380672499858) (lf 9372080995515052818484) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 17249001657) (lf 140752723378208) (lf 17249001657) (lf 17249001657))) (node (node (lf 5435957263) (lf 98964972666932) (lf 5435957263) (lf 5435957263)) (node (lf 105015777091763) (lf 10604118094) (lf 105015777091763) (lf 105015777091763)) (node (lf 69825364418639) (lf 963872580610719802) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227913) (lf 140754334285892) (lf 3227913) (lf 3227913))) (node (node (lf 10805780631) (lf 1144016568994218042) (lf 10805780631) (lf 10805780631)) (node (lf 105015911309471) (lf 1135019264605519916) (lf 105015911309471) (lf 105015911309471)) (node (lf 128108608413863) (lf 1035953265466703950) (lf 128108608413863) (lf 128108608413863)) (node (lf 3547567) (lf 882802293920530452) (lf 3547567) (lf 3547567))) (node (node (lf 122608365592731) (lf 981902375437156438) (lf 122608365592731) (lf 122608365592731)) (node (lf 15638077641) (lf 1135019264605519918) (lf 15638077641) (lf 15638077641)) (node (lf 17114718439) (lf 1022439170599796748) (lf 17114718439) (lf 17114718439)) (node (lf 3482023) (lf 120959433834564) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1187975) (lf 125353251864620) (lf 1187975) (lf 1187975)) (node (lf 11879645328) (lf 117658348077102) (lf 11879645328) (lf 11879645328)) (node (lf 103367511432038939215151174) (lf 9371864823832450269238) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153056760108089528) (lf 1022431475763118118) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 1543675923) (lf 1144013269854748679) (lf 1543675923) (lf 1543675923)) (node (lf 3825655861) (lf 1035947771666677850) (lf 3825655861) (lf 3825655861)) (node (lf 14967054545) (lf 9298140900131284402234) (lf 14967054545) (lf 14967054545)) (node (lf 3227927) (lf 140752723837016) (lf 3227927) (lf 3227927))) (node (node (lf 12550627475) (lf 112157702848517) (lf 12550627475) (lf 12550627475)) (node (lf 14161584323) (lf 1144031961552699436) (lf 14161584323) (lf 14161584323)) (node (lf 1049465172316979368) (lf 126451354222676) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3244369) (lf 891809493309505558) (lf 3244369) (lf 3244369))) (node (node (lf 12013838499) (lf 1026940570734198874) (lf 12013838499) (lf 12013838499)) (node (lf 42336231399437) (lf 117655261069358) (lf 42336231399437) (lf 42336231399437)) (node (lf 811059) (lf 1044959917650018318) (lf 811059) (lf 811059)) (node (lf 3506557) (lf 120959031279678) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1812045835) (lf 100064484048942) (lf 1812045835) (lf 1812045835)) (node (lf 12550856883) (lf 837769596852715574) (lf 12550856883) (lf 12550856883)) (node (lf 1549287205854838808) (lf 963870383332311094) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 208915598835820) (lf 14765391971) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 10182836929063844724740) (lf 1135007170581987382) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 32439015923739) (lf 5637521452) (lf 32439015923739) (lf 32439015923739)) (node (lf 1153043565163249872) (lf 963882476215369804) (lf 1153043565163249872) (lf 1153043565163249872)) (node (lf 3457325) (lf 792723703766220812) (lf 3457325) (lf 3457325))) (node (node (lf 12684845205) (lf 119855827861582) (lf 12684845205) (lf 12684845205)) (node (lf 1026932878448541828) (lf 918833285130780718) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1958115) (lf 1144031961552912470) (lf 1958115) (lf 1958115)) (node (lf 3440987) (lf 120958091526176) (lf 3440987) (lf 3440987))) (node (node (lf 56628540203047) (lf 1035953267681312868) (lf 56628540203047) (lf 56628540203047)) (node (lf 8707854107422429315212) (lf 1144052852273938478) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224480056518695862450) (lf 1022405086409916438) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 10604290094) (lf 990906280519008326) (lf 10604290094) (lf 10604290094)))))) (node (node (node (node (node (lf 90119) (lf 112160790323276) (lf 1153043563685855302) (lf 90119)) (node (lf 8486322021408760414342) (lf 1135032459349426276) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535523106831) (lf 837768492375031860) (lf 44535523106831) (lf 44535523106831)) (node (lf 7852564565) (lf 1022435872735952918) (lf 7852564565) (lf 7852564565))) (node (node (lf 2885902347) (lf 112159112134702) (lf 2885902347) (lf 2885902347)) (node (lf 1482805) (lf 1026920781202620470) (lf 1482805) (lf 1482805)) (node (lf 1777817) (lf 9298140897932261146678) (lf 1777817) (lf 1777817)) (node (lf 9445872513900345000124) (lf 17181728944) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1237015) (lf 1144014369970962486) (lf 1237015) (lf 1237015)) (node (lf 94905178124557991190806554) (lf 139646432821292) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1153042465383121056) (lf 1144026463994544204) (lf 1153042465383121056) (lf 1153042465383121056)) (node (lf 3440943) (lf 972874285931233292) (lf 3440943) (lf 3440943))) (node (node (lf 10805747853) (lf 9060614222) (lf 10805747853) (lf 10805747853)) (node (lf 98531217785703672605851654) (lf 1135006070465789998) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1663147) (lf 1135026961187209306) (lf 1663147) (lf 1663147)) (node (lf 3318163) (lf 1153043561135718432) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597579) (lf 126454441484390) (lf 1597579) (lf 1597579)) (node (lf 15637749925) (lf 138546787516423) (lf 15637749925) (lf 15637749925)) (node (lf 14027432081) (lf 1135006070466052148) (lf 14027432081) (lf 14027432081)) (node (lf 2089207) (lf 124806382223392) (lf 2089207) (lf 2089207))) (node (node (lf 1171471) (lf 138547525812270) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759956) (lf 963882481047224396) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16980353243) (lf 918836586081779770) (lf 16980353243) (lf 16980353243)) (node (lf 2105597) (lf 936853182742134846) (lf 2105597) (lf 2105597))) (node (node (lf 1677910037) (lf 1026922978548154426) (lf 1677910037) (lf 1677910037)) (node (lf 1564735) (lf 102260219002924) (lf 1564735) (lf 1564735)) (node (lf 107598678076771388835266596) (lf 9372081008709192351820) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391803) (lf 1153035863346249742) (lf 3391803) (lf 3391803))) (node (node (lf 88521357615255) (lf 8926396500) (lf 88521357615255) (lf 88521357615255)) (node (lf 5973352521) (lf 981886979388424238) (lf 5973352521) (lf 5973352521)) (node (lf 1957999) (lf 1022405085738827788) (lf 1957999) (lf 1957999)) (node (lf 3359083) (lf 140749837828152) (lf 3359083) (lf 3359083)))) (node (node (node (lf 319495) (lf 102263507337260) (lf 319495) (lf 319495)) (node (lf 1351104630041640972) (lf 119857371365420) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 102762974708232082422267924) (lf 8486340043499488362550) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17248985273) (lf 1022425978070679588) (lf 17248985273) (lf 17248985273))) (node (node (lf 10805715087) (lf 981883683873701940) (lf 10805715087) (lf 10805715087)) (node (lf 101717107859607) (lf 125354929586260) (lf 101717107859607) (lf 101717107859607)) (node (lf 17114587351) (lf 1135009369000935482) (lf 17114587351) (lf 17114587351)) (node (lf 3195149) (lf 1044959921408114758) (lf 3195149) (lf 3195149))) (node (node (lf 12416458905) (lf 963882476215304197) (lf 12416458905) (lf 12416458905)) (node (lf 139650796044470) (lf 138546787237932) (lf 139650796044470) (lf 139650796044470)) (node (lf 1908841) (lf 139646433361998) (lf 1908841) (lf 1908841)) (node (lf 3227975) (lf 120958896734228) (lf 3227975) (lf 3227975))) (node (node (lf 8191075032088930599054) (lf 1035945568885194757) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 6107537483) (lf 126450682937390) (lf 6107537483) (lf 6107537483)) (node (lf 1657386792662171728) (lf 1022399588314824718) (lf 1657386792662171728) (lf 1657386792662171728)) (node (lf 3473779) (lf 140750777352262) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1253509) (lf 9060614188) (lf 1253509) (lf 1253509)) (node (lf 11879645328) (lf 138549069316142) (lf 11879645328) (lf 11879645328)) (node (lf 122609976631495) (lf 1135007169977630774) (lf 122609976631495) (lf 122609976631495)) (node (lf 1007675) (lf 12617908323) (lf 1007675) (lf 1007675))) (node (node (lf 12013707411) (lf 100061195714565) (lf 12013707411) (lf 12013707411)) (node (lf 3825639449) (lf 1135032461027147876) (lf 3825639449) (lf 3825639449)) (node (lf 17248805025) (lf 1035930176393625658) (lf 17248805025) (lf 17248805025)) (node (lf 3178785) (lf 140752723886174) (lf 3178785) (lf 3178785))) (node (node (lf 102815008776339) (lf 1144026463994478597) (lf 102815008776339) (lf 102815008776339)) (node (lf 55531042021443) (lf 1035953265466703916) (lf 55531042021443) (lf 55531042021443)) (node (lf 892971) (lf 1144052852273938516) (lf 892971) (lf 892971)) (node (lf 3473749) (lf 120958896750614) (lf 3473749) (lf 3473749))) (node (node (lf 55528894341157) (lf 119855828041818) (lf 55528894341157) (lf 55528894341157)) (node (lf 100344827885064449117683724) (lf 119854284357678) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2007267) (lf 1022408384810631188) (lf 2007267) (lf 2007267)) (node (lf 3441023) (lf 990900782423916606) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 548883) (lf 10603888645) (lf 140752254074968) (lf 548883)) (node (lf 2751782949) (lf 1144039658738401380) (lf 2751782949) (lf 2751782949)) (node (lf 52232104501263) (lf 918833285265195060) (lf 52232104501263) (lf 52232104501263)) (node (lf 2007269) (lf 1022405086678351898) (lf 2007269) (lf 2007269))) (node (node (lf 10403045515) (lf 117656670355502) (lf 10403045515) (lf 10403045515)) (node (lf 11363446580124630417428) (lf 918836589168787514) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 12765696389844702937114) (lf 9298185933928534933558) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 14093884496544902529086) (lf 1022421581366280248) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 100615985504407) (lf 102263507501114) (lf 100615985504407) (lf 100615985504407)) (node (lf 103916399583387) (lf 1135006070465789996) (lf 103916399583387) (lf 103916399583387)) (node (lf 811043) (lf 963882477960216652) (lf 811043) (lf 811043)) (node (lf 3424565) (lf 990899679556829196) (lf 3424565) (lf 3424565))) (node (node (lf 14832377997) (lf 139647037456462) (lf 14832377997) (lf 14832377997)) (node (lf 1035937878814244998) (lf 100060793061422) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8389533805) (lf 9371981942711529554020) (lf 8389533805) (lf 8389533805)) (node (lf 3424613) (lf 936845490522816548) (lf 3424613) (lf 3424613)))) (node (node (node (lf 7158066364012550996100) (lf 138549069316101) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 139647037456496) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 9371927873127721943092) (lf 6107603027) (lf 6107603027)) (node (lf 17114783975) (lf 1022421579755667488) (lf 17114783975) (lf 17114783975))) (node (node (lf 711647915559436422) (lf 819754097153851444) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 31339772796967) (lf 1135019266887614540) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810637) (lf 963872580610670650) (lf 1810637) (lf 1810637)) (node (lf 3416479) (lf 1044959920871243838) (lf 3416479) (lf 3416479))) (node (node (lf 2214797333) (lf 1135009369000722437) (lf 2214797333) (lf 2214797333)) (node (lf 4228309039) (lf 102262098051116) (lf 4228309039) (lf 4228309039)) (node (lf 9003056068993060733092) (lf 981902372551442510) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3522875) (lf 6789077440436839301140) (lf 3522875) (lf 3522875))) (node (node (lf 105014166282391) (lf 138546787287047) (lf 105014166282391) (lf 105014166282391)) (node (lf 14027399367) (lf 1135009369000722478) (lf 14027399367) (lf 14027399367)) (node (lf 7584210991) (lf 1022418279878557708) (lf 7584210991) (lf 7584210991)) (node (lf 3506539) (lf 17181409456) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1368199) (lf 5637505029) (lf 1368199) (lf 1368199)) (node (lf 11068532857727317475340) (lf 138549069316140) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 52232775721031) (lf 918834384776822838) (lf 52232775721031) (lf 52232775721031)) (node (lf 17248886969) (lf 140752723410980) (lf 17248886969) (lf 17248886969))) (node (node (lf 11879456909) (lf 1035926879402246196) (lf 11879456909) (lf 11879456909)) (node (lf 7010591510958326464662) (lf 139648580960340) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245099679) (lf 8486466146488078221370) (lf 122610245099679) (lf 122610245099679)) (node (lf 3211535) (lf 1022439175163199568) (lf 3211535) (lf 3211535))) (node (node (lf 50031738707987) (lf 981896874993221637) (lf 50031738707987) (lf 50031738707987)) (node (lf 4228325409) (lf 7516880940) (lf 4228325409) (lf 4228325409)) (node (lf 13282128667113555558440) (lf 1135024762163740756) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3440973) (lf 999920073488187412) (lf 3440973) (lf 3440973))) (node (node (lf 8191210140077751713934) (lf 1135024762163740677) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 14698520779) (lf 117653516222510) (lf 14698520779) (lf 14698520779)) (node (lf 958563) (lf 124806382075918) (lf 958563) (lf 958563)) (node (lf 3187075) (lf 120960776011864) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1384593) (lf 139646432804869) (lf 1384593) (lf 1384593)) (node (lf 3959873587) (lf 98966650388532) (lf 3959873587) (lf 3959873587)) (node (lf 8191327264458147414166) (lf 1026920777310175286) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056379) (lf 124807724531780) (lf 2056379) (lf 2056379))) (node (node (lf 14161207443) (lf 981884780365135877) (lf 14161207443) (lf 14161207443)) (node (lf 12416639145) (lf 1144040759793533030) (lf 12416639145) (lf 12416639145)) (node (lf 17248788689) (lf 1144016568390123578) (lf 17248788689) (lf 17248788689)) (node (lf 3326241) (lf 7674485122781442850828) (lf 3326241) (lf 3326241))) (node (node (lf 120409073901723) (lf 8926167118) (lf 120409073901723) (lf 120409073901723)) (node (lf 97926681079912863791333380) (lf 1135033558256893996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 811051) (lf 8486529212276024311894) (lf 811051) (lf 811051)) (node (lf 3178841) (lf 855780696558911514) (lf 3178841) (lf 3178841))) (node (node (lf 125906229469349) (lf 1135026961925505114) (lf 125906229469349) (lf 125906229469349)) (node (lf 114912724033677) (lf 1135032458745249838) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023635) (lf 1022425976996937748) (lf 2023635) (lf 2023635)) (node (lf 8925855751) (lf 1153043563148984382) (lf 8925855751) (lf 8925855751))))) (node (node (node (node (lf 1335429) (lf 117658348077061) (lf 1335429) (lf 1335429)) (node (lf 7046766629) (lf 1135033558256893957) (lf 7046766629) (lf 7046766629)) (node (lf 62127843434573) (lf 9298077846437966217268) (lf 62127843434573) (lf 62127843434573)) (node (lf 16443547829) (lf 1022425977399590938) (lf 16443547829) (lf 16443547829))) (node (node (lf 1155085) (lf 126450682675205) (lf 1155085) (lf 1155085)) (node (lf 103916265447603) (lf 981886983952089146) (lf 103916265447603) (lf 103916265447603)) (node (lf 122610245066955) (lf 1135007169977909302) (lf 122610245066955) (lf 122610245066955)) (node (lf 141304358756543) (lf 124807321976894) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 118208171532435) (lf 102263507550266) (lf 118208171532435) (lf 118208171532435)) (node (lf 9224227824150619963546) (lf 100061195714604) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1859747) (lf 9298140910026889052236) (lf 1859747) (lf 1859747)) (node (lf 3408183) (lf 7674566188674247294990) (lf 3408183) (lf 3408183))) (node (node (lf 14832607381) (lf 117656804573268) (lf 14832607381) (lf 14832607381)) (node (lf 1646665) (lf 1026920777309929518) (lf 1646665) (lf 1646665)) (node (lf 7315693645) (lf 1135033558256975974) (lf 7315693645) (lf 7315693645)) (node (lf 3359079) (lf 828759099599945766) (lf 3359079) (lf 3359079)))) (node (node (node (lf 303109) (lf 139648580960263) (lf 303109) (lf 303109)) (node (lf 3020251147) (lf 1144052852877934716) (lf 3020251147) (lf 3020251147)) (node (lf 14430134419) (lf 9371981916323250487348) (lf 14430134419) (lf 14430134419)) (node (lf 16577650871) (lf 1022435873407041568) (lf 16577650871) (lf 16577650871))) (node (node (lf 1187857) (lf 918833289090400308) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855654) (lf 119857371365454) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232909938767) (lf 102262098214970) (lf 52232909938767) (lf 52232909938767)) (node (lf 3383707) (lf 124809335308356) (lf 3383707) (lf 3383707))) (node (node (lf 5972959257) (lf 1144016568389681157) (lf 5972959257) (lf 5972959257)) (node (lf 69823216705591) (lf 963882476215304236) (lf 69823216705591) (lf 69823216705591)) (node (lf 108203214782563847118798918) (lf 119854284357710) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440961) (lf 792723704303091732) (lf 3440961) (lf 3440961))) (node (node (lf 122606218076311) (lf 139646433132551) (lf 122606218076311) (lf 122606218076311)) (node (lf 14564270277) (lf 963882476215304238) (lf 14564270277) (lf 14564270277)) (node (lf 8523735119) (lf 1022431474018287628) (lf 8523735119) (lf 8523735119)) (node (lf 3408241) (lf 140750240481342) (lf 3408241) (lf 3408241)))) (node (node (node (lf 598033) (lf 119852807585797) (lf 598033) (lf 598033)) (node (lf 11142328850567594852366) (lf 112160789856302) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 52232641470487) (lf 8412634131997808754742) (lf 52232641470487) (lf 52232641470487)) (node (lf 1153056760913526968) (lf 1022421580158320678) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 14027202705) (lf 1135006071070359604) (lf 14027202705) (lf 14027202705)) (node (lf 9076653869361651826838) (lf 117658348290134) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14967087313) (lf 8412697184591615311930) (lf 14967087313) (lf 14967087313)) (node (lf 3277077) (lf 124809335472216) (lf 3277077) (lf 3277077))) (node (node (lf 10671579275) (lf 1026932874152804428) (lf 10671579275) (lf 10671579275)) (node (lf 175926021652512) (lf 1035945568885194796) (lf 175926021652512) (lf 175926021652512)) (node (lf 15638257833) (lf 1144034160575987796) (lf 15638257833) (lf 15638257833)) (node (lf 3440975) (lf 7969714098252183502870) (lf 3440975) (lf 3440975))) (node (node (lf 1319071) (lf 1144031961552699399) (lf 1319071) (lf 1319071)) (node (lf 1679437) (lf 139646433132590) (lf 1679437) (lf 1679437)) (node (lf 974931) (lf 1022431474152505358) (lf 974931) (lf 974931)) (node (lf 3416479) (lf 140752387965022) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1646761) (lf 98959536537607) (lf 1646761) (lf 1646761)) (node (lf 12550840499) (lf 98966650617908) (lf 12550840499) (lf 12550840499)) (node (lf 1777753) (lf 8043744286519220420662) (lf 1777753) (lf 1777753)) (node (lf 208915598884980) (lf 114361021456464) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 1220629) (lf 100064484524086) (lf 1220629) (lf 1220629)) (node (lf 833265998702641304) (lf 98959536537644) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 14564335777) (lf 112157702864972) (lf 14564335777) (lf 14564335777)) (node (lf 3375405) (lf 7674512144379207122956) (lf 3375405) (lf 3375405))) (node (node (lf 12684894363) (lf 119852807864325) (lf 12684894363) (lf 12684894363)) (node (lf 918844288368394372) (lf 1144052852273938476) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1941731) (lf 9298194958719975735382) (lf 1941731) (lf 1941731)) (node (lf 3342681) (lf 855780696961564704) (lf 3342681) (lf 3342681))) (node (node (lf 1026919682161262724) (lf 1144034161180262490) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8117504253868195217548) (lf 1144040757645852718) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1859795) (lf 1022439171136667668) (lf 1859795) (lf 1859795)) (node (lf 138547525812229) (lf 999920076709412932) (lf 138547525812229) (lf 138547525812229))))) (node (node (node (node (lf 1335431) (lf 119857371717722) (lf 1335431) (lf 1335431)) (node (lf 12416524455) (lf 1144040758115811430) (lf 12416524455) (lf 12416524455)) (node (lf 62127843418129) (lf 1135006070466002996) (lf 62127843418129) (lf 62127843418129)) (node (lf 8523800631) (lf 1044959918455324698) (lf 8523800631) (lf 8523800631))) (node (node (lf 9887797121270329483268) (lf 9060614190) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 101716973625493) (lf 1135009371282964538) (lf 101716973625493) (lf 101716973625493)) (node (lf 9224371956933029609626) (lf 918836584202731578) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9408965512754617893054) (lf 124809066807384) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 7895918115861830975622) (lf 963872583899070522) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 139100906021045) (lf 100063074762796) (lf 139100906021045) (lf 139100906021045)) (node (lf 107598678076773038304280644) (lf 9298194953222417596492) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227961) (lf 990896381156114446) (lf 3227961) (lf 3227961))) (node (node (lf 990895282853200020) (lf 126450682986501) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 7047028807) (lf 918836583665713198) (lf 7047028807) (lf 7047028807)) (node (lf 7315497005) (lf 1022395190134030348) (lf 7315497005) (lf 7315497005)) (node (lf 3539303) (lf 855785096081817656) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1351813) (lf 100059182366725) (lf 1351813) (lf 1351813)) (node (lf 12550758563) (lf 112160789856300) (lf 12550758563) (lf 12550758563)) (node (lf 48933972254741) (lf 837769591484006454) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577798361) (lf 1022408385884373028) (lf 16577798361) (lf 16577798361))) (node (node (lf 2214731789) (lf 963869282075574277) (lf 2214731789) (lf 2214731789)) (node (lf 101717107957911) (lf 138549069316174) (lf 101717107957911) (lf 101717107957911)) (node (lf 1576312102422495310) (lf 981886979388637242) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3260681) (lf 1022431477910601798) (lf 3260681) (lf 3260681))) (node (node (lf 12416393367) (lf 112159112151116) (lf 12416393367) (lf 12416393367)) (node (lf 140200551866551) (lf 1144026463994478636) (lf 140200551866551) (lf 140200551866551)) (node (lf 9076870068535266394310) (lf 1144039658134208590) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195205) (lf 936845489449074708) (lf 3195205) (lf 3195205))) (node (node (lf 105014031999119) (lf 981902372551442439) (lf 105014031999119) (lf 105014031999119)) (node (lf 15638143177) (lf 1144026463994478638) (lf 15638143177) (lf 15638143177)) (node (lf 62129856913489) (lf 1044959917515800588) (lf 62129856913489) (lf 62129856913489)) (node (lf 3539313) (lf 999906881227702340) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1253511) (lf 125353386082348) (lf 1253511) (lf 1253511)) (node (lf 1450152) (lf 119857371365422) (lf 1450152) (lf 1450152)) (node (lf 103367511432038939215151126) (lf 100061195911222) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153055660596461752) (lf 1022435873809694758) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 1812111379) (lf 1144013270459334708) (lf 1812111379) (lf 1812111379)) (node (lf 31339772813353) (lf 119857371545690) (lf 31339772813353) (lf 31339772813353)) (node (lf 17248805081) (lf 9371927876426256826426) (lf 17248805081) (lf 17248805081)) (node (lf 3277079) (lf 124809469722718) (lf 3277079) (lf 3277079))) (node (node (lf 14698111123) (lf 112159112429644) (lf 14698111123) (lf 14698111123)) (node (lf 13624729795) (lf 1026940568519524396) (lf 13624729795) (lf 13624729795)) (node (lf 909421) (lf 1135033558256894036) (lf 909421) (lf 909421)) (node (lf 3260753) (lf 936845489583292438) (lf 3260753) (lf 3260753))) (node (node (lf 8338730055520019054755) (lf 1035947767908483077) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388872717) (lf 1135024762163740718) (lf 44535388872717) (lf 44535388872717)) (node (lf 679987) (lf 140752723230734) (lf 679987) (lf 679987)) (node (lf 3539325) (lf 120959433932868) (lf 3539325) (lf 3539325)))) (node (node (node (lf 2885787659) (lf 100059182383111) (lf 2885787659) (lf 2885787659)) (node (lf 12282388643) (lf 100066161967158) (lf 12282388643) (lf 12282388643)) (node (lf 1549287205720621080) (lf 9298122883533751631926) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 141304224653501) (lf 15235514544) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10182981044251920580612) (lf 1135007170716205110) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11585104751532957909034) (lf 117653515911212) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 999920078052524192) (lf 981896874993287244) (lf 999920078052524192) (lf 999920078052524192)) (node (lf 3506477) (lf 103365905317900) (lf 3506477) (lf 3506477))) (node (node (lf 14832328853) (lf 125351037091845) (lf 14832328853) (lf 14832328853)) (node (lf 1026932878649892996) (lf 98961684070446) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1958091) (lf 9372081014206750490710) (lf 1958091) (lf 1958091)) (node (lf 3473755) (lf 140749300826144) (lf 3473755) (lf 3473755))) (node (node (lf 88859811120682653817520134) (lf 125351842578437) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8707854109071898083468) (lf 8486322028001467220020) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007157) (lf 1022408384944848918) (lf 2007157) (lf 2007157)) (node (lf 10604306478) (lf 8560226107782356140102) (lf 10604306478) (lf 10604306478)))))) (node (node (node (node (node (lf 155655) (lf 10604290126) (lf 999920077514719312) (lf 155655)) (node (lf 1035927981128999046) (lf 1135032458745249799) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 52232238784527) (lf 8412553066105004310580) (lf 52232238784527) (lf 52232238784527)) (node (lf 7852564533) (lf 124809334931478) (lf 7852564533) (lf 7852564533))) (node (node (lf 5033385995) (lf 8926117934) (lf 5033385995) (lf 5033385995)) (node (lf 29140480991253) (lf 100066162245686) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232909840411) (lf 9371927874227233570870) (lf 52232909840411) (lf 52232909840411)) (node (lf 9335178535360133824700) (lf 17181311099) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10256632912558071889926) (lf 918836587491065914) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 105016045559987) (lf 819754091852234796) (lf 105016045559987) (lf 105016045559987)) (node (lf 827491) (lf 8043744298613848326220) (lf 827491) (lf 827491)) (node (lf 3457327) (lf 120958091362316) (lf 3457327) (lf 3457327))) (node (node (lf 12684894357) (lf 138546787237893) (lf 12684894357) (lf 12684894357)) (node (lf 98531217821732469624815622) (lf 1144013269854748718) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9224444023323630321834) (lf 1144034160576168026) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3514795) (lf 103365905514532) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335443) (lf 126454441500774) (lf 1335443) (lf 1335443)) (node (lf 12416589993) (lf 138547525812336) (lf 12416589993) (lf 12416589993)) (node (lf 114912656949392) (lf 1144013269855010868) (lf 114912656949392) (lf 114912656949392)) (node (lf 2023655) (lf 1022418281220735008) (lf 2023655) (lf 2023655))) (node (node (lf 43433863553039) (lf 139646903238702) (lf 43433863553039) (lf 43433863553039)) (node (lf 9002839869819446395028) (lf 981896879556739148) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810651) (lf 9298077849736501100602) (lf 1810651) (lf 1810651)) (node (lf 3162371) (lf 1022431477373730878) (lf 3162371) (lf 3162371))) (node (node (lf 2214797335) (lf 1035930177802911802) (lf 2214797335) (lf 2214797335)) (node (lf 4228341815) (lf 963872580610506796) (lf 4228341815) (lf 4228341815)) (node (lf 9003074085041039229124) (lf 7516880974) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3440955) (lf 999920073085534222) (lf 3440955) (lf 3440955))) (node (node (lf 88521357615247) (lf 9060614228) (lf 88521357615247) (lf 88521357615247)) (node (lf 7047094345) (lf 1026922976333217838) (lf 7047094345) (lf 7047094345)) (node (lf 7584211047) (lf 1022407284762116108) (lf 7584211047) (lf 7584211047)) (node (lf 3391851) (lf 104466222547006) (lf 3391851) (lf 3391851)))) (node (node (node (lf 581639) (lf 112155286667269) (lf 581639) (lf 581639)) (node (lf 1351139264859291684) (lf 125354929586220) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 12544308434414017740820) (lf 837769593765707830) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16443580633) (lf 1022431475628900388) (lf 16443580633) (lf 16443580633))) (node (node (lf 11879456911) (lf 1026919680013271092) (lf 11879456911) (lf 11879456911)) (node (lf 135802102669463) (lf 126454441230420) (lf 135802102669463) (lf 135802102669463)) (node (lf 14967038111) (lf 1144016568389894202) (lf 14967038111) (lf 14967038111)) (node (lf 3244301) (lf 140752723689542) (lf 3244301) (lf 3244301))) (node (node (lf 14563942553) (lf 963882479369502796) (lf 14563942553) (lf 14563942553)) (node (lf 1144019321196298398) (lf 139646433083436) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 62129454243941) (lf 1144052852273938510) (lf 62129454243941) (lf 62129454243941)) (node (lf 3260743) (lf 990896381558767636) (lf 3260743) (lf 3260743))) (node (node (lf 8191210140627843104918) (lf 1035945570965700694) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 6107553867) (lf 7516831790) (lf 6107553867) (lf 6107553867)) (node (lf 1657386792662138960) (lf 1022405085873045518) (lf 1657386792662138960) (lf 1657386792662138960)) (node (lf 3539315) (lf 972891880533196880) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1384581) (lf 138546786959365) (lf 1384581) (lf 1384581)) (node (lf 1466419) (lf 139648580960302) (lf 1466419) (lf 1466419)) (node (lf 135804653068487) (lf 1144014369366589494) (lf 135804653068487) (lf 135804653068487)) (node (lf 2072827) (lf 15235252400) (lf 2072827) (lf 2072827))) (node (node (lf 14161191059) (lf 100064484294710) (lf 14161191059) (lf 14161191059)) (node (lf 11511025036863824265240) (lf 1144039660281905252) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14832836817) (lf 9298194943326812946490) (lf 14832836817) (lf 14832836817)) (node (lf 3211553) (lf 140753059471464) (lf 3211553) (lf 3211553))) (node (node (lf 120407194820755) (lf 1144026464464650316) (lf 120407194820755) (lf 120407194820755)) (node (lf 46734412161093) (lf 125351842578476) (lf 46734412161093) (lf 46734412161093)) (node (lf 909411) (lf 981902374027870294) (lf 909411) (lf 909411)) (node (lf 3490133) (lf 990896381692985366) (lf 3490133) (lf 3490133))) (node (node (lf 88253503491431971867082756) (lf 1135026961187028997) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12249124497688531386380) (lf 1135026961187029038) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2007251) (lf 124806382125076) (lf 2007251) (lf 2007251)) (node (lf 3473791) (lf 990910678028714046) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 77978150488493595035746308) (lf 10604290132) (lf 1153043564893814872) (lf 77978150488493595035746308)) (node (lf 3825541159) (lf 126451354222597) (lf 3825541159) (lf 3825541159)) (node (lf 100949364644900102929465414) (lf 918833285667848244) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2007221) (lf 1022407285701640218) (lf 2007221) (lf 2007221))) (node (node (lf 11476787339) (lf 119852807602181) (lf 11476787339) (lf 11476787339)) (node (lf 11363716797751741530148) (lf 102265185222714) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 12765696388194831515674) (lf 9371972910223507357750) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 14093884496544902398014) (lf 1022435875017654328) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 118208171548823) (lf 102259816349703) (lf 118208171548823) (lf 118208171548823)) (node (lf 105015911211163) (lf 1144013269854748716) (lf 105015911211163) (lf 105015911211163)) (node (lf 1876195) (lf 9298122895628379537484) (lf 1876195) (lf 1876195)) (node (lf 3473717) (lf 1153043559793541132) (lf 3473717) (lf 3473717))) (node (node (lf 14832607393) (lf 117653516222469) (lf 14832607393) (lf 14832607393)) (node (lf 8486466154191170060422) (lf 100061195714606) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584194637) (lf 1135032458745348196) (lf 7584194637) (lf 7584194637)) (node (lf 3457381) (lf 120958091558948) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1089541) (lf 138549069389948) (lf 1089541) (lf 1089541)) (node (lf 3154485291) (lf 1144052852273938437) (lf 3154485291) (lf 3154485291)) (node (lf 6107619411) (lf 9298185932829023305780) (lf 6107619411) (lf 6107619411)) (node (lf 17114783959) (lf 1022424878290599968) (lf 17114783959) (lf 17114783959))) (node (node (lf 79174434898054) (lf 819754097288069172) (lf 79174434898054) (lf 79174434898054)) (node (lf 31339772698647) (lf 1144026466142371916) (lf 31339772698647) (lf 31339772698647)) (node (lf 2072797) (lf 981886979388588090) (lf 2072797) (lf 2072797)) (node (lf 3482023) (lf 140750239850558) (lf 3482023) (lf 3482023))) (node (node (lf 3825410069) (lf 1135009369605242938) (lf 3825410069) (lf 3825410069)) (node (lf 8523341879) (lf 1135009369000722476) (lf 8523341879) (lf 8523341879)) (node (lf 9003074083391570215076) (lf 117655261069390) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3350935) (lf 792721505279803412) (lf 3350935) (lf 3350935))) (node (node (lf 122608365609119) (lf 138547525812308) (lf 122608365609119) (lf 122608365609119)) (node (lf 14564270279) (lf 1144016568389681198) (lf 14564270279) (lf 14564270279)) (node (lf 8523735143) (lf 124807187365900) (lf 8523735143) (lf 8523735143)) (node (lf 3539307) (lf 882809992380973118) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1630343) (lf 117653515894789) (lf 1630343) (lf 1630343)) (node (lf 1351139264859242508) (lf 139648580960300) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 52232775720983) (lf 918834385179476022) (lf 52232775720983) (lf 52232775720983)) (node (lf 17248755897) (lf 124806382272550) (lf 17248755897) (lf 17248755897))) (node (node (lf 14026940557) (lf 98964972896308) (lf 14026940557) (lf 14026940557)) (node (lf 9076653869361651925158) (lf 981902377114878038) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 140202699612319) (lf 963872582355566650) (lf 140202699612319) (lf 140202699612319)) (node (lf 3244303) (lf 1044959922079203408) (lf 3244303) (lf 3244303))) (node (node (lf 50031738707979) (lf 981896877879017548) (lf 50031738707979) (lf 50031738707979)) (node (lf 21475344440) (lf 138546787287084) (lf 21475344440) (lf 21475344440)) (node (lf 13282160193960348811304) (lf 1144031961552699476) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3457357) (lf 140752253517844) (lf 3457357) (lf 3457357))) (node (node (lf 1318945) (lf 1135024762163740679) (lf 1318945) (lf 1318945)) (node (lf 13758980235) (lf 119852807913518) (lf 13758980235) (lf 13758980235)) (node (lf 958547) (lf 1022418280012775438) (lf 958547) (lf 958547)) (node (lf 3219847) (lf 140751985311832) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1646737) (lf 139646903238700) (lf 1646737) (lf 1646737)) (node (lf 3691405347) (lf 963869286907691060) (lf 3691405347) (lf 3691405347)) (node (lf 9076798002144061571222) (lf 100063075008566) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072701) (lf 124807858749510) (lf 2072701) (lf 2072701))) (node (node (lf 12013756563) (lf 1026920779524898870) (lf 12013756563) (lf 12013756563)) (node (lf 12416639129) (lf 138549069316208) (lf 12416639129) (lf 12416639129)) (node (lf 14832771233) (lf 9372080998813587701818) (lf 14832771233) (lf 14832771233)) (node (lf 3195173) (lf 5903624713299868942348) (lf 3195173) (lf 3195173))) (node (node (lf 8043618172539877081226) (lf 9060384846) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 112713432342723) (lf 1144040757645852716) (lf 112713432342723) (lf 112713432342723)) (node (lf 614443) (lf 9298185951520720978006) (lf 614443) (lf 614443)) (node (lf 3211609) (lf 120958091477018) (lf 3211609) (lf 3211609))) (node (node (lf 810740302977712260) (lf 1144034160575987717) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 121510062301325) (lf 1144039658134208558) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023603) (lf 1022431474555158548) (lf 2023603) (lf 2023603)) (node (lf 9060384773) (lf 7674737355146901635140) (lf 9060384773) (lf 9060384773))))) (node (node (node (node (lf 1597573) (lf 117658348462166) (lf 1597573) (lf 1597573)) (node (lf 7046897705) (lf 1135033558861054054) (lf 7046897705) (lf 7046897705)) (node (lf 62127843434569) (lf 9371864822732938641460) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023543) (lf 1022431474957811738) (lf 2023543) (lf 2023543))) (node (node (lf 42334217707533) (lf 126452763508782) (lf 42334217707533) (lf 42334217707533)) (node (lf 101716973740181) (lf 1026922980225876026) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610245066907) (lf 1144014369366868022) (lf 122610245066907) (lf 122610245066907)) (node (lf 9445881521099734106334) (lf 124807724630084) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 118209782145171) (lf 102260219002887) (lf 118209782145171) (lf 118209782145171)) (node (lf 9224218816401005428890) (lf 963870381587218476) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1876069) (lf 9371927886321861476428) (lf 1876069) (lf 1876069)) (node (lf 3424567) (lf 7305658328797149446158) (lf 3424567) (lf 3424567))) (node (node (lf 14832607373) (lf 119852807913477) (lf 14832607373) (lf 14832607373)) (node (lf 4899528773) (lf 100063074762798) (lf 4899528773) (lf 4899528773)) (node (lf 7315693613) (lf 1144040757645934694) (lf 7315693613) (lf 7315693613)) (node (lf 3408231) (lf 936845490657034278) (lf 3408231) (lf 3408231)))) (node (node (node (lf 565253) (lf 8925855788) (lf 565253) (lf 565253)) (node (lf 3959808043) (lf 98966650126380) (lf 3959808043) (lf 3959808043)) (node (lf 14698569923) (lf 1135006070466281524) (lf 14698569923) (lf 14698569923)) (node (lf 17249001705) (lf 124809335013408) (lf 17249001705) (lf 17249001705))) (node (node (lf 1140973581) (lf 98964972617780) (lf 1140973581) (lf 1140973581)) (node (lf 93696104730989123407855638) (lf 125354929586254) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 69825364451415) (lf 1135009369000886330) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178761) (lf 1044959921273897028) (lf 3178761) (lf 3178761))) (node (node (lf 5973155865) (lf 1144016568860000314) (lf 5973155865) (lf 5973155865)) (node (lf 69823216705583) (lf 1026932871938015276) (lf 69823216705583) (lf 69823216705583)) (node (lf 108203214782563847118798886) (lf 1135026961187029070) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473729) (lf 828759098391986196) (lf 3473729) (lf 3473729))) (node (node (lf 105014032031887) (lf 139647037456468) (lf 105014032031887) (lf 105014032031887)) (node (lf 15638012101) (lf 981896874993221678) (lf 15638012101) (lf 15638012101)) (node (lf 8523735087) (lf 1022435872064864268) (lf 8523735087) (lf 8523735087)) (node (lf 3441009) (lf 936856486444400708) (lf 3441009) (lf 3441009)))) (node (node (node (lf 598041) (lf 119855827861548) (lf 598041) (lf 598041)) (node (lf 11142328850567594819598) (lf 10603839534) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 52232641372183) (lf 918834387058524214) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153056760913395896) (lf 1022424878693253158) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 7674638256168252850316) (lf 1135006071204577332) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9076653868811560468630) (lf 1135024764445753430) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17248805085) (lf 8486484160886587736122) (lf 17248805085) (lf 17248805085)) (node (lf 3162391) (lf 1022439175700070488) (lf 3162391) (lf 3162391))) (node (node (lf 12550660251) (lf 1035940071326973957) (lf 12550660251) (lf 12550660251)) (node (lf 4765294659) (lf 117655261069356) (lf 4765294659) (lf 4765294659)) (node (lf 15638241481) (lf 125351842578516) (lf 15638241481) (lf 15638241481)) (node (lf 3457359) (lf 7305658333195195957270) (lf 3457359) (lf 3457359))) (node (node (lf 1319057) (lf 1144031962157006934) (lf 1319057) (lf 1319057)) (node (lf 44535388921925) (lf 981902372551442478) (lf 44535388921925) (lf 44535388921925)) (node (lf 974899) (lf 1022435872199081998) (lf 974899) (lf 974899)) (node (lf 3441021) (lf 140753059053672) (lf 3441021) (lf 3441021)))) (node (node (node (lf 7379454317793767374980) (lf 98965106622510) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12148170915) (lf 1135006072748081204) (lf 12148170915) (lf 12148170915)) (node (lf 12691760790363645214744) (lf 8412679167994082541622) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 208915598884972) (lf 118759067770968) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 46732801122323) (lf 100064618741814) (lf 46732801122323) (lf 46732801122323)) (node (lf 1531963) (lf 100059182383148) (lf 1531963) (lf 1531963)) (node (lf 17248755873) (lf 1135019264605536332) (lf 17248755873) (lf 17248755873)) (node (lf 3391789) (lf 792721504742932492) (lf 3391789) (lf 3391789))) (node (node (lf 14832378011) (lf 119855693643854) (lf 14832378011) (lf 14832378011)) (node (lf 8412634141899923931268) (lf 819754091852234798) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1941707) (lf 9371981935014948159574) (lf 1941707) (lf 1941707)) (node (lf 3359067) (lf 882802294725836832) (lf 3359067) (lf 3359067))) (node (node (lf 1368103) (lf 1035953265466703877) (lf 1368103) (lf 1368103)) (node (lf 8707800064226900869260) (lf 138546787516462) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1859763) (lf 1044959918052671508) (lf 1859763) (lf 1859763)) (node (lf 10604290092) (lf 140752253911108) (lf 10604290092) (lf 10604290092))))) (node (node (node (node (lf 1597575) (lf 119857371734106) (lf 1597575) (lf 1597575)) (node (lf 15637749927) (lf 1144040758250029158) (lf 15637749927) (lf 15637749927)) (node (lf 12396576851988690042896) (lf 981883680853753908) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7986798679) (lf 1022407286104293408) (lf 7986798679) (lf 7986798679))) (node (node (lf 13758472331) (lf 138546786975749) (lf 13758472331) (lf 13758472331)) (node (lf 134702591025301) (lf 1144016570537721914) (lf 134702591025301) (lf 134702591025301)) (node (lf 9224362949183415074970) (lf 7896125300132025040954) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 17249067261) (lf 15235514556) (lf 17249067261) (lf 17249067261))) (node (node (lf 7896026202252887867526) (lf 981886979388424197) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16980091067) (lf 1135007169977434156) (lf 16980091067) (lf 16980091067)) (node (lf 107598678076773038304280612) (lf 9371981929517390020684) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3277113) (lf 990900779202691086) (lf 3277113) (lf 3277113))) (node (node (lf 990895282853200012) (lf 126452763508820) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 5436416069) (lf 102259816349742) (lf 5436416069) (lf 5436416069)) (node (lf 16980484325) (lf 1022398488668962828) (lf 16980484325) (lf 16980484325)) (node (lf 3228009) (lf 936849889374634040) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1613957) (lf 100064484048940) (lf 1613957) (lf 1613957)) (node (lf 12550758539) (lf 10603839532) (lf 12550758539) (lf 12550758539)) (node (lf 12544308436063486623812) (lf 837769591886659638) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16577667257) (lf 124806382256164) (lf 16577667257) (lf 16577667257))) (node (node (lf 5435957261) (lf 963869285229969460) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091751) (lf 139648580960334) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967070935) (lf 1026922976333430842) (lf 14967070935) (lf 14967070935)) (node (lf 3293449) (lf 1022435875957178438) (lf 3293449) (lf 3293449))) (node (node (lf 14563877015) (lf 112155823800325) (lf 14563877015) (lf 14563877015)) (node (lf 140200551866527) (lf 5637783596) (lf 140200551866527) (lf 140200551866527)) (node (lf 9076870068535266394278) (lf 1135033558256894030) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3293509) (lf 120958091427860) (lf 3293509) (lf 3293509))) (node (node (lf 122606218043535) (lf 981902375571374166) (lf 122606218043535) (lf 122606218043535)) (node (lf 1663051) (lf 5637783598) (lf 1663051) (lf 1663051)) (node (lf 13577312605488510992464) (lf 140752723214348) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3359091) (lf 1044942877501489220) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1384583) (lf 126450682658821) (lf 1384583) (lf 1384583)) (node (lf 11879645328) (lf 125354929586222) (lf 11879645328) (lf 11879645328)) (node (lf 103367511405016791359471638) (lf 981884780365332534) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1024123) (lf 1044959919260631078) (lf 1024123) (lf 1024123))) (node (node (lf 1812127763) (lf 837769595174993974) (lf 1812127763) (lf 1812127763)) (node (lf 3825655849) (lf 1135026963469008986) (lf 3825655849) (lf 3825655849)) (node (lf 14967054497) (lf 8486529196882861523002) (lf 14967054497) (lf 14967054497)) (node (lf 3326231) (lf 127558584336488) (lf 3326231) (lf 3326231))) (node (node (lf 12550627467) (lf 1135019264605519877) (lf 12550627467) (lf 12550627467)) (node (lf 14161600707) (lf 119854284357676) (lf 14161600707) (lf 14161600707)) (node (lf 893027) (lf 1144040757645852756) (lf 893027) (lf 893027)) (node (lf 3342673) (lf 120958091444246) (lf 3342673) (lf 3342673))) (node (node (lf 1351717) (lf 1035947769988956250) (lf 1351717) (lf 1351717)) (node (lf 59928820162573) (lf 1144031961552699438) (lf 59928820162573) (lf 59928820162573)) (node (lf 111830139851395718072385586) (lf 1022401787740766228) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3359103) (lf 120960776110168) (lf 3359103) (lf 3359103)))) (node (node (node (lf 5033271307) (lf 100064618266670) (lf 5033271307) (lf 5033271307)) (node (lf 12282388627) (lf 100066162016310) (lf 12282388627) (lf 12282388627)) (node (lf 1777879) (lf 9371909859828724056118) (lf 1777879) (lf 1777879)) (node (lf 141304224522429) (lf 122057602654302) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12147925139) (lf 1144014369366392837) (lf 12147925139) (lf 12147925139)) (node (lf 11585104751532957909018) (lf 119852807602220) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1153043565163249824) (lf 1026932871938080844) (lf 1153043565163249824) (lf 1153043565163249824)) (node (lf 3522861) (lf 855780695619387404) (lf 3522861) (lf 3522861))) (node (node (lf 12684845197) (lf 125353251864654) (lf 12684845197) (lf 12684845197)) (node (lf 1630279) (lf 963869282075574318) (lf 1630279) (lf 1630279)) (node (lf 1958059) (lf 9371972930014716657754) (lf 1958059) (lf 1958059)) (node (lf 3490139) (lf 7969822190140798730272) (lf 3490139) (lf 3490139))) (node (node (lf 127005875298467) (lf 125353251962980) (lf 127005875298467) (lf 127005875298467)) (node (lf 52232238784587) (lf 9297978767246163886132) (lf 52232238784587) (lf 52232238784587)) (node (lf 8389566565) (lf 124807187447830) (lf 8389566565) (lf 8389566565)) (node (lf 98966650789940) (lf 1153035867104346182) (lf 98966650789940) (lf 98966650789940)))))) (node (node (node (node (node (lf 155659) (lf 10603839495) (lf 1153043564356943952) (lf 155659)) (node (lf 1035927981061849222) (lf 1135032459483644004) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 43435743043599) (lf 8486340042399976734772) (lf 43435743043599) (lf 43435743043599)) (node (lf 7852433461) (lf 1022439171270885398) (lf 7852433461) (lf 7852433461))) (node (node (lf 9597722763) (lf 9060335662) (lf 9597722763) (lf 9597722763)) (node (lf 31339638464533) (lf 1135007172259708982) (lf 31339638464533) (lf 31339638464533)) (node (lf 12765696389844703002698) (lf 8486529194683838267446) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2089087) (lf 17181925552) (lf 2089087) (lf 2089087))) (node (node (lf 10256777027746147745798) (lf 918836587625283642) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 105016045559979) (lf 98961684070444) (lf 105016045559979) (lf 105016045559979)) (node (lf 843875) (lf 8412679180088710447180) (lf 843875) (lf 843875)) (node (lf 3522863) (lf 140749300662284) (lf 3522863) (lf 3522863))) (node (node (lf 14832378005) (lf 138547525812302) (lf 14832378005) (lf 14832378005)) (node (lf 127008023044291) (lf 837769590141796398) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941613) (lf 9372081016405773746266) (lf 1941613) (lf 1941613)) (node (lf 3375461) (lf 855780697230000164) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1597587) (lf 10604290160) (lf 1597587) (lf 1597587)) (node (lf 15637815465) (lf 139646903238768) (lf 15637815465) (lf 15637815465)) (node (lf 1728595) (lf 8486466143189543338036) (lf 1728595) (lf 1728595)) (node (lf 2023639) (lf 124807187529760) (lf 2023639) (lf 2023639))) (node (node (lf 9961448974183116652550) (lf 139646432821255) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9002857884217955877012) (lf 1026932875830526028) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832853197) (lf 9371864826031473524794) (lf 14832853197) (lf 14832853197)) (node (lf 3187075) (lf 972881979761164350) (lf 3187075) (lf 3187075))) (node (node (lf 3825410071) (lf 102263507779642) (lf 3825410071) (lf 3825410071)) (node (lf 4228341807) (lf 1026922976333217836) (lf 4228341807) (lf 4228341807)) (node (lf 9003074085041039229092) (lf 138546787287118) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3473723) (lf 1153043559927758862) (lf 3473723) (lf 3473723))) (node (node (lf 105014166282395) (lf 138546787287045) (lf 105014166282395) (lf 105014166282395)) (node (lf 7047159881) (lf 1035930175722176558) (lf 7047159881) (lf 7047159881)) (node (lf 8523751535) (lf 1022408384273760268) (lf 8523751535) (lf 8523751535)) (node (lf 3441003) (lf 107764757430340) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1171591) (lf 8926117932) (lf 1171591) (lf 1171591)) (node (lf 11068532857727317475340) (lf 126454441230380) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12544308436063486509076) (lf 9297996782744185028662) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16443449529) (lf 124809335046180) (lf 16443449529) (lf 16443449529))) (node (node (lf 14026940559) (lf 1026919680147488820) (lf 14026940559) (lf 14026940559)) (node (lf 105015642841255) (lf 10604118100) (lf 105015642841255) (lf 105015642841255)) (node (lf 17114587295) (lf 8043744288718243676218) (lf 17114587295) (lf 17114587295)) (node (lf 3326221) (lf 1022435876628267088) (lf 3326221) (lf 3326221))) (node (node (lf 14564139161) (lf 963882476215304199) (lf 14564139161) (lf 14564139161)) (node (lf 139650796044446) (lf 119852807913516) (lf 139650796044446) (lf 139650796044446)) (node (lf 62129454227529) (lf 981902372551442516) (lf 62129454227529) (lf 62129454227529)) (node (lf 3342663) (lf 990899680093700116) (lf 3342663) (lf 3342663))) (node (node (lf 8191210140627843104910) (lf 117656670568534) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 6107521035) (lf 138546787237934) (lf 6107521035) (lf 6107521035)) (node (lf 1657386792527921232) (lf 1022407284896333838) (lf 1657386792527921232) (lf 1657386792527921232)) (node (lf 3252619) (lf 120960239140944) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1646725) (lf 138547391594540) (lf 1646725) (lf 1646725)) (node (lf 3691421747) (lf 918833290633904180) (lf 3691421747) (lf 3691421747)) (node (lf 122609976533143) (lf 963870381587464246) (lf 122609976533143) (lf 122609976533143)) (node (lf 2089211) (lf 104465416609854) (lf 2089211) (lf 2089211))) (node (node (lf 10403111059) (lf 100061195714567) (lf 10403111059) (lf 10403111059)) (node (lf 101717107974297) (lf 126454441312358) (lf 101717107974297) (lf 101717107974297)) (node (lf 17248788697) (lf 9371981919621785370682) (lf 17248788697) (lf 17248788697)) (node (lf 3244321) (lf 5903597691702104670220) (lf 3244321) (lf 3244321))) (node (node (lf 102815008776331) (lf 1144026463994478599) (lf 102815008776331) (lf 102815008776331)) (node (lf 55531042086981) (lf 1135032458745249836) (lf 55531042086981) (lf 55531042086981)) (node (lf 909387) (lf 9298140915524447191126) (lf 909387) (lf 909387)) (node (lf 3424599) (lf 140752253534230) (lf 3424599) (lf 3424599))) (node (node (lf 88255274414891845003001860) (lf 1135026961791287386) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12249124496039062568972) (lf 1144034160575987758) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2007219) (lf 124807187431444) (lf 2007219) (lf 2007219)) (node (lf 3506559) (lf 999920076306759742) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1138821) (lf 10603888647) (lf 140752388325470) (lf 1138821)) (node (lf 7046766631) (lf 126452763590758) (lf 7046766631) (lf 7046766631)) (node (lf 100949364644900102929465358) (lf 7896125296833490157620) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980549861) (lf 124806382174234) (lf 16980549861) (lf 16980549861))) (node (node (lf 13624270987) (lf 119855693643822) (lf 13624270987) (lf 13624270987)) (node (lf 11363716797751741530132) (lf 102265185271866) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 104576584825607806998102042) (lf 9298194941127789690934) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14093884496544365527102) (lf 124809335210040) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 118209782161559) (lf 102263641718842) (lf 118209782161559) (lf 118209782161559)) (node (lf 9224227824150620029098) (lf 837769590141796396) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892579) (lf 9371909871923351961676) (lf 1892579) (lf 1892579)) (node (lf 3506485) (lf 792716007318929422) (lf 3506485) (lf 3506485))) (node (node (lf 12684796045) (lf 117656670355540) (lf 12684796045) (lf 12684796045)) (node (lf 1035945575462789254) (lf 963870381587218478) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7584194605) (lf 1144039658134306916) (lf 7584194605) (lf 7584194605)) (node (lf 3506533) (lf 140749300858916) (lf 3506533) (lf 3506533)))) (node (node (node (lf 106501) (lf 138549069316103) (lf 106501) (lf 106501)) (node (lf 3020251171) (lf 1144052852743716988) (lf 3020251171) (lf 3020251171)) (node (lf 14698602707) (lf 9371972909123995729972) (lf 14698602707) (lf 14698602707)) (node (lf 17114783927) (lf 1022425977802244128) (lf 17114783927) (lf 17114783927))) (node (node (lf 86871083442310) (lf 837768495663366196) (lf 86871083442310) (lf 86871083442310)) (node (lf 30239992635415) (lf 10603888718) (lf 30239992635415) (lf 30239992635415)) (node (lf 16980353229) (lf 1026922976333381690) (lf 16980353229) (lf 16980353229)) (node (lf 3514795) (lf 1022425980218163268) (lf 3514795) (lf 3514795))) (node (node (lf 5972893717) (lf 1135009369000722439) (lf 5972893717) (lf 5972893717)) (node (lf 8523341871) (lf 1144016568389681196) (lf 8523341871) (lf 8523341871)) (node (lf 1892455) (lf 1135024762163740750) (lf 1892455) (lf 1892455)) (node (lf 3375425) (lf 6789122476433113088020) (lf 3375425) (lf 3375425))) (node (node (lf 87421577519247) (lf 139646433132549) (lf 87421577519247) (lf 87421577519247)) (node (lf 15638012103) (lf 112155421147182) (lf 15638012103) (lf 15638012103)) (node (lf 7449927759) (lf 1022421578413490188) (lf 7449927759) (lf 7449927759)) (node (lf 3285391) (lf 936853187909517374) (lf 3285391) (lf 3285391)))) (node (node (node (lf 204817) (lf 117656670355500) (lf 204817) (lf 204817)) (node (lf 11142112669538808283150) (lf 98966650126382) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 48934106488855) (lf 7896125297933001785398) (lf 48934106488855) (lf 48934106488855)) (node (lf 15638143161) (lf 1022418281623388198) (lf 15638143161) (lf 15638143161))) (node (node (lf 11879587985) (lf 98965107114036) (lf 11879587985) (lf 11879587985)) (node (lf 9076653869361651925142) (lf 1026938373388664918) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 140202699579551) (lf 9298122885732774887482) (lf 140202699579551) (lf 140202699579551)) (node (lf 3326223) (lf 140752723771472) (lf 3326223) (lf 3326223))) (node (node (lf 1270046982567772170) (lf 981896874993221639) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 175926021652512) (lf 139646433132588) (lf 175926021652512) (lf 175926021652512)) (node (lf 15638257893) (lf 119854284357716) (lf 15638257893) (lf 15638257893)) (node (lf 3490125) (lf 1153043560330412052) (lf 3490125) (lf 3490125))) (node (node (lf 158331889188880) (lf 1135024762902249558) (lf 158331889188880) (lf 158331889188880)) (node (lf 14698504387) (lf 7516880942) (lf 14698504387) (lf 14698504387)) (node (lf 958515) (lf 124807187382286) (lf 958515) (lf 958515)) (node (lf 3375485) (lf 122060556075102) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1384601) (lf 98959536537605) (lf 1384601) (lf 1384601)) (node (lf 3691405331) (lf 1026919681690992692) (lf 3691405331) (lf 3691405331)) (node (lf 9076770979996205891734) (lf 1135007169977679926) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1711436586065756268) (lf 114361021259856) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14161240211) (lf 1035927976698888197) (lf 14161240211) (lf 14161240211)) (node (lf 12416622761) (lf 139648580960368) (lf 12416622761) (lf 12416622761)) (node (lf 17248788641) (lf 112155823816780) (lf 17248788641) (lf 17248788641)) (node (lf 3227941) (lf 792714907673067532) (lf 3227941) (lf 3227941))) (node (node (lf 10805797013) (lf 117653516173317) (lf 10805797013) (lf 10805797013)) (node (lf 125907840311491) (lf 138546787516460) (lf 125907840311491) (lf 125907840311491)) (node (lf 109412288176133264657432618) (lf 9371972927815693402198) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3227993) (lf 140749300776986) (lf 3227993) (lf 3227993))) (node (node (lf 1026913085091496068) (lf 1144034161046044762) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 121509793800333) (lf 126451354222638) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056419) (lf 1022435872601735188) (lf 2056419) (lf 2056419)) (node (lf 119855827861509) (lf 8560181070686570725444) (lf 119855827861509) (lf 119855827861509))))) (node (node (node (node (lf 1138823) (lf 117658348077063) (lf 1138823) (lf 1138823)) (node (lf 11342766245) (lf 1135033558995271782) (lf 11342766245) (lf 11342766245)) (node (lf 62127843434513) (lf 98961684283444) (lf 62127843434513) (lf 62127843434513)) (node (lf 8523800679) (lf 1022435873004388378) (lf 8523800679) (lf 8523800679))) (node (node (lf 9887652990688889487364) (lf 8926396462) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103916265447589) (lf 1035930179480633402) (lf 103916265447589) (lf 103916265447589)) (node (lf 9224371956933029675210) (lf 9372080996614564446262) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445881521099734106302) (lf 124807858847814) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 118209782210711) (lf 102263641767994) (lf 118209782210711) (lf 118209782210711)) (node (lf 9224227823600260169882) (lf 981884780365135916) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 64328477483045) (lf 9371972922318135263308) (lf 64328477483045) (lf 64328477483045)) (node (lf 3473719) (lf 936845489046421518) (lf 3473719) (lf 3473719))) (node (node (lf 846764701211852940) (lf 119852807913479) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 5436416071) (lf 1135007169977434158) (lf 5436416071) (lf 5436416071)) (node (lf 8389501005) (lf 9372081023002843512934) (lf 8389501005) (lf 8389501005)) (node (lf 3424615) (lf 1044931881714122790) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1155205) (lf 9060073516) (lf 1155205) (lf 1155205)) (node (lf 3959775267) (lf 100066161770540) (lf 3959775267) (lf 3959775267)) (node (lf 14698569875) (lf 1144013269855240244) (lf 14698569875) (lf 14698569875)) (node (lf 17249001689) (lf 1044959918857977888) (lf 17249001689) (lf 17249001689))) (node (node (lf 2214731791) (lf 98961684070405) (lf 2214731791) (lf 2214731791)) (node (lf 93696104730988573316399126) (lf 126454441230414) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 69825364451407) (lf 1144016568389845050) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211529) (lf 140752723673156) (lf 3211529) (lf 3211529))) (node (node (lf 10268893333) (lf 1144016568389681159) (lf 10268893333) (lf 10268893333)) (node (lf 69823216672815) (lf 112157702848556) (lf 69823216672815) (lf 69823216672815)) (node (lf 108203214782563297027211302) (lf 1144034160575987790) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3522881) (lf 855780696156258324) (lf 3522881) (lf 3522881))) (node (node (lf 122606218076303) (lf 981902372551442437) (lf 122606218076303) (lf 122606218076303)) (node (lf 14564335817) (lf 112157702848558) (lf 14564335817) (lf 14564335817)) (node (lf 7449731119) (lf 124809334849548) (lf 7449731119) (lf 7449731119)) (node (lf 3457393) (lf 972885283463430212) (lf 3457393) (lf 3457393)))) (node (node (node (lf 79791760605869320014184452) (lf 125351036813317) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 91277957943849737030778894) (lf 10603888686) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 65427317907479) (lf 9298077847537477845046) (lf 65427317907479) (lf 65427317907479)) (node (lf 1108019664322756792) (lf 1022425978204897318) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 1204243) (lf 1144013270325116980) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 1144031963700510806) (lf 1515577) (lf 1515577)) (node (lf 14967087265) (lf 981886980865081402) (lf 14967087265) (lf 14967087265)) (node (lf 3211543) (lf 1044959922616074328) (lf 3211543) (lf 3211543))) (node (node (lf 14698143899) (lf 1035940073407561804) (lf 14698143899) (lf 14698143899)) (node (lf 13356277955) (lf 1135024762163740716) (lf 13356277955) (lf 13356277955)) (node (lf 15638241449) (lf 1144039658134208596) (lf 15638241449) (lf 15638241449)) (node (lf 3178833) (lf 855780696290476054) (lf 3178833) (lf 3178833))) (node (node (lf 11208532131) (lf 1026940568519524357) (lf 11208532131) (lf 11208532131)) (node (lf 44535388921869) (lf 1035945568885194798) (lf 44535388921869) (lf 44535388921869)) (node (lf 811091) (lf 124809334865934) (lf 811091) (lf 811091)) (node (lf 3473789) (lf 855787295641944120) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1006739467) (lf 100059182383109) (lf 1006739467) (lf 1006739467)) (node (lf 12148170899) (lf 1144013272002838580) (lf 12148170899) (lf 12148170899)) (node (lf 12691760790363645214744) (lf 8486466144289054965814) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1711436586065756268) (lf 124809066709080) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 46732801155093) (lf 1135007169977434117) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638576050203) (lf 5234868268) (lf 34638576050203) (lf 34638576050203)) (node (lf 17248690337) (lf 1144026463994495052) (lf 17248690337) (lf 17248690337)) (node (lf 3440941) (lf 7674566187574735667212) (lf 3440941) (lf 3440941))) (node (node (lf 10403094669) (lf 119852807864327) (lf 10403094669) (lf 10403094669)) (node (lf 1026930679425286276) (lf 837768490630152238) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1941675) (lf 1135024762163953750) (lf 1941675) (lf 1941675)) (node (lf 3391835) (lf 936845490254381088) (lf 3391835) (lf 3391835))) (node (node (lf 30239724199971) (lf 1035953267547095140) (lf 30239724199971) (lf 30239724199971)) (node (lf 8707854109071898132620) (lf 139646433361966) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1728691) (lf 140752723279892) (lf 1728691) (lf 1728691)) (node (lf 10604306476) (lf 1153043563551637572) (lf 10604306476) (lf 10604306476))))) (node (node (node (node (lf 1204363) (lf 125354929856612) (lf 1204363) (lf 1204363)) (node (lf 11879653541) (lf 138546787516421) (lf 11879653541) (lf 11879653541)) (node (lf 12396716465226405969936) (lf 1026919677798547508) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7986798647) (lf 1022408385615937568) (lf 7986798647) (lf 7986798647))) (node (node (lf 13758505101) (lf 138547391594542) (lf 13758505101) (lf 13758505101)) (node (lf 103915996881045) (lf 112160789872716) (lf 103915996881045) (lf 103915996881045)) (node (lf 9224371956382669815962) (lf 8043699252721969889338) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249067261) (lf 127558584074344) (lf 17249067261) (lf 17249067261))) (node (node (lf 7896026205551489900678) (lf 981886982408585274) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 16980091061) (lf 1144014369366392876) (lf 16980091061) (lf 16980091061)) (node (lf 107598382910851810972958756) (lf 1135019264605814860) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3326265) (lf 1153030365788028942) (lf 3326265) (lf 3326265))) (node (node (lf 990895282450497676) (lf 126452897726548) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 5973286981) (lf 102260219002926) (lf 5973286981) (lf 5973286981)) (node (lf 15906676941) (lf 1022399588180606988) (lf 15906676941) (lf 15906676941)) (node (lf 3309929) (lf 120958628528184) (lf 3309929) (lf 3309929)))) (node (node (node (lf 122887) (lf 100059182366727) (lf 122887) (lf 122887)) (node (lf 24741897609229) (lf 10603888684) (lf 24741897609229) (lf 24741897609229)) (node (lf 12544182333624451366932) (lf 8043618185729653817398) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 17248985321) (lf 1022418281489170468) (lf 17248985321) (lf 17248985321))) (node (node (lf 5436088337) (lf 981883680853491717) (lf 5436088337) (lf 5436088337)) (node (lf 105015777091735) (lf 117658348077140) (lf 105015777091735) (lf 105015777091735)) (node (lf 17114587355) (lf 1035930175722389562) (lf 17114587355) (lf 17114587355)) (node (lf 3326217) (lf 124809335324742) (lf 3326217) (lf 3326217))) (node (node (lf 12416393365) (lf 112159112200268) (lf 12416393365) (lf 12416393365)) (node (lf 140200551833759) (lf 125351037091884) (lf 140200551833759) (lf 140200551833759)) (node (lf 9076843046387410583718) (lf 1144040757645852750) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3342661) (lf 140749300727828) (lf 3342661) (lf 3342661))) (node (node (lf 122608365592727) (lf 1026938371710943318) (lf 122608365592727) (lf 122608365592727)) (node (lf 5302231115) (lf 117653516173358) (lf 5302231115) (lf 5302231115)) (node (lf 1657386792662171752) (lf 140754333827084) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3391859) (lf 140750643134532) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1646727) (lf 7516553221) (lf 1646727) (lf 1646727)) (node (lf 1450128) (lf 126454441230382) (lf 1450128) (lf 1450128)) (node (lf 103367511432038389123694614) (lf 1026920777310126134) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1040507) (lf 140752723427366) (lf 1040507) (lf 1040507))) (node (node (lf 10134659219) (lf 918834388467810358) (lf 10134659219) (lf 10134659219)) (node (lf 3825655833) (lf 1144034162723766362) (lf 3825655833) (lf 3825655833)) (node (lf 17248805073) (lf 9298185936127558189114) (lf 17248805073) (lf 17248805073)) (node (lf 3162395) (lf 17181728988) (lf 3162395) (lf 3162395))) (node (node (lf 14698111115) (lf 1135019265209892940) (lf 14698111115) (lf 14698111115)) (node (lf 1613893) (lf 1135026961187029036) (lf 1613893) (lf 1613893)) (node (lf 1007725) (lf 138546787516500) (lf 1007725) (lf 1007725)) (node (lf 3375445) (lf 140749300744214) (lf 3375445) (lf 3375445))) (node (node (lf 29140078338083) (lf 1035947770123173978) (lf 29140078338083) (lf 29140078338083)) (node (lf 59928551661581) (lf 1026940568519524398) (lf 59928551661581) (lf 59928551661581)) (node (lf 2023669) (lf 1022405086275698708) (lf 2023669) (lf 2023669)) (node (lf 3383707) (lf 140752388063326) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1812062219) (lf 102263507337262) (lf 1812062219) (lf 1812062219)) (node (lf 12550824099) (lf 963870386419318838) (lf 12550824099) (lf 12550824099)) (node (lf 14564384969) (lf 8412697182392592056374) (lf 14564384969) (lf 14564384969)) (node (lf 9445872513900345131228) (lf 127558583976040) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12147957909) (lf 1144014369836744758) (lf 12147957909) (lf 12147957909)) (node (lf 11585104751532957843482) (lf 125351036829740) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1153043565163184288) (lf 112157702914124) (lf 1153043565163184288) (lf 1153043565163184288)) (node (lf 3359023) (lf 882802293383659532) (lf 3359023) (lf 3359023))) (node (node (lf 14832328845) (lf 126452897726542) (lf 14832328845) (lf 14832328845)) (node (lf 56630687948871) (lf 1026919677798285358) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859787) (lf 1035947768579670106) (lf 1859787) (lf 1859787)) (node (lf 3539291) (lf 120958896832544) (lf 3539291) (lf 3539291))) (node (node (lf 819747502366670982) (lf 125353386180708) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 44535523139599) (lf 9371765743541136310324) (lf 44535523139599) (lf 44535523139599)) (node (lf 8389566549) (lf 1022425977131155478) (lf 8389566549) (lf 8389566549)) (node (lf 100066162434102) (lf 999920076843630662) (lf 100066162434102) (lf 100066162434102)))))))
set_option maxRecDepth 524288 in
private def p27342 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1db621d876ca27f078c89f51398c1a44e28a1c27306320a9a8a0c231220144fe30285050b2a08b428e8245227b1e2c3e486f6a277421c3935139807200ec13891388dff1f7c37f513985d20a92896c20b1cb93b4689680569d73414c39747978c4e11f432847538f2e1f243a9478d8f721e326dfced11d720f6c6df46a7807e1a9a89bc5ad0a651ae63e386b900ad1bae3ae81cf0e5a1baa89ac5fd0b22141415281dd0a3a19c4899c78b0f921f523b7c76f08f144c63b586d58f961b52897c48300e91efe3e987bf0bb91aee35d8056a247073c89186d88edb44bc07d876d0da31f34368512f873e11ea896d11d0d6d44ae06c8106a0e704f408c46c3a0e61b0a88fc329223d44a66768325192d449e30b861f192d1c563e487148f831f243e085dca24b1b8c364c7cb0d911dbe3b791238f8e1b9a890c329065a311a3b4c61d08b21da4299511f864e2fe288ec7cd0d85443e88e84b5221d44766b384b91a69446e08b82d0a233051406780748da70edc32846bb8d7603ec3d786d2a0ff11ec02b907f0ee1445e0699115844a0962377c7c70ddd282e5048a0b00e9444e80f834ca223051c03a510f896e34ba886c23105fd442e093813508b519be81185ff0ac219ba395c72b0e721dfa11bc6670c5616e434b41e5846208dc0f247678f921d9a884c7b90b4a1ea2883c5a7096a186486551058e721caa38bc7170f331ee43cc50958ade425439350918cc60ccc84847dd8fba1c84345c65f0d16175417d5103a0a61f3a880c663064a424284ec507213943fe30b85ad0d1143f61bf8532a1f715142df50bf8cd6405c18a901904fe0a0485f50f9839e053c37186df8f961b7a87bd07f00ad405e3358583047608f480b50f5839e0b9438dc6e70f8e1c6a879c42d08b51ace35986f2a1e3169c34447a98f5215ba877c62d0d2943b632e86190d1942f633585f704fe0a0485e849e8fa319ac3e88498a1d719ac2528161093612642c187d18bee0c5a355c6ab0fa143a620985c2a1cf09e435650a38cc20f0c2cb90a2a1cb055486c47758fbe1dd2347c65f0d1d438e2d9868ea08f19ac82350e18cba166433a90df86a243763e887d30e61436e30d868ca12719ac13c9092a1b319ac13c83390621097e84486fe84b7097c035825aa16719ac0b590b2a1af18cc08b82d488e31dd435987b10b8511ae23885eb08d543562da865f0c360cdc34550d38cbe19bc20390d18cbe185c2d6868a8a6f141c29b50cf8b2e19e62ff8678a19b087410b8526a197409c34447a38d661e8c2b750c9898a14023d2c56f04a21e943e98700a18f15bc3e787df0f451df6287851304011abe357877ca18b165c861c4b70cbe430433787cf0d661dd43ee9042a18312dc1e285b30cbe17242e68689209e121a3bbc7d30eed42fe1e890bd879e00aa1e4c3cd079200aa85dc689209f413c3bb50b98b1e1f7435987b10b7d42de85087e2a16b1444289802aa16710bc265849ea163186425c8688a15f1f5c3a6c7b90e9942b60b18167005542ae2df90a98fa21f4c3d946a78d4e1b2405450a7a03a1ec2852c58f213e16fc37f87df0f61428e3f086ab0eee1f7435987cf0cde173424347238b4e1c1e32f868a8d5b18cc08b82ce880f42243ee42578a0e1c8c39386ab0d5a1c043ca87a904ae14dc203856e8d631ac438347058cbe1c12381c70321431f243cb509f845a0942812d0250add42761bf85368ed31e643dc8768a13710442e1509981960982382c22d065e1c1284bc56f0ef642563dc87a88e0b1a443f286ad0e0a0942849c339061d424613582faa11f10a422c46898cbe1a22846c23504a1422e3ba90898fbe1f3a843c7b90e09421638287b90fc9420e06f810083ff012c0ff508180ae1c7483fc7af0d7541f613e85f901d60b3a83dc357071541e601d821703ae07c283bc2bf05e541d636890738f9a1b92071c42f0931001607280e30bf1000e0018005029d41c6139830ea0df09c4167506d87561092835c1d703dd41a630682a288cb0ea41d583f088c7119423185f8a0cf01341d78074a0cb143c333862b0bf1418e179860d054d418614b82f28ddb1f343764381842e012c0eb820280030024001800100ae0e0435a87418f961d02210c42100e9417e0e984c709f9417635986778f9e19da82dc6650b3a183c34050598bfe197c30c842920af415433b87cf0d661c843de82fb0ad6177282ac55d0ac6177417d87c10f921c923d5c74f0ade1abc3d541698c4e11fc234416582ca05a401550538fbe1c82828c65f04d6186c18190370d15413e35587e0a02b405424f502f8a0a18142ca902ea09b045c236504b84e60a9a824c50d0a49411e18883130bce15dc34250458c6617e2821c65f0b660f1434485d3090d1cde3588736a0830ecc328503f8cea158c17d503d86de00aa81dc6010b3219c281cc65f207140ce32f90330d661f3c81687230d561f8481cc68d0d1e17242ad8670a05b0bf42e7902ca06f1f8481ac7d30e4540ce32f87210fba0bf42ea868ca06309a417d502f83c6148a816c2ff0ac619c2815c65f0eea1ddc35986ab0f9e1f84337855b0d1140a636487cb0ead409e2b787e1204b1f4c3d250238cc210ac24350218b6a0cbc1a6868b203f1cbc80ec7df0fb9406e2cc8674a03312742fb8314a02f127480ac435086e00aa809c62f0d3540462d285a91a71) (q (ReplayFast.packedGroup 6 0x47a8e7c21b0409473613982a2827304e408c51cb8bfe45fc8459042a393158433851c782c242fa8e2c4290879129e1e584a70939470e13985f8a3831abc3f3868ca37f12bc34251bd885646ba886c3cb2219469e31291a6a37717e48dcc35906e546de31585b90d2940ae81584870ac2159c8dac671080e1a228d9c6070f8146be2ff866f2056121c3f091aea363407424391af8ace1a228d6c5430ca1469e2a7853b0a7e15c486691a703fd46ae2038670a3531d943ec51a783ae149a8d2c3570711468e338910305f946863a68762a33f1644861519d895a19fa8cdc21d03fd46663bb8486a32f194430682f2a32b1674307867e8a4b155429243718b3e0dc4824508986ce422289bc609226d464e1148558a3230c6418a445988b21d9c3bc518f84d20bf2828c59320a142268449042a31b1f843bb9042a31716643384535842a083429a466f8eee1aac33751898daa1aa28c3c4ad0d05461604580aaa30715d433f51818c461a528bfc5970ce144d62cb913522b7422c33851378b4212bc33f5135885a44ae1e18486a21b128424b51078c12194a87ec2270ab1436e1e28486a11310f43b08778a0ef009c08c506181ce046282bc46b08d210cc08c5055897a10bc24b505186ce146a826c22d0f41410e1e190228e13181438442578b6e095a81fc65d226940c632f9106a05b197482b50218cba40fa3b4c5070ed119be32e866ea02b19a480a455f8abe415280dc65d2059406632f90208a4b143429247df8c3a43f2382c5b50e091f4e33590188f9b12dc82147cb8666414229ac5070a691f26319904c8f8f17ac8ad47c58cc640c23e1c04122551ef628391368f73197c84441e5806607923dbc66322191ebe32e901a8f5b04ec83b47a98b56427a3cec65f21b51e4e110906085ff198c17f451b8a0a146a07cc03101f114ce283853283cf00cc0f3436b806a0daa1b4c03506d1025e0178096813300bc04c409b805e026a083c041020d04260208108820b010408240a7807e029a054c03f015107ee02181fa81f700c407d4383808a0e0a1c2c04507091a3632f868c8deb1f4c37a47898fa61e2235fc7df0d7d1e163ef87928e231f7c388400d8f5e00323adc7af0eb51d163d787448e871f1c3ce46f18f8e1bc236cc7c70db11ce63e387428e331ce438c46fd8e721bf23b2c7850ec91d3e3c2874e8f431ee43d4478b8f721eda385c7c90e151d863e487608e7f1f243c5472d8e5a1cfa3cfc72d0f411dce39687728ebb1cb43ae47478e5a1d1a3c1c7830f3d1cee3e6873a8b0b1f2c2c247818f961e022eec7c50bb91e9e3e185dc8d7f1ef42ee456f8f5a15ba35ec7a70add015e35f80568d6f1af402b46b58d6e015a354c6b500ad0036354800ca1c7197c87142fb8cc60bea181c66306050bf633182fc8603198c18046758cba19d2348c65f0d21122e330848a891f198424744878cc2121a244c66109111236330848c8a3b141428e45218a0a148228fc5050a3d148e282852286b701341ad5073809241ca877c66721dd45be10b81fea19b143486650838072420a83dc04d20f542c62d990b081c719a407150718cd641c2835c21720d5080602582008407012c10142078096081a1c6c04d07190e460268390871701341c54389809a0e221c7c04d071d1a6633386988d2f199c34b46958cce1a5234dc6670d35404e3339012840b012c10241ef807607ba24dc669093512663348498862f19ac18b449f8cd2127a24bc669092d1276334849c8d07199434141db8a26076a056c047015902c602380b08a83143c2a0411b8092046a08ec049023904860248120823f012408f40af808e02ba055c0470155028601b80a0820300e4080411980920462293c50d0a4d14ae286852a8a7f143c29f453d8a1e14f229dc50f0a7507b601d81ec83e300ec0f841f3807607ca1bac03d06e90dce01e837286f300f41bc4377807a0dda1bdc03d06f50c3e335830e862319ac18843138cd60c4a18ac66b062940ee32e903a8a531434294452d8a1a14b2342c6650d091a0633286808cff199433f51618cba45ba3bec03b22c11a96025877c8b0b1a94006408f811e16128bec38d0a220d742fc517b8b0208f411d85f922f310c4219802a81231604048476d825e00d43b640918afe024485a5177859a06fc16845358b5a14d21adc35b071545d62f185e90ca1458e305850d0a4e194c1109162a2e72aec25c8ad4a2e316540f18244a1af09e419c90d6a2df198432f8d868cb7196c8b6c04d08d545ae28285071b1145a630b86191ae54136262904c8a4b182c82085248cb7189c235846d06ba0e2a32cc6590bbe196a897c481225d459e09e813b0ca945962f685e722c71944329814705e5458602e801b03e10bb6024804b05a9042e31482ed02160b3a82ec65d20b9457628385b10c3e45728afc2350fbb0cd43ee515d83f214d23eec5b50e4319743ee46b38d661c828adc5e508c21952381c70304a11c2628287870e121474146854305ae194a33bc65d0ced45662fe85910ce3197433846f98f721be28abc3c5204545566f38e41050e3a228a9c31922a300e401d860d2095453e3109056a29b1b7c0a7514b846a4402339c65d0ce540c611a9030a11310b425a84888fbb19c484487dc8eab1ee43aa5149865e0ca443f5147896a1a2282ed05d0e4145163ed87370699) (ReplayFast.packedGroup 6 0x1b5c985533784360bca99ac0b507b64cce20286caa66301dc05a80a8858349ec08d42b985820ae42fc40558d9e1b243ae86e3083a01540e7532f8c5e1a62996c011003201d2995c00f002e01d2994c3ef06e50a76313862507190a560808295053a17e2993c40501514c9620180a88d7700c435d41b5836a4612908c13d24214c8e19387c4a6430ca4118868aa63f186c19682d922261c1a83ac35906f1093622781068487090c2b1824c820b049406e9123020941ce073907281f7073c83a80faa63b0ea48d2531b806a0e7c87b5319811642d298bc2e91da94c56024804b24a529e653c8a9d064a2a2253cc329065a29e20a9c04901ce42d40a98118a62702dc6e953119bbe04bc719409b87b602f404d530f82464c2e06c81049d633ac475a839d1d9944b6985912d1c914c36099812b1bdd4c2e109820f1c753ac61d283a11d614c2605d80bf1b654c1e1f78378a60b1b34054530385363b52980c043007e372297fc087015939fe73f820f1c994bf606d876ca263041c8988474a5f71dc423d52f9817601e404b86c38d86073a76ac50d0a263b5297bc125020d4bd602280411bfd4bce2f485f30a1e14441c5846ea5e315b424641f18a1a144c11181f09c5b38b421d8e32a5df14342888376a5db143428790fd1d051ade3c186b6a5d70b5c1a652e987d20ec41ba52e79c9237d41438e90a5cb14342878d571ac215146ae52e384020b42369c5e90bc60ee43694ed5844207c2703cec11daa113c70352e1843208023a2c50d0a1e01c4037855882bf183c342415b82be056c015447787320d5421d838508ee1d143b852df86ae0dda96ec6e50da203e296dc21b0405420e09b9082861f09fc11d830ea33715048cd853aa5b314b41119048a5af18e432185f8a5ab012402381caa5a705ac85e92cea5a30f2c250849aa59f05ac80a8316a17b17dc85e50158b0608ec11e9014a59b0524965c42d091d404e19d90128a370d9c28d51af885612dc8d752c98c361c1a963c629059d4b1624786af0fce42c23efc5070fbd12462fb8491092a4b0e80b8316a58319c484590daa57f462c85492a4a57b04ec08f52bb8fae1e2c2de50bd893e0f4485e52b9885e11a28a3c619228d4ade3149206a56b150c2de50b3a16605ac2c18316a40f19ac90352b3a20a1fa438352b1897a038a957c20105994ab61968706a55715142d292a4a55312f488652a78e0e15a417d52a58b1e16fa8ddc7a30de51eb63d087a68f2746e41b9835708d1196e31386510a9e155432a82290a1a1a6432d9167057e1eb43c98293237614b2951c78d0ef5146e28d83e125431d3c3c7504186f60ed4820529f897e1a5294ec3b506f54a6e2d3832924a14a662a78656a52f3ae41a652958cce18bc949c2710bf14a4611882fa8f131e243d9528fa03a1c1a946c27701fa0a8a945c59f07e20fe482480cd0aae155403a52898a8a146a943c5eb0cad4a1631482e920dd47c685386888f3719ac8f84719a2ba07e43cd8719056d4a0e08d833f023918ee07480eb0c8a18ec2fc5281823a49ee07580e90bf11aa693d86a887f715c42bd83f487e70fec2ba83f28dd702fc375841ca4ff09fc11d8314a4fb02fc37381cea4f71b5408252798aee160c1fb52778536040293ac6130a591d1e3a386dca4e716e434d472d865e0c9c1958c488d8f01cc912436986d21cb4363519787720edc0398071232d49c61308225044e1962362c6c5013149be2b8857b07ed1a9e03f86a6a4db3f44935c18d1f5549262c59248a4d3162c933c6010ce149961389242a4c7184434242d3842200cc020812721ed0b2e16985ed05954986113825ca4bf1e643d352418182490292ec0c70159496e0ec81f0a4b3182c29352578d8a025a046c08d01591b5e36b86d101f51b2e03b80a90d96447404c5255810e0304055468ba03a414c34547318e621cbc81a901d0d15494e2fa85e905a14946331924f0f421c9c3f2868aa49f17442ec924d8e0e492e81b82faa49342ac3385247844207ba922c26705b20a32921c62905991b6636686d9020d490604380a0a47f10bc236523d887217e291dc55b0e0d48e62ea82faa46f02dc7bb523580fe02a2919c0bf01723c42918c3a31d9948be1128258a45b10b42148d52a457185c86890b70f7948a62f685f708d9489e11a825284b3031412c522580da0962911c4070ce948862da8690a43f1c2c147521d84ce4772905c5ff2315482613c833b2412482a90dc59323ed48661e183e6a42f18243285215a2f60c3a8ffc62923fd484e2cb8674a423039c08d520f85b2099c15a520385d2480a906c7e70fb240e2905c62f06761a5a904c57d062d481e13c85f8a3ff18348ff460583c6181428e52058b6a1a3a901c27120d148062ff8672a3ff0ba432a51fd8ac619c28fdc27105d20a828fcc6130bf147ae19d82790c5e47ac34b4b378b2e2cda244c42b091147de1b38522a3eb0d248ed51f3863241c28edc31923b547c6139917b20e147be8bd83148c6318c42fc51ed9b1e469e30591a6a3d715f418b8181061d47a63118698a3cf099c30091dc9ae3187c3108d70a3cb04dc08c51e383f2094259bc599166d47862cc8b4aa3bf187c0fc915d0e2f1c5c15951dd8a0e187c3e051db84e60c42826c5b7209947662a1853ca3af0f141e18cf2a3ab1ae436651d3885a10ac6a451d1827a))) (q (q (ReplayFast.packedGroup 6 0x49941688339023611f432b85430a3a1e24952435d97f228cc517860d04e6364464b87031b2e143c31291c327ea0d740aa8af086bb49fc18a91ef0aee15f42c1919b08ca0d741c453f59b22348c83a93eaa7e71a8c5b98d9901ee364490393f1063230e27e7c4851f9d4fc62c4860327be078c6cb862527da148c302835f06ce150c6918bf90b564e6c37986fd0dfe1eec3d485c303ea104429e93ef8ae215ec1f853ed8f221bf49cd8bf886ef0ecc1bb53eb86ce3ee214dc5ab0b7d03de90380f727a6366412d829aa7d3153c9f1c6250a790a6e14d8af0a07b167c824903d0a4d3e760f4802a8e670f0c8218e79212d0a6e5b9858f0c1628cc517850d272205540e991611b0e43642158c970e6630e4139831517f208ac7d4857709aa139c27584ab1f3a0a6c16b82a127c64f9e0ee82449f3b05541398315047a43643358191014249041518069038618e493d91ef02390a6e30581971f3a192c14d85269f3b348c7ce84131a891cce303873281ef0c6407b53e580ae1d7420e53e38b561bcc37e86ff0f761ea495281f90a86365c31286568e67325c16c8267069a1ccc38591dd248a365c9e6c1dd26b103de07b831d15e14d66305854f234e0a3e293852b07520d5c2cf837281ef1454903831d146228b46cc8b7318720a3c64b80f717f146961d29358851f0ce48d240f7845a16ac303858f05b2099c1a687350e661be4843878b0e164f2412282510b8616fc14780bd042607e41d280f726b1481e35092070d464f349de4141828204021c3c04d070e00aa9eec21b0401481e3509206a78315ec24f5207863a36649e0831916e6364461c9207192e2fe40f185890c064e6c9ee86f709561cfc9f0d1f71a454f7e2c4854525561e2430253dd83c6162430185ab27361bdc37e8af10e7e1eec0aa85230b864eec1af8367082215dc2c183f11a454f6e3c287b0a7ab41d42fc53c1a7aa4f029ecc42b09194f5e024804703911f463e8858309354f5618e93d3895a057a9e8ca6506562a229e7c1ed0a4d4f069e093bd0d424f3687293bea797055418953c98b1e09229e3c3f307ee00f41e44023804610e2809d0130afa4f160aa93baa78705ac2609015217a0c5a9e0d3bd0d420c8c8d293bf992e481e1958bf8a07b07a481e51a58d4228cc517907d8a1a18a4305920704f219ac18c815503a64eec2bb857d047608f496c8359005649ec83e82d5038a192c1758201234a14ea96cc52d25b207b29dec6a115e14eee13c8339062d4ee619692c8a333451c21684b523321f829dbd2a50f461ec29dac1f504a14ece2a185be8e0716c438153b181be046a9d7c61b203a414c383856922014eb68ac87cf20a640742fe859123460bfc2ea85690e0d4eae2c885fd0a394ea61e5849aa74f13049d2c4a502b54e162d5938482b74e7c0ad93a38932126c21b93a187a200aa9cfc435079e125a210c42308414e1e07e819a8e0707e43819386a73b169c98f539b845a45c29ccc23522b2440c88046978d42188c34b53978ce21f3c82983290c3644042b491aa8e271f3c2b48712a72b11f421787c8a72716c42a29384a72312948e352a9885e4aa29c7c27906294e362d585b51ac146ee11691bb04914e2e116903b22e24e2637e87daa35746ac3835267a4ce440c3e253878a8a4572948c26925214a2e305928aa3df19ac8f752158cd64852813c65f204d4e062c5938080ab02fc02a51a58752469214ac13f052903ee09580faa2f719ac8bd517d809a45f2848c61b21214cce05d9332a38b17fc8e2536d8b164db29c2c58b0b7d4d4e06e9352a673037499c5383824a073a23bc12f08ed1c6630f8718a49f159492750898c064222852c5ab21494b262d392c8a64b02e499251f98a1a47e2126c12904991b2e05a86caa6f30ebc9bc5263863e498a994c3b3265149de09f9276a4cb0ba493247df8b5e1f7a10fc21f03dd48de05c92368a6b185c29a4b378b162cda3e1c1230f851ef630b87bca26f1a8c89b52df87524b7a97fc0c125fd4ace1d992eea4e718ac939435b87560d6a8b7c1d722dd41ee1d4907aa0d700ec835509186664acc84850278a0e409c8684277a28a49a213ac27704e94e068d592c8a6ff0c9c94b9322a22344143ed86728e27414c17d448b896e122a2b1c55b0ac64932159c2252221023e3df87130565023606280ad011a023a9bec6250a754dee025802b03fa04629bcc53907154dde06381b7836e4612993c47d08d540a6993902908394336866820084eb09d4015537581a609729b9c59707860f828e1c66b2385498e2579262a6e305740ac90b4a6df0efc1f0536da3164dae85485c28f8f11ac31387c708d14da61d5838aa6cf16ac12953658672476a9b1c5070b4a1e8a0afc59d02bd4d863f4868ea5131624944535f885e132424b52cf8bee124496747cb846a1f2a3b4c37f0a8a1da29aec1e31f091b5e06c86d6a34b118c8d2446788ce046a9add11d26754d6635b854aa6af01dc05a8098a6ab00d41ce90f6a6a702dc99c532580fe4c9231ec63d0c8e0012361c6c301314d4687b877108f14d3e1e98098a69b43dc9a5c6e9039d4d26320863724f54d1e03c80bd1da24cf29a2c74707094b7696e81cea6870ed41bb5341875e0e328fcc27123f14cfe1ab83a906e54cf605e83db01314cee03c8098a67304948918106a61708a403a46d78246) (ReplayFast.packedGroup 6 0x12349fd856d078e094c05c9028a87b010c01f8254a85b0d34a168350a87702fc9a6543984b63ec2a1bc41126d950cea079433286b16ac314858b0ce21f5c3ed878b0e6e170c1a6835108220b5c0e684fb08fa50d488692d10bee05840ab9211068e0b3aa1acca721d60ce455654338b56162c4f689f10ce21f5c3ed878b0e6e4e142e19431869a0d441d2942d842a02fc098934ca81f50b45f39431194e503c968543182c24b443c48c5916760c649f882d918294f6e5d693db177550be16c834ca85b162c2d5942d0ce21f5c3ed878b0e6e4e142e1834d06a20e9405f8131042a50bc0ab81cf25a21b9c4b189670d7150be1a490eb153950b62d5858b190a27b44f886710fae1f6c3c58737270a170c1a68351074a02fc16e82df269950ae2599156a853440c8c554278b6e1e82840c58b0ce21f6c39b87cf20a61f5c3c586f904624fc49e49291048a4db49528351042204c405e90808a2b48d40988514a84b1884816508185ca0e948405423809601342a0541183ba076a9fdc42b27f50f961e183e4a80b15b42b383c727924a942e18099074a3b421a5c34b1f614fe60eb8200a7e70c649c853f1a28a462a9edc16125a14b7625281612561449620d80bb0b86159c1f25109815244940e750a580f202ec3614fcf81b604ac96e4a31806200d422247338b3e14a2358c25b1f5115be30991ee8a2b0e948ea40f781ee1a84a1186a30ade30e48848515145a28c41e98b73284a1ac4991456f8d42442428a86a301ee508c2b78d870e662dca3ddc7df27b616fa399c2310d4618345168a3107a62fe419387330d620bfc17d91410292099464b92d10c52136c2608657068e150c16681f5214915be35091090a2a1a8c07b856f28451cd62d485be8adf2dcc1188a2d14620f4c5fc825b064e1ac417d85cf0add1ac62d583270462163c39390530df2421c3c5872f048a4f2491385c30b7e0d341a88211016a4d5c1d281311da115be39985ab064e2dcc118858f095628cc51783d30cc64504a1082fb192e2bc42ec82650d623ea42b78fcf03ba091437986f90dfa1e8c39a87bb078a0d341a885c30b7e46ee09883a50dd53f3e2c7860d0956496415285430aae03fc0c793b708420ef41fb456f89562dcc0e98629029216ac2c7860d1b2215bc152819920d6024c8bb8fcf237515be2d5858f085603cc6a283c5209a4edc2b787630a861bf432b824508e6146422146b18c5216ac5b9858f0ae2167c6c88d45078a4edc2b785430a8a1ac46cb93f904a147e62839404a2131a8c6cc45158d46145407b86a1284630e48848d228e1f1d9438751098b1a28b45188bf9064e16ac9bf932305c20b8c3939053210e1e2c39792270b860d4405c84192699425e209936e8e670c9c16b82e9252e09ac64b451581ee1a84a11851509ce13bc25284ad1b0e348c5b994250462163430683c30cc616ac3998d91221218a417486570a86153c9f893b68e6716ac193858d0786198c282860306ce505c39987a30e4e1cd40c9878705f60d34291826505ae5042399c58d078610ac282860306ce505c84b87a30ec605243a48445243203cc04981968a2b1a8c07b86a12846509c3508d230e6603dc28a51098462163464b91092282159c39386f90f164fca28ac6690c1a28cc517825b0a2a3644a14862923f210d49ea83471f614f560ab93a7098207a424d85750a4d1456334860d1a4614541b394290c5209c4a1583471cd24f547d6542b82ae130424c90751f7150a61a18fb08e6703dc35094230e66509e19394248e671a846c380f70e66508a884c2310cc6325c8a087270df209140ee93591b2e141c884541786ce180c28283c30b1a1e343a687a120a216ec1f0473396e608c41e1858d0cc62fe412d85ab1cf21ccc3d091bb0ade1e8c39387630ef61ac43d882fb244e170c2e78411266a505a8fdc60d23f550963518bf8a8471a8c676434b86963de2a10c327046a0bfa950d2a12431505e2159043087a12c4a0b8af0a83f055c2608498a83b141c2d787a0a83710bc2fc52b9897a4ae2a0cc5af0f45505e23981d309f51ab616b86aca82b131408b81c484fb09f40155413891a15b417f541183ba0a92931c5a124c5503e0ab8a9ca81b1be4124540b898250260ab92d0a80f130496854058c3a1f02a01d0870f1609442df91d983ea476294bc235252e0beaa00c5b90c5614f29ffc0e102010dce1d98372a4fb1ae493e53fd825e4d429fdc3c50919425e1e190968047008c0b653f983ea14f29fbc3bd0f414fce9e4927587ae170a293d27527e6149a9fac35927e70ed41b953f18a0e365a9f6c5b722ae101412953e186560d42903c3bf07cd032e06580a0a12f425c1ae50e98b361e8207bc6a101ed40f62d490e88f13126424d85f70b060c52381c6132079127e18b857d0b061a6c2f5849e8a3b024c9e444658a0e187c0fc808e86bb10ac1e1848c81ef1a8c2328c390c1a14741ae8b731b3203dc6c885890c0614145198a2f17f216ac1169391095645846c38d2308560d9c1e187a10f461d8c3c384450a4603cc0ee904a88cb0d743518b731b3203dc6c885890c06119228ec35d0d46366407b8d91063216243018b731872119625581e327da4f821aec0f70d46366490393f304b636445b993f11872183413985890c062fe42d5822d06ba18a490182e901fa03fc15081dd20d6)) (q (ReplayFast.packedGroup 6 0x47e62ff865d23f14f461248351276b04c485251f9885247e2961c56b0bb20bea91fc543131134de07b85ff0b16000c33887cf20a61a845cc9141160532de2149424894f1a8400184a713df0c9c53244a7894e03dc2c580030d4229949338a768d83161436044a7894e03dc2ff858b000619c43eb908705ea1a841a38a6524ca08d42d593b4894f03dc35080030bfe162c33887cf1512414c880823514c9000e07b86a1094e000c69b84c10b1617fc25281570936126496885750bca329c65b85a9082619c43eb874d0f164dbc2de835f06ce150c4f74f9f88fa189c91f4d7d820607d416a4d37894e1a8454e4003894e1a840018cda93df4124670400381ee17fc2c586710f9e1dd4253800306461a844f78d3702922a740e9941519a250ac65b4d37a7f632da4f7c4a700061a843968bac894f129c00149898c521834174865686970d2c7cf48db8a320daa253c3230d42129c8758161094a138c26088d927a218a413c82ed2585236601b80390331129e335832301ee162c35085ff094e12c426a84e309b6137c46c862904f226240aa810b23b64eec11585810ce21f5c3e786f90eea236c12480930332420c08082cf0c8600124c4c4b10bfe096c526918b0f9e1dd456f904322ae3de47e58fc702660e8c37548d98962162c2ff86710f9e1dd446c48db96c2455c5a248d991b2455c46d44a7864603dc2c586a10bfe129c0e9815527ae07148ed90830ce21f5c37c8d3727764364115898913de092404981990956259460a907d22e2345a4f7c6a1281e2cea4c4c155277608ac0e990d90f16476c9eb858b0cba40f4a02898913de2f9c615907d271635f24c4d417131241f469d540590da2d8483e941716d134de19184a702aa476c69b9404a823120c23e811ca80b1a841919405281f12ac943540598b20cac5dd528783a649e60e29083038e4bfc0cc4d3781ee17fc2c586a10ce21f5c3c5903d11b1236e642832b17cd2366632832b1791129e350832301ee162c2ff84a727a209e446c8317149a08ac8c587d70df209240498aad14ca12ac93c85ab286d236607b86a10bfe29348c587cf0eea052456f93fb1579129e35080f70b1617fc33887d70f16236a1e3c60b25b1000e35083c7126624dc00184b101ee17fc597918b27e21f6c39b8351094e336c2608a9c894f17fc8c587cf0eea1f5c2c5904311b2408a1e3c00309b603dc3508d37078e162c2ff81610ce21f5c3ed86f9210e1e2c39b834d06a20b5c0989405094e16aca1e87a9045a4e149b6820d04a609241d280bf26ae00bc76844a797922eec2d484a7250e4a92a02cb3b1606129c9c292878a86229e2f29286878f34dc00184b101ee162c35085ff280a10ac1e386710faa1f3c3b087751462229c811519184e64642a02c58b13da27c45b0918b27e21f5c3ed86f9210e1e2c39b835102622f9c2d587a9045a4e149b6820d04a609241d280b91da24d5a9edc3a50d7134de00184b101ee162c35085ff0ce21f5c3e7878b0eea410c25084c111b740f455e44a18b1619c43eb878b207a34da001c0f70b161a842ff86710fae1e2c00188db19b6501465384a127b6336c2c586710fae1e2ca028ca70942503aa02d03d196d4fde1b3936e91b7000c07b85ff0d424fdc46d9405094a4f6ea1a93da91b7000c46d54059a2a12aca198be6a7ef000c07b85ff0d42236c2c586710fae1e2c81e93f721d60ce455e53f784f2162c33887d7210e2f9c5b093f10f520b5c0fa924306722b7a46dc0f70bfe1a8446d4e799f620c247d448db8b1619c43ed87370fae421c37c858b0cba096ca02834d11b60b646428b1f17320584252822d0b56126c73c93f691b72c345c288d71856236c3d4822d02c2129480a81f5048a42f4a08815aa80b162c306827306320d347d482d7094a0a845f38b6103ba40a611682448eaf05ac9dd40038d421d5c0018bac91b304c43c586f90ada092446c82448007000c3ab80f70bfe162c33886a10cba40a40a49405177612aca1c833914c9501645288a90fae299419c90d9277641f4115941717d940a62ff858b0ce21f543b0842b14621f3c3ba835d114e123263ec3a50839229e2b687db0e6e1f5c3c586f90b16229c58193f1049209141a8813111b302ec10894048e870e7c9a846b185b24fc2001c7570d422eb40018757085603dc2ff858b0ce21f6c39b87cf0eea1f5c3c586f90d420d341a881310d620b8416c8c59163e12ac8148901039a17fc2c586710faa1d842158a310f9e1dd43eb878b0df2104405f84fb280a11cc23e9023087a31f41ce84b30dd51ac62ff858b0ce21f6c39b834d06a204c421587cf0eea1f5c3c586f916061ac418c8c1511b22ffc25582dd0e8640a62e185690ace0924852848c8e8707342ff858b0ce21f543b0842b14621f3c3ba87d70f161be420880bf09f65014239848d1f9e1102358cbbb06cb12ac35840038eae03dc2ff858b0ce21f543b0842b14621f6c39b87cf0eea1f5c3c5874d0d420d741a68351224a04c40e786e30dce1b7c3a180032052170c9b985c70b4a0d9c1b282150a9540a620c86b905ba2e623abc0f70bfe162c33887d7210e16aca1e878b0b864e141d287d50ec210ac51887db0e6e50b21e3c5ff0b1619c43eb90870f9e1dd42d5878b270a170c1e383a522ae408c2b682530d4f02e420e86a70ead0f1e1d2842b0912) (ReplayFast.packedGroup 6 0x405a264c4c921dd127e266833d02d6127a83ed2c30f7d408e26694089f3b462408342e784e203fc17382a29cf316e429d437b87660dea3d5c7ab26dd34de2d585c2996f00f401d852c8a4f3e742934c2b867a02125f9c42b21112d1619f8117099e0722238c5ab08e128a602c802a91b304fc080471d8b32462c116940d0fad10ce0b0831903390d9608a843301e10796319911a81ef0cac1a640958c6645ea042c15523b5000e07b85ff00061a8404a8ceb010a0d945b8918b0f9e414c0f28b710f6e052496884c115dd1bbe32e832504d6453a253d05325850d9667585ff1a4219cc3eb87cf20a62dc40f285970cba4b0c6a183bf209a2fda180c26b0bfe32da04ac0850d42000c04a80f685ef0ce49e1423982d6501a04aca27145617fc32e939102c2129418c901725622dc461b8d79231610a43ea823927762bba042c00301ee1a842ff8095186e19cc3e7905305ee03dc2ff86a10006361404a8c370ce61f6c39b87d70df21f540428d2108561974255836516e22fdc12d84a727363ea41808d8e894f2dc42cc8c3717ee096c870822d04920d3473c82e3214a3db21b2c23916e1025600186a1010a03dc6c2809519d607942ff86730f9e1f6c39b90530eea1f5c37c842b28262dc41188b710b32438412493b5069902563508003010a025469043018646289c515907d15dd025618c8364810b03dc35080030bfe165c33887cf20a6021461b809505ef33ac9918bf6812b03dc00186a1010a30dc6c28aef0bfe165c33887cf0eea0d740a4904309621f543eb86f907a610ac5138a2b0cba074c04a8323038a071c5b892412106065c11c8bf720fa4e6c6c742398e163254133924523ba07740f18d9503fb4d646c7409581ee000c3508085186e361457785ff0b2e19c43e7877506ba05243eb86f9144e28ac04a833927764364115907d16e245c46c740958bfe165c33887db0e6e50bc64a408580061a8407b8d850bfe165c33887cf0eea0d740a487db0e6e1f5c37c860d010a33ac04a81e5864e2fda04ac0030d4203dc6c285ff0b2e19c43e787750fae1be43ed873706ba0524306808519d60a0c51481e505522dc45fb85ff0b2e19c43e7877506ba1f6c39b87d50ec21f5c37c842b046a092412290e1069a02547e782110262111422082e526361c720f2c0030d4203dc2ff8d850b2e19c43eb86f90fb61cdc3e7877506ba0524306808519d6414c64a9101046a2fda042c59704e62dc45fb822d048a077418c91db05420c8c97540558c4e1834139917b2321000e00180f70cba1a842c585ff0ce21f5c3e7905300aa129c0ab84a50982126c1de87d504720bfc19182f7046202142bd92d103a6236407187db0e6e1d343c68d37170a2eec4548bdd04d24e9c8fc81e517e62fb40fe93e885ff055c25284c1250d0bde96190f4847319742c59053094a055c260849b077a021424c85e525a2074c46c939f05060bfc19193d727aa08e41188bbb168a2fb211cd053094a055c260849b077a021411c850505ed0bfe32e858b20a612940ab84c109360ef404292c325f208e217bc157094a130424c85e525a2074c46c939f11524f545f64239a0a602143d085a91791021619382350b564b0c3d0405580061a8402a832717ce1a840018055064e02141e28bc8810b000c02a832701ee17fc2c586710f9e1dd4350808505ee4f645f34085894e1bbc02a832301ee1a8400185ff0b1619c43e7877520a608e4193808505fe05245dd8be70956408c258928685ff0c042ed82691855021617481d3177612ac892405581ee162c00185ff0ce21f5c843878b0fb61cdc11c918f0f9e414c2b682ff010a0154840925680ab159c2b6825306a2170c05b83ff00aa02a28c7c23901ee17fc00186a123ee463a97cc231160530ae2468c2aa31f162c33887cf20a64b0c3eb865d05fe1e842d58b032103162c33887db0e6e1f5c37c93d127e11bbe00186a10dde03dc2ff858b000619c43e790530d42463c2b68567220223f44809081163d495e3508b02a31f000c07b86a10bfe162c33887d70f9e414c961918f23ef08c492b518f8b16197488087a10b562e6211cc00301ee1a8433684a70472463c193832303a617fc2c586710f9e414c3eb86f905ea47dc5818b85049209a41908093060205240cb819d210613540e251f78eea0bdc1ae8be6a31f17fc2c586710f9e414c3eb92f923ee08c48c752f98ada0f0c17d82691855463e2ff858b0ce21f3c3eb925723ed07961b381e507ce463c1a6835105c64be28fbd0532586162c32e90f585f61e8413485ab170908e611c84a701ee000c35090f504e20ba419183270c1a074c2ff858b0ce21f5c37c8b03046209140ee91fb054a064c892c25b06952d162828b44a1eb08e414182a901ee17fc00186a121ea47dc1e18b60a1eb162c33887db0e6e1f5c3c586f90e9a08c49f8824506a24494098821121e947de00180f70bfe162c33887cf0fae1a8432e91f724af08d458151f7a0a64b0c3d085ab16052d163a6878d0b1617fc32e905106ce07941f085bb0f411bbe1928327173108e6350800301ee17fc2c586710f9e414c9fd87d70df2197411c8c85163e08c4a0b824526c632340ee9359192108e62ff858b0ce21f3c82987d70f16450481e8b4483cb08e48fb905106ce15240f283e707c21bbc20d9256a7f715b41e191011909)))) (q (q (ReplayFast.packedGroup 6 0x4c2e1ae908b219d4a8e0188035088d42a62039200a08316cc25b868899c70f146714ff7867a131c34c4ce7898e301a672c5a90b562f2266ec7d70f164e1235bc6870005153635b854c99ab18248ce4a97a0864a8c82844f989f22a5a665c3ad071932fe31386569963165c2e985c922b644aa650c0cf04c52e9e8548d36914f0ee498544f9997e229c27c9137194113e645384f919960f4c3518ba719aa0f0c673947919ba0d9c67288a70d46182427c8ccb0c46410465884b31fed51e645393ed8d46519a673c4f91996131c672cce71962338e2d99198974f460c4534b298c3243c2453cce5114e4fb44538ce7098e338c5d391e9064632c4a3d8ca1197e2ca48118cd4965317fc2c58b290ce1301e19f932e914f13e46658619197e229c8de8cd4914f32fca058ca1219e1f3c80e84f91996186460344f9914e1824351919d0b0e13e2956c2670c0e1efa94ec68f0cde1f82453cce319ca162c4534c438c364ab227cc8a7098a12b431386a30c1211f48ca84f90ca219541dc9192980f4e5c5d348a7974e51fc1918ce3253a339c67294792906301c300867127021f5c621878b053609dc23e854305ae229c3e45483974e51fc1918ce3253a339c6729479290619c49c087d718861e2c14d847d247d520ea418ce4a8ff51fc5d354838bfe32faa40c6ab0ce951fe672929d19ce0cbc67194790c4e11f465f85ff28fe1794924923b0a86310c32b8117250a0b5c13b8c06a8ff17fc94e8ce719c651e43e4938118854a7634384cf0c5a4a7434c93ed800632fa1bac6a108fa0dd294ec4cf19c64fb4650929d19ca32c4a3dd03d0f661aaca3d529d8c5a1a7c34a8571197e32846718cb10826199c23e86090d021954328865b19ba464c94e836707721b1c7da53eda7da44dc67253eda55233549f68ba6a8fb0b6413b53ed864651ec594c58b0fae1f3c843878b0eea34dc65f8cb127da08b4594547b8f5e2ca2a3ccce30b562e9a053c077014d51de02190f68233047c08c862724f551d6304867e87670ecc01e8047018a0acaa2ecfcd1e7e10ec7df508188e610eca2e46e18d0a12a4840400d801a1b840a754738b52492286dc42d0966436aa38c78b0e4d51be25991348d77036435d5429a8524502a20c3c30f4147f681a86ab23fa4402877c66121dd236e1d088daa83f1294a0f521b8c325102828c603243514de30b85369f3f12f47cf47d38c064142302c5950c0915be34f856e8d0b12a418e8161062a179c34287d28d53010c354465b8c16196aa36cbdb17e20dfc5e3456f897e128ca36867f0ade177c2bd929ea8db12fc2b88575253e17ac24b5095846a42548a546bda3ba1af2a35c2350f49460e25681570982460a73cc62b1cf151a620883f6a21b12fc886545f86821a62038c07128bd519618f9464a8cf12b48ca5465895a18428d0d1a107cd518e022804108b94d7e21584291ad11326264857b094a4d7aa30c59d196d1eae1df87aa8d0b15d4342545f80d21092a2ec3e128b71044280545982ae070aa2bd03528ab08d417d503d8b1a40f21bac5010c5a11ac1d5911a86af0d5c1ba54538b1a2ce2898c12922610ade0218041056d51462bd83f8a89f198c2da82350f4118463088682a89b198c118858f0f4146368c68690a897510c25b9286a89344143f487290d5e10b425a86910ace123aa23c4131a4d511609583db2149510e2d984b70d21460e24c849b0bca460aa20c5b309721a429b7c26b06664dba92fc50724be4572a1fc4a501c550de2d385b315711f2e2da87caa86b0df4206461382a2044c0e2426d8a1609b435f43cd813a0f341fb436f8b3e0f241b7802a826f04dc08e436f86de0fc2293c6130a4d50be2b191aaa0bb10ac1204247845a091a318c50f0c6115bea17867e8acb09cc2b7455da0ba0bea120c2410aba15948d554338b1619c28dfc5a1237d487e90f87d48c6310bc318542f8bca125a9e5c23121214bc609d811ca477169c9c05103846a503a181d2f1060543a6118920b22060bea349c31d0d2542f618e93caa1670efc87444cb82d6132c85e90b2848319743df87c10fc21f5491d423f847e09043d0542da09e451aa13c5a7228d509683582d0a8331624302913d22e1505e25881c6a49b0cd42da82352499503e2db83bf0f4550361e29426a80f16d4947523ba47619c2a02d2ff038d4e869cf93a1092d14de2d685368fbb08c42cc87dca3931ddc35591c927b10c3e1878200a7f716243d0427d84f609f2071c15701c540ce1949032a7ab4d7c2bd84c8a7a305ac07153b5a6421bca071c4cb01c5478e2d9918e8a4f32dc2935047845a478a349c1610952411c3c486930d0617942f3816109520c5486ec58309390a9e01d8039054d03de86e80f6a76304dc9d85397865e4c6a813c5ad204d42ee8c6868c8f4b141c2d881f90f493fd685d90429e9b3d34805843b1fe94e4625b91568bbb197c2ee536f8ac64e5a9b2c31d21c947062c785c2a0fb198c81a907ca37b12d48de47b9896a47043dc531b8b6a1c1a97cc5a70b1646aa953d28f0f9d4a1e82790da8bbb493c2ee87c1220a1f8c953524f8ad6493a92bc2d7203147de0e481c5011602b2888d1110f89463e2cc91aaa31305549b2514f876a4bba892c3af08d5446e236846b08620e2a87ad2ff038543be28383c5283143860b091daa11312c48db508182c2) (q (ReplayFast.packedGroup 6 0x479486b91f78bd2178c32951e5a3ca0eec32492eca3cb17a480985e321ae1952873c50d0a26530a86bc0031ac141161748c369d67391c28c8eb2a02b15fc28685730a220ec41fbc3f706f1404e2868d8f05d230dc5b8825517ed403e0739318a00b19541dd85589fff000c9724fb3845a506229dc47d242d14de261869888c708f40b393ba819f033c88a43878b16430a1b2d0ff216e14da187c47d098a13ec23180c703910c2e1978fb284370c2c188833921ce045c13c90d7043618cc176815504fe0c5c1878095047a1794321864708de0e1c12d836503263f42185c3110c6609e419c82ed21ce045c86c9093242a0c2c2f2864708dd14be6128d5d169e35849ef8d56861f09fc100430b82c6059c18890d70672439c10d830b04760e1c18744cf899e404a188c155062111de197827688c713148fb431180c2003c00990d70672439c10d8279022e18cc224866b06220c5c35282011ffe15f488a818d015a072c23b84630c863f4223bc061222a14bc29d864f007200f47e58fc11e7a11dc7dc4fff80c2003c05681c09ffb487c338493985320bca48bc27d2089241e483901500b20134023805f08fa44dc351891b121e109479384b9096624e42b7891e920f11f47fe8047009a405448789311236241c48f84b3122e3c9a792d0051e4a100c7ff49178d42245c8de8938920f241ca0588009ffb241c4878ffd100211f448d84b32816247a803c37f20013ff627284f1202a403a483c931274624e44878929120e405402c805f082610948f28ffd200d4796862891f202a011c02484f523c94e8e494890700b2017c9d1890f084a104c3508ffd809a011c791cf2308163ff29d1c929120e405402c805f2746243a9e8c4e5201d4e8e20984250d42401a793d0072006100c79351e5a8b220028f0c6ab22b118ae2dc862b284540564878801098e131426089391236338c48f4165a73e05949d14a2b843607fa3c4c22d0b320cbc2da865f07861ebc3eb87cf0f424074349c5d1263517b61168252861b0c342f6869325ba28ac3c48d77097235023c4c31d02c212c42518788945736645158a270dc11a4e2f692dd0d2526064c1898100551a4e349830d15de2b4c25c8ab88d2717b418684b10d26479419c8c9509622fdc80a8c370c020b6407b8b70a02b28ac0b58a2720291a4e2f684b121d617b419c83230d261f3c80e84a527a247849e0cc7921aa2f628f0c61909724c6c5e246938ce619d42ff91e08bdb0c346758cb309722a64a1f8ccc861b4f04186833d0d0e17b49e0830d067a15bc67484b10d264b449e0830d067a19745d484b1236e13e4191833f188a328c2cb8cb3077e52f4595469382ae0c3654c93c10962298419d8693158e20a4413830d150a2bb42ff8161232229cca608a48a7834f04a3cc4b121d54f0654c84b12782188ca3c53c18962127c34385eb0d3217b60018cc0893f05ac24f85ed0bee4f028f2cceb15de28ac51392d29ed3112c2278f68a21301dc8844fdd81be47927a1c1f923b21e5481a914a8d673f6c7a1843b1fb915a6194929084ab4c8c359939a849f09542b4824e811f099c30382d9011d53162d894c4a99708c419a94c98b6a1c82a24c61928914ff616681b105a10e361d5838ca3b3187484e45dd885218642ee4435886a10dc2ba91d8a06f40dc90d51b3885646ca9fdc50527f5176605e93fc894f198c33887d70f9e129ca4745d78bae172c2e885d9205951c6991947105350f962cb83e4a947528c3e7524b84620ca4390c7212992173c92554c98e0e172439054c786664b22a62c331229607e489d8250a2df18348b781ff04360a82a61c22303dd09fe13f823b062d530616c80f6a97f16d41a890df0e5e4a3e2e4928ea97b08b43d2509d8b5e4272815c42d096a1864815448b878a122aa5dc089005552e62da832f0d21506e334941aa85f176c2e985cd0e270ca42b1942f0e2619c2a5bc60d007600e415254b582aa464280ad015232147661e883cb0a4d1ea62d5858b0ce21f5c84387a923b249229e0d3c10d350c361869014a1bf437c8c554a78b6214caa4fc505293d440e3319102a3ab529c3e9425f8b56475401f825ea96708ac9dd54b19f7e14647c754af894a4152a56c4c300061a52a55c329235547161b390cf23524712a54cbd509722f02a53d133219d478e19691e2a94b0cdc91d54a3a03a4352a50cac1096a2afa8d8c7752361413e8279040a88f511c680549f8b2a4132a4ec14923e9526e1978a5aa1bb12940b090dd232152662d385b5179d525e196879ca92b16d4197868ea927101c34754918c324e5a91cc68f0d1a15a491c4d7d9afa117a3d5c3670f55523e11a940ca91b10ac1b38444952f12dc871454d878610ac2c983670cbe141454b904317e61dec3bc878d0e9a1e843b087d307ce0f842d6844504260e9405e812f0a994a861b392a120a1522e2ea91a2a75b0ca49d650978b120d9c84b90cea37b18648de54898b4e1a3aa43c22d26cd4b0621592c084bf08d48ac825f04a552160a4848ea90715147f84ba7974e45faa3fc6c701a6109284bd0af212d47562d5865d0b121414193823522b21f5c3e787db210e1e2c3d090530e6e42349138d37053650841a68351041e02e41ff8547246a04c48ea547b84b63eaaa3cd4790d354dbe30d936e81ef03dc8c5547982ae4f0233cc58b0cf1) (ReplayFast.packedGroup 6 0x143428883d325de4d0c039807f0d96367203fc031007e143428981ef1c2236b474d8e9f1c8201fc04c812f04263b426fac18b03123a721fbc57f0a1a15cc28883f69b17143428883789a63143496f4c9189c63b3a619cedb1d7e11547024c2f866a058a604cecb08063b023b9ce070ee6112c2268dfe8ee73af422a8e028c0b012407386048dbb10142058eba820f041c36e877308f12ffe05d9338970f17a42f98903809201342374393808e0e4a1c6c50f0a220e32302c5130a2200dca5d43b58afe15cc0ca83f12481029e05a80a685470cb45ca41f384b639aa0b4c32d170d059e05b8dca82c7058c0b3832b02ce0c8c74a8a6482c705a45cc816911fe240c0b383230b0217d4396831702c62a220b3c1690a1a0a8c6468c2f192e07cc2a18c0922b21f5c3c693ab03ba059c2fa85e3163e2c343028bff076a0a92617cc0902d207cc151850d191a144c58f94c3161a30bc71e4c0982d20a8c47f890308f605a41a18e9283e705a4151850f1922143464681f30a8a32520f9c169054614346468eab1812325c58f8e9f03e63924617c1e3063e2ffa0f9c50d0a2607cc18d8342981305a4151850d191a3a7c8ac87d70f1a4eac0ee8df502d2143464681670bea178c973903f17fd080e28785130432080a5f6d4b711ad0e4e01c85130a22022c070802a870308c42ae42a387260a8c1c08319160614345f681670a2607cc7278b8487030e4c1c08bf90a1a2fb42fe8b6d975a50a4581438185460c7c1c981670a1a144c0f983811c7e2db45f681e316052db61c0850d02ce30bc2878c33186e15147488e61161b34fc93043818546143c1c082d918650e0628682d9063a0e0250dc50f0a26087410142a39d260a8c0b48342870330245868c2f22821c9c61b878b25550a8e0b38e8916da05a415182d911ae11ea151c5f50b020c547448b6d0a1e178ca5b82a10546058c1c08a1a96db01240258d30943b37ec70485311bfd286e7ee8d30872705a450d83431d26143c2898169040e286c1a18e5303f2059c74582d918660e4c18f8d968727143c0b48513040e286c1a18e530a1a07e46c593990725286e7268a1b202628740fc850f0a1a362c2fa8581062a059c18c8c3316da393e16c81e31c7d28762fa858114360c54287851302d2081c0b3850d1c9e0b6418e8319161a30cc6178c39045a16c412891e10e01286e287851302d2081c50d8e530612394250dc1690a1e28740fc8a1b26e139360b4850f1c9a28740fc8a1b1d9a058c1a48e689d9b143c0fc816902ce16042fa83170692398416c94b518653936287851302d2081c7264d319bfa0ab4728439389f207e45d64167a00a059c1c985e90bc64acc328439382d23adc8028eb5225a059c2f485f30a1a4acc97792df07260ec47ff8e5d1c923b5c7618ecd008600cc8a284691dc2112c2008d30a28b138c71b8133017e43dc00192faa16b13147ee5011a02238ba1d3d0b5074e0e9476350b5a4623b5a856c50d0a224ba2808ce1f0a6238da772c3d306f1386e70d8ee49dab144c28681ee9d8b0a5c76a4939827e24e275bc50f0a264b6a757ceaf0a32390a75ac50d0a26491a70dce5f0a623b126fac1931db928764818a1d03f222a20b3c5130a1a491c0b38fff1bea401474f4df582ce401475b8181032619347ff8eb51dae386c97e8df49d6f059c8028fff1db938b67168dde844b3b9475b85191c95059e741850f02d2144c1128203200a14347728eb71c96397c28c8d8b191a07e45f6416382c6059c85a50058452192c69f82631d0511ee2c085f508f53a560b485810bea144c28888a5173222a41928bad215a0c5a72ac4af07f138ee6d68e9507b63a62514c5130a2201845144d1d842238f268bce3b0a3239523dac50f0a264b82297c3b125dd125e8a2915888f74dc418a43b5832639ea175c50f0a264b849294169a00a05a417585430c960ba41da847b0a1a143c29791d51dbe12ac3da447b82d20bac1148d3f0c960ba41da931708f630e424b8b72876b0bac0b4850d0a1e464c1da864b0c9e14346ab8ed91d6e3a8421d8edf032637da23dc5730bc64672175c16905d240142f485e305d611ec32886a30006143c6b18c251aba49a43eb878b27262f4a23dc64d08f63b92175c2eb0bd217d42f7850d0a1e178c6c58d5700063b948ba848108fa45f476285310d4a397a60ac26905191ed659d850d0a1e347468b93df1829125e13181e31c7911ee98b8e4b0a324acc75b41698bd2178c24b91e5092e1ed4287850d200a192480884eb09de39dc7308e231ce204d400180bf074611ec3b881690ab20824111821d1c7a3934019947682d31a8c2a183af02d1411610e86a4a0231ed473d4d3f8a1a143c69dc06d00d615623ddc0031ac51ed6287850d092e089c91290fc82d317cc286850f09aa05a43da8d8b1b2234ec8088d6f0b161eea3dac7b51b2e34fc2fe94728f6b16242d285bf0f6a1ecc85086ab22b235143ef8d7a892f17a42bf85f30bc6194c32b904509ce136c24b91f71ffe3b828fbc0031a9a34a42598d52a08b17a42f1847d0cad404e2868513043d4016822901321ae17a4286850f0bc647dc1119004a027411490a8c37202633ac2fa85e306320a82822d045242b0a0c90a8ed521ae14346c78b7103c6392a90ad0d70a1a363c8fb854317ee44fc5b851e58caa0eec9765013a026))) (q (q (ReplayFast.packedGroup 6 0xa7e3068271054d087e02580490bee17ac16a4203903612d440a41bd818e41b20dbc3a906ad059e30f925e81e3164c28d404f809e01440788167032a389a0b3c0511c6903c66fa804e816710ec36b408b8bd217cc078846e810f39741568e90809f021c028804f011613cc2728e34811702f40288e3109ea3b3a027c087017a01442f485f3009e11bc23681b7192238c2027c051011602cc0b381bd009e37e42768e04837b38cc2768ed282cf00041af857f0ae60fe427684eb1c71013e028804f00a60004286850f037a388c71781670f6a0d542279011070a34246b5874106ce1dac23a41bd89ee13b476f40b3810e02d405e805100020d7c2bf857307ea38c47008dd31d8e074c76484d71d96014c05981bd230a38520dec44d0002143406e9131159e0d9c55140f187564bca045c50f0a220e42043cdb700a2368c0c68dac80a3014c00080bb016e022c02893091b36059c3da8dbb1b4e06dc6d883550a62021c6cf80f11b4203740de83850e8e4bda0dec1b71b6211542278db909b236d2078c001036e36c41aa839326ee36746dc8455268a1f0a043c0bb00a2022c98481671b7602dc6cd87b51b4e06dc6d8853101e2011c807808681e30004286850f007627dc28c8da4810f014405d808b016e366c3da8da72612059c6dd81b71b6214c4000850d0a1e404c6d28519010e06ec57040878bd215e42c085f50a1a143c6d7831709f22b840de869b185e2fa2028c051017e03c4000835f076a3a62028c0510116059c05991151c99014605b8087036e3744000808b02ce3764289850d043e371c28c80370166143c1db80511b86080c6e4853113f20acc1758dcd055a321a028c3b7000202dc04381b71ba20d5404581671bb2144c286821f1b8e146401b80b3009204f403a82191b9214c4028873d11b60f4c212405180a601443c1854a8407012c10182b305d507ce000835f1d5e14c468b4087810e02cc05641b78a1e14449b4416787723822045c0bf02ce0a7c7388e7b07da490203fc0db01f501ce1cb90f6800307cc95981f3229e0004036800104121a92036c2090a1a144c0f7912c800307cc00092ef00da01cc1318e7680af4d6c35a400183e614342888ee503e6022c856807f0a1a1444698808b03e642b41d38e4d0d520004161807f02660b5c158837907ee015c35a911d267606dc6f5817b1c2506de85681b725de05ec036807304c2383a0dbcded1bba100c2008dc11be6379406281b686f330240f942b1811607cc85683a71c9a1aa4161807f026600c4158405783e642b46d98db10806366c9178da880030b0c03f813305ae07cc856803d0a1a1444977837900be0fbc98483f70d6a015c88e875d083a3aec6d9933b1c2a02649ab80011ba6113c8078e0087ef00c4019802f07ee3672161c6dd05864bd2698d307261130262868511260d1aa669881f28a5f1434287855887ef36949818daa811707cc2868511268607cc297808a853f02ec6d441b582660494701408b80fe07cc1d386a91daa06d40788d8b011637546e383f7026600cc10980570eba374c354850d0a224bbc03683a906f20f4c20e82631811022e03f81f3007a14342b985130a22022c099930d024a380c06f804900560f341bc408b9b1601fc0f986a91daa06d407883a7053e022c1098e3d244a4bba045c1f30d523b54045803f05634d3403f408b8066022c15881771c19362e03f81b501e207cc3548ed5074e376476b8e49007e04cc01981cf0dce069435c4c099b96100c73646dd808a010c72b40ab803e044405541b5a5fe06d2363ce071d7d06d60da81f28d5301cc97743f7808a34c46e843b382623a32158c033005e369214fc03f00fe07cc28781cf0dc61ba4364907b034a43dc0198e45264a390a0d2c2090d4a44b2078c0bf2625022e01880331bc101fe0f9808b00fe069407841b58a5e0fda078d2ef01e2060c80a40f1807a4bbc80a80f124a9069604584ef034901fe045807f1bae06346e7408b80fe07cc28685111b8a4d0c2978e230a2238c404580bd1b4614349838e3481170a7c70e87b51c3e031404592b31c660e4c71b8e31074a084c0198047007a144c28881b51b46021c01580d701be37e409486a9055a445471241b59c3e010c7058e371c620e9470e8213006614342888079036a1ad488e934f06f106d69598e33026a04a47128df921060a64713408b9c6e38c41d28ddf25fe368c05e8e23011604b40978e25076638ca045c29f1c3a1ed470f80431c6e084c019803d0a1a144435a911d0116382c772933a81171ed470f80c5008e144c288808b201e00ac6fc80d70d520ac40da8e2a853f3ad472741a9853e07c2078c5130a22011c04380f0834b07cc95986c681e300ac2f985f50352069407846c783e6453c8ba407f83e61434287851100fe41ec36392ef26864acc1d886dd1812138c8ba46c78a1e41ec71784031bfd01fe0f9850d0d8e01fc96f8e2e80ff07cc29781f30a1a14449a18d3100fe062474b407f9a623b0c6c58e51074a02e403f4e518a1a4b7c75d46c783e61b1c297850d0a220de42558ec89c9f4acc726c5e90bc6195a35dc1230d753826286850f21f937fe2978e3085870b0c75b46c783e637fc97786c71c4537fe6ff81f29c0f3b4c2278e04888b10a42224dff88220e5c05c850d0a2237d41bc807f87ee05d40c681872566) (ReplayFast.packedGroup 6 0x80c197806100ca098418d85b51072210c98f883d063a3e9419c87f487b31824351918681eb10642c78203045a01840328261063616d432f8037007600f407a8f851df63e9c731852903c614649db83bd07b222c42d08e548a530c6c030806504c2080c20c80f5065e3e94153802d076a23149ce83a90672207a07ac31b005a14a407a831d076914a63a3831a81eb080c030806504c20c6c01d803d227e078c07a94b088330184032826106360a9c10185b50cbe00dc01d803d13fa106449383ef119a21841168595227e078ca588ef91f123e141c2867d0cf60f641de83f912b5106618d82a713fa080c20c88cd04aa218220cc2030b6a44e443093cb11e50d8e2c4832f0b6a43ec85390d086370c6c0308037007601941308f8f06c63be218dc31b005a14a4469841910cd14a6030806504c2080c18586872272454c1a14419863600b451082030b6a197c0308037007a0194116858f03c609745018fbf1e0e3a0430583cb17da1ecc4af83d920490c6e1b1831a879700ec01e8cb70a56161c9d94363805a0184032826106c600f401c8f391e7a13ac79d83db0956257a1b1c02d144201840328261005a00f44d48363079610ec0978fb909de12ac25284eb09aa3dd44af89e71f6a3eec05d8419096a0fee3b781ce879700f47db8fcb095613ac4af83db1f890d8e01b803b007a1924273864109e214ac1f98a0327d6257a18dc02d00c200e401b803d00ca09847778eff135210ec78184e71e090c46134924c853f080c11685b5116224148b883350d161bca101c203005a227c44b85a7106a0a7c18d887f2796369214fc203106a225c2d3860d007200ec14f904b10f24f2c43f420390e200b444f82a71122018401d806504c220d40f18f8f1f0a03d633e8f8c805b23b42d38203100a0fec1888889227221c441a903b0fae1e2c37c878d0fd60184032825d0b1600e401b802d00764afc9b687dd0a8608cc11787331122078c8178ef91e660d8c99e80f50d810c461fd852906220c6414f43118a520fec101880511da169c31892490a860c449c583cb0e661ea44ec881f237a1d02399c03b007a1cca1e5c63111da0c449c5858b0b4e080c40283fb0a5250cc3eb878b0b86104401b803d07960fd42bb859f0eae207a188c8ed0b16169c101880507f614a4a1987d70f16170c2088037007a0c4446083cb07ea15dc3ab87fc862322e429483fb237a22f418887fc8c6323b441c87f90c621f823fcc7f9109e42c442347f98a520fec18887f48a53080c40288ed0b1614a43fc915f10851fe641a852991da162c2d3852910fe08c48a487208fbb00ec01e85bf22e2150c39988908a530fec101880511da162c2d3803b007a1f7489c88af0ce24e2c3eb89230f16167c9d9852887f7080c40287f907f6200c41e48058bf617fc2fe8bed13310fee47687f9045a080c2c585a7006e00f4401832f23164db48c790d30fae104430a88f107f6500a401d4a511d91fe647685a7111221e441a85ff0c360cb48c747a991724e2c4cc46a5906a435441e42038ff20cbc48588ed04061a9413994b705ae1ea42ff8c0911c91ea647685a727024fc441e46a584061a94455860111da162c01d90d3247623c4472935911c11a9610188ed0b4e24fc46f85ff2701080e48588ed2272080c45886a50fc21c8c30c89450622200a352c8ed0c631aac9344203a27223b410187e10d56433c93488b8840718a43fc890b11da162c2d3865f29121c8c86885c90ba21864318898f138a1ea44dc86a504051ea63d4875710291ea62be87a9109d1a9686787d707864c2c3d08149296518c64858279055223b4188880d104618c440d90c50d4918c63358631100a182c84b881e8ff3242c47685a7110622242ff90cf0f9e40743fc93810e4621e430c8d6a8ff30c8c441890b12261fe44768889219e1f3c80e8da1111651e4594491391da220c44490cf0f9e40749dc88789217242c441888910fe433c3e7901d1b5221c48a48889219e1f3c8298d9a915723b445588b90bfe48ea485c8ed0b1634c46d588ed1226433c3eb878b207a242a6d5c8ed0b1634c44824da991da21fca638da5a27221e2698c3351a61368647685a711161aa44474d9fa2722372698c235299123b669889a291c323b441e88e1115536762ff84b72581366e94888349b1708d434547f986221fe26b5c7f90622222a698cd31112e23cc6b587cf203a414c9cb8619138e44e44668d8b124e0c444134d8b866a1f126b5cd3111e644e4466903b10c134c644b85b5066e186c2ff918f10c1345e203943291c30d9c4704d098c1614aa648c9fd06f2256a643c867054e2162617c2d7092d3026196911327712fb601d803d0b3e14b25f4d1130d1d0a1614287c095c3169c2df49f99f7e0f6c78349bf8b4e4a922aec26b0ab9238681d9133205d1536301854c8d77010435d48db8b4e4a9485393b88f870cb491d47838b4e162c8da4747863a22ba3a0c311137d1cf621d8ff28daf12d489a46a987864662352c8050622238234dc5972901146e2c385910b1632dc4fe44d78b1619d223ac32103410fde13491a287df0c6c8a843ed91ae09c45f643b592460a9c49643a991da0a9c47c43a78b22166442c43818b320e021c2c5050f461bcc8b843798b3e182c65b43578826520a175c6330c1a09c4a0d42b18b16434a153c60f28c1)) (q (ReplayFast.packedGroup 6 0x3e2039c0bf00e501961ed806486af528c8bf431b8c321c4a163c00f0c5218341748319010a0b9c94692850f36046a159c5df0bca11ba153c32f0ff50a9630682a484bb003c453425588aa4ce202bc02f00ad01fe05b807e83ff18a432b40678a661d4c206406581764cea031c39d074a3fba030c3bf0b52103201ec58f205100ee22385cd087d005639491050d5e1f6c24685610ce9004e00780750566089c32940118bfe456c9ec400f80c2003c306803b007a004c43f801510f20044448852b106a225c8a0854f0e4e22543c585a507950046030801310fe005443c80110bfa50a441a401380260c9c0088235001e183428d825522b219c42e785ff28aa1c9c3c589a3133216ac1e5401380260184421402d83f23e62009c061001e004c193832b1b3d004e0318011005a0184007801300ca019c49185fd092e0b5ca5b827103fe249c2d592bf0a86500418d4255801e1f3c3ed90530e6e0bec1a6826505ae52da033c22d00221664007806727e219c416b87cf296e414c13282fa80cf018c00885ff0bfa2662031c067064e018a033c00f0c1a00442cc8061124e16ac1e594810f65018e00780110b32018c03394290ce223cc3ed82710e6e4baca5b4067807600f4007860d0a56150c2e794550e4e44e42a7879911e645745074063807600f4007860d0a56150c0338010805b0184008800f0c1a00b401d803d114a24d4193886d00c628242958a270a86019e2d583cb257e1ecc2e7945680c700b44528061126a0c9c008800f0506018c61783ec80c70044030802d126a22949cc88fe80c3454c00740398fae19d201bc6a11fed0046007860d007200ec8a18063125a005447c8065002607fc44f802d145e080c50a94010a9e00445104015a272003a008c06100ca0984031800f227200b451786231406004c0328067002215642dc919b00c600b45178623002a019c1c494ad1351004603188f900ca004c0ff889f005a28bca008a150a8a07e47cb400f80c6004c00a806500ce0a9c163825d06ae150c007889f1442257c3998a0310ce151412a8a15125a39e4a00838903fe133c416400f86ae150c12e803b007a003c0088d0912a500461ab806100ca0984163803b007a0042007c3570a8601840328261058e00ec01e8733001e004442c400f86ae150c399806100ca0984163803b007a003c44880118d4252c2007c65d06ae150c39983a7054e003c2d58601006e00f49b6841109560fca007c22d06ae150c39982c7001e0a9c0088013002a26044fe85b7070a0f144f09023104d0d5e12e82a706ae0de4430913f19210de61ab825d054e018c1c5895f10ce44fc1bc8a02871733749344357854e018c44f8897110a18042d492bf10690c6e49285451245097618d825d005a000c4b5431b80c200dc01e8065063609844fc431b80c20194130806100ce0f4c2128fc884bb097444b85a9054e018c44f860108264db441a425d8636166c1168357077e0b1c153806304ba104c510865d20761f5ca0e8a0f05131a848db425d8b3608b4030806504ba16dc1df806707a610941538063007200ec7398f3b1f1639bc144902521661ecc3eb85c30ce228821abc06100ca09742db806707a6109401e83a906ae0c6c1168e731f6a39bc85987d707150c6e03188610636219a1d4c2c7054e018c2098a210c02130c25f89c728de27821c5c03b00c2019c1e984251f160a9c01c8f3b05120b1c03183df0ce2131c4164357806e3c0218dc58d054e180433884130b1a16dc9b542c7805a289c0318a2f114a0a9c93487d70f164e142a1803b007a0b1c6848a08858f00b44528063145e49a43eb86f9273621b2153c8b5001e018405687fd00ca098401688d7002a019c26382a71e3246dc7e9840b07163f0a153c02d000622e214fd29103c6414c3844203846a5312031c0630d4644dc30482a7005a018400a806500ce080c4d8893f134615bc31182c712d610944ce838b0ab2104c2a2853b1ff60dfc4c74203895a0a7c03191370406018401e806504ba3ee214fc0630d4644dc30482a70022005403280670ade188c16385590ca214ec2398439053e12c41ab831b11062fcc447435792762fcc4ba431b80ca0a9c03386090d4615bc31182c70ab2018489b842500c600f42db831b129a27844ee836706ad0b1e0088013002a019c2dc91b7046e130c21c838920ca466c1638540863710ac311856f00c61a8c89b8609054e004400a806500ce1564328853b08e610e414f84b117e6256c4a2876912ad0a7e31191070c12199434a91e90ae215e434082b90bf20a4c8b240638d4644dc153866d005a018c030801300ca019c505889112a625f44fe84250826207c2638c07236e07fc1d4826113ee07e47ca4203805a25941b389b081eb16541c2402d840603d420c806100ca098418d802d007600f41da9139053e321c41c858928e21a8ca58429f840603d411a82f508320c6c15385b50b1e4c8494d86f30f620ef49e48d3707ae10441f7829f12a50fbe01b803d0b420fd21dac0f505ea080c20c832f00c20194130831b054e16d40168687007600f41a18f871f5a0ed43d883ef10b24f2c1d443ef8b12146414d43b581ea080c2da901d26421a9207ac20308320cbc030806504c20c6c2da802d0d0e00ec01e80f507de44e41da8843068623747c38fad21aa146485c40f581ea) (ReplayFast.packedGroup 6 0x9921f1c7d524010efe2cb8769215e19c21d7c327252d0dc6954910d13a10a462ff87a92352482a132c0350e963f6a125c15f04960992145c02f006a0f0c2c691a10f51092e125828b226e00bc019803500620dc42ba859d10be211442b8603091a41442a288530f0e1e3c251856f20aa40743c2876510d6213487f82910f790dc63518cd4866314948dc428b9096092e125833127da2684017803304861bdc37d873f0e9e0a2c1b84331a26e24f2125d137049625643519137005e00cc01a82430dee1cfc198946712a1092e0178033006a166c1259219077e1d42125c02f0066092c1d790510f220efe37e8242875f1a8c25694750aee46544eb86851241092e2cd86a3005e00cc118824b0dee1bec39f874f20a2519c4fd8371877e25ea1b2c32d289509961328a1f08fa11cc43289a71396057c30e898506fe0d9437b86fb0ece1d3c84783bf09662574415940b13c90d962c7824711390a2e2c4828a8663180c944426582be261419883af06e2272c13288f707c6269c3058365095228b400186230ca112a6196921a86cb18743f28799213a07e444e4265930a057c1d7837113960dfc30e83310a0e00cc314898911a20f8c30586510cae1a8416b8a2d0cbe42c425c87e30fc20d94385876703ea269c214860708be1efc60a810304ca24ac16a833910550f8e5008545143d0dc650f833102be26142d787f30a0e1514500860b0f2e1a84516865f0c2e14843f287e10e9a1ddc1df895d2552269c4f2842b078a0dc425b848f11ee052495688d100aa2194a26892a86e30dc441543bf805e00d41df858d08260f8a1b8c60b0f2e1a845168627130a4e5430789e506e2269c25b904312b90ebe4c2815f006600d450f83af1402162428f8787203a1e143ef89cb0aaa23dc2998a2d0c2e14821d7c15f130a0cc450f85af0c160ebc3508a2d0c2e18444e584a90a434ee482088f713ca4e5441543af943e1e5c32889cb0c4618a43ef8a2d11ee42843f193b8866320ac1988a010a8626140af85210f0e1e143ef89cb0c4e13142aa88f7022e183c1d793268aab457444e45218a8600cc01a85210c06269a198c543130a057c2aa8a1f066223dc3148533145a20ac30789cb0c231f7c85b90b08c1f131408b911a8a671a84673882a8663182c0af882b0a6628b43508623006e1954495889d05ae09ac19891de8a67057c4c285af277212a63f2878b254a2192228c4ab09fd0abe3b38429055e47e2225c2d70cb10abe157845e88870cdc29943e78c4e4ae2148c44b08a2110a145c033006a151428f415f8fe20f9c4ed879b14261b8427c803302be286442e8a0d04620e242d393b482bf0f9c4ed879b142612a414588c902be183c42e428b8f36284c1f389db09520a4434e861082bf1e6c50983e713b612a4148815f13ea1fc437084f9006600d4018826905161c343c6902f10b90a463f883e713b61e6c50986e109f212a40198031063e232442e826904620a4450c860f05161c3437c83891419183e3cd8a1305ae0b6447786290c121a743298a0d232a150c4fa8fb311250a461188269005e00cc018856906521c9c39286f90e16092c14885c90ac50f9e1f384f90c1e232413480330062266c215860714621c3c148474b805e00d40188f0b031e3d1a307c79b14260c7c30793d313e9183e3cd8a1324c6255401780330fb90f9e3cd8a13063a00bc01a885d0e9623244cd842b0c0e28c43b1878d0e9a40bc4fa860f237e25541e1859b07cd1d2e42e879b1426498c4aa859b13361e6c509831d0fd600bc01a926312aa0f0c1f387490eea1d2c3b087f10f520d742e5814923221a7402a822b141a286481889c28fd71e6c509926312aa00bc019905b13ea1f76246899a8f5310ac518479b93361e6c464885d0b3200bc019920b0fae1be4125822b046213e4a5a88208f3721742cc802f006640ec3eb86f9049608b4449476f8ec21c2c51885db0521148e2c891592266148a3b4c02f006a481a3abc5ff085628c43b1874d005e00d42cb92188a4700cc01a85fd0a45091e0178033048d003e00793708ea7003c48b4165801e05923a3c00f238d1d0600793f28dc3003c370436f801e0dba399c00f25a51596007856484fb003c13e4713801e4e82265c00f09950256007809480ab003c02a4709801e4e9217bc00f05ed1c0e00787028d83003c9e14421801e10820adc00f02b51a9600793a68d03003c9bd4275801e09d233ec00f259d054e00781528923003c248467b801e4a2a32dc00f23dd18c600791788bc3003c8bd4091801e02422e6c00f225d164e00790168ab3003c85f43c9801e0f2229dc00f20cd00ae007802a80eb003c03a45379e0a3f1c1ed8fb88a6707e4299447b801e11ec1f74533a3b242dc90d4205840a473c10e86588a5f524ca1942018b72080212fc32704bd14ae2cb8ba680e7011403945298cc246ca28dc59327ed0dd626183748a331984a4744cf8bfe4b02030c41300c1127e1dc852e892f180ca46448d8b264a82223c5ff239103e609180f8806f188c01b443f8c5a14da20cc33d093d10362d38ce485cf183417343f38c1a47321f7c60d23850fb6306928c87bf183494a42a18c1a0a821e5c5e10bc617942ef8294876b199c32d43a98bfe41721d3c60122210e2e330940c8713163c1224385865a4eba1bcc00f0776089c88c40f981b2))))) (q (q (q (ReplayFast.packedGroup 6 0x4c43754073817e010409293552695018e05f81cf0dce1ba435c807300c51ef602087bc8f1f04ac3c747bf8a2617e23dec04500863d5210cc04b043201d23d4c44d26a504b6096812b02463d423cdc3df28bd1e5e3cb80bb017e3c023cbcef5017a3dda2e3c5c71e2202d477a47918f221e5c05e80b91dcd1e5e77b80b51e251e4605d80bf016e3baa3b1c6290ec51e3e09881251e55030602380c100e91e1e91b92331e2d171e05d80b71dd117162e3855b0b8901fe78c8f7b1e7e01fc7b7469781ce047233dd34902350f261e4867a8d2b182c82446838d0630fc19b8ba28d070ccc19a8b908cff0e749a3453b8cce0d1a107c53b1f26083c7d0453b841a08547cb4537857e4bc2201c21527b5025613c809486d300a496c400b9e1e100c7ac40078eda10ec003800b06d108a69fa85f8815f074c256869d0c12188c33f85710d2a137432a86510452050c16b85730cca138434b8683232a44dca3281d503120c7417982630a760ae405790750a6e1e1c3c28fc88f0f302c5d7937f19311e1678c84031f851dbe793840508023c7a22cc42d08b2436a12ec47d219103460a180d104b91c8611887208ed31664a65476581b24bda18dc2690c020c6a166c32705990d3e885834f024a04cc22d41d98a1a14b41e3802503b248f23a8c1e322e244f4828474f896a410a39fc61b0c2e186463b47258e4a3bcc05f8eec8e4b02f405d8f308597012402582ca888f0cd422346c18096087403a416784ce059a225c5ab0b5216945e1444786662e32185c627224a194217fc54308950b1e17f8b27058e1bdc5b342c78e9e2da41638b5b05fe2c9c5a485ff0e4a2c6430d91af167d0b1e17f8b2710b60c2c5a48a450bfe0bfc59382c70e9e2da419c8239088e2c62185c6e116cd0bfe3a78b690d822d9452286a3226e2cd42c6918316b60f0c94d823515fd0a1e7c88fd7050e3d02163c7510e7e2c9c1858b6705fe216c30082c716111d461858b6710b61cfc59382ff04f21d445ad87258e9e1c945b44751894a05842c983168e7f0c2c360cb67169217fc3a78b69065219cc3e78aff0b6a362a294d26520d61c32185c6a30615111e57f835716690bfe5b28b1905fe2d9c3a78b690c360cb439187e10d5649a45848529164e43848ed8b5b0292111c5a445298e7e47f217fc74f16d22c6430d832d0e461f8c3f285a7226e2cd42c68a45226e2cd43a78b69065a1a8c756885b05fe2c9c3608b5b049608ac85e42ff8e9e2da419686a31d5a51945a4826b0e9e2da430d8b090a520bfc5ad430b8e9e2da457f825b06151d3e3a886870e9d1d463a884c714891d8e30682e90ca50cee19d932e8ea346dc5b18aff0ea22c9c01b8a448ea3080c58c8ce714891d3e0018b488e9709a417d469f8d3e519239fc5ff16911c968158b5104362912387c06905e51c3613882e905491bee0ee82d705411bc62d3823106524c8428a92510f6249d22b1c32d0c3609ac1c285630f9e19d22eec60704d21772342d28f0f611846111822905490e660948399089e11e2307c58d0f1649d43d041078252041a1b4d33d07b60da20fdc6a32329077e286860b0bf106ee30c861703be086c0dd93651ae5078616b81f527f906ee30b861903be086c19c861104f218542e48b5323161f5c3e787db210e407439b81e117ae16d486f868f039a06eca0b41e182aa077e30b86fb15d21a1452f85b50c322b4441286110c3617442e4865f00aa291c3078599231608b486f871d0fae1f3c3d180bb00fa1be4843901d048a427c2f6868f03c2077c0fd84090de24c1237dc6170d0a1864568882504f21854304831d0cb51a1630b816115b21a1457486f7863a0f62342c617158a05242e484470fc219cc3e787750f9a2ada308c6190c2e184410d832f17ad184630b832f14bd183e5fd8a710436309a2cdc271054115be1a181c48aab0cd491045338c4a153c30586528a43176c17e451f8b6a2fd228ac2310b4e4ed49e442898a2a0a24258862f0d42301c34a857119aa2ba228ac51509621a846034515851212c452f8ae70b161a848f48ab706460cec25984f915a2499c23e91ff14e1129e19384a68953173ca19428989620a22148c3270521128e10b93f8859b0d4475c87c48523175c11a865d0b1616ac33a87d70f9e1f6c843878b0f42414c39b936704a234dc14d942106a20d3405c83ff041e14520ddc0a3069a093c16b81f505a206ec166424b8cc25102123d2b50ca100ee2c782468073092c01d803913420a4442f448d8c46195223dc02f0066090a01cc58b005e00cc23d82430df200e223dc84b088b17fc3d491a928650f8e0668424877f01c427d437184420bca0afc3290e0e1f8481a86ab0ce6173c810403b8496057c01d89950fda12941b889af0c2e16b44d0858b077e180445b8741122219d419492a6877f162c2d686170fda0ac4a55832312221b04405437182be1a8425f93d512d24e7c4c68391200d00ee12584a300750996209852a807717fc01a803107c648043ea87cf0ec2414c01d8a31088a11cc213848d285e000c13288bf23fe23ac8a5888c84cb12941b8826520f60f9c4a183bf12dd0f8e2ff8035006211ec222876107c511ee2ff92010faa1d84518842709521fbc4db88bf0c4e0c6423d44a9a5ba437445d44a38bfe0f8c01980310edd123648e8919094a11f41f392a9267e) (q (ReplayFast.packedGroup 6 0x356242ed053064e4b0c881485b86521e2c84382351a6e513c42cc3ff26cd215e2ff85fd19791cae39590da8a431484a0948539afa476238bc62103f20cac38b91d88d4f0e94353473385b240620b5c16b25aa1cca232c4290ff90bfe17f8464909f19c42cc82c6909b189430592988ffb181c3fe484b81724f923ecc62104d61f0232bc6012475127635787d909ad124688287db09ad0da613c92c684fb0b2c13e40ef89221272011c0ef004507b611081ec844f4dd488b82270cad07661b481d887630ec48dc48478c522082422c6390c8604ec16048438a9e1c0a41cc129107120f60128100907304d47a84835826204947b0482da0163d9c2279000904f0374126463f885a0f1496246358c7e18d42fc482384f618a40ef476f8ede2bba03dc07d00f61e82410c60d2525032e03180ca824f049c7a9481f8bfe17f43008c1e9037169c7fa48158b4e50b4247480d8c124ada2acc16b0ab11ff6134907c8ff7106416347f584e20ba48fd862928491fce2c585a724951fbe2cc924a8c8b0bc432247eba10643d23e6c5050b1240c21d0c00107420e5476147c5800200d40278e050082049c06e8f9c8753186c196826707511ef688293608f37045c1a1476f95320cd4530473f814607345a246f186520cbc52846e7865e29521b2c61b06c907260e4830903851b062cb8d308d334e5c5d1467fa0a6191e19394548c8b0bbc03a462fa18219cc3e78775203a1f322d7c59724cd031602380c48af304ac852452f8b1642ac26b44e98c5a1a621b5c58b26d6135a167c54906d509f613e82ce899b169c297433b82560cea20cc58d0de10f9e19794be842f11f41f341d7842e075a1dbc4cd08310e3e2d5940280cf16bc03340578176015a1bbc6011ff90cee05d9108841f0caca5e4119a56e0462100c3090685062e1978329173504b639190a715c103569c783488197169c39f80c7a3e2170a031c5890b1e0b1a018c3b7018d00be06a8ff88027096c00987f50d42200a009c0cb005e004c09e86a10cfe062c1009283004e4ca497f84e5236e0e3c3338623230215e431d812d0c8e018c8e882c904b61f14018406384b61a8433f8013005e4bfc8db838f027a062c1009283004a301c10387c50c4646042bc812d0c8e199c31d80cb004e4ca427280319e7e1e1c7bd820f006204ac031418b805e062c0654201a65e4744100940481970cec01787f5002604f4350867f23d24a0c00f80ca8677004c09e86a10cfe199c31191e923024a0c3f985710af2009c07580e924f651d40ef860d06ee4fbc27984e923a20cec3fe44e9806e1ff2009c25b00261a842728fd08027004c350867f005e13fc0a2c1951f55004e01780c90026445431740138d4219fc2748145005e03240c48171002618ba10cc76f1e463c9a009c62323021204009857d0432179c168831528bd18be01786a103123eaa274c25b0cfe1a840e9802f25fe070c0be8faa818f031c21243e9a6c613e2017c6a1005e51ea096c667027a04b2017c02f07d21a8412d828309d206043fa44e9833213943cb8f7b1ede3f3c79f43e98d4219fc18c860d230215e48f48623236e05141f481d30f36517c2fb82e90ec618443f743e98cce04b693d9282805f096c01740b18b164daca19402f8d423eac350867f230200bc058857b0ae21fec27283f4816319fc35091810ae200bc27483e928ea47a4058812d033113a6350867f005e4604255926e816313a4279926e805f096c05886a1005e08a60c08faa816302c40d0867f0d4246042b8947523d200bc096c309064102c6350802f02ea3f42017c25b0d4219fc01786090c8a02c4305837b0c8e46dc0968199032e13943cb8f7b1e0e3dbc1148f490256036c03c81cf05731b8c406832084533dbc7bd87eb214a104c1ed8ab7156a15147de412d805e182440a80b184b602c206ac40b1e4102c635084e91fa100be12d82b9033213943cb84ad0d4219fc8db8039090612040cb91810af215c41c791e90c46199c017864f01aa3dec373862f0642482479f82f3239e04ac10487bd00c500be15c819909ca12b4350867f032e46042bc91e90c46199c329881b0c5e08a47e4812d0d4219fc8db8483090246042b880b10d8200ba114c229060a0c8240dc2b9033212b440ac1970dcf00dc19042b98d42188c27481d500263f4206ac64f23720dec15c91628163035469d80b100420f1a009c4830902004a1cdd13b244d008e24a802280c7018c9a6839b0dcd10e61ac84388cff096c33f480d85ea4532298c5311fa9201679f880383263eaa017c02f1f311ff6190819a8a633e642988fc283a3027c0e8819c8ff715c4a2847f985b24dfa009c01300ba098233fc4d10fe900be021802f1e0e3efc7d18f6f041a19fa3fac6a11fa1031606280128aa7154c03a45398a720b423f9c1b124211fbe1a087ef0e1a09c40f492e28fe3022405047ef86320d043868271284914a629483208fdb18049b6478f8ae615fc1f846978ae615fc1fc413781be04da1cdc06307364d32100c13d0d2d075e0eb82008c5f04f4333811b23a218bc93d412d8f1e04b21c7c3ad071d05b6996932b02d90e6e1d0839b1fd91fae09581311e691f7e2c5858f28a51f762c592bb24d11f160228043007e3c52017c031006a00bc77847bf83da496c3df46e79ff60e547f8412d825a3ca40938f2e8d73) (ReplayFast.packedGroup 6 0x4ba01ac0cd000e02ac32586a3049a0194287851300da068408d832105e20ba414b92db1c4644b40a98001006a013c045838d05860e849a6406d8156192c00384df019a09340328001006a17a42f985ef0a1a143c28985e30c0a013c045838d05860e843b980dd04421efc98b828325b601b435a93510da237bc07c8e0281bb0194302800701160e341d0817d01b9046e17682f2819b019400384eb03023a82035c0010a1a25244c9836713810196003800106be17a42bf85730bc6019406686551c9a127c27583b900d63a740c783f90849033600380ab09d60194066819d0532420c045838d0c960e841618129009e1a8c190811b041204ba08dc5810bea0c5c055864b000e13ac03280cd033a0a64841808b071a0e84161930312720af48968134819b02ac00384eb00ca063c74e40ab8156001a048c1c31031019600385e90bc601940488654815717a4286850f0bc602aa032c0070bd2143428785e300ca066427580ab8ca21b4c8c9409189d61002044c0cd014101962008195015501461ca8000800f001c7268051161a3992003c2010a1e144c003813f2606058c03280e1072605ec3c884fb0a06040432582e925b604dc89693010235019602880072606058c2878513033a022432584d5034a0ba417780fd25b6024409480648123012404882591cc9019689685e90be6143c288804f08da20d403283910ee502260288163000e4c0c28785130a02069417492db026e04a441a8089009e17a42f186510402000401a850f0a2243dc032877108924d049a68e331bf20e6471741a5a10604a4000835f1c4e38ec6d690a51c21058e028800703223a7209bd0b5026d04d6027811b825204ba044ce4b0416397a003c051011208040008e9b1d3236b40038de68113046c000835f00a205fc3c7808881bb013c000835f1d3e379c7208dfd0d66084c35d408981121fc451480d701b9046e02880aa81bb000474d876d1bcd02ae0008e9b1bce4bf4708405180a205e409a8e4d161a04d47269045015501961008001006a0192055c051023604d4726819309f61e5c0d48745107202ac06e80df216a0472055c0ab0402000401a85e90bea494c8bb924301be06fc23384490dba019209ac05105a6080428785130c964c0c14c819321064f74094804f225a20d40974129836a04a2097c001006a4d3471a411b831e0142055c135076638ca028c20102c601440c087c480a3058c0d2812f1c9a439c100805105a6093435180ab1436234c021811b0402000401a934c834b08040008e331c6206946ef40ab9c9a34fc3a292610155046e106820b1c7d02ae2fa8e4d21ce0a94190820100a239341268001006a160418c93c503e2411441c925311a6010c18480ab02361124032c74300ca38ca184c787040300041ce839f1d8d058e0ca86da825f00041af82d30d421a8c3258eb1025e1c940cc88d705e6058c000820102d20c22179c319001e017402d82f291af0ba4176832086133aa46f48ea5000e36ba176c5e90bea003c18482ec8e4b04bc36dc17d080104be169864b0d46096c097424da61a4c42028c00100a21c947198e31034b001c6d1412f832a00041af8eb1006a143c2898797034a4b6c73f88d300861b6c7198ddf049a04ba36dc50f0a264b6c4698043000200d436d48d38002369c72d8e59000e378a032c001006a1ad43a1911d1d8e385c0328db4834b06543cb818100020d7c75880350b0217d4287851305d24c5c7118321261a0c5c0d293dd057e20d49a647c580023b4c7648df1000e36da097c12f20fd1e1e00080350f0e388c98086dba61a4d32169c5030326140c0ca80011db20e7c0008ed91d9e37dc0038dbc849b00041af8e2c81bb013c000850f0a223b4c70c8e471d1e38141cf821105a6037436d87c5049a11249a08ebe826b04d40998e249073347473041299c6604a46fc4835808601046fd41bf837e4ec20c5c18b17760c9c6534395872a0e7c75e4127907220d40938f7c919b18cc168411f8236047c01280e9255d232609781331e592316638832b17a5072605681c89183335c25b8cb28ed716d4129465b88da177c2fb865a8a7314e40ff45df8bbe179423643a38ed60e8a45fc40524691cf67a5873d201110060008df11c324bf4769402f805e10042028f1c907304cc41c45518aa24f8a2a9c54f0d2915462a8855288f3045c87a4169865205a21d1c3a308f11c3e035870e917b0ef407a48bb865e0cb45ba4853865e225480f931a8c3b17dc213837f0c3a1d9c85088528f7b0cd43de94549173197c2da822d219520562168814916f52a425a84b7177d0a8e19782a2916b000c6a948b1865e4c6c842909e915f07d49f448ab865e0cb45c848a780062f4a452cd6917aa4354639489f865616c482348978b3240a20ecc60b03b105ae260816a912b0cbc1a848938f5e135c5ae48918006340a447c0031a51223630c91aa911702f49f2481b8c3212d440d48898b4e21c2124c58f045a0922442cbe31aca35fc7a18c8090bf217c6a448838652177243fd29b0b86024c1de946883c3052419394210e4e414c843872f211a07841a647ab8a0a1eaa43cc235066a4942438c619096a4632436d12722d2365a290c235064e4d9a0b4c32f02d10056a178329002a406c845852090d71044a1a48678e4e191a430c60b0ca1217e6368bcf1e86))) (q (q (ReplayFast.packedGroup 6 0xf0c2c594b50456096c8678e81218d0eae5e4946f17b90e861e1858b170a49a416c82670fae0ddc3a690811f990e7e1cf8387177a33bc3c48b3c873f340c5e9938d1a52104c1b5430b8d26513a144c40d0b1634a46548c5b177a111ca63923b046a1f942e5824a819f129425680cf05122b7215fc997132a32ec1488bcc855f09945d14289819e0a242528ada85130e7c067c30b051212b40678687277a298c55d91eb153612ac8ff82bf14ea2b543959322819f12b45768687095612b41d093bd076a2b545558abb019e12cc8ab877b0e9a1d5428d82af00c10e862568ac885130c2c350830b09560a24261862d236e140403882bf07550a2614484ab158e2aa42ff8ab928de2b4a144c4ab07420a2415fc4c30a0246dc21f8375057e123432c87c70c1634ec83642898b160ee42ff82890ce21f3c3ba8aa328562a7a144c5ff0b16433c8e587d709620a243a6878b0a0246042d284110ae216f49b9852b0a8615141af869514b90f7e64d893d12820a445d843a1876a162c31183a128be12c41dc83df099e2a7a1efc6230766517a1dccaaf157e127486d43a18b160ee41d08aa3153e0eee25984ce87430e842ff86230b16112c98591cb219e052425887d70a0246043a6878b082215c42be93730a5616f48c8836714ba150c8b143b99542162c5578abf14ae104c23890da876b130c31691b70a0201c41d5d05707564da483b911a876712c48e543a1a112472a185c4ad094a0c2c56e830b094a2b6c185839f894a12ac5608aa50bfe296c1328ab2872b26ec1488bd485ff17242ff815f1975059e13382ff02cd0e4e40b8a9105222962185c4ab095a0e5455584ad06160e4c1cac30b09560e548628a550f1228f2185c0c506150e662a1852e87230e44821437990660a44532430b895612b4185837915560e565548387153d0de6256837907270a7c5648aed14c6410c19783918d5e1f9ca4443798b2e0de4258850108220e4486787d70f160e4c530878914910e4e2d385c28723165c563949914ae0cbc69b86850a550e363008a6a86f3472c0368ac6861712ac5568acb095a0c2c258850108222bc42cb90cf0fae1e2c5778d3714c90c2e56584ad23962bc2184c2c10a550bce2ff8b370ce10bb62d3929c85d7340c5e98c711aba0f0c3d242d397fe3c1a0f0c5ab03c10b0ea4c9198858312c4a2d40d381a649c2157cae306fa0dfc8d38ae8854b150c3ee429f896e2aea000c00110890a5e0008846852b000431a425980022082126c00125ad089e000880c8233000408c422580020b02111c00125010886000867a843b0004175421980021d4a105c00128350236000808c840300041f741f380024d220f8c001052907be000863c837f00041ef41b5800218ea002c001000906a600085f8834b16d4215868f0fca1f84843878b0eee4d9c24484870ac20a6c3538d36831f12dc82791568313448454b8d412772318a0c3c407291106162d3852e82fb05f43e7901d16522b320bed43324d217fc60e4179814614820bbc00118c60bac60d40cd955a294c5338a8b15422a8c19a80cc825333ac0948ba882c7253c4a58c9f05222ed20a9ccad12ee25cc1488bc0827f329c8618c98826f169ca4984d6826b0ca4549412f8f1640f2094cc4506ae328a08dc57b07a21a0429e40ef897229b206ec0031a9903462ff92f8819f2aec2098aaa819b09a482c40c580062b2a059c4b5102902ae2da8878811716d43de40878b6a22c2037c0ef0fa1003e2d5800e800f11fc003406da14632c4878406b8b2a0a7a032c47d0769014631082ae809f12cc22c40358b321c82007c3272119001e2ef830a800300d400384f3006a11f4027800f009a0124003800106be1e3c03584dd1865013e01a800f009a012c02480070bea14342878187009e19343249315031a41a43be9155118e232c45681f3010e2872027c04f1d4100d6028800f170e0134024800700020d7c27784f709c61e3c01a4051801e001c000835f0bd2178c32a806500da1a5c0c4818300a101b6024804d170e0332032c5e90bc61954003818d030e01462fa800f00ba144c28681ef00b60124000906305523a6c6f380b31bf900d63b9806a801f003c12d8e64801f014400385e90bc6003c01a84f50ca500d60288007019e00d2007c051000e0de40074051800e014403284f722e9019600380510bd2178c06884f70ca901460038185001e0144003818d00020d7c3c790130a1a06247698edd1d9236dc6f88eb307b610ec67e4051961a003a027c18d000d003e003818d1cf5001e12d8e6504b639ec00384e5001e001c2f485e3009e139c329404f809e001c32483bb0bd2178c24184d1018a06540008ecf1dc6376c99a8dbc809f001c3248e82801f001c272800e806b1934741400f800e193c3268ec5028e00041af85e90a1a143c28885e308fa12042688ccb1d061ed40628e1b0432089469c40078bea001c03280351c9a127c0378223001e4ffc0bc82a0801f00d47268007093e01742f185e90caa13ac35180650bea1844007804f0c0a11d2027c0351c9a001c24f85e30bd21954275821d0412013c0458835071a01440364035800e17a42f18227000e00d409f806527fe0ba40bd815301160e3402881290726143c28992db26024c0c0bb85c70156192c896812e819b1b1c0354035800e445c01a406d849a) (ReplayFast.packedGroup 6 0xd4c6868c5700aa4e7460943538b4e12d48cc856d03490c2e25684ab019e03742529161025e0ad418584ad02aa0d5c1978391096e0154631832f072212dc224858d0c364ee43f287e30fc21fa43c587150eee1cdc69b835d0836306c16c920f26720d4a1abcb9700aa4e745c1430b8856206c63d83651a5d0ad66808c6f27721f943c5903d1a4d04be6b187bb1a4604bc6bd84c50a0210445fc85ab277e348c2c683c30856325c0aa80550c4e30e4157860704ce0b643ba904306ba3514a3f82b50ba2503c1168b72856b1c4437f86bf056a15ac7108e750f524d9a097cbf90b1a04bc28084111a6e1ecc3bb90db1a8904be25890431a8a04bc3bd42af8b1a1d243d883e10b820d9c2a188611b21037606784a5095603741578d851a22165c17f8cd71a622f8a17fc4a51a9e17fc2558d11219e1f3c80e82ff1902086c5f194911ac90bfe1ab8be2855f037425284ab0b160c2c1f785a705fe058c1578d3108322bf2157c2af19590e5615f85a705fe0feca1987d50ec210042e9861914620e52200c5a702bd0fee2d382ff28661f3c80e8cc70c321a621f7ccdb13da0f964f8829117cd0c2e18580dd019e1294255821b01ee224c3e7901d07ca3414a488bb487cb086c44987cf203a169c1b584131782524469543b5979a52446a3430b81ba0c2a1d9d3b9187d0eae634856319750e1e66d8d53190a0c9413590e916c10c2e25284ab01ee04fc2ff830b0f863142185c5ff115648ec5c8826518b906162d388ab114a1864383413f98d24ee43f086ab0f5e2d1a07bcd151aa617fc25040dd819e129425580f7030a037409f830b0c5e33ca185c3c30b2e0ac41c390c3219e4c2c8e587d70f9e052480e9415064623041858bc4870f165c8de8ccd1a622f62158ccc11a622f3a09fcceb1ac234842ff859721ae19c43e7905317ee4c8c8ff8c3681bb061425580dd05620e1c2c5813f1a622eba09fc58b027d0d7e4a38bb305223272158c0cf01ee061406e8387078601b42d3835f2616052486787cf203a1f5c2ff84b10b160eac3e48117282a17942fb832305620ecc1cc803515ed0ece235863309f214e416b82e904ee30021d5d0cf0f9e40743eb85a70d520f0c2c583ab07321fbc57d43ab8b4e1aa45d0878916490e6619a944f0ba21c8a1afc3870b160f946988bbc861332e44c8898d05222f2a06ec185095603741f7426f994e0a445dd40dd81ee061406783a1076612ac9858149061209bc06e4309822e070c23581bd0006140206ec0dd06122f72137c003089217fc18483aa830b03dc06784ab02aa086c86c8193166e06148e9826f0cea1f3c3ba835f19fe46f4685435fa25612d45ec878916a909be12d8d611a42435c86791cb0fae12c43a6850108224dcc1af945c830b03dc06793c504b612ac59b815521b206540c9822b0672086c13785a7070e135c3eb87cf210e4074a13818506d610441d287970732071c05183b504962ecc1978252876b39d471088c907f50e66258806d19e109be07b80cf04b612ac0aa90d9032a064c231833904de071c92e85011122484c3eb878b207a223a137c4b109aa134c3cb8f3f1e0e3dec7b780db01f604ac8e590a481ef129425680cf095603dc1378399076a435a1ccc4ad0956129406780f704de0e641768400860717fc3e142ed8bfe50cc3e79053203a1dd43eb842b070e162c0b482ed24761c8c2e885d518760c0c242944f171510060b4840111c6239c61e8291171910062c5922325910f965cf878916450e6625684ab094a033c07b826f00060e82137c15504de435c0fe82f385e631545ca878916350bce8de83a905e61f3c80e90d517b201545c041fd82aa07f2137d16104de0e642ff94330f9e40741c385a71886312c2d385ff28661f3c80e8c43070e2e2c3c48b1087330bac6268b8d0f122c4a175c3870b4e162c9dc832d0fca1f8491d86ab0b9618043d78b31049608aca5a8c1684df000c0b3cc710b162f4c462938d28fa30941cc94b504e60c64115857d047645bc9f182ea81ef12ac07b816704de0ed6151812918aa2e5462283778786165c05541298bfe158c09442a398da158c660426f99d6358464a85ff064a09ac1c08b7082cf03dc25284ad22c2033c255816702aa07f41378c55237a0ea46858055182109be2ff842b05ea165c3ab82a32396433c98590c309621f5c3e785010e9a10441f2937300f20d84630861b06ae0904136889904de00320fecc6d19fe2f3ca4c86a906ae352430080551841059e6908597078635842ff842b192a2fdc19583b5186e0b64133816706ee19c48e58d950fae1f54258874d0ec21c2c8409245087a07741b381fc876b0c64a3d4289989a158c64d40f78b1612ac07b83b502d2169c14485ff05da50cc25887d70a021e2c84d4289870e0a241ef43b587420ed41f7cbbb12ce258c1488ca6876b1d5c1da8c4912020ee61488b98876b0ed4184c5ff06110ed62ff8b6c874333144d7839f936609761488bd281ef162c06784ab073e17fc07b91bd28661f5c3c583a10f862e246278d37082209721d0c5ff28661f5c3c585a70b1601b4258909b0a0103de255839f0bfe0e845dd8c590b5649242a1865905ae03dc59d43a189560e7c2ff83a118ca09945cc43a1895a12ac25280cf073e17fc8b083b507420c2618491ca874317fc1d584c504ba51fc1d043b5881a)) (q (ReplayFast.packedGroup 6 0x35941798d78809f00b425280d3031600dc25584730cba06940fc8d851a42165c1e1862117ee083c6ca8d430966013c5f9837d23d9083e1078b7083f346f417f41a5992a46f4640418b88fa13442738473150a062c8db81f883172b1c56d818b15dd04a625a8ada81a700b423e84d109ce11cc25584a5025247a48db8013064606946b880d3048e17fc42f8d2481a7333466b8cb301a613e2123c1a51ae209ac12391d32059091e4428d32834b31b463c8c55190231842ff946e8253069425284ab005a11f426881290496095c1d0847d04ae0e1c2c584730cba17fc9af8247126e329c668893307861884a19930b238a1f543e7814919c215bc3b0876704da040ca08843d08ba035c1b0837d001a469c04183e8848f0c9413585ff0702091c5ac42578b4e0c0c1d582890d52158c65c424b8496312448088fd0771092e23e85a7040a17fca1987cf203a092c1768c72849718648de86830e4508166268c690d52319a094c47d040a04a46758d611af2091e19283008253081409482a2840b32546368c7918aa32042ff86d6834b1294016847d09a2139c23981a5236e004c54281f99ae22b6c5698ab901a62b9a0d2c02d08fa129425581a503f22b2c2ff935f15122a743778ad683f305e42ff818914f248ea0d2caef05462b6c0c5d1bd15a5062654091bd14fd05e6a508aa100da2b020b1c5ff1a2d054e2ff85fd1aa9052e314860d044a1fd2097c6290c1a08949424113832614a2069c37f009d033e11181c2811f3f7495e906880cf2e641928bac80cb0cb4540402d819e037400886a119cd004626384a5095a00440168d5119061adc8db850117ca36040fc820501a63e62016c4ab094a004426386a10c4600dc8c091e90a02168c1918411005a34446a78cd717c632042cb85ff046a1572016c58b02a6058c15f90970bfe433c13287d717be1e2c0334011802212ac2568661098e1a843118037236e47a4191802d1abe324c5fa8d4119d2364c215826b0a0e3d0c0fc861f1aee023c1ba8c35020618348d68718805b131c35091b7040a1404a3f806518ae2ee40168d1a80cb00dc26386a1236e47a419191810b4604bc2808411040a51fc31186610b1a052c0328b9718c6323c11a87ab21de322c3d880678c16091a032c6610d4200dc26391b70a0251fc10291e9064646042d1812f078616340a584110c46019411a87a51a7a1eac6c4860b0ca2150c2e087b31d024092032c3c3098e1a842808411230215c48f491b70c462fc430f81790bf6180c246865117d6465c2a183e300ce0dd408980650f2606c40cb92770a59019e5e38bf117b651b4259806682f346dc5f8861f0a0e09ac1e1842b2302168c33087ad04622c020a5cbab02f2311a097c6611a0231bc5e88cc31ab60f0c2c6946a802312ac0978661098e1a8401b91b7230247a48eb85a30646004467f8ca318aa2edc68c842b0bfe09ac11a861f0abe052a008c6610b2e062421585ff0316433c00885d70fae1f54125823505f22e548ee8bee831731145d484f9041e2caa0c4cc6d19822f3c6928d5904d608d40fc861f04ae191a097c4c7025d05e601684f8829b0a4401f8520825f1a848db8501082204ba0a5c5070d7904be225836a81bb129425584ad01ba04bc0a58d8719b2360c689841916bd052e09780dd019e12ac256814b1b32347c6af8ce9029a0ca40bc8d77098a045c2358bf5267e08d468f842b143e288c6a09391096e512c3bd854d0ba2185c6c685191b26161c2a941798a3e21c20a6c4ad01ba052c0978d99192633a45fa85b5046a42420a5c14d029604bc06e84ad019e12ac0bc842b031232945dc818b06a6343426287c9022e17942fb846b06fa18a40d28d1b0a720b5c174937f1825069630b90d124561f842a187fd1312304a0c4c4ad09560374097814d02f216341e18189223e0e4425b80ab178d06265d5832f072212dc65a41799a022f4466183c30b1a02aa0a6c14b025e037425684ab19da358c69187bb17f216ac1e1862923fe30e4991872920a61abc15782c12085052e256812f01ba12ac06784a522c20c2c8908343066210ac0a58c57194a2ee41b294c70f9608d40d287e5029212c48438179038d052e25684ab094a458406e812f06160cc42159121068616340a6818907221f9425b878b18c62f1c69b84110295053665a8365188d052e444858d0786186c13594c70f961f943f1814b029a513c38a85cb0a12142c7538e291d460adc145858502660e8a198cd01198610645a6430b99da358c69187bb192e44a45fc8235078616342d587a51b2e18946a2841310ba0aba097c0dd094a12b48b080cf095605540978d871b06344c2d3830b19064f1410d833921b208ac5f28d67032a096c19786191cce3bf49cb860f0fc90c2e6c193b90fca1e2c81e8d34825f033c06e84ad095604bc6cc8d1f1abe0c2c10d8bf51aee16d41978870861710ac6cc8c9306ca3502097c0cf02aa19ac06e84a5095a4584255812f278a09e48c4821b0672436411585770476064c0ca830b0b4e0cc419d8bb91a1a0cbc1a9cce306a50cee2d383310fbe096c1e1919917b60cbc1c88f731dfa399c79b84b706764094380876a866334043548d4a8617358c69187bb18722dcc3a88d91056b18a41e3833103bd04be25684ab019e03742529161025e0ad421581550616315c5dc832d06ca) (ReplayFast.packedGroup 6 0x269368f7b017e3f440928e851d023cfc06c80c11e0e073c07d86e30dca1ba436486d5223a1b4439d875b25ee4c3c07c84290c42099c95686070d7e1e9c3d9875f012e3c64023802d08e610f41ce83db00e64cf404d86eb083e00242c782cf0e69025e9ab80a7266201dc1eb83dd209a025a060cf3f01b249b47bd80bf1fa23a1474081331f9a13447e9817d27063f3c371933904aa041407d86c908a6115c7e182670c0e0eb435f875f087a01cc10482db1f46051c060817882fb05f47e84133a4da3dec7e8813302fb05fc7b7413388e63cfc06c80bf267203ec224844f026651720bcc8bf1e3104ce98e8fc281bf3a1c0998131024a04ac7e68fa31ebe3cfc7ee80df27620b1415d83cb08c206a20b4c22d071d059e23e8cbe82c7130c0a0414d88fa004a0a0c02d09f904fe8b38224825f00b427d41298b32462c9c48244824301248b6411f8faa1d843eb874d0f1a10ac2cb85ff06ce41443e9849726e6486421e8213074a1762089c103241d03de193839b0c8d03d69f382a080af106402b40dd846a129c2e585cf0716219a06ac6632129034e0e3879b0385033e28b87c08167035418940578b4e163c11885150f6e0e241a685c306a208441d2813100ad01ae0668d0d0d46033468680cf00d6313c0598d0f273a342a035c0d3193a18a403540d3819a34344a482270c522ccc5d9822d0dc22ccc0668d0d050602cc6878cf10b66197c3328d05078a03d4683859d0a4a46e40ec406b84d202cc68780cd1a1a0ca430484ad232a01ac59940b381662a8a067d465181d033655180cf0cda0332067c0b31a1e033c627918901a6303a067c0b31a1e0cb430d8bb3166616d407b918e80e3037427d4031806201c406740e983664a12047c12101d2023a035c06b1a0d03de2ff8cf881a72a8c599903b0f9e40743eb90870df24f145d9822b0afa0cbc9cb85b5273606ec12888af1a0d033664e8bb3128634340668d0704be342a066cd0d019a32745d980f701a60b5c174937f181d03de2a18d0b270a1ecc06bd0350d5612a432340d38c1607fc0698d0f0ed22cca069c0131a15033664e8bb3046a251c4a18c4f04d644043939053210e1e2c39780cd1a1616ac2c583af04064f8429093850b860b7409880b7234903366278bb327323272059c1d301061a8419f8d0b0026004482f40838d42131c8f440678fb61cdc3eb86f9048a1bec1a6404f87fe413200fc72d003d009e0a480b2803f05a4033400d805a139c272800d003e12ac25280270cd609e40aa9189278a43942bb823b0326065412d82b506f63cfc7e48f6f1ef63efca228f06804f339c23e8473004e013c1d085ff26be50cc3ea8761254610f404180cd12ce09ba066c4730bfe50cc3ea87612546034c0668bdc81a750cc3eb90870a560f6c38e814d165d03362ff94330f9e1dd4a158bc881070f9466d404f8b4e0e54027858b0bfe46f4222943306be1f5c3e783c3203a020c3c483991649020e8de8ba108322bea027c3df0d520c22013cce70cba013c5fb8d851ac235e46908ceb064e165c86783c3238a08d41d387d71b1e175c61b87a105d216c4013404f809e020c8de82c30ac20ac2041cccd1a160ddc5ec404f99ae34443608be2804f14cc6ca401f805a1394273801f28f60bd40c98181032a096c3cb8f3f1e0e3dbc7bd812b00f2036c87c401f89560034016848308fa139426884e701a6013c0c880830282009c1b9801f210618a41a3827d03de36fc066404f88e6139c268847d090612ac25280d3009e020e8f48013064629cc5308a990b5e2aa2027c0830b16013c1d085ff0ce21f543b092a306f22a72027c0d71fbe5284027867881af06040ca84d7009e05f47c18f4f1ee23c340368578809f1f3c80e87d50ec252842ff92a3009e0e4a041c3470ede2bbc0418fea81a719b406b8193276247ec942853b01a5035e3b182e904e218a438692030c22034c3338347250a044c299811e81a70ba4138860d0c5204bc112834705a2075c8c0408382522b4a027d1bd0c32296c391833515250036016847d0cba034c0278013094a05e4255813f01ee059c016847308fa034c0278013094a05e427384d10902120c255813f01ee058c33585ff26be003468790cf0faa1d8421e844106ce35bc30580832822088c0138025036a189414e8d75040e096c29840839a1e433c3eb908713a617fc0aa81c503860c8c0518bdd04ca093c0fb8184801b00b423e804f002611cc26880d3094a05e427384ab027e4d7c2ff84e501ee058c0aa858b0cd60bd432e8621088a50cc3eb87d50f9e1d843b3877504da10f4220946328560614081941108ba43cc06b81b506aa096c7ea8f6f1f923a042dd8485001a020c3d0418582aa0bd40e281c319ee028c19185ff28661f5c843844526160d8406d800d01064d9c5e4416398e231642ff935f219e1f543b0843d173214ac1ed871d163d03de00980f6827f062409f830305d504fe0c28163027d06262d382050bfe50cc3e7901d030a509c6278b8f0f122c520bcc4a5005a11f4027801301a611cc32e8189095605e456f8aad15ae2b2c98591c5219e10ac2ff814915ca1f548fa870b14ee0b64133921d051a4f345754179860605e20c4c4ab1512169c0c48204809f034c01684a5031600dc255804f1a9e07f46b0404f81a600b4252818b08fa00dc0aa84ab009e)))) (q (q (q (ReplayFast.packedGroup 6 0x2c2e6401d8016164a00dc00b005500660058074802b169c063400b8032005400d800b003a074c40c401d808e0124048400b8016005400c801b003a273c4c9804b008e012425884e1103213040e089bd064625c42d9929c8037002c02984f109be048200cc00b0032012c00d84b9001600bc9e8804c805f012c00d8049002a011c02881c30c32002c02c805f084a4b44351802e80a3012c00d84b9001613cc27b804d809a01248068f692005006e00a801b028a011c02481c31011006e005801989be1364269801a802f02240cc4015802a005c2608018802f00540a4804b002e20740aa84c512f2247c4de8329206e018200bc00b002a136426984df09620524025805b00b2017402f805102da19ac00d88191012122c3578017241a1bdc4184017809a01241598323065a005c3ff40518016005426984df03720554262804b00a2012c1948fe8803312c40a4804b02c220041948019220a1fa4a44882880331edc3fb4015801601340248015039a05bc0ba801900da069c279846b09ee006c40c406d809a011c02480c11e8a3f9c7b28fe31e3601dc05a80d90246115420586d90151006602582a702aa1a1c197801880a3243c671891a802b012c00a82a7002a012c3438051103a05842528347009a011c7f38fe31e36102c4044051802a01340248051264e2062028c04b0c3210b4a258808802b012c026804927ae055c0aa8323002a241c48f846b12361864216944b121d00560ab814927ae0c8c028801d220a1f6c025804d009201b4993801480db27ac26b89e2802b512400a401d803a002a028d3d706460144030c7b710a90146029804b0016013402484f108d601443db885080a318643dc4015802a273a025c04b00a5009e25280de803b016402f91370849006e02680491059002e005805280230cfc008401991520ca44404017802e007410f809a80170064013804b0962136c351800b144a006c4f184c11051006e87f87e10cde2692005c00b0962006c4f58987135a10ac94390fe80371304418400b8b1612c487f87e50f1616b42df84b121fe1f84355812b0a8a150c25890ff0fc21aac934804d0092002c02882b3097a32fc16b8061003601b446140619312162c0308c0911d101862ff84cf23162152028c99324162142005c5450a8643fc3f086ab24d21f943aa837f00c2006c4c490ff0fca1e648ec837f0fc21aac3f18051001623a41568c0880a317fc028918b1081006e00d805d118e22cc305859f279d012e350811a804f009c00c84b10d421a8c4c5897f009a012c312853f0a86260c4c38887065e4e148539488804f006406686a3142e28442c584b1004e267a066c01909b612c40664133a6421ec44df40cd8c56013402586a30c4a150429f85a30a86153c325811b019a04cc09c889b10fa236c41b4139865e438c3f2878b270a23d44ff861b0bfa463c4314133944a281c47d832d0b12186c09640cd809a012c02482cb05a20c8c2fb827104f2438c23787e50fc21e2c81a86ab019a24c4451932311a9033606689c912520c6c46740cda70a49a443a402f906220448d7881c804f133c4ef84c11049002e02c804d008e012402e826300163d6a00cc6a10d4604e40138019009a01240999327009a011c4ea90c5019a12ac01741338d4604e40138019023612cc1e28047009246f485887e110221ddc0e992cd0385009e00c83c5008e01245198133139e20c451281d3004e070a09cc6a3027227ac0a3883082731a8c00c804d008e012409c89f3103a074c0e1814902aa247c0a593271379052e25c9032828f011c02481d328b104e60268047094a00ba099c04d00924c9a00cc019002e006c00e898b130e04cc4bc8139130105160e98808827325b409c89710c3217fc2d3858b2956243c87588490646463a09cd43f101104ce026898b009204cc9938970826746f44b6412b8f5e212208dc0031369041e2d987ee81f7046c1ad40f98c461a7490b40f5885e19a431381de805f00bc79240f38e9644041724011a0be074c00840e78c1a09d40d440e58462124417d40df897e126c24c857b0bd64a7a06dc619185103067c081711e1102de39387e52471029e2d3858f04624c8428a87b110fd02563069191012a0c6417391890cd6052c1748319240619ac14b80e523f618a4173860d04f246442b28577047a089429382d106b2154c251409b8c66240c10c40978df203d202bc5a70652015c952407f85c20b8ca1d407984b60022039c0e70271014e02c805d04c200267e8800924d63dea004c00904523dba004c805095601cc00480df095a014c7e74073817602dc78392411e31014e02981451e0d014e0e786e30dbe036c14180f302920734049807900e6065a004c4ad00123d7c02981af1ede200c79f812b01b63eac0ca8f07017601e47e781cf05060ae2039c14f05ea0c82029c8031e3208a47b780b7039a12ac79f807f0256073c37186c9246a014c7e484050f0a3f4c99f84d128b9014e0048f5f009213940164009a4da3f440048fc909ca3f342698fd3089a3dec09280731e7e03643b286d50dc6073c029810680e705ec0c882d31edd00260048fd103223c1c004926d1ef602fc0928fd1039e1b8c37286d5223a025c99e80991f7e0f4c99f8fc301363f4c12a807281373f440bd84d11ede209c7e640979fa201e4039c17b1edd) (ReplayFast.packedGroup 6 0x186c196812d0b4e4ee43f2878b23820e943f487370fc61c5437c939d247601ec23d8c0906a2173c119822f05be0b7405f82b70d6a4474376809903a90016002825b00f204ac7d440058b4e001404180bd034a4e749e58c2d063a301205ec013017a020c00285a7140228141908ae303de086c38386191ad902f6002832f17d60cbc19481fc81070c7c0418197017a4ee2041c1810c1a00140ff85a70106042c66f81330e62150c102834c83030014194831919bd020e041821b021700142d380bd0e0e186418f8d6c817b1fa439b87e1206a1f943c586f9000a0c7c18c8a0500ae337a041c00501062b8a002c1ff0b1e169c002810b050601ec05e80b1257e04a41d2821303024fc486990df0a9604c43cf871f05c902f600285ff158501ee2c785a70cbe236c60493b90c360cb416f87e50fc646ac37c878b0e2a172c2e7847b2792470415b80bd0c1e01ec20186c482170014537860102160b5c0c093f08217042c2d3800514de180495f854324d21f3c80e816714ba5244567410b8b4e001453786010162104493487cf203a01e452e864107ce52540e684b10245001633681ff035e0c8433581550406069413c833900f204ac0e986290216207ca1987d70df24f240498199210604041b486430009080e9dc87e10d56135a0d7c60d040606bc0cb88db1812150c102c2d702cd080e18c87f30b1e169c664861910ae46d425c8cae835f09c430687f30b1e086c0d78cd3197a367465741ff845a08c4003822d04560c645bf939d034a4f1452e41fd863a001a041c687063a0b1c54a8083154e106457241fba72e001a0fcc543026507de5638a8f083228fa0f9c329065e001a0f8c0030d422b2a0f7c5a70fca1fa43c58737238250c44df405fa56212f402f81ae83cf04cc99084190e624a6c3d88351069a0f148dd91c0802b186425c801483af52d41a441d583ce090a0e5d39714c10706889868c83772b7414f8af083730c8c87540ed843a01ca02fc5f704f603b402f4073a87e3e7c25284bd25524ac40399073077e41820dac19b0fd606720d9c6a121ad06be319820a8357000c03840918122126a0c8c6f1032106a630682930351038607081f0834f087409c41a599122a0c0d28197098e32320d2c197191a1a840a6800982420754938800883471a840a6801123d1020e2d08082832f31ac0d18c8b0bfe065c3e7884e834744dc37b8c530ff631020cbd01d1506065c1978b92832f169c383861918ea50fc63f8a9718bd06061978a5c829f11f40c040a78cd6029c139831520e2053c0ed815d008d065617880ff07e5064e1fa84ed07f106464f78a9c831705540ce418980d633d46918c571772110c68d408f8272023a0c2c619085a46c43e786750ab615848cc418183a61314090417f8cc61f620bec61b23c505ee312853882f317ac30e41198cd604620bac199053206720b8c0bf072e49f20b6c13d03e604720b2c0bf039d01ce0d1807282c7077444b415b88fa048a078c0f10237000c03c40f181e2309207cc0131ac503c65a780131ac640ec3eb86f927362f4a061c1cb038a030c05640af8c361cca003c0071756004e3518078800f2944003801317422e745d690b10fc21aac5cf91bd219e2e8ca058b9a80272e745288007175a2ea42c5943f174612dc2678b9e800f2e745cf8ba9029a02bc3e787750d42004c5d1862322ae50ac2588ba114a213a48db811b0356001c88d40af975202bc5bb869f0cf22eaa057cba9029a004c5d183c50c0e49a45d59137015e03e45cd802d0a86104c0fd80f11749004e0ad8a5100262ea20adc6a10991053e15e859a827309c430693b1044a0b1483440a78c660962041c4af014d01c612d800900e21a8c6804071976233fc09c8c0d24d21f6c39b87cf203a1f5c3c5858b0106340c1978d37272e52541a884110c3212c40e6806b08fa01c209cc0831a0604e464d814f189a4624550414f954233fc0418d0327721f9437c80831a0604e464d8cff03a652d418c8155001a2cc4115851d0339020e5508cff029e004e00986a10022020a0a7caa101061a8423e801082970c6403a41478c1a09cc01794b48283186404341338b4e04ca09cccff0b1634c45d84125846204a204bc55703d64962033cd4f012e019c15f8d50812f019c65d81411aa62d1c6a7841919f616840a08d5300ce32ec0538067197610642578cfa80cf019c09283d880cf35445e68b471a9e16641168125028e1a846a9832f0272307413980672866172404b939682734e7409c8c68828f51ec092cbcd028a354c2da831d0632354460e8b47263e31a40928ac0828b096c350800882831a7403c413995822d1c092d03b0f9e407482985691976086c1da4109824a448c084412f88fa04f4110412b89aa13ac27784e70245025e80c87e505ae025a073c00511b1002e00580e6812b002c04a4123801604ba090c00b028101c600580708237002c0b1402d801600b2006c00b0019037e005855081b3002c32d40cd8016210a037c00b00dd031e00585588183002c32240b580164f1a04dc00b07910246005843480ef002c0b2407580161d1a036c00b0e810186005836e80bf002c389405d8016132a02ac00b00a9016e005870880b3002c17b405380161c0a028c00b08410136005815a8097002c3524049801619f2023c00b0c6100be00585e08057)) (q (ReplayFast.packedGroup 6 0xcd42da868a80eb16e411b864b27c5011630580448013328c03881af0012329c03a806b0bfe326468b90b080eb32640d785ff0012329ca1987cf0eea4e4464f943f151500462ff80708013328c3508c99029a06bc0048c9f0b1601c41dd806b1516004421f4009829a12fc004405f80be01ca026c669283e50240ab85e50bd610dc0e28081077e0472024c8b500f100fe41e805a803b00fc425400b83ae47ca000c01d00020bbc178864d005a002c260806f09f6008402880890047055c0ba400b8046193431c8001003a0ba401686a105de0bc403a8051009200b426f939f0d4219a4026814b00420d1453c800b0762028403881f70189012614c814b009101d600082e90c9a0074091802d0d42052c53c84b105ae0314a1b8be88047193431c8001003a00b407682ef26ea426409184c10cd210cc0118299035212540cc406f898201da024c34514f23e9200ec00109de052c00e82ef03a60ba43508a7919423ec200ec4ef0002074c174814b0681000603a8001019200742fb8049060e0ce40dd8143035a01bc0c68076837704ac03a80c90002007402483390e1e055c21784370a6e06ec260849a849b19748f341c9819e08940cd817f0886065a0ddc3d10926072200ec0c90cd2000403a824d060a055c095801c8027004c0dd418980260622167c01310d90b2e00987ba8593004c3ef42c58026511a161c01322d50b06009910e857f004c41742bd802620aa15dc01311a10ae6009889c856f004c4f442b580262792159c01311410ac600988f6855f004c4b042ad802626aa155c013188d0a9e0098c828547004c63d42a180262f9214fc01317e10a760098b828527004c56a428d80262f6a145c01313990a260098cb48503004c55d427d8026298a13bc013150d09d60098cce84df004c497426d802624aa132c01315b9098e0098cd884c3004c61a425f80262b2212cc01317a1095e0098b9684ab004c631425180262a6a127c01315d1092e0098bf88493004c6bb42478026324a119c0131b1908be0098d408453004c5fa422780263662112c01316e5088e00988688443004c432421f802633a210ec0131a6908660098d828427004c6c9421180260c82107c01317f9082e0098a74840f004c614420580262c2a101c01319e907fe0098d1e83fb004c5dc41db8026344a0eac01318ad06de0098c12835f004c65241a58026346a0d0c0131671067e0098b00833b004c5af419b80262d5a0cbc013168506460098a4a8303004c596417f80262daa0bbc01316dd05a60098bea827f004c637413d8026357a09dc0131a9504e60098c22825b004c5a641198026330a085c0131a4d03be00989a68193004c19080748003004c03a8001064102867f28fe108763d12037c371266e076a000c6690c8601bc000813b085e0462037c161002601bc52b8a630bfe1a840098a6514c604ac5308f9f003a10342c58a5906462232037c01305ea0b5c35080c51f3e0cbc037830d22e609dc0778a6880df0cbc2da8be8803b007413f806f062e0f3c1e88281003501d635086430c7219a4073812b00ea067c0cd80c909c6126c9d483d1014101d6095807502ae0d1c0c88fd880eb04ac03a40e1868e41ba06dc01315d9008e0ce81a100460382067c0cf1635009e3508157004d033e57a80790026042c5878b1d0d422c7c0678b1700e62c5430c93970fc21aac934806d1609033e0098b1d01b62c1406784b71621036e0858b0f01b628da085c013163a20ec41f829081b7004c58e86a1163e055402a8b13237a2c52067c601065e133205ec4310bca11ac9bc8cbe817318cc164846c8153004c5784045909a4332020c0450082117a043c005058d020609e8222808710a4301817e807b18a4334860d043a04fc942403b8026001405c803b015200f201dc32f0b4e1c1c04387e500861be401d80808153001405e85a70baa18640548cb50a2a1b2c07b40a9800a02f40544081817a0cbc2c785a70e0e04b442990190fca15242a381310df21e2c124888b238100f6040800506c6169c01e8c8f273a4f2c618831909f100f631280bd065e14142c785a70cbe318c9ce93b90c364f2c6048c1b0fca1f8c0968087196a0aac10086f9084e033c01e40b9800a02f428285a70cbe02643f28c430026318c00280bd08320cbc32f85a70a0a02643f287230c32004c65a80a99a5e02f406d4099845a1be430782488103004c00280bd0b1e169c0858099010234dc3d8901d0151020600280bd02160264197858f010204b430d8c628103001405e810b013201e40958005017a096c1b1832f0b4e02043f280a99886318a040c547045a169c32f908727f64d9c05c808101521b3436787390eba31f41e983c107aa0e0c7e081b71f71042e05e822d065e169c099932108321cc42a387b1112a0d3435c91c0817b08b419785050b1e169c32f80bd1a6e1ecc3d89025203a1bfca44840926cd02f6116832f0a0a163c2d3865f017a1f94a4483fd080a409438085ec817b08b48438859293d026603c862904b600141b1832f0b1e169c65a8d3d0cd609e406d80991a5e186438387e50df205a405e939b0afa19342418c1b212604e416840db855201e4343812b045a0cbc2d3865f08fa086c05e87e5291206ec0bb88bd20a902f637c878b273626fc91f8c1a813307d4835808723f64d7406d40838b1e) (ReplayFast.packedGroup 6 0x134610860104b601e40d9903b0e3a04a425b87d71cfa08fa026c0430b32009c018862701ba051c660402780e600c46a4804301b2009c17a830d016a00c402683b71ac2525c19681870fc21bf435591591aaa2f3c0188d25008602d42218d59015e058c5a54027809a036c06c80b50062010c0ab8cc1004e12946b0809102a64dba06dc0b50062010c6608c21064a0e9c5e740738062019c05a82a900e502d605a80d98062019a05ac03118da02d401881451ac102d60188b4b0086013402c8cc1020e3492026cac7006303640a28031008617fc08d804d0ce21f3c80e80db094a038ca058059016a18648589397178902d60218d2d00d6333405a8bd881b7010c2ff86710f9e407406d80e916ba34cc6b281070436335a074c0430bfe19c43e78d9d1a5a086c65980771789036e02191bd216234ca026c04301b20134a058b36809b010c2cc811b16ba010c2cc862f168100c60e980db0cd21294260815701c6502ca0f804d0bca109c2f5832301d2000c090803109fd03a602185ff24021f3c80e93c10086186485890ed04823184135830c81b7010c06d80e9192a18bc63040e98086036c0748bf70c5e2f12074c0430236186c854939681b7010c2ff8d8519022d74021861b065a463c2da8be281b305140218aef0052480456987cf0c3240740e540af8c16153c92c828f0ae24df2052c6270402015421394848087036c07480a5043203cc3508115044e08a490287e10eee02bc021813d08561f943aa85b508fa04ac26281d309f6104411783c5091e103c0a480a301a502be07986a1022a03a41138229240a1f8c38a804308fa189c08782470c36036c26280af028e0554130811301b102be07986a1044e043c12380af0451043e021821b01b503ce021814f01b503a60528219045e12dc07940a581b650fc021c0a5029209241178145044e12e4021863f0431010e02181610149010e11780a50292092410f80db021e086425983c525961de43bf86af220a1f9c09a82270086098499182288087010c123833f014a09240df8179042603a493941358c3216cc1948690821f055c052c0a501e7051411340a5845208bc09a821f021e16cc12484b90c321a443f2908702ee17b405282350c321a443f0903505f6176c38287e90e6e1f8c3b3889503820d3c0e7820d0e3603ca09ac5b3049212e430c810f0d221f8c09a80db0cbe010c123833904f209fc12d8e670c52499492182d504c204f40f690830852181c7c382851e6d04d60fa824909721864114870502ed01d626081348087092402180db02a2089c19e822f05520554615827f04c2099c16c822904b61c5c1958f9b042628ac03a4151849218840a88219096a08a419b85b50d221f94843865f055205dc382889f03ea084c11783c5293e08cc8d393e90a9e4c742b88694815f0c64057826082a3197c02182f501b60924310830d098208e411481ff0b6a52e40bb825b045e1f941168e7d2165010e0b981ff02a2092406d82270306087c199862102fa09840218219217604f2021c333094a055c048813d045e08cc90d80430fc5060e25c822e82fb0ccc3ce8621066605f43f0417382a2087c11380db04921884a058219096a05ca0bec465027905ce199868d0fc240d48a0817682a3036c117821f0492131c35091b704523d0c109413582ae071a016c47d0059047e197827c821b04340e24115844e043e19782288153051405440fb830a0642068c599024a40a42e7867f0de502d62cb885d0ced027e0a28abd0dce051455e8281157200a4558861901a22aba014c02900e602d407d8a7d065a2abc04f8a9681f700a403980b50d0e480431787cf14f61dd480e8385065a0ea430d8707151a29a42b3949d27b102d65408067156617fc0be8a42813f29f4196880f10162b1c0f78182805300a404f80b50c5e2ada05ac02908fa18bc05a8ab90a9e21344c482d714d211dc52a409f805218bc30b8aaf24021f3c80e809e816b00a405a862f156902d6014919f22b21f6c39b87d70f1616442918449100e2abc52a811f065e2ae49c28d3706a20d342a386b8813f4e5c8208a54805300a403385ff016a027c09a4029a552085c99f8f9f021e03b4841811508fa10bc33480b5026a12c4319805b094a52bc014827b10464ac40a481510d663d340b9829501f6056a0a8ca8f275a2b0a09ac135255203b425e84a525623e7c10b847d0292420c99f90330e7a2a3a09ac067026a17fc2668ada816b02d496e80670bfe2b6ca4d84cc816b4b7403385ff013f12c452d832f0b6a2b6ca1987db01621cdc23e841106a20734091402b83a607a40f5802b0b3e027c05a8151033102462608091283d064e0a2816f82de01e20c3c7db0fd240e20c2c183028a29320c1c1851476060c52190c51479060e0c28a3b0b2e060c25292dd01da4ac402f8a39146a05242fd832907ed061651e8183255218bc5214183948228f42d9818314861864524858b147e17fc8da94ab25f212c40dc8a38830746f451f4175819e0cac1968b0282df000c5a7415982b24e1a05ac423013e02d204ac66b052e0ba490183ed02de060c8c8809500aa15dc2c184390325057e0c38678829b19a417381a68287131c0d140c98822056a062c32d04ae086c13e40998b560262021c5050085028625a8184811316d403b815f0f9e17243394077846a))) (q (q (ReplayFast.packedGroup 6 0x3ea200ac0031989002e0008145002a169c1918079025600740e9802b000a09cc19c94b5063200c40aa806d008608ac2bb857d0b0608ec11e818b023a45bc01a84b109be136c34787e50fc2421c3c587770ed6002c16485c315c20b142a193e3031240f4821821c8017006c08e81d307a607441f8806101be0db403180cb058600e40e482cf0032030457083a511720824093800a806b05540e990f4805700040a2800f002a0074191818104da09bc00382750c3200a60f79396804b12d4131401d898a11f43138147068609c41748117119a02f405c400f8026003c00ac03700f1003e00780130646000400a801d0b4e08c42c781e6803b169c118858f06460ad415b93210266106428a924f0e620d441a686f30f6202ec09880570b86100c39383a505421d6442d841c802b169c118858f098212940ab849b077a4942007c013028a0004112800f033a1304076940903360b240d0819708260052007c01d019e004c00082e9033e08d40a28271044a0c8c014802500c60b1c01581f5001e1c0484380ab016e40d42429420805707940cd87cd078a065a012c1450026067c1128323004a1e5485090350fc6191c2ea87228053169c16481a107864942012c00103a6004c03c8629033e08d40a2812b04e208942d383230b3e025c03b873103c21ec41a8834d004a00a404e83cd033203fc02840258b3e0ba43148271004a044407e82d10e1a00ac02240298262088c1108053019a150c0bf85c50c2e14d40b894a6803b051417a82a90685004e0a2801302de05140098079064603942e781250066000c1cf40138b4e0c8c01a858b0002074c00985ff0b4e00d42c58d31099a46ac25886190162032457d40139a622be2005c3ff0039000601380130016013c0008029007a162ca1987d70f9e1e2c80e829b00962ca452c404b807a00042c594330fae1e2c14d8090807b000401e804b065e017c30087830c32017202fc04b065e002c527404b807a002c000804b099900f6005805f007a01d4032861914d901d6000858b0c0249a497c87d70fb618643c58737102e204c52c8d3708ee0d441d2807e80cb169c000858b001600f48d585ff14d500f61978090801700f40058065028a2a72032c03d0016000403280291521019603287cf203a00f430c81fa80cb000401e9201151d002e000831928f607c4005802700f619ac018808f00ea019c56685ff0c324be4191928500c901d6000831928f6009c0f8800b0b1601ec03a86750cd600c404785a70002162c3eb87cf0f1640748a393b914fe02547b18a591efe042405f8d3680f7052c03ac075031a13bca3d4075801a000202fc029000101760148a58809f0004025c5ff071900f607d8001004e1fcc009c1f100f1002e000802903e1000602582f50002084402580130cd2002c0548191009e00f4942812f131207e4013400180960bd4009800b0c520514000820b05d205340704001809602a4000832900b90006009800128f5017602782830096004c00580a900ba4b1c921825f21061774143829301ea41e202ed47b0bce012c00980a90256017c149888304bd013e02582f5028a0d1a025c251004e0644005827900260afc15e80a904fa0cbc01d80f50526027c0f790b08027009c054811f009e06442c780a90b4e012c0a2827d045a00ec23e9027049e213400982d717d1013e13283c5013d012e05482650526338c04f400b804e05140c880a90b4e09dc30d832d0e461f943c591c10b1e421c32f834904fa096c04f85ed1cce013a002c1450016096c002804b0496031403c812b1f61012e002821b028a009c0258b0302ea036c067404b801602140138005043601e403985a7098a002c02e81d30106056c45d84110fd90016025800500ab01cc03c404b828a092c0cf8005051a002c013858f02d60a84a1380850fca0a7437c878b273a26fc12b8543278a08ac2bb824522e2077492c8168800b009c2d3858b00aa012c5be8afb0c0249a49ce92bf0fae2e3c2a186f9278a08ac2bb824522e2077492c80048097015402586010bfe2dea025c0270c32002c0aa827f0096162c2d388b723690156042800b80ea051419c8323004e02d418c805528f604ac063800b0456035403d80dba47617fc57c4055828a01d419180270672095c96487e10eee1f943c580b5063209cc03c819f025626fc06385430542055400581d300aa010c93f82590afa08f4146916f0e9e4f8c0fe829f00a64aac0b440b580ea0ce4191802703a602d415982b904ae067c06cc1ef259102d62d380b501b221ec43b8b7503de1804391948926da1864258841102b62e3a06cd2c9273a21bc43981ee816b2bcc32b80ce810702d41e980d5247618042fe808315e5035643d8877019e2e440f78a97171502d605a8b91171243145c540b5a4764b2430087e10d362de203ac14506720c8c03a831900e651ea03ac24b17322c0c03a8b848123024405a802904f902d60a28a64812305145328a590972027a03ac6010d6101ce35088a6809b074c03a40438632056201bc6a1059500c618c8194804f009c0188d24804f009c0188b4a804f009c0188bce804f009c1e280310b6e01346a48ac70966010c2cc803104b601cc6b081b3098e339c01b8e7d18da035466040738c321664197918f0b9622e2026c031158e08b42db8027078a00c4021865d098a) (ReplayFast.packedGroup 6 0x2400185a723821ec480e8017000a0b04a4a40118822169c8e087b1203a4ee499086ff0f661bd42c7865f00220c8ca4487070ba2001c11682530f46102412a821b051100460e9861300220aac0aa802104fe04340e3820f02020664049924107d6090c04d81e3010d004e03c84df002e00240018005033a004c25b81968027004c0cd8017033a10ac20881d3003200540cb40198baa186c067821b0302022c0cf4015878a169c34487e50fc61f843aa87150eee103c24780a30292070c0e38103022e0c8c00580cf241e0812009c017033a18640c78196801f09bc13681ef0301002600480050272042c0a180f9002604ec00b80670b52451c15680ef001d004e0098119028a03e410d939d027d004e2d48269002603e412c87f9059a03dc39f813e802709a400b8067096e022c12c400f825a003600f81ee801300140858005025a00ac01081190462163c1e2929b004603e2002c017000a0064a1987cf203a00340108009001e019c0f98a96801f0014004858b1b3a01e40958005003250cc3e7901d001242c40068021002e162c0078013002200a46634013a7720ecc3f980ce80130064a1987d70f1600142d48143002e162c02480130006133c258819326da40f4208800903a61142009c017028601240068021000a162c66280dd17a500360098143002e0124016800d000a0064a1987cf0eea26cc00a90db1a9a086c12e8cc4805b004c08d400d8286004c00b8049003200142d4858b005a000c26784b103a6003427f8411016100b600c94330faa1c2c0098143184a31c492281dd002e03c46ab80050b52074c30580af1aba0934213922d1a9a131400d862708fa11a420882a5051d005622289ae80270064a1987cf203a1f5c3c58005002e162c9dc90b10026007c2668a9709622e44639847d03a60052009d4330fb61cdc3e79053203a1f5c3c590870b52162c00f91ab099a434c54b85d50c2a12c401882f51a62004c01788b70292074c016847d0f92045c23c85e50be217dc993819901ce05ea018c5a90b16001c9c28d37287a0d441a68415082e101410a813126ce4d3411593c5123900660a185ff0c0200c400c8c03184a1fcc583403180420bd40028031078a18042ff85cb0b92050c2c58c25160e12dc45c8006806317fc015c01700cd00a66988bd4800b005c0a180050092074c2c58bc1003e34c40148cad0822008400d8c190c0200aa00ac0151a6d00be5f08d3109f1007e00f81f2805750cc3ed87370fae1e2c2d3858b2356133430c84bb17aa1e0469b83510dc60d340988164802b1044091401386520bf2002c1d3002619ac0aa800500f204ac00a832f0052104400d825b014204dc7d88f6d1ef212c419c80bf2672048c0b68f5c802b050c44740138026015400985ab00f2064c00a80d7064e03443808033287a0a4200ac1430029004e0e9858b03e6004c69880290822006c590890d121232ac0f794268027074c0f9800d04b6001c0098fb08053169c2c58d3701621ec42e49406800f00140034021801e0212008c1d3022e0c3a004c009035601e2004c02700020024008801f865e0012008c0710022000400f85ff0052005c0104029803e17fc00484b5096e01ac91d821b18950086004801f24764be46288619043601aa008c15f003d002600080110012007c34381d3004201ac08b84c500e217fc013800d02b64c9c2d3858b061e06f419180d30292522ca554021802e002400f8071237a02245da40118012007c01080cf00224dba010c00900420ccc00f826b21d201c2010c01f0b3200246988b88803f00040d0801703b607f40108009003e01ac25a8619055e15543f287e10fd21be43c590350e6e015c0134021803e01ac30c802103aa09e400080170672076c0fe81a1096a1c140fa92572485007e0fe801f036e00840ea8001022e131410d800926fe0c4416b861708fa4c9c0d292290bbe05ea00fc02103aa09c4013803103fa007c0048335046a1cc41a68001001e1ab200fc1fd04e21834319868704360c64100802f014e007c02381e900760682010c2a90c360cb4015806b0042076c018800103a6080c25b8029288500c62d982028057000400b81db096a074c154832d0c36080c2d99443005201ac3f0877721b6080a014c7e30e2a1f943aa81d5065a186c23e8029036e483c0818203078a00ac26280008057048c435846a80531f8410190350eee07541e280a5001245040d040238286009a00fc15d047a02ca00bc4c1003e005c010d43f0001005e02d8021094a005c00081570186070c97f80ad033201a4014803e802f000433484a502ae126c2ba857b002e013493c808d25fe008c1a540178002507c2f58669002e129427d85e5010201640ab802b005206d2015c0290421005e252800100de008492e804d000206c4968806f0042005c8418029801e009a00fc1d3000100760e28000803713140ad4019801e096c00c807902563ec4194832700e500660038079001e000400c801f002a244461e8b23122a036200cd28524ca045c00a8b2303ea050465c400f8c1a0c8c0a2800f001600641a1800700f20ba400e801512222c8c48a801b0b9200a200ec0150bfe0ba4306801b8b56162c32e832325f21334a1985d10c321f5c3ed90870f161cdc57085c30a86059c59283510e3a02649999486803301e4095825b0632)) (q (ReplayFast.packedGroup 4 0x2403c8003003e01e400280090006001c0068021040a4e74067400d80f204ac19c9438800f01e40e980110036005c0048003000a003415486290026003c335815500420ce413c93c5000e007c12d8f731ed615dc01d8faf017e04140ec81df1eae03ac21c40138b1e169c19493210a2a08c420c872f0f6249441a68351238201f409880bf0d85003e00480790006169c002801703a6004400d8019003e003a006c07903a6004400d80170012000c00280130fca1f8c3f087e90df21e2c3b390350e6e0054258801d0852186402087e50df211ec006401d85160a8c02b939d04ea00841034015800a01e40048003002e074c008801b00261fa439b87e1206a1f943c586f90246190431b801d0516015c00a82750cd6020200ec0790022074c09186370c8211cc00280090006005c00d80130fd21cdc3f090350fc61d9c3f2878b0df210a430c946300ae0054081808108b619ac0124015800a01e40048003002e074c008801b00261fa439b87e50f161be43f0903500ae0054196939d001e008415d81ee802b1fa439b87e50f161be43f0903500ae0ac41558155003a0c8c0f740138b4e4ee4011401180f20024001812b000a137c00980110029008e15391470545005600480030b4e10448e087b126420054003401984c6451c13a40158822) (ReplayFast.packedGroup 1 0x9c0008005000e01e40e980110036066c0048003001a0604441820500160ca40959438801b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27342 : (runProg 6 (evenMask 217) (s27342,get4 s27342 0) p27342).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4191 := (m.poolC true [22, 25] [2] 0 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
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
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4523 := (m.poolC true [38, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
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
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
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
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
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
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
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
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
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
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h15 h24 h30 h32 h46 h64 h78 h86 h87 h96 h103 h106 h112 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s27342 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4068 u15 15),(R (R Z7829 u46 46) u64 64),(R u1 Z4 1)⟩,⟨(R Z966 u87 87),Z4685,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1982,(R Z5329 u103 103),Z1982,Z1982⟩,⟨(R u57 Z2953 57),Z6210,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u1 Z188 1),(R Z4200 u87 87),(R u1 Z188 1),(R u1 Z188 1)⟩,⟨(R u121 Z1280 121),(R Z4958 u15 15),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u124 (R u112 Z2285 112) 124),(R Z5484 u120 120),(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,⟨Z3206,(R (R Z6489 u24 24) u64 64),Z3206,Z3206⟩⟩,⟨⟨(R Z490 u106 106),Z4367,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1472 u30 30),(R (R Z5071 u86 86) u87 87),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u112 Z2505 112),(R Z5670 u106 106),(R u112 Z2505 112),(R u112 Z2505 112)⟩,⟨Z3538,(R Z6823 u24 24),Z3538,Z3538⟩⟩,⟨⟨(R u78 Z688 78),(R (R Z4538 u103 103) u120 120),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1787,(R (R Z5204 u87 87) u120 120),Z1787,Z1787⟩,⟨(R u117 Z2748 117),Z5830,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3750,(R Z7457 u46 46),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4101 u15 15),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1010 68),(R Z4714 u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u112 Z2067 112),(R (R Z5378 u106 106) u120 120),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z3015 57),(R Z6301 u24 24),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4247 u87 87),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1336,(R (R Z4992 u15 15) u106 106),Z1336,Z1336⟩,⟨(R u112 Z2376 112),Z5527,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u124 (R u112 Z3296 112) 124),(R (R Z6566 u30 30) u64 64),(R u124 (R u112 Z3296 112) 124),(R u124 (R u112 Z3296 112) 124)⟩⟩,⟨⟨Z545,Z4397,Z545,Z545⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z5104 u86 86) u103 103),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2584,(R Z5704 u120 120),Z2584,Z2584⟩,⟨Z3589,(R Z7023 u46 46),Z3589,Z3589⟩⟩,⟨⟨(R u78 Z704 78),(R (R Z4573 u106 106) u120 120),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u4 Z1834 4),(R Z5226 u87 87),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2787 117),Z5966,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3800,(R Z7641 u24 24),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4132 u86 86),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1095,(R (R Z4912 u15 15) u86 86),Z1095,Z1095⟩,⟨(R Z2159 u46 46),Z5425,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u124 Z3090 124),(R Z6362 u30 30),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u68 Z361 68),Z4282,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1374,(R (R Z5013 u15 15) u106 106),Z1374,Z1374⟩,⟨(R u112 Z2431 112),(R (R Z5547 u106 106) u120 120),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3372,Z6642,Z3372,Z3372⟩⟩,⟨⟨(R u68 Z587 68),(R Z4475 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1600 u87 87) u96 96),(R (R (R Z5144 u86 86) u103 103) u120 120),(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨Z2665,(R (R Z5748 u103 103) u120 120),Z2665,Z2665⟩,⟨Z3642,(R Z7128 u30 30),Z3642,Z3642⟩⟩,⟨⟨Z752,Z4600,Z752,Z752⟩,⟨(R u53 Z1877 53),(R (R Z5260 u87 87) u103 103),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R Z2882 u24 24),Z6030,(R Z2882 u24 24),(R Z2882 u24 24)⟩,⟨Z3837,(R (R Z7669 u24 24) u46 46),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4174 u86 86) u120 120),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R (R (R Z1233 u87 87) u96 96) u120 120),(R (R (R Z4933 u15 15) u87 87) u120 120),(R (R (R Z1233 u87 87) u96 96) u120 120),(R (R (R Z1233 u87 87) u96 96) u120 120)⟩,⟨Z2219,(R (R Z5460 u103 103) u120 120),Z2219,Z2219⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6450 u24 24),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4326 u103 103),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 Z1405 32),(R Z5042 u15 15),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u112 Z2489 112),Z5576,(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3446,Z6702,Z3446,Z3446⟩⟩,⟨⟨(R u78 Z635 78),Z4507,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1717,(R Z5171 u86 86),Z1717,Z1717⟩,⟨(R u53 Z2724 53),(R (R Z5785 u106 106) u120 120),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3710,Z7243,Z3710,Z3710⟩⟩,⟨⟨Z875,(R Z4634 u120 120),Z875,Z875⟩,⟨(R Z1945 u46 46),(R Z5287 u87 87),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2931 121),Z6114,(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨Z3882,(R Z7772 u46 46),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4080 u15 15) u103 103),(R Z7843 u46 46),(R u1 Z14 1)⟩,⟨Z970,Z4690,Z970,Z970⟩,⟨Z1992,Z5339,Z1992,Z1992⟩,⟨(R u124 (R u121 Z2973 121) 124),Z6226,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4214 u87 87) u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1308,(R Z4965 u15 15),Z1308,Z1308⟩,⟨(R Z2318 u46 46),(R Z5495 u120 120),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3232 u64 64),(R Z6494 u30 30),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4377 u103 103),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1476,(R Z5082 u86 86),Z1476,Z1476⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5675,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3563,(R Z6852 u46 46),Z3563,Z3563⟩⟩,⟨⟨(R u78 Z692 78),(R Z4550 u103 103),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R Z1813 u103 103),(R Z5210 u87 87),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2754 53),Z5855,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3776,(R Z7504 u24 24),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4108 u15 15) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1016 68),(R Z4719 u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u57 Z2086 57),Z5388,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u124 (R u121 Z3029 121) 124),Z6313,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4252 u87 87),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1341,(R (R Z4998 u15 15) u120 120),Z1341,Z1341⟩,⟨(R u78 Z2384 78),(R (R Z5532 u103 103) u106 106),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3323,Z6582,Z3323,Z3323⟩⟩,⟨⟨(R u4 Z555 4),(R Z4408 u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1557 32),(R Z5110 u86 86),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2609,(R (R Z5716 u103 103) u106 106),Z2609,Z2609⟩,⟨Z3595,Z7038,Z3595,Z3595⟩⟩,⟨⟨Z736,(R Z4582 u106 106),Z736,Z736⟩,⟨(R u68 Z1848 68),(R (R Z5231 u87 87) u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2809 53),(R Z5982 u24 24),(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3806,(R (R (R Z7648 u24 24) u30 30) u46 46),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4148 u86 86) u103 103),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R Z1100 u24 24) u30 30),(R (R (R Z4917 u15 15) u86 86) u120 120),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2189,Z5430,Z2189,Z2189⟩,⟨(R u124 Z3095 124),Z6394,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u68 Z371 68),Z4293,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1384,(R (R Z5019 u15 15) u106 106),Z1384,Z1384⟩,⟨Z2439,Z5553,Z2439,Z2439⟩,⟨Z3382,(R Z6658 u46 46),Z3382,Z3382⟩⟩,⟨⟨Z599,Z4480,Z599,Z599⟩,⟨(R (R Z1604 u87 87) u96 96),(R (R Z5151 u86 86) u106 106),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨Z2679,(R (R Z5757 u106 106) u120 120),Z2679,Z2679⟩,⟨Z3671,(R Z7162 u64 64),Z3671,Z3671⟩⟩,⟨⟨Z756,(R Z4608 u120 120),Z756,Z756⟩,⟨(R u117 Z1903 117),(R (R Z5267 u87 87) u103 103),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2914 57),Z6050,(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨Z3861,(R (R Z7677 u24 24) u64 64),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4183 u86 86),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u57 Z1242 57),(R (R Z4941 u15 15) u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2236,(R Z5465 u106 106),Z2236,Z2236⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6458 u24 24),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4332 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u124 Z1424 124),(R Z5049 u15 15),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u112 Z2493 112),(R Z5582 u120 120),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3472,(R Z6719 u24 24),Z3472,Z3472⟩⟩,⟨⟨Z640,(R (R Z4513 u103 103) u106 106),Z640,Z640⟩,⟨Z1734,(R Z5182 u86 86),Z1734,Z1734⟩,⟨(R u53 Z2729 53),Z5795,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3721,(R Z7291 u64 64),Z3721,Z3721⟩⟩,⟨⟨Z899,Z4643,Z899,Z899⟩,⟨Z1961,(R Z5298 u87 87),Z1961,Z1961⟩,⟨(R u121 Z2936 121),Z6134,(R u121 Z2936 121),(R u121 Z2936 121)⟩,⟨Z3886,(R (R Z7793 u46 46) u64 64),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4084 u15 15) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z984 4),(R Z4696 u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2030,(R Z5359 u120 120),Z2030,Z2030⟩,⟨(R u121 Z2979 121),(R Z6254 u30 30),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z225,(R Z4230 u87 87),Z225,Z225⟩,⟨(R Z1313 u30 30),(R Z4970 u15 15),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2322,Z5502,Z2322,Z2322⟩,⟨Z3237,Z6526,Z3237,Z3237⟩⟩,⟨⟨Z531,(R Z4381 u106 106),Z531,Z531⟩,⟨Z1496,(R (R Z5091 u86 86) u103 103),Z1496,Z1496⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5683 u120 120),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3572,(R Z6934 u24 24),Z3572,Z3572⟩⟩,⟨⟨(R u78 Z696 78),(R Z4555 u106 106),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R Z1817 u103 103),(R Z5214 u87 87),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2758 53),Z5862,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3783,(R Z7522 u30 30),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4116 u15 15),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1032 53),Z4731,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u121 Z2123 121),Z5410,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3039 121),Z6326,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z333 u87 87) u103 103),Z4266,(R (R Z333 u87 87) u103 103),(R (R Z333 u87 87) u103 103)⟩,⟨Z1358,(R (R Z5003 u15 15) u103 103),Z1358,Z1358⟩,⟨Z2401,(R Z5537 u103 103),Z2401,Z2401⟩,⟨Z3339,Z6606,Z3339,Z3339⟩⟩,⟨⟨(R u4 Z563 4),Z4416,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1564,(R (R Z5128 u86 86) u106 106),Z1564,Z1564⟩,⟨Z2623,(R Z5724 u103 103),Z2623,Z2623⟩,⟨Z3615,Z7076,Z3615,Z3615⟩⟩,⟨⟨Z743,(R Z4586 u106 106),Z743,Z743⟩,⟨(R u68 Z1857 68),(R (R Z5248 u87 87) u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2819 53),Z6002,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3826,(R (R Z7656 u24 24) u46 46),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4156 u86 86),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1151 u24 24),(R (R Z4923 u15 15) u87 87),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2200,Z5446,Z2200,Z2200⟩,⟨(R u124 Z3099 124),(R Z6410 u30 30),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u68 Z378 68),Z4305,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1391,(R Z5024 u15 15),Z1391,Z1391⟩,⟨(R u112 Z2481 112),Z5558,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3413,(R Z6672 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z626 78),Z4489,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R (R u32 (R (R Z1630 u24 24) u30 30) 32) u64 64),(R Z5159 u86 86),(R (R u32 (R (R Z1630 u24 24) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u24 24) u30 30) 32) u64 64)⟩,⟨(R u124 Z2700 124),(R Z5766 u106 106),(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3679,Z7191,Z3679,Z3679⟩⟩,⟨⟨(R u78 Z786 78),Z4617,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u117 Z1917 117),(R (R Z5275 u87 87) u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z2920 57),Z6074,(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨Z3874,(R (R (R Z7684 u24 24) u46 46) u64 64),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4190 u87 87),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 Z1265 121),(R Z4947 u15 15),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2240,(R Z5472 u106 106),Z2240,Z2240⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z6470 u24 24),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z436,Z4350,Z436,Z436⟩,⟨(R u124 Z1436 124),(R Z5056 u15 15),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u112 Z2497 112),(R Z5654 u103 103),(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3501,Z6740,Z3501,Z3501⟩⟩,⟨⟨(R u78 Z680 78),(R Z4520 u103 103),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1750,(R (R Z5189 u86 86) u120 120),Z1750,Z1750⟩,⟨(R u117 Z2737 117),(R Z5807 u120 120),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3729,(R Z7396 u64 64),Z3729,Z3729⟩⟩,⟨⟨Z914,Z4647,Z914,Z914⟩,⟨Z1971,(R Z5305 u87 87),Z1971,Z1971⟩,⟨(R u121 Z2940 121),(R Z6154 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩,⟨Z3954,Z7806,Z3954,Z3954⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4088 u15 15),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1002 68),Z4705,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2042,(R Z5365 u103 103),Z2042,Z2042⟩,⟨(R u57 Z3011 57),(R Z6278 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4239 u87 87) u120 120),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1326,(R (R Z4975 u15 15) u120 120),Z1326,Z1326⟩,⟨Z2344,(R Z5521 u103 103),Z2344,Z2344⟩,⟨Z3260,(R Z6546 u30 30),Z3260,Z3260⟩⟩,⟨⟨Z540,Z4385,Z540,Z540⟩,⟨(R u78 Z1532 78),(R Z5096 u86 86),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2576,(R Z5698 u120 120),Z2576,Z2576⟩,⟨Z3579,(R (R Z6981 u24 24) u64 64),Z3579,Z3579⟩⟩,⟨⟨(R u78 Z700 78),(R Z4566 u106 106),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u4 Z1827 4),(R Z5221 u87 87),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2762 53),(R Z5871 u120 120),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3789,(R (R Z7577 u24 24) u64 64),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4126 u86 86),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1043 53),(R (R Z4907 u15 15) u86 86),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z2131 u106 106),Z5417,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u124 Z3085 124),(R Z6346 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4274 u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1368,(R (R (R Z5008 u15 15) u103 103) u120 120),Z1368,Z1368⟩,⟨Z2418,(R Z5542 u106 106),Z2418,Z2418⟩,⟨Z3353,(R Z6628 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u68 Z577 68),Z4420,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1591,(R Z5136 u86 86),Z1591,Z1591⟩,⟨Z2649,(R Z5738 u103 103),Z2649,Z2649⟩,⟨Z3620,(R Z7110 u24 24),Z3620,Z3620⟩⟩,⟨⟨Z747,Z4590,Z747,Z747⟩,⟨(R u68 Z1863 68),(R Z5256 u87 87),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2843 117),Z6018,(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3830,(R (R Z7663 u24 24) u46 46),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4166 u86 86),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R Z4928 u15 15) u87 87),(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R (R Z1229 u86 86) u87 87) u96 96)⟩,⟨Z2210,Z5453,Z2210,Z2210⟩,⟨(R u124 Z3103 124),Z6426,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u1 Z389 1),Z4311,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1395 32),(R Z5031 u15 15),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u112 Z2485 112),Z5564,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3425,(R Z6686 u64 64),Z3425,Z3425⟩⟩,⟨⟨(R u78 Z631 78),(R Z4497 u120 120),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u65 Z1694 65),(R Z5164 u86 86),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2715 u120 120),(R (R Z5779 u106 106) u120 120),(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3691,(R Z7231 u24 24),Z3691,Z3691⟩⟩,⟨⟨(R u65 Z845 65),Z4626,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1931,(R (R Z5281 u87 87) u120 120),Z1931,Z1931⟩,⟨(R u57 Z2927 57),Z6094,(R u57 Z2927 57),(R u57 Z2927 57)⟩,⟨Z3878,(R (R Z7737 u30 30) u46 46),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4194 u87 87),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 Z1274 121),(R Z4952 u15 15),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2267 u48 48) u60 60),(R Z5477 u120 120),(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R Z6477 u24 24) u46 46),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R Z461 u14 14),Z4362,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1464,(R (R (R Z5063 u86 86) u87 87) u106 106),Z1464,Z1464⟩,⟨(R u112 Z2501 112),(R Z5663 u106 106),(R u112 Z2501 112),(R u112 Z2501 112)⟩,⟨Z3531,(R Z6794 u24 24),Z3531,Z3531⟩⟩,⟨⟨(R u78 Z684 78),(R Z4524 u103 103),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R Z1763 u106 106),(R Z5196 u87 87),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2742 117),(R Z5813 u120 120),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3737,(R (R Z7430 u24 24) u46 46),Z3737,Z3737⟩⟩,⟨⟨Z935,Z4676,Z935,Z935⟩,⟨Z1975,(R Z5312 u87 87),Z1975,Z1975⟩,⟨(R u121 Z2945 121),Z6174,(R u121 Z2945 121),(R u121 Z2945 121)⟩,⟨(R (R Z4054 u15 15) u87 87),(R Z7819 u46 46),(R (R Z4054 u15 15) u87 87),(R (R Z4054 u15 15) u87 87)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4074 u15 15),(R Z7831 u64 64),(R u1 Z8 1)⟩,⟨Z967,Z4686,Z967,Z967⟩,⟨Z1984,(R Z5330 u106 106),Z1984,Z1984⟩,⟨(R u57 Z2954 57),Z6214,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u1 Z192 1),(R Z4206 u87 87),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1288,(R Z4960 u15 15),Z1288,Z1288⟩,⟨(R u124 (R u112 Z2287 112) 124),Z5486,(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,⟨Z3207,(R (R Z6490 u24 24) u64 64),Z3207,Z3207⟩⟩,⟨⟨Z493,Z4368,Z493,Z493⟩,⟨Z1473,(R (R Z5072 u86 86) u87 87),Z1473,Z1473⟩,⟨(R u112 Z2506 112),(R Z5671 u106 106),(R u112 Z2506 112),(R u112 Z2506 112)⟩,⟨Z3539,(R Z6824 u24 24),Z3539,Z3539⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4540 u103 103) u120 120),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1788,(R Z5206 u87 87),Z1788,Z1788⟩,⟨(R u117 Z2751 117),(R Z5833 u120 120),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3756,(R Z7487 u64 64),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4102 u15 15),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1012 68),(R Z4715 u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u112 Z2071 112),(R Z5380 u106 106),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z6302 u24 24),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z281,(R Z4248 u87 87),Z281,Z281⟩,⟨Z1337,(R Z4993 u15 15),Z1337,Z1337⟩,⟨(R u112 Z2377 112),(R Z5528 u120 120),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u124 (R u112 Z3302 112) 124),Z6577,(R u124 (R u112 Z3302 112) 124),(R u124 (R u112 Z3302 112) 124)⟩⟩,⟨⟨(R u4 Z548 4),Z4398,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1553,(R (R Z5105 u86 86) u106 106),Z1553,Z1553⟩,⟨Z2585,Z5707,Z2585,Z2585⟩,⟨Z3591,(R Z7026 u64 64),Z3591,Z3591⟩⟩,⟨⟨Z732,(R (R Z4574 u106 106) u120 120),Z732,Z732⟩,⟨(R u4 Z1836 4),(R Z5227 u87 87),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2806,Z5970,Z2806,Z2806⟩,⟨Z3801,(R (R Z7642 u24 24) u64 64),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4134 u86 86),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R (R Z1097 u24 24) u30 30),(R (R Z4913 u15 15) u86 86),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z2160,Z5426,Z2160,Z2160⟩,⟨(R u124 Z3091 124),Z6374,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u68 Z365 68),Z4284,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1375,(R (R Z5015 u15 15) u106 106),Z1375,Z1375⟩,⟨(R u112 Z2433 112),(R Z5549 u106 106),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3373,Z6646,Z3373,Z3373⟩⟩,⟨⟨(R u68 Z589 68),Z4477,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1601 u87 87) u96 96),(R (R Z5146 u86 86) u103 103),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2666,(R (R Z5749 u103 103) u120 120),Z2666,Z2666⟩,⟨Z3645,(R (R Z7133 u30 30) u46 46),Z3645,Z3645⟩⟩,⟨⟨Z753,Z4601,Z753,Z753⟩,⟨(R u53 Z1879 53),(R (R Z5263 u87 87) u103 103),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R (R Z2883 u24 24) u64 64),Z6034,(R (R Z2883 u24 24) u64 64),(R (R Z2883 u24 24) u64 64)⟩,⟨Z3839,(R (R Z7672 u24 24) u64 64),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4176 u86 86) u120 120),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R Z4935 u15 15) u87 87),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨Z2226,(R Z5462 u103 103),Z2226,Z2226⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z6453 u24 24) u30 30),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4329 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 Z1406 32),(R Z5045 u15 15),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u112 Z2490 112),(R Z5577 u120 120),(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨Z3469,(R Z6706 u64 64),Z3469,Z3469⟩⟩,⟨⟨Z637,Z4509,Z637,Z637⟩,⟨Z1720,(R Z5178 u86 86),Z1720,Z1720⟩,⟨(R u53 Z2725 53),(R Z5788 u106 106),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3712,(R (R Z7253 u30 30) u46 46),Z3712,Z3712⟩⟩,⟨⟨Z882,(R Z4636 u120 120),Z882,Z882⟩,⟨Z1947,(R (R Z5288 u87 87) u120 120),Z1947,Z1947⟩,⟨(R u121 Z2932 121),Z6118,(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨Z3883,(R Z7778 u46 46),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4081 u15 15) u106 106),(R (R Z7845 u46 46) u64 64),(R u1 Z16 1)⟩,⟨(R u4 Z973 4),Z4692,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1995,(R Z5352 u103 103),Z1995,Z1995⟩,⟨(R u124 (R u121 Z2974 121) 124),Z6234,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4218 u87 87),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1309 u30 30),(R Z4967 u15 15),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨(R Z2319 u46 46),Z5497,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3233 u64 64),Z6498,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z525,(R Z4378 u103 103),Z525,Z525⟩,⟨Z1481,(R Z5086 u86 86),Z1481,Z1481⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5676 u120 120),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3566,(R Z6859 u46 46),Z3566,Z3566⟩⟩,⟨⟨(R u78 Z693 78),(R Z4552 u103 103),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R Z1814 u103 103),(R (R Z5211 u87 87) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2755 53),Z5856,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3778,(R Z7506 u24 24),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4113 u15 15),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,(R Z4720 u120 120),Z1023,Z1023⟩,⟨(R u57 Z2089 57),Z5396,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3036 121),Z6314,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z329 u103 103),Z4254,(R Z329 u103 103),(R Z329 u103 103)⟩,⟨Z1343,(R Z5000 u15 15),Z1343,Z1343⟩,⟨(R u112 (R u78 Z2389 78) 112),(R Z5533 u103 103),(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩,⟨Z3331,Z6594,Z3331,Z3331⟩⟩,⟨⟨(R u4 Z557 4),Z4413,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1558 32),(R (R Z5111 u86 86) u120 120),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2610,(R Z5717 u103 103),Z2610,Z2610⟩,⟨Z3596,Z7042,Z3596,Z3596⟩⟩,⟨⟨Z737,(R Z4583 u106 106),Z737,Z737⟩,⟨(R u68 Z1851 68),(R Z5233 u87 87),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2810 53),Z5986,(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3808,(R (R (R Z7651 u24 24) u30 30) u64 64),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4149 u86 86) u106 106),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1101 u30 30),(R (R Z4919 u15 15) u86 86),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2194,(R Z5443 u103 103),Z2194,Z2194⟩,⟨(R u124 Z3096 124),(R Z6398 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u68 Z372 68),Z4296,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1388,(R (R Z5020 u15 15) u106 106),Z1388,Z1388⟩,⟨Z2440,Z5554,Z2440,Z2440⟩,⟨Z3384,Z6662,Z3384,Z3384⟩⟩,⟨⟨Z618,Z4481,Z618,Z618⟩,⟨(R u32 Z1612 32),(R (R (R Z5153 u86 86) u106 106) u120 120),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R Z2690 u60 60),(R Z5759 u106 106),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3674,(R Z7167 u46 46),Z3674,Z3674⟩⟩,⟨⟨Z757,Z4613,Z757,Z757⟩,⟨(R u117 Z1905 117),(R (R Z5268 u87 87) u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2916 57),(R Z6054 u24 24),(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨Z3866,(R (R Z7678 u24 24) u46 46),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4185 u86 86),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u57 Z1248 57),(R (R Z4942 u15 15) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2237,(R Z5467 u106 106),Z2237,Z2237⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6462 u24 24),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4337,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u124 Z1429 124),(R Z5050 u15 15),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u112 Z2494 112),(R Z5583 u120 120),(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨Z3475,Z6725,Z3475,Z3475⟩⟩,⟨⟨Z641,(R (R Z4514 u103 103) u106 106),Z641,Z641⟩,⟨Z1735,(R Z5185 u86 86),Z1735,Z1735⟩,⟨(R u53 Z2732 53),Z5802,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3725,(R Z7334 u24 24),Z3725,Z3725⟩⟩,⟨⟨Z905,Z4644,Z905,Z905⟩,⟨Z1963,(R Z5301 u87 87),Z1963,Z1963⟩,⟨(R u121 Z2937 121),Z6142,(R u121 Z2937 121),(R u121 Z2937 121)⟩,⟨(R Z3907 u87 87),(R Z7795 u64 64),(R Z3907 u87 87),(R Z3907 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4085 u15 15),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z986 4),Z4701,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2033,Z5361,Z2033,Z2033⟩,⟨(R u121 Z2981 121),Z6266,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z228,(R Z4233 u87 87),Z228,Z228⟩,⟨Z1315,(R Z4971 u15 15),Z1315,Z1315⟩,⟨Z2332,(R Z5504 u120 120),Z2332,Z2332⟩,⟨Z3247,(R Z6534 u30 30),Z3247,Z3247⟩⟩,⟨⟨Z532,(R Z4382 u106 106),Z532,Z532⟩,⟨Z1497,(R (R Z5092 u86 86) u106 106),Z1497,Z1497⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5685,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3574,Z6940,Z3574,Z3574⟩⟩,⟨⟨(R u78 Z697 78),(R Z4556 u106 106),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1818,(R Z5216 u87 87),Z1818,Z1818⟩,⟨(R u53 Z2759 53),(R Z5864 u120 120),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3784,(R Z7567 u24 24),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4119 u15 15),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1033 53),Z4732,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u121 Z2125 121),Z5411,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3041 121),Z6330,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z334,Z4268,Z334,Z334⟩,⟨Z1363,(R (R Z5004 u15 15) u103 103),Z1363,Z1363⟩,⟨Z2412,(R (R Z5538 u103 103) u120 120),Z2412,Z2412⟩,⟨Z3341,(R Z6614 u46 46),Z3341,Z3341⟩⟩,⟨⟨(R u4 Z564 4),Z4417,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1566,(R Z5129 u86 86),Z1566,Z1566⟩,⟨Z2634,(R (R Z5728 u103 103) u120 120),Z2634,Z2634⟩,⟨Z3616,(R Z7083 u24 24),Z3616,Z3616⟩⟩,⟨⟨Z744,(R Z4587 u106 106),Z744,Z744⟩,⟨(R u68 Z1859 68),(R Z5249 u87 87),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2820 53),Z6006,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3827,(R (R Z7659 u24 24) u64 64),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4157 u86 86),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1153 u24 24),(R (R Z4925 u15 15) u87 87),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2202,Z5448,Z2202,Z2202⟩,⟨(R u124 Z3100 124),Z6414,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u68 Z379 68),Z4306,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1392,(R (R Z5025 u15 15) u120 120),Z1392,Z1392⟩,⟨(R u112 Z2482 112),Z5560,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3417,(R Z6674 u46 46),Z3417,Z3417⟩⟩,⟨⟨(R u78 Z627 78),Z4490,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R (R u32 (R Z1631 u24 24) 32) u64 64),(R Z5160 u86 86),(R (R u32 (R Z1631 u24 24) 32) u64 64),(R (R u32 (R Z1631 u24 24) 32) u64 64)⟩,⟨(R u124 Z2701 124),(R Z5767 u106 106),(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3683,Z7197,Z3683,Z3683⟩⟩,⟨⟨(R u112 (R u78 Z788 78) 112),Z4619,(R u112 (R u78 Z788 78) 112),(R u112 (R u78 Z788 78) 112)⟩,⟨Z1924,(R (R Z5276 u87 87) u106 106),Z1924,Z1924⟩,⟨(R u57 Z2921 57),Z6078,(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨Z3875,(R (R Z7686 u24 24) u64 64),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4191 u87 87),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1268 121),(R (R Z4948 u15 15) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2242,Z5473,Z2242,Z2242⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z6471 u24 24),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z440,(R Z4354 u120 120),Z440,Z440⟩,⟨(R Z1441 u96 96),(R (R Z5057 u86 86) u87 87),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u112 Z2498 112),(R (R Z5659 u103 103) u120 120),(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3527,Z6742,Z3527,Z3527⟩⟩,⟨⟨(R u78 Z681 78),(R Z4521 u103 103),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R Z1760 u106 106),(R Z5192 u86 86),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2738 117),Z5809,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3732,(R Z7425 u24 24),Z3732,Z3732⟩⟩,⟨⟨(R Z915 u86 86),Z4648,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1972,(R Z5306 u87 87),Z1972,Z1972⟩,⟨(R u121 Z2942 121),Z6158,(R u121 Z2942 121),(R u121 Z2942 121)⟩,⟨Z3966,(R Z7812 u46 46),Z3966,Z3966⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4090 u15 15),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1004 68),Z4706,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2046,(R Z5371 u103 103),Z2046,Z2046⟩,⟨(R u57 Z3012 57),Z6286,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z4240 u87 87) u120 120),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1328,(R Z4977 u15 15),Z1328,Z1328⟩,⟨Z2345,(R Z5522 u106 106),Z2345,Z2345⟩,⟨Z3263,(R Z6550 u30 30),Z3263,Z3263⟩⟩,⟨⟨Z541,Z4388,Z541,Z541⟩,⟨Z1533,(R (R Z5098 u86 86) u120 120),Z1533,Z1533⟩,⟨Z2581,Z5700,Z2581,Z2581⟩,⟨Z3583,(R Z7005 u46 46),Z3583,Z3583⟩⟩,⟨⟨(R u78 Z701 78),(R Z4569 u106 106),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u4 Z1828 4),(R Z5223 u87 87),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2763 53),Z5954,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3792,(R Z7634 u24 24),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4129 u86 86),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z4909 u15 15) u86 86),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2151,(R Z5420 u103 103),Z2151,Z2151⟩,⟨(R u124 Z3086 124),Z6350,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u4 Z345 4),Z4277,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1370,(R (R Z5010 u15 15) u103 103),Z1370,Z1370⟩,⟨(R (R Z2423 u15 15) u48 48),(R Z5543 u106 106),(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨Z3355,Z6630,Z3355,Z3355⟩⟩,⟨⟨(R u68 Z580 68),(R Z4470 u103 103),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1592,(R Z5137 u86 86),Z1592,Z1592⟩,⟨Z2660,(R Z5742 u103 103),Z2660,Z2660⟩,⟨Z3633,(R Z7112 u24 24),Z3633,Z3633⟩⟩,⟨⟨Z748,Z4591,Z748,Z748⟩,⟨(R u68 Z1864 68),(R Z5257 u87 87),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2865,Z6022,Z2865,Z2865⟩,⟨Z3832,(R Z7664 u24 24),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4168 u86 86),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R (R (R (R Z1230 u86 86) u87 87) u96 96) u120 120),(R (R Z4929 u15 15) u87 87),(R (R (R (R Z1230 u86 86) u87 87) u96 96) u120 120),(R (R (R (R Z1230 u86 86) u87 87) u96 96) u120 120)⟩,⟨Z2212,(R (R Z5454 u103 103) u106 106),Z2212,Z2212⟩,⟨(R u124 Z3104 124),Z6430,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u1 Z392 1),Z4312,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1396,(R (R Z5032 u15 15) u120 120),Z1396,Z1396⟩,⟨(R u112 Z2486 112),Z5565,(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨Z3427,(R Z6690 u46 46),Z3427,Z3427⟩⟩,⟨⟨(R u78 Z632 78),(R Z4498 u120 120),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u65 Z1698 65),(R Z5166 u86 86),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2721 53),(R Z5781 u106 106),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3692,(R Z7232 u24 24),Z3692,Z3692⟩⟩,⟨⟨Z859,Z4629,Z859,Z859⟩,⟨Z1937,(R Z5283 u87 87),Z1937,Z1937⟩,⟨(R u57 Z2928 57),(R Z6098 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨Z3879,(R (R Z7744 u30 30) u46 46),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),(R Z4195 u87 87),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u121 Z1276 121),(R (R Z4955 u15 15) u103 103),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2268 u48 48) u60 60),Z5479,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨Z3199,(R (R Z6478 u24 24) u46 46),Z3199,Z3199⟩⟩,⟨⟨(R Z462 u14 14),Z4364,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1469 u30 30),(R (R Z5064 u86 86) u87 87),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u112 Z2502 112),(R Z5664 u106 106),(R u112 Z2502 112),(R u112 Z2502 112)⟩,⟨Z3533,(R (R Z6819 u24 24) u30 30),Z3533,Z3533⟩⟩,⟨⟨(R u78 Z685 78),(R Z4529 u103 103),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1764 u106 106),(R (R Z5198 u87 87) u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2744 117),Z5816,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3738,(R (R Z7433 u24 24) u64 64),Z3738,Z3738⟩⟩,⟨⟨Z941,(R Z4677 u120 120),Z941,Z941⟩,⟨Z1976,Z5322,Z1976,Z1976⟩,⟨Z2946,Z6182,Z2946,Z2946⟩,⟨(R (R Z4056 u15 15) u87 87),Z7821,(R (R Z4056 u15 15) u87 87),(R (R Z4056 u15 15) u87 87)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4078 u15 15) u103 103),(R Z7837 u46 46),(R u1 Z9 1)⟩,⟨(R Z968 u87 87),Z4687,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1986,Z5334,Z1986,Z1986⟩,⟨(R u57 Z2955 57),(R Z6218 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u1 Z193 1),(R (R Z4210 u87 87) u103 103),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1296,(R (R Z4962 u15 15) u120 120),Z1296,Z1296⟩,⟨Z2310,Z5487,Z2310,Z2310⟩,⟨Z3209,(R (R Z6491 u24 24) u64 64),Z3209,Z3209⟩⟩,⟨⟨(R Z514 u15 15),Z4374,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1474,(R Z5073 u86 86),Z1474,Z1474⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5672,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3540,(R (R Z6825 u24 24) u46 46),Z3540,Z3540⟩⟩,⟨⟨(R u78 Z690 78),(R Z4545 u103 103),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1789,(R Z5207 u87 87),Z1789,Z1789⟩,⟨(R u117 Z2752 117),(R Z5834 u120 120),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3763,(R (R Z7502 u24 24) u30 30),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4104 u15 15),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1013 68),(R Z4716 u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z5381 u106 106),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u124 (R u121 Z3027 121) 124),Z6306,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z291,(R Z4250 u87 87),Z291,Z291⟩,⟨Z1338,(R Z4994 u15 15),Z1338,Z1338⟩,⟨(R u112 (R u78 Z2378 78) 112),Z5530,(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,⟨Z3317,Z6578,Z3317,Z3317⟩⟩,⟨⟨(R u4 Z551 4),Z4402,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1554 32),(R Z5106 u86 86),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2607,(R (R (R Z5713 u103 103) u106 106) u120 120),Z2607,Z2607⟩,⟨Z3593,(R Z7031 u46 46),Z3593,Z3593⟩⟩,⟨⟨Z733,(R (R Z4576 u106 106) u120 120),Z733,Z733⟩,⟨(R u4 Z1837 4),(R Z5229 u87 87),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2807 53),Z5974,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3803,(R (R Z7643 u24 24) u30 30),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4141 u86 86),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R (R Z1098 u24 24) u30 30),(R (R Z4915 u15 15) u86 86),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R Z2161 u46 46),(R Z5427 u120 120),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u124 Z3092 124),Z6378,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u68 Z366 68),Z4290,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1377,(R (R Z5016 u15 15) u106 106),Z1377,Z1377⟩,⟨(R u112 Z2434 112),(R Z5550 u106 106),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3375,(R Z6650 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u68 Z590 68),Z4478,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1602 u96 96),(R (R Z5147 u86 86) u103 103),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2667,(R Z5752 u103 103),Z2667,Z2667⟩,⟨Z3647,(R Z7141 u46 46),Z3647,Z3647⟩⟩,⟨⟨Z754,Z4602,Z754,Z754⟩,⟨(R u53 Z1885 53),(R (R (R Z5264 u87 87) u103 103) u120 120),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R (R Z2884 u24 24) u64 64),Z6042,(R (R Z2884 u24 24) u64 64),(R (R Z2884 u24 24) u64 64)⟩,⟨Z3841,(R Z7673 u24 24),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4181 u86 86),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1235,(R (R Z4936 u15 15) u87 87),Z1235,Z1235⟩,⟨Z2232,(R Z5463 u103 103),Z2232,Z2232⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z6454 u24 24) u30 30),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4330 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1418 u60 60),(R Z5046 u15 15),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u112 Z2491 112),Z5579,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3470,(R Z6710 u64 64),Z3470,Z3470⟩⟩,⟨⟨Z638,Z4510,Z638,Z638⟩,⟨Z1723,(R (R Z5179 u86 86) u120 120),Z1723,Z1723⟩,⟨(R u53 Z2726 53),(R Z5792 u120 120),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3713,(R Z7261 u46 46),Z3713,Z3713⟩⟩,⟨⟨Z885,Z4641,Z885,Z885⟩,⟨(R Z1948 u46 46),(R Z5290 u87 87),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2933 121),(R Z6122 u24 24),(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨Z3884,(R Z7787 u46 46),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4082 u15 15) u106 106),(R Z7847 u64 64),(R u1 Z18 1)⟩,⟨(R u4 Z978 4),(R Z4693 u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1998,(R Z5353 u106 106),Z1998,Z1998⟩,⟨(R u124 (R u121 Z2976 121) 124),Z6238,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4221 u87 87),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1310 u30 30),(R (R Z4968 u15 15) u103 103),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2320 u46 46),Z5498,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R Z3234 u64 64),Z6514,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z526,(R Z4379 u103 103),Z526,Z526⟩,⟨Z1487,(R Z5087 u86 86),Z1487,Z1487⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5678,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3568,(R Z6882 u64 64),Z3568,Z3568⟩⟩,⟨⟨(R u78 Z694 78),(R Z4553 u106 106),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1815,(R (R Z5212 u87 87) u106 106),Z1815,Z1815⟩,⟨(R u53 Z2756 53),(R Z5858 u120 120),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3780,(R (R Z7508 u24 24) u46 46),Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z35,(R Z4114 u15 15),Z35,Z35⟩,⟨(R u53 Z1027 53),Z4729,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u57 Z2095 57),Z5406,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3037 121),Z6318,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R Z330 u87 87) u103 103),Z4256,(R (R Z330 u87 87) u103 103),(R (R Z330 u87 87) u103 103)⟩,⟨Z1349,(R Z5001 u15 15),Z1349,Z1349⟩,⟨(R u112 (R u78 Z2390 78) 112),(R Z5534 u103 103),(R u112 (R u78 Z2390 78) 112),(R u112 (R u78 Z2390 78) 112)⟩,⟨Z3335,(R Z6597 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R u4 Z560 4),Z4414,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1560 32),(R Z5113 u86 86),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2611,(R (R Z5721 u103 103) u120 120),Z2611,Z2611⟩,⟨Z3613,(R Z7070 u24 24),Z3613,Z3613⟩⟩,⟨⟨Z741,(R Z4584 u106 106),Z741,Z741⟩,⟨(R u68 Z1853 68),(R Z5234 u87 87),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2817 53),(R Z5990 u30 30),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3809,(R Z7652 u24 24),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4153 u86 86),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R Z1102 u24 24) u30 30),(R (R Z4920 u15 15) u86 86),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2196,(R Z5444 u106 106),Z2196,Z2196⟩,⟨(R u124 Z3097 124),(R Z6402 u24 24),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4298 u120 120),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1389,(R Z5021 u15 15),Z1389,Z1389⟩,⟨Z2443,(R Z5555 u120 120),Z2443,Z2443⟩,⟨Z3385,Z6666,Z3385,Z3385⟩⟩,⟨⟨Z619,Z4482,Z619,Z619⟩,⟨(R (R u32 (R (R Z1628 u24 24) u30 30) 32) u64 64),(R (R Z5155 u86 86) u106 106),(R (R u32 (R (R Z1628 u24 24) u30 30) 32) u64 64),(R (R u32 (R (R Z1628 u24 24) u30 30) 32) u64 64)⟩,⟨(R Z2691 u60 60),(R Z5760 u106 106),(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3675,(R (R Z7169 u46 46) u64 64),Z3675,Z3675⟩⟩,⟨⟨Z758,Z4615,Z758,Z758⟩,⟨(R u117 Z1907 117),(R (R Z5269 u87 87) u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2917 57),Z6058,(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z3868,(R (R Z7681 u24 24) u64 64),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4186 u86 86),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u57 Z1250 57),(R Z4943 u15 15),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2238,(R (R Z5469 u106 106) u120 120),Z2238,Z2238⟩,⟨Z3158,(R Z6466 u24 24),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z430 65),Z4346,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u124 Z1430 124),(R (R Z5052 u15 15) u120 120),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u112 Z2495 112),Z5586,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3489,Z6733,Z3489,Z3489⟩⟩,⟨⟨Z651,(R (R Z4516 u103 103) u106 106),Z651,Z651⟩,⟨Z1739,(R Z5186 u86 86),Z1739,Z1739⟩,⟨(R u53 Z2735 53),Z5805,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3726,(R (R Z7339 u24 24) u46 46),Z3726,Z3726⟩⟩,⟨⟨(R Z911 u86 86),Z4645,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1965,(R Z5302 u87 87),Z1965,Z1965⟩,⟨(R u121 Z2938 121),Z6146,(R u121 Z2938 121),(R u121 Z2938 121)⟩,⟨(R Z3934 u106 106),Z7797,(R Z3934 u106 106),(R Z3934 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4086 u15 15),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z990 4),Z4702,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2036,Z5362,Z2036,Z2036⟩,⟨Z2999,Z6270,Z2999,Z2999⟩⟩,⟨⟨Z244,(R Z4234 u87 87),Z244,Z244⟩,⟨Z1317,(R Z4973 u15 15),Z1317,Z1317⟩,⟨Z2334,(R Z5505 u120 120),Z2334,Z2334⟩,⟨Z3258,(R Z6538 u30 30),Z3258,Z3258⟩⟩,⟨⟨Z535,(R Z4383 u106 106),Z535,Z535⟩,⟨Z1498,(R Z5093 u86 86),Z1498,Z1498⟩,⟨Z2560,Z5686,Z2560,Z2560⟩,⟨Z3575,Z6964,Z3575,Z3575⟩⟩,⟨⟨(R u78 Z698 78),(R Z4557 u106 106),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u4 Z1822 4),(R (R Z5218 u87 87) u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2760 53),(R Z5865 u120 120),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3786,(R Z7572 u24 24),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4122 u86 86) u87 87),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z4905 u15 15) u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u121 Z2126 121),(R Z5413 u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u124 Z3083 124),(R Z6334 u46 46),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4270 u103 103),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1364,(R (R Z5006 u15 15) u103 103),Z1364,Z1364⟩,⟨Z2413,(R Z5540 u103 103),Z2413,Z2413⟩,⟨Z3351,Z6622,Z3351,Z3351⟩⟩,⟨⟨(R u4 Z566 4),Z4418,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1568,(R Z5132 u86 86),Z1568,Z1568⟩,⟨Z2635,(R Z5730 u103 103),Z2635,Z2635⟩,⟨Z3617,(R Z7107 u24 24),Z3617,Z3617⟩⟩,⟨⟨Z745,(R Z4588 u106 106),Z745,Z745⟩,⟨(R u68 Z1860 68),(R Z5250 u87 87),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2821 53),Z6010,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3828,(R Z7661 u24 24),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4160 u86 86),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1154 u24 24),(R (R (R Z4926 u15 15) u87 87) u103 103),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2207,(R Z5450 u120 120),Z2207,Z2207⟩,⟨(R u124 Z3101 124),Z6418,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z384,Z4308,Z384,Z384⟩,⟨Z1393,(R Z5027 u15 15),Z1393,Z1393⟩,⟨(R u112 Z2483 112),Z5561,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3422,Z6678,Z3422,Z3422⟩⟩,⟨⟨(R u78 Z628 78),Z4493,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u1 Z1663 1),(R (R Z5161 u86 86) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u124 Z2706 124),(R (R Z5775 u106 106) u120 120),(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3684,Z7220,Z3684,Z3684⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),Z4620,(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨Z1925,(R Z5277 u87 87),Z1925,Z1925⟩,⟨(R u57 Z2922 57),Z6082,(R u57 Z2922 57),(R u57 Z2922 57)⟩,⟨Z3876,(R (R Z7687 u24 24) u64 64),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4192 u87 87),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 Z1270 121),(R Z4950 u15 15),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2264 u48 48),Z5475,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z6473 u24 24),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z450,(R Z4356 u120 120),Z450,Z450⟩,⟨Z1447,(R (R Z5058 u86 86) u87 87),Z1447,Z1447⟩,⟨(R u112 Z2499 112),(R Z5661 u103 103),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3528,(R Z6781 u24 24),Z3528,Z3528⟩⟩,⟨⟨(R u78 Z682 78),(R Z4522 u103 103),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1761,(R Z5193 u87 87),Z1761,Z1761⟩,⟨(R u117 Z2740 117),Z5810,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3733,(R Z7426 u24 24),Z3733,Z3733⟩⟩,⟨⟨Z917,Z4673,Z917,Z917⟩,⟨Z1973,(R (R Z5308 u87 87) u120 120),Z1973,Z1973⟩,⟨(R u121 Z2943 121),Z6162,(R u121 Z2943 121),(R u121 Z2943 121)⟩,⟨(R (R Z4050 u15 15) u86 86),(R (R Z7814 u46 46) u64 64),(R (R Z4050 u15 15) u86 86),(R (R Z4050 u15 15) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4092 u15 15),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1006 68),Z4708,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z2052 u48 48),(R Z5374 u106 106),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z3013 57),Z6294,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4245 u87 87),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1330,(R Z4978 u15 15),Z1330,Z1330⟩,⟨Z2346,Z5523,Z2346,Z2346⟩,⟨(R u124 Z3291 124),(R (R Z6554 u30 30) u46 46),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z543,Z4389,Z543,Z543⟩,⟨(R u78 Z1536 78),(R Z5100 u86 86),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2582,Z5701,Z2582,Z2582⟩,⟨Z3585,(R Z7018 u46 46),Z3585,Z3585⟩⟩,⟨⟨(R u78 Z702 78),(R Z4570 u106 106),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u4 Z1831 4),(R (R Z5224 u87 87) u103 103),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2784 117),Z5958,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3795,(R Z7637 u24 24),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4130 u86 86),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1069 117),(R (R (R Z4910 u15 15) u86 86) u103 103),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2157 u46 46),(R Z5421 u106 106),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u124 Z3088 124),(R Z6354 u24 24),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u4 Z347 4),Z4278,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1372,(R (R Z5011 u15 15) u103 103),Z1372,Z1372⟩,⟨(R u112 Z2428 112),(R Z5545 u106 106),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3357,Z6634,Z3357,Z3357⟩⟩,⟨⟨(R u68 Z581 68),(R Z4473 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1595,(R (R (R Z5138 u86 86) u103 103) u106 106),Z1595,Z1595⟩,⟨Z2661,(R Z5745 u103 103),Z2661,Z2661⟩,⟨Z3639,(R (R Z7114 u24 24) u46 46),Z3639,Z3639⟩⟩,⟨⟨Z749,Z4592,Z749,Z749⟩,⟨Z1871,(R (R (R Z5258 u87 87) u103 103) u106 106),Z1871,Z1871⟩,⟨(R Z2880 u64 64),(R Z6026 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩,⟨Z3833,(R Z7665 u24 24),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4169 u86 86),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R (R (R Z1231 u86 86) u87 87) u120 120),(R (R Z4931 u15 15) u87 87),(R (R (R Z1231 u86 86) u87 87) u120 120),(R (R (R Z1231 u86 86) u87 87) u120 120)⟩,⟨Z2213,(R Z5456 u103 103),Z2213,Z2213⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6442,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4314,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1399 32),(R Z5034 u15 15),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u112 Z2487 112),Z5572,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3430,(R Z6694 u46 46),Z3430,Z3430⟩⟩,⟨⟨(R u78 Z633 78),Z4505,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u65 Z1700 65),(R (R Z5168 u86 86) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2722 53),(R Z5782 u106 106),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3696,(R (R Z7234 u24 24) u46 46),Z3696,Z3696⟩⟩,⟨⟨Z864,Z4630,Z864,Z864⟩,⟨Z1940,(R Z5284 u87 87),Z1940,Z1940⟩,⟨(R u57 Z2929 57),Z6106,(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨Z3880,(R (R Z7759 u30 30) u46 46),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),(R Z4196 u87 87),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u121 Z1277 121),(R (R Z4956 u15 15) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u124 (R u112 Z2274 112) 124),Z5480,(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,⟨Z3200,(R Z6481 u24 24),Z3200,Z3200⟩⟩,⟨⟨(R u78 Z472 78),Z4365,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1470 u30 30),(R (R Z5065 u86 86) u87 87),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u112 Z2503 112),(R Z5666 u106 106),(R u112 Z2503 112),(R u112 Z2503 112)⟩,⟨Z3534,(R Z6820 u24 24),Z3534,Z3534⟩⟩,⟨⟨(R u78 Z686 78),(R Z4530 u103 103),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1765,(R Z5199 u87 87),Z1765,Z1765⟩,⟨(R u117 Z2745 117),Z5827,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3739,Z7439,Z3739,Z3739⟩⟩,⟨⟨Z958,(R Z4678 u120 120),Z958,Z958⟩,⟨Z1979,Z5325,Z1979,Z1979⟩,⟨(R u57 Z2951 57),(R Z6194 u30 30),(R u57 Z2951 57),(R u57 Z2951 57)⟩,⟨(R Z4058 u15 15),(R Z7822 u64 64),(R Z4058 u15 15),(R Z4058 u15 15)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4079 u15 15) u103 103),(R Z7841 u64 64),(R u1 Z12 1)⟩,⟨(R Z969 u87 87),Z4688,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1990,Z5335,Z1990,Z1990⟩,⟨(R u57 Z2956 57),Z6222,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4212 u87 87) u103 103),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1302,(R Z4964 u15 15),Z1302,Z1302⟩,⟨(R Z2316 u46 46),Z5494,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3211,(R (R Z6492 u24 24) u64 64),Z3211,Z3211⟩⟩,⟨⟨(R Z515 u15 15),Z4376,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1475,(R (R Z5078 u86 86) u106 106),Z1475,Z1475⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5674,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3543,(R (R Z6828 u24 24) u64 64),Z3543,Z3543⟩⟩,⟨⟨(R u78 Z691 78),(R Z4548 u103 103),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1805,(R Z5208 u87 87),Z1805,Z1805⟩,⟨Z2753,Z5837,Z2753,Z2753⟩,⟨Z3775,(R Z7503 u24 24),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4106 u15 15) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1015 68),(R Z4718 u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2083,Z5385,Z2083,Z2083⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z6310 u30 30),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4251 u87 87),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1339,(R Z4996 u15 15),Z1339,Z1339⟩,⟨(R u78 Z2383 78),Z5531,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3318,Z6581,Z3318,Z3318⟩⟩,⟨⟨(R u4 Z554 4),(R Z4406 u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1555 32),(R Z5109 u86 86),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2608,(R (R Z5715 u103 103) u106 106),Z2608,Z2608⟩,⟨Z3594,(R Z7035 u64 64),Z3594,Z3594⟩⟩,⟨⟨Z734,(R Z4581 u106 106),Z734,Z734⟩,⟨(R u4 Z1838 4),(R Z5230 u87 87),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2808 53),Z5978,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3805,(R (R Z7644 u24 24) u30 30),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4146 u86 86) u103 103),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1099 u24 24),(R (R Z4916 u15 15) u86 86),(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨(R Z2162 u46 46),Z5429,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u124 Z3094 124),(R Z6386 u46 46),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u68 Z367 68),Z4292,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1378,(R (R (R Z5017 u15 15) u106 106) u120 120),Z1378,Z1378⟩,⟨(R u112 Z2437 112),Z5551,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3380,Z6654,Z3380,Z3380⟩⟩,⟨⟨(R u68 Z592 68),Z4479,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1603 u87 87) u96 96),(R (R Z5149 u86 86) u106 106),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2678,(R Z5753 u106 106),Z2678,Z2678⟩,⟨Z3651,(R Z7148 u46 46),Z3651,Z3651⟩⟩,⟨⟨Z755,(R Z4606 u120 120),Z755,Z755⟩,⟨(R u53 Z1891 53),(R (R Z5266 u87 87) u103 103),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R (R Z2885 u24 24) u64 64),Z6046,(R (R Z2885 u24 24) u64 64),(R (R Z2885 u24 24) u64 64)⟩,⟨Z3854,(R (R Z7674 u24 24) u46 46),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4182 u86 86),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u57 Z1239 57),(R Z4940 u15 15),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2233,(R Z5464 u106 106),Z2233,Z2233⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6457 u24 24),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4331 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1423,(R (R Z5047 u15 15) u120 120),Z1423,Z1423⟩,⟨(R u112 Z2492 112),Z5580,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3471,Z6716,Z3471,Z3471⟩⟩,⟨⟨Z639,Z4511,Z639,Z639⟩,⟨Z1729,(R Z5181 u86 86),Z1729,Z1729⟩,⟨(R u53 Z2728 53),Z5794,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3719,(R (R Z7289 u46 46) u64 64),Z3719,Z3719⟩⟩,⟨⟨Z888,Z4642,Z888,Z888⟩,⟨(R Z1949 u46 46),(R Z5291 u87 87),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2934 121),(R Z6130 u30 30),(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨Z3885,(R Z7791 u46 46),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4083 u15 15) u106 106),(R (R Z7850 u46 46) u64 64),(R u65 Z20 65)⟩,⟨(R u4 Z980 4),(R Z4694 u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2001,Z5354,Z2001,Z2001⟩,⟨(R u121 Z2977 121),(R Z6246 u24 24),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4222 u87 87),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1311 u30 30),(R (R Z4969 u15 15) u106 106),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2321,Z5501,Z2321,Z2321⟩,⟨(R Z3235 u64 64),(R Z6518 u46 46),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z529,(R Z4380 u103 103),Z529,Z529⟩,⟨Z1495,(R Z5088 u86 86),Z1495,Z1495⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5679,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3569,(R Z6905 u24 24),Z3569,Z3569⟩⟩,⟨⟨(R u78 Z695 78),(R Z4554 u106 106),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R Z1816 u103 103),(R Z5213 u87 87),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2757 53),(R Z5859 u120 120),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3782,(R (R Z7511 u24 24) u64 64),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4115 u15 15),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1030 53),Z4730,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u121 Z2121 121),Z5407,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3038 121),Z6322,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R (R Z332 u87 87) u103 103),Z4258,(R (R Z332 u87 87) u103 103),(R (R Z332 u87 87) u103 103)⟩,⟨Z1355,(R (R (R Z5002 u15 15) u103 103) u106 106),Z1355,Z1355⟩,⟨(R u78 Z2394 78),(R Z5536 u103 103),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3337,Z6602,Z3337,Z3337⟩⟩,⟨⟨(R u4 Z561 4),Z4415,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1562 32),(R Z5114 u86 86),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2613,(R Z5723 u103 103),Z2613,Z2613⟩,⟨Z3614,Z7071,Z3614,Z3614⟩⟩,⟨⟨Z742,(R Z4585 u106 106),Z742,Z742⟩,⟨(R u68 Z1854 68),(R (R Z5247 u87 87) u103 103),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2818 53),Z5994,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3823,(R Z7654 u24 24),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4154 u86 86),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1150 u24 24),(R (R Z4921 u15 15) u87 87),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2198,Z5445,Z2198,Z2198⟩,⟨(R u124 Z3098 124),Z6406,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4300 u120 120),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1390,(R Z5023 u15 15),Z1390,Z1390⟩,⟨Z2446,Z5557,Z2446,Z2446⟩,⟨Z3390,(R Z6670 u64 64),Z3390,Z3390⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4483,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R Z5156 u86 86) u106 106),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R u124 Z2694 124),(R (R Z5764 u106 106) u120 120),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3677,(R Z7171 u64 64),Z3677,Z3677⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),Z4616,(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R u117 Z1914 117),(R (R (R Z5273 u87 87) u106 106) u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2918 57),(R Z6062 u30 30),(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨Z3873,(R (R Z7682 u24 24) u46 46),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4189 u87 87),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u57 Z1251 57),(R Z4946 u15 15),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2239,(R Z5471 u106 106),Z2239,Z2239⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6469 u24 24),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4349,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u124 Z1435 124),(R (R Z5053 u15 15) u120 120),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u112 Z2496 112),(R (R Z5653 u103 103) u106 106),(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3491,(R Z6736 u24 24),Z3491,Z3491⟩⟩,⟨⟨(R u78 Z679 78),(R Z4517 u103 103),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1744,(R (R Z5188 u86 86) u120 120),Z1744,Z1744⟩,⟨(R u53 Z2736 53),Z5806,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3727,(R (R Z7342 u24 24) u64 64),Z3727,Z3727⟩⟩,⟨⟨(R Z913 u86 86),Z4646,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1968,(R (R Z5303 u87 87) u120 120),Z1968,Z1968⟩,⟨(R u121 Z2939 121),Z6150,(R u121 Z2939 121),(R u121 Z2939 121)⟩,⟨Z3942,Z7801,Z3942,Z3942⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4087 u15 15),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z999 68),Z4704,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2040,(R (R Z5363 u103 103) u106 106),Z2040,Z2040⟩,⟨(R u57 Z3010 57),Z6274,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z4238 u87 87) u120 120),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1325,(R Z4974 u15 15),Z1325,Z1325⟩,⟨Z2342,Z5508,Z2342,Z2342⟩,⟨Z3259,(R Z6542 u30 30),Z3259,Z3259⟩⟩,⟨⟨Z538,(R Z4384 u106 106),Z538,Z538⟩,⟨Z1499,(R Z5094 u86 86),Z1499,Z1499⟩,⟨Z2575,Z5697,Z2575,Z2575⟩,⟨Z3577,(R Z6976 u24 24),Z3577,Z3577⟩⟩,⟨⟨(R u78 Z699 78),(R Z4559 u106 106),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u4 Z1825 4),(R Z5220 u87 87),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2761 53),Z5868,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3787,(R Z7576 u24 24),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4124 u86 86) u87 87),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1041 53),(R (R Z4906 u15 15) u86 86),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u121 Z2128 121),(R Z5414 u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u124 Z3084 124),Z6342,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4273 u106 106),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1367,(R (R Z5007 u15 15) u103 103),Z1367,Z1367⟩,⟨Z2415,(R Z5541 u103 103),Z2415,Z2415⟩,⟨Z3352,(R Z6626 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u68 Z574 68),Z4419,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1571,(R (R Z5134 u86 86) u120 120),Z1571,Z1571⟩,⟨Z2639,(R Z5731 u103 103),Z2639,Z2639⟩,⟨Z3619,(R Z7109 u24 24),Z3619,Z3619⟩⟩,⟨⟨Z746,Z4589,Z746,Z746⟩,⟨(R u68 Z1862 68),(R (R Z5254 u87 87) u120 120),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2822 53),(R Z6014 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3829,(R Z7662 u24 24),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4165 u86 86),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1155,(R (R (R Z4927 u15 15) u87 87) u106 106),Z1155,Z1155⟩,⟨Z2208,Z5452,Z2208,Z2208⟩,⟨(R u124 Z3102 124),Z6422,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z387,Z4310,Z387,Z387⟩,⟨Z1394,(R Z5028 u15 15),Z1394,Z1394⟩,⟨(R u112 Z2484 112),(R Z5562 u120 120),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3424,Z6682,Z3424,Z3424⟩⟩,⟨⟨(R u78 Z629 78),Z4494,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u65 Z1689 65),(R Z5163 u86 86),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u124 Z2707 124),(R Z5778 u106 106),(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3689,(R Z7229 u24 24),Z3689,Z3689⟩⟩,⟨⟨(R u65 Z840 65),Z4625,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1928,(R Z5280 u87 87),Z1928,Z1928⟩,⟨(R u57 Z2926 57),(R Z6086 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨Z3877,(R Z7688 u30 30),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4193 u87 87),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1271 121),(R Z4951 u15 15),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2266 u60 60),Z5476,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z6474 u24 24),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨Z456,Z4361,Z456,Z456⟩,⟨Z1461,(R (R (R Z5062 u86 86) u87 87) u103 103),Z1461,Z1461⟩,⟨(R u112 Z2500 112),(R Z5662 u103 103),(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3530,Z6787,Z3530,Z3530⟩⟩,⟨⟨(R u78 Z683 78),(R Z4523 u103 103),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1762 u106 106),(R Z5194 u87 87),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2741 117),(R Z5812 u120 120),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3735,(R Z7428 u24 24),Z3735,Z3735⟩⟩,⟨⟨Z928,Z4674,Z928,Z928⟩,⟨Z1974,(R (R Z5309 u87 87) u120 120),Z1974,Z1974⟩,⟨(R u121 Z2944 121),(R Z6166 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩,⟨(R (R Z4052 u15 15) u86 86),(R Z7816 u64 64),(R (R Z4052 u15 15) u86 86),(R (R Z4052 u15 15) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4098 u15 15),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1008 68),(R Z4713 u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z2056 u48 48),(R Z5376 u106 106),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z3014 57),Z6298,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4246 u87 87),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1331,(R (R Z4991 u15 15) u103 103),Z1331,Z1331⟩,⟨Z2347,Z5524,Z2347,Z2347⟩,⟨(R u112 Z3293 112),(R Z6562 u30 30),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨Z544,Z4392,Z544,Z544⟩,⟨(R u78 Z1545 78),(R Z5101 u86 86),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2583,(R Z5703 u120 120),Z2583,Z2583⟩,⟨Z3587,(R Z7021 u64 64),Z3587,Z3587⟩⟩,⟨⟨(R u78 Z703 78),(R Z4572 u106 106),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u4 Z1833 4),(R (R Z5225 u87 87) u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2785 117),Z5962,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3799,(R (R Z7639 u24 24) u46 46),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4131 u86 86),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1082,(R (R (R Z4911 u15 15) u86 86) u106 106),Z1082,Z1082⟩,⟨(R Z2158 u46 46),Z5423,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u124 Z3089 124),Z6358,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u4 Z352 4),Z4281,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1373,(R (R Z5012 u15 15) u106 106),Z1373,Z1373⟩,⟨(R u112 Z2430 112),(R Z5546 u106 106),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3359,(R Z6638 u46 46),Z3359,Z3359⟩⟩,⟨⟨(R u68 Z586 68),(R Z4474 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1598,(R (R Z5142 u86 86) u103 103),Z1598,Z1598⟩,⟨Z2663,(R Z5746 u103 103),Z2663,Z2663⟩,⟨Z3641,(R (R Z7117 u24 24) u64 64),Z3641,Z3641⟩⟩,⟨⟨Z750,Z4598,Z750,Z750⟩,⟨(R u53 Z1874 53),(R (R Z5259 u87 87) u103 103),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R (R Z2881 u24 24) u64 64),(R Z6028 u64 64),(R (R Z2881 u24 24) u64 64),(R (R Z2881 u24 24) u64 64)⟩,⟨Z3835,(R (R Z7666 u24 24) u64 64),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4173 u86 86) u120 120),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R (R (R (R Z1232 u86 86) u87 87) u96 96) u120 120),(R (R Z4932 u15 15) u87 87),(R (R (R (R Z1232 u86 86) u87 87) u96 96) u120 120),(R (R (R (R Z1232 u86 86) u87 87) u96 96) u120 120)⟩,⟨Z2215,(R Z5458 u103 103),Z2215,Z2215⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6446 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4322,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1400 32),(R Z5035 u15 15),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u112 Z2488 112),Z5575,(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨Z3441,(R (R Z6698 u46 46) u64 64),Z3441,Z3441⟩⟩,⟨⟨(R u78 Z634 78),Z4506,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1712,(R Z5170 u86 86),Z1712,Z1712⟩,⟨(R u53 Z2723 53),(R (R Z5784 u106 106) u120 120),(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3707,(R (R Z7237 u24 24) u64 64),Z3707,Z3707⟩⟩,⟨⟨Z869,Z4632,Z869,Z869⟩,⟨Z1943,(R Z5286 u87 87),Z1943,Z1943⟩,⟨(R u121 Z2930 121),Z6110,(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨Z3881,(R (R Z7767 u30 30) u64 64),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4198 u87 87),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 Z1279 121),(R Z4957 u15 15),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u124 Z2276 124),Z5482,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3205,(R Z6486 u24 24),Z3205,Z3205⟩⟩,⟨⟨(R u78 Z478 78),Z4366,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1471 u30 30),(R (R Z5067 u86 86) u87 87),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u112 Z2504 112),(R (R Z5668 u106 106) u120 120),(R u112 Z2504 112),(R u112 Z2504 112)⟩,⟨Z3536,(R Z6821 u24 24),Z3536,Z3536⟩⟩,⟨⟨(R u78 Z687 78),(R Z4536 u103 103),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1782,(R Z5202 u87 87),Z1782,Z1782⟩,⟨(R u117 Z2747 117),(R Z5828 u120 120),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3741,(R (R Z7449 u30 30) u46 46),Z3741,Z3741⟩⟩,⟨⟨(R Z964 u87 87),(R Z4680 u120 120),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1981,Z5326,Z1981,Z1981⟩,⟨(R u57 Z2952 57),Z6206,(R u57 Z2952 57),(R u57 Z2952 57)⟩,⟨(R Z4064 u15 15),(R Z7827 u46 46),(R Z4064 u15 15),(R Z4064 u15 15)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27342 ok27342)

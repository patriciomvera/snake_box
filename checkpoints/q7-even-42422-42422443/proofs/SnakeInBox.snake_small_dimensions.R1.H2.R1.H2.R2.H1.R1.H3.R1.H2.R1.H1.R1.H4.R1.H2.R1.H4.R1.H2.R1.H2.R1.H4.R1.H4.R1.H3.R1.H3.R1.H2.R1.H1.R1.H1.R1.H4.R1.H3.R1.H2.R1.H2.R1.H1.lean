import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s40340 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3260687) (lf 7305766421785276301338) (lf 90119)) (node (lf 127005338443943) (lf 17046683655) (lf 127005338443943) (lf 127005338443943)) (node (lf 14161600707) (lf 123159664394326) (lf 14161600707) (lf 14161600707)) (node (lf 9076843046387410583718) (lf 1022435875822960708) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 9597722763) (lf 3260741) (lf 8560181050895361425440) (lf 9597722763)) (node (lf 103915460059277) (lf 1080989263820882020) (lf 103915460059277) (lf 103915460059277)) (node (lf 100948774286038799349235726) (lf 9298140915524447191126) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1941677) (lf 6789194529629104635916) (lf 1941677) (lf 1941677))) (node (node (lf 18522243090) (lf 3449251) (lf 1153024869840420902) (lf 18522243090)) (node (lf 1080961229026295952) (lf 139649654702126) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1108004270019068102) (lf 137999446966294) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2007219) (lf 7305658328797149446158) (lf 2007219) (lf 2007219))) (node (node (lf 999903581619568782) (lf 1008905281503756340) (lf 8191246182614638837816) (lf 999903581619568782)) (node (lf 12416639129) (lf 9298194940028278063156) (lf 12416639129) (lf 12416639129)) (node (lf 6510338129) (lf 1022413883576811558) (lf 6510338129) (lf 6510338129)) (node (lf 1153055660596461752) (lf 891803990382395414) (lf 1153055660596461752) (lf 1153055660596461752)))) (node (node (node (lf 1204359) (lf 3277083) (lf 7231862355198526914592) (lf 1204359)) (node (lf 3825541157) (lf 139646903238734) (lf 3825541157) (lf 3825541157)) (node (lf 56630151028807) (lf 139653010145376) (lf 56630151028807) (lf 56630151028807)) (node (lf 15638257833) (lf 140752723771472) (lf 15638257833) (lf 15638257833))) (node (node (lf 11610988683) (lf 3178841) (lf 8560036937906308562980) (lf 11610988683)) (node (lf 8707709976289488437388) (lf 8855274919476792344620) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16174948497) (lf 9371972933313251541088) (lf 16174948497) (lf 16174948497)) (node (lf 16040911023) (lf 7674692288364302270476) (lf 16040911023) (lf 16040911023))) (node (node (lf 3825475609) (lf 100064484048903) (lf 6936804530807277813808) (lf 3825475609)) (node (lf 6863008549520194945170) (lf 9298140893534214635566) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 123709622493337) (lf 127558583386134) (lf 123709622493337) (lf 123709622493337)) (node (lf 2072821) (lf 7010609502809062080526) (lf 2072821) (lf 2072821))) (node (node (lf 15100813457) (lf 963870384875814966) (lf 8191291220809935880252) (lf 15100813457)) (node (lf 103916399648923) (lf 1135007169977630774) (lf 103916399648923) (lf 103916399648923)) (node (lf 141302345441489) (lf 1022418282294476848) (lf 141302345441489) (lf 141302345441489)) (node (lf 1153060609606975676) (lf 891813885987192854) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 319495) (lf 3440941) (lf 7010555469509138186272) (lf 319495)) (node (lf 1400875) (lf 138552693284988) (lf 1400875) (lf 1400875)) (node (lf 5436416069) (lf 1080981565829988430) (lf 5436416069) (lf 5436416069)) (node (lf 109412288176133264657432618) (lf 7674485122781442850828) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 783705509597364358) (lf 3490145) (lf 8191201135623248773156) (lf 783705509597364358)) (node (lf 131403519221903) (lf 1008922876307046444) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698569875) (lf 1022424876948422668) (lf 14698569875) (lf 14698569875)) (node (lf 132507191877809) (lf 1153035863212032012) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14698111123) (lf 1035922481221517356) (lf 8560145030894435418160) (lf 14698111123)) (node (lf 1098981675520925874) (lf 9297996781644673400884) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1126021967331803290) (lf 1022407286104293408) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 7986667575) (lf 1153040261392826382) (lf 7986667575) (lf 7986667575))) (node (node (lf 10773132750418941878306) (lf 1008908580038639674) (lf 8191327250706466537534) (lf 10773132750418941878306)) (node (lf 139100906021037) (lf 119859250413626) (lf 139100906021037) (lf 139100906021037)) (node (lf 1859779) (lf 1022420481854636088) (lf 1859779) (lf 1859779)) (node (lf 9445881521099733975230) (lf 999906875724562454) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1106053) (lf 3227961) (lf 7010609512704666730528) (lf 1106053)) (node (lf 6862972516324592599178) (lf 1026940570734198874) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15906513093) (lf 1144052852273938510) (lf 15906513093) (lf 15906513093)) (node (lf 1941613) (lf 6493974566855176880140) (lf 1941613) (lf 1941613))) (node (node (lf 10805715085) (lf 3441003) (lf 1153035864822644772) (lf 10805715085)) (node (lf 62125695672361) (lf 8043591159733843034158) (lf 62125695672361) (lf 62125695672361)) (node (lf 47834326425623) (lf 846754801915494414) (lf 47834326425623) (lf 47834326425623)) (node (lf 974965) (lf 6493974567954688507918) (lf 974965) (lf 974965))) (node (node (lf 103364831690892) (lf 981880385204600878) (lf 8560262124484747264048) (lf 103364831690892)) (node (lf 1107989974287311026) (lf 1035944474608189492) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 69825364418639) (lf 1044959918857977888) (lf 69825364418639) (lf 69825364418639)) (node (lf 16577667257) (lf 972865486348091414) (lf 16577667257) (lf 16577667257))) (node (node (lf 8412490009117514285188) (lf 14630838362) (lf 8560262136579375169606) (lf 8412490009117514285188)) (node (lf 12819325103) (lf 14630469710) (lf 12819325103) (lf 12819325103)) (node (lf 9003074085041039229092) (lf 972880880249536572) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3514795) (lf 6493974574551758274586) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 155659) (lf 3277077) (lf 7674737332057157451802) (lf 155659)) (node (lf 127005875364007) (lf 117656670355534) (lf 127005875364007) (lf 127005875364007)) (node (lf 178125716103234) (lf 138552827412566) (lf 178125716103234) (lf 178125716103234)) (node (lf 57731273498697) (lf 140754334285892) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10403045515) (lf 3211591) (lf 8560226086891635212320) (lf 10403045515)) (node (lf 103915728511117) (lf 1144040758250029158) (lf 103915728511117) (lf 103915728511117)) (node (lf 62127843434569) (lf 9371954913417183887446) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584211023) (lf 7674638245168773726220) (lf 7584211023) (lf 7584211023))) (node (node (lf 10256632912558071889926) (lf 3391869) (lf 1153025969352065062) (lf 10256632912558071889926)) (node (lf 3959857203) (lf 1035923578652573742) (lf 3959857203) (lf 3959857203)) (node (lf 53332287348809) (lf 124806381305878) (lf 53332287348809) (lf 53332287348809)) (node (lf 2023603) (lf 6936768483318561112078) (lf 2023603) (lf 2023603))) (node (node (lf 158331889188880) (lf 1035926879402246196) (lf 7231979464182001549372) (lf 158331889188880)) (node (lf 1531963) (lf 12214452278) (lf 1531963) (lf 1531963)) (node (lf 53332689952801) (lf 1130506871703568422) (lf 53332689952801) (lf 53332689952801)) (node (lf 1007707) (lf 140748628738070) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1335435) (lf 3277089) (lf 1153011675298037792) (lf 1335435)) (node (lf 7046897705) (lf 119860995596378) (lf 7046897705) (lf 7046897705)) (node (lf 98531217785703672605851654) (lf 139653278580836) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1080992019110461608) (lf 1044959922616074328) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1187981) (lf 3342681) (lf 7010555471708161441828) (lf 1187981)) (node (lf 26941189316623) (lf 119858310889516) (lf 26941189316623) (lf 26941189316623)) (node (lf 6107619411) (lf 124805710831654) (lf 6107619411) (lf 6107619411)) (node (lf 62129856913457) (lf 8191210129628363997196) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14563942553) (lf 810742499852582956) (lf 1153022671488221232) (lf 14563942553)) (node (lf 4094107701) (lf 9298194936729743179822) (lf 4094107701) (lf 4094107701)) (node (lf 1794139) (lf 1022407285701640218) (lf 1794139) (lf 1794139)) (node (lf 16980549861) (lf 1153025967741452302) (lf 16980549861) (lf 16980549861))) (node (node (lf 87650737709102135901454371) (lf 1008906381149601846) (lf 8560262131081817030716) (lf 87650737709102135901454371)) (node (lf 9224218816401005428890) (lf 8486466144289054965814) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1013431976446263456) (lf 1022421580829409328) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 14093884496544902529118) (lf 140749836845078) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1630343) (lf 3440943) (lf 7969786161343779700768) (lf 1630343)) (node (lf 3959808043) (lf 1008923973201428566) (lf 3959808043) (lf 3959808043)) (node (lf 7047094345) (lf 1080983764853276750) (lf 7047094345) (lf 7047094345)) (node (lf 1941707) (lf 792710503452557324) (lf 1941707) (lf 1941707))) (node (node (lf 3288473615) (lf 3424613) (lf 7674701308757696561188) (lf 3288473615)) (node (lf 131403384938639) (lf 8043744281021662281772) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098997070630109380) (lf 1022439170599796748) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 141303419347121) (lf 1153049057351761932) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12550627475) (lf 1135001673158066220) (lf 8191237171017337569328) (lf 12550627475)) (node (lf 1499191) (lf 119858847760436) (lf 1499191) (lf 1499191)) (node (lf 23354671194) (lf 846764697520144416) (lf 23354671194) (lf 23354671194)) (node (lf 2023607) (lf 792718200033984534) (lf 2023607) (lf 2023607))) (node (node (lf 10773348927599370633253) (lf 1080966172666970119) (lf 1153049060707205182) (lf 10773348927599370633253)) (node (lf 16980091061) (lf 131953878499386) (lf 16980091061) (lf 16980091061)) (node (lf 57731139018789) (lf 1022431476971077688) (lf 57731139018789) (lf 57731139018789)) (node (lf 17249067249) (lf 1044943972181000214) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1187973) (lf 3391803) (lf 7231979448788838760480) (lf 1187973)) (node (lf 33538124898341) (lf 1135026961791287386) (lf 33538124898341) (lf 33538124898341)) (node (lf 129756332376260) (lf 1026940576035799130) (lf 129756332376260) (lf 129756332376260)) (node (lf 8389501029) (lf 7305631306099873546252) (lf 8389501029) (lf 8389501029))) (node (node (lf 14027071633) (lf 3375473) (lf 6789194543922755797030) (lf 14027071633)) (node (lf 11216124826914795094032) (lf 9297969756748374245422) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 103367511432038939215151126) (lf 1130512367651176462) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1007735) (lf 7674566188674247294990) (lf 1007735) (lf 1007735))) (node (node (lf 12819112091) (lf 1080959577006932014) (lf 1153049059767681072) (lf 12819112091)) (node (lf 1515577) (lf 9298122882434240004148) (lf 1515577) (lf 1515577)) (node (lf 140202833862875) (lf 1022408385884373028) (lf 140202833862875) (lf 140202833862875)) (node (lf 16443580633) (lf 792723697592205334) (lf 16443580633) (lf 16443580633))) (node (node (lf 1368103) (lf 15301910628) (lf 1153049061244076102) (lf 1368103)) (node (lf 140200551833775) (lf 16107044942) (lf 140200551833775) (lf 140200551833775)) (node (lf 1892455) (lf 1044938474623098940) (lf 1892455) (lf 1892455)) (node (lf 3227913) (lf 8560027925209495666714) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 548883) (lf 3211543) (lf 1153035864151556122) (lf 548883)) (node (lf 8486322024707362447494) (lf 123154228576334) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 178127595176005) (lf 126458467762266) (lf 178127595176005) (lf 178127595176005)) (node (lf 108807456308923179341512744) (lf 1130525565549002822) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13624369291) (lf 3440975) (lf 1153040262600785952) (lf 13624369291)) (node (lf 130304812884133) (lf 95669054717996) (lf 130304812884133) (lf 130304812884133)) (node (lf 62128917192777) (lf 8412724223781565628506) (lf 62128917192777) (lf 62128917192777)) (node (lf 7449927727) (lf 1153018271025725452) (lf 7449927727) (lf 7449927727))) (node (node (lf 1253401) (lf 3539325) (lf 7969930279830390702118) (lf 1253401)) (node (lf 12550840499) (lf 981901278676992046) (lf 12550840499) (lf 12550840499)) (node (lf 1549291054346862616) (lf 124807186710550) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 1859795) (lf 7674638246268285353998) (lf 1859795) (lf 1859795))) (node (node (lf 1297089471455625232) (lf 837769595174993974) (lf 8191210156016643063868) (lf 1297089471455625232)) (node (lf 94905178124558541550665770) (lf 123157516910646) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332287299617) (lf 1022425978204897318) (lf 53332287299617) (lf 53332287299617)) (node (lf 2056411) (lf 882802288551657494) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1597603) (lf 3260709) (lf 7231871362397781671968) (lf 1597603)) (node (lf 15637749927) (lf 125358553735268) (lf 15637749927) (lf 15637749927)) (node (lf 126457193447558) (lf 138554572243056) (lf 126457193447558) (lf 126457193447558)) (node (lf 893003) (lf 1130531064717836382) (lf 893003) (lf 893003))) (node (node (lf 9961448974183116652550) (lf 3490139) (lf 8560081973902582349860) (lf 9961448974183116652550)) (node (lf 91277957943849737030778894) (lf 131952938975276) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14430150867) (lf 1022401787203895308) (lf 14430150867) (lf 14430150867)) (node (lf 13577312605488510992464) (lf 7674728317161321299980) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 50031738707987) (lf 11543830572) (lf 7674692308155511570480) (lf 50031738707987)) (node (lf 93091568025198314593337380) (lf 7896026217641687826484) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 50033349713947) (lf 1022421579353014298) (lf 50033349713947) (lf 50033349713947)) (node (lf 16443547829) (lf 7674737325460087685134) (lf 16443547829) (lf 16443547829))) (node (node (lf 11476983971) (lf 1135007170716205110) (lf 1153049060572987452) (lf 11476983971)) (node (lf 68723570860085) (lf 9298167919530025418806) (lf 68723570860085) (lf 68723570860085)) (node (lf 1153045214162190496) (lf 1022431476434206768) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 115457101795695841518534718) (lf 1044938474622779414) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 598023) (lf 3260721) (lf 6936804522011184791584) (lf 598023)) (node (lf 11611234467) (lf 1035945570965700694) (lf 11611234467) (lf 11611234467)) (node (lf 1663171) (lf 1080987063388209230) (lf 1663171) (lf 1663171)) (node (lf 1958091) (lf 936825693675896844) (lf 1958091) (lf 1958091))) (node (node (lf 5435957261) (lf 3424615) (lf 7674728330355460833316) (lf 5435957261)) (node (lf 8781442908838841073806) (lf 8486484153190006341676) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 134154714497220) (lf 124804099391502) (lf 134154714497220) (lf 134154714497220)) (node (lf 132506789224625) (lf 828740400520019982) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14698373275) (lf 837765197128482862) (lf 7969885249331675054128) (lf 14698373275)) (node (lf 34638307581975) (lf 131953475846196) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332690034767) (lf 1022424878290599968) (lf 53332690034767) (lf 53332690034767)) (node (lf 16577781975) (lf 747685501624123414) (lf 16577781975) (lf 16577781975))) (node (node (lf 99517413499043) (lf 1105998) (lf 8560226106682844512324) (lf 99517413499043)) (node (lf 34638576148527) (lf 1080966172667134010) (lf 34638576148527) (lf 34638576148527)) (node (lf 107598678076771388835266596) (lf 140754334187576) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 17249050849) (lf 1044949469739221014) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1384593) (lf 3522875) (lf 8191210140623480274976) (lf 1384593)) (node (lf 33538124849165) (lf 1026943869269082208) (lf 33538124849165) (lf 33538124849165)) (node (lf 129755929673868) (lf 1035951073825439840) (lf 129755929673868) (lf 129755929673868)) (node (lf 16980517101) (lf 8560009903114404757516) (lf 16980517101) (lf 16980517101))) (node (node (lf 188435) (lf 3482023) (lf 8560081975002093977638) (lf 188435)) (node (lf 132503030849705) (lf 14228504622) (lf 132503030849705) (lf 132503030849705)) (node (lf 122610110881991) (lf 1130525561790906382) (lf 122610110881991) (lf 122610110881991)) (node (lf 811091) (lf 1153009475066789902) (lf 811091) (lf 811091))) (node (node (lf 14966841505) (lf 837768495663366196) (lf 1153024871048380472) (lf 14966841505)) (node (lf 1405154423445291048) (lf 9371927873127721943092) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 17114603743) (lf 1130506871569350692) (lf 17114603743) (lf 17114603743)) (node (lf 17248886969) (lf 882795691481792534) (lf 17248886969) (lf 17248886969))) (node (node (lf 56628540203047) (lf 15436144742) (lf 8560289163674697580624) (lf 56628540203047)) (node (lf 1597507) (lf 14631469146) (lf 1597507) (lf 1597507)) (node (lf 108203214782563297027211302) (lf 140754334220348) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3178765) (lf 7674638252865355120666) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204357) (lf 3326231) (lf 6493992592248802672672) (lf 1204357)) (node (lf 3288670247) (lf 126452763508814) (lf 3288670247) (lf 3288670247)) (node (lf 15369674949) (lf 125359358771296) (lf 15369674949) (lf 15369674949)) (node (lf 132506789404901) (lf 1022439175163199568) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 147335631970314) (lf 3244369) (lf 6494001601647080685604) (lf 147335631970314)) (node (lf 8707709976289488486564) (lf 810742496161595436) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 101553901350691461298454544) (lf 9371972930014716657754) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175194343) (lf 7969822179145682452492) (lf 16175194343) (lf 16175194343))) (node (node (lf 5972893719) (lf 3441023) (lf 8560262118987189125158) (lf 5972893719)) (node (lf 12282388643) (lf 1135023666007867438) (lf 12282388643) (lf 12282388643)) (node (lf 15101272279) (lf 124808529051670) (lf 15101272279) (lf 15101272279)) (node (lf 2007157) (lf 1153018271159943182) (lf 2007157) (lf 2007157))) (node (node (lf 1843361) (lf 100064484245558) (lf 7674737350748855124028) (lf 1843361)) (node (lf 94905178124557991190806554) (lf 138550679928886) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123710025179297) (lf 1130525563401519142) (lf 123710025179297) (lf 123710025179297)) (node (lf 141304224719037) (lf 1044931877552914454) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1613957) (lf 3227943) (lf 8560036935707285307424) (lf 1613957)) (node (lf 12416589993) (lf 126458065379430) (lf 12416589993) (lf 12416589993)) (node (lf 4899528773) (lf 131955623329870) (lf 4899528773) (lf 4899528773)) (node (lf 909355) (lf 140754334580840) (lf 909355) (lf 909355))) (node (node (lf 9961593105863866925062) (lf 3318163) (lf 8560118002699601379364) (lf 9961593105863866925062)) (node (lf 105015240155303) (lf 1026915279751987244) (lf 105015240155303) (lf 105015240155303)) (node (lf 14698602707) (lf 1022413881831981068) (lf 14698602707) (lf 14698602707)) (node (lf 141303419363561) (lf 1153030365653811212) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1269899) (lf 981879285692973100) (lf 1153024870511509552) (lf 1269899)) (node (lf 103916265447589) (lf 9297978767246163886132) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610245001371) (lf 1022435873004388378) (lf 122610245001371) (lf 122610245001371)) (node (lf 8523800663) (lf 8191291195521168441358) (lf 8523800663) (lf 8523800663))) (node (node (lf 1351717) (lf 102259816349703) (lf 7969930293024530235454) (lf 1351717)) (node (lf 103916399665325) (lf 9298239977124063477814) (lf 103916399665325) (lf 103916399665325)) (node (lf 811075) (lf 1044959919931719728) (lf 811075) (lf 811075)) (node (lf 141304358756543) (lf 999903577189629974) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 335897) (lf 3473717) (lf 7674674284960909033504) (lf 335897)) (node (lf 12550791339) (lf 1144031962022789206) (lf 12550791339) (lf 12550791339)) (node (lf 14698504331) (lf 1135033558256894030) (lf 14698504331) (lf 14698504331)) (node (lf 2056395) (lf 6493947545257412608012) (lf 2056395) (lf 2056395))) (node (node (lf 9731956877) (lf 3260777) (lf 1153030367264423972) (lf 9731956877)) (node (lf 1450033) (lf 9298194935630231552044) (lf 1450033) (lf 1450033)) (node (lf 48934106587159) (lf 1022408384407977998) (lf 48934106587159) (lf 48934106587159)) (node (lf 8892402629997261095088) (lf 1044913185855029262) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12684894349) (lf 95666437734446) (lf 7969930285327948841008) (lf 12684894349)) (node (lf 105015777091751) (lf 1035926877187457076) (lf 105015777091751) (lf 105015777091751)) (node (lf 69825498701903) (lf 1130517866417356832) (lf 69825498701903) (lf 69825498701903)) (node (lf 17249001689) (lf 855771894291628054) (lf 17249001689) (lf 17249001689))) (node (node (lf 125905692598437) (lf 14362386518) (lf 8191291226307494019142) (lf 125905692598437)) (node (lf 1432213954964701230) (lf 9298140900131284402234) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 128108474179749) (lf 1022425979681292348) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195139) (lf 140751984590870) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1006739467) (lf 3547567) (lf 7674728328156437577760) (lf 1006739467)) (node (lf 103915728511147) (lf 1135030260460388448) (lf 103915728511147) (lf 103915728511147)) (node (lf 52232238784527) (lf 1135039061720793200) (lf 52232238784527) (lf 52232238784527)) (node (lf 1941733) (lf 8191093036038052151308) (lf 1941733) (lf 1941733))) (node (node (lf 12013756563) (lf 3424627) (lf 7674674288259443916838) (lf 12013756563)) (node (lf 797232803100295312) (lf 125356003328046) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 135804653068487) (lf 140747018821646) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023669) (lf 8560027918612425900046) (lf 2023669) (lf 2023669))) (node (node (lf 14966841487) (lf 116560313229364) (lf 1153025970560024632) (lf 14966841487)) (node (lf 101717107974313) (lf 9371954894725486215220) (lf 101717107974313) (lf 101717107974313)) (node (lf 17114587351) (lf 1022435873675477028) (lf 17114587351) (lf 17114587351)) (node (lf 1153056760913526968) (lf 792724797103849494) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 88859811120685952419553286) (lf 16912523388) (lf 1153049062854688862) (lf 88859811120685952419553286)) (node (lf 13356277955) (lf 16107864176) (lf 13356277955) (lf 13356277955)) (node (lf 131407143297191) (lf 1130525565012131902) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293453) (lf 8560117997202043240474) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 155655) (lf 3178773) (lf 8191210137324945391642) (lf 155655)) (node (lf 100617059360931) (lf 17046757502) (lf 100617059360931) (lf 100617059360931)) (node (lf 14161633475) (lf 125358687682646) (lf 14161633475) (lf 14161633475)) (node (lf 9076870067985174806694) (lf 1022439174357893188) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10403029131) (lf 3293509) (lf 1153030366995988512) (lf 10403029131)) (node (lf 103915728511141) (lf 1135032459483644004) (lf 103915728511141) (lf 103915728511141)) (node (lf 100949364644900102929465358) (lf 9371927891819419615318) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1957999) (lf 6936768482219049484300) (lf 1957999) (lf 1957999))) (node (node (lf 151736094490642) (lf 3187075) (lf 7231979452087373643814) (lf 151736094490642)) (node (lf 1080961228892078224) (lf 981880382318821422) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1108007568621101254) (lf 124805575901206) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 2056439) (lf 8191102044336818536462) (lf 2056439) (lf 2056439))) (node (node (lf 122058542678158) (lf 1008905279020367879) (lf 8191291218610912624696) (lf 122058542678158)) (node (lf 12416622761) (lf 9372080995515052818484) (lf 12416622761) (lf 12416622761)) (node (lf 6510338081) (lf 1022418281623388198) (lf 6510338081) (lf 6510338081)) (node (lf 2056315) (lf 936839987327189014) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1335431) (lf 3178785) (lf 7305649331493499338784) (lf 1335431)) (node (lf 7046766629) (lf 139647037456462) (lf 7046766629) (lf 7046766629)) (node (lf 56630687899719) (lf 126459138850916) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175145189) (lf 140754334384208) (lf 16175145189) (lf 16175145189))) (node (node (lf 1155211) (lf 3211609) (lf 1153012775078117412) (lf 1155211)) (node (lf 1433647) (lf 11543363628) (lf 1433647) (lf 1433647)) (node (lf 132506252353681) (lf 8855473106447699329120) (lf 132506252353681) (lf 132506252353681)) (node (lf 17114718383) (lf 8191201122429109239820) (lf 17114718383) (lf 17114718383))) (node (node (lf 5972959257) (lf 8926117895) (lf 7674674293757002055728) (lf 5972959257)) (node (lf 1482805) (lf 8412724199592309817390) (lf 1482805) (lf 1482805)) (node (lf 14564368537) (lf 17181728790) (lf 14564368537) (lf 14564368537)) (node (lf 2007269) (lf 7674692289463813898254) (lf 2007269) (lf 2007269))) (node (node (lf 1335331) (lf 981884783251111990) (lf 8560226102284798001212) (lf 1335331)) (node (lf 9224227824150620029098) (lf 1080980471016194102) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709622460577) (lf 846773493613166640) (lf 123709622460577) (lf 123709622460577)) (node (lf 1153060609606910140) (lf 936849882931986454) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 581639) (lf 3457325) (lf 7231916398394055458848) (lf 581639)) (node (lf 3154485291) (lf 139652204896382) (lf 3154485291) (lf 3154485291)) (node (lf 5973286981) (lf 1135024762163740750) (lf 5973286981) (lf 5973286981)) (node (lf 1958125) (lf 1152999579327774732) (lf 1958125) (lf 1958125))) (node (node (lf 1187857) (lf 3514795) (lf 8560136017098110894116) (lf 1187857)) (node (lf 96218744414351) (lf 1035944474071318572) (lf 96218744414351) (lf 96218744414351)) (node (lf 8043744303020015894674) (lf 1022425976460066828) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 141303419347177) (lf 8560262104693537964044) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12550627467) (lf 1035922479140667399) (lf 1153025970023153712) (lf 12550627467)) (node (lf 1098979476296319140) (lf 12080234548) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1126020317460381850) (lf 1022408385615937568) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2089207) (lf 8560289127390813863950) (lf 2089207) (lf 2089207))) (node (node (lf 10773348923201055662114) (lf 1008908580172857402) (lf 1153040264614051902) (lf 10773348923201055662114)) (node (lf 16980091067) (lf 123157785346106) (lf 16980091067) (lf 16980091067)) (node (lf 1859747) (lf 1022424879901212728) (lf 1859747) (lf 1859747)) (node (lf 9408965512754617893054) (lf 1044942872669356054) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1187975) (lf 3277113) (lf 7674692299359418548256) (lf 1187975)) (node (lf 1417261) (lf 1026940570868416602) (lf 1417261) (lf 1417261)) (node (lf 14027366541) (lf 981902380738756694) (lf 14027366541) (lf 14027366541)) (node (lf 7584194661) (lf 6789122472035066576908) (lf 7584194661) (lf 7584194661))) (node (node (lf 11879456909) (lf 3457387) (lf 1153040262869221412) (lf 11879456909)) (node (lf 62125695672337) (lf 8264952088618760306734) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232641372183) (lf 1022420479036063758) (lf 52232641372183) (lf 52232641372183)) (node (lf 958563) (lf 6789122473134578204686) (lf 958563) (lf 958563))) (node (node (lf 12617728140) (lf 1008901982968873006) (lf 1153040263674527792) (lf 12617728140)) (node (lf 1107986675685277862) (lf 1080980470881976372) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 12913153249393756520526) (lf 1130531060557086752) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 17248985321) (lf 999887084514967574) (lf 17248985321) (lf 17248985321))) (node (node (lf 8412526037914533249156) (lf 15033475168) (lf 1153040265150922822) (lf 8412526037914533249156)) (node (lf 140200551866543) (lf 15033172046) (lf 140200551866543) (lf 140200551866543)) (node (lf 8707908163813707907236) (lf 1022435875286089788) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3383707) (lf 7010483408616565243930) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 286731) (lf 3293461) (lf 7969930273233320935450) (lf 286731)) (node (lf 6715398561535624495238) (lf 117656804573262) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1459221259681833026) (lf 139652339056726) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 62129454243913) (lf 1022431477910601798) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 11476787339) (lf 3260743) (lf 1153035864554209312) (lf 11476787339)) (node (lf 130304812916909) (lf 1135039056553410672) (lf 130304812916909) (lf 130304812916909)) (node (lf 62128917192783) (lf 9371972927815693402198) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584210991) (lf 7969786150348663422988) (lf 7584210991) (lf 7584210991))) (node (node (lf 10256777027746147745798) (lf 3416479) (lf 7674728331454972461094) (lf 10256777027746147745798)) (node (lf 3557187619) (lf 1080959575597367342) (lf 3557187619) (lf 3557187619)) (node (lf 12691792317210438467608) (lf 138000520839190) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2056419) (lf 7010555459613533536270) (lf 2056419) (lf 2056419))) (node (node (lf 1297089471455625232) (lf 1080962875541815348) (lf 7305766440476973973564) (lf 1297089471455625232)) (node (lf 34638710399003) (lf 14228570166) (lf 34638710399003) (lf 34638710399003)) (node (lf 6510288977) (lf 1022421580158320678) (lf 6510288977) (lf 6510288977)) (node (lf 1007675) (lf 828759092217905174) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1597579) (lf 3522851) (lf 6494001599448057430048) (lf 1597579)) (node (lf 11342766245) (lf 119860995612762) (lf 11342766245) (lf 11342766245)) (node (lf 98531217821732469624815622) (lf 131956831289446) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909421) (lf 140752723837016) (lf 909421) (lf 909421))) (node (node (lf 11611021453) (lf 3359067) (lf 7674638258362913259556) (lf 11611021453)) (node (lf 34637904994319) (lf 123156845821996) (lf 34637904994319) (lf 34637904994319)) (node (lf 5839151123) (lf 138001326563388) (lf 5839151123) (lf 5839151123)) (node (lf 62129722695761) (lf 8560145011103226118156) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14564139161) (lf 837764097616855084) (lf 7010609521500759752752) (lf 14564139161)) (node (lf 3825639461) (lf 100067638165556) (lf 3825639461) (lf 3825639461)) (node (lf 6376087579) (lf 1022413882771505178) (lf 6376087579) (lf 6376087579)) (node (lf 16980549845) (lf 7674728318260832927758) (lf 16980549845) (lf 16980549845))) (node (node (lf 11208532131) (lf 1035927978913873974) (lf 1153040264479834172) (lf 11208532131)) (node (lf 9224227823600260169882) (lf 8855419040162426601526) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1153045214564909216) (lf 1022424879364341808) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 14093884496544902529086) (lf 855787287454646294) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 139271) (lf 3457327) (lf 8191147090228696973344) (lf 139271)) (node (lf 3959775267) (lf 1008923973335646294) (lf 3959775267) (lf 3959775267)) (node (lf 7047159881) (lf 1135026961187029070) (lf 7047159881) (lf 7047159881)) (node (lf 1941675) (lf 828739301008392204) (lf 1941675) (lf 1941675))) (node (node (lf 5435957263) (lf 3457381) (lf 8191210142822503530532) (lf 5435957263)) (node (lf 131404458745999) (lf 8265105209906579554348) (lf 131404458745999) (lf 131404458745999)) (node (lf 118761551708356) (lf 1044959917515800588) (lf 118761551708356) (lf 118761551708356)) (node (lf 132507057660081) (lf 720654007852515342) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14698111123) (lf 1144008871808172039) (lf 8560172052492199690288) (lf 14698111123)) (node (lf 34638441930791) (lf 123157382692916) (lf 34638441930791) (lf 34638441930791)) (node (lf 23354900576) (lf 1022420480244023328) (lf 23354900576) (lf 23354900576)) (node (lf 17114783975) (lf 936833390257324054) (lf 17114783975) (lf 17114783975))) (node (node (lf 95119098552483) (lf 1135009369605242938) (lf 7674737355146901635140) (lf 95119098552483)) (node (lf 16980091053) (lf 138550948364346) (lf 16980091053) (lf 16980091053)) (node (lf 107598678076773038304280644) (lf 1022439173552586808) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 17249067233) (lf 140750776483862) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1253509) (lf 3440955) (lf 7305766425083811184672) (lf 1253509)) (node (lf 33538393350181) (lf 1135026961925505114) (lf 33538393350181) (lf 33538393350181)) (node (lf 114362766885004) (lf 1035947775290556506) (lf 114362766885004) (lf 114362766885004)) (node (lf 7315693613) (lf 7674566187574735667212) (lf 7315693613) (lf 7315693613))) (node (node (lf 14027202705) (lf 3408241) (lf 6936768496512700645414) (lf 14027202705)) (node (lf 97318524526761) (lf 100067235512366) (lf 97318524526761) (lf 97318524526761)) (node (lf 103367511432038389123694614) (lf 1022431474152505358) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 974947) (lf 7969714093854136991758) (lf 974947) (lf 974947))) (node (node (lf 14966595739) (lf 1135002772669693998) (lf 7010609525898806263864) (lf 14966595739)) (node (lf 31339772813353) (lf 9371909858729212428340) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101321435) (lf 1022418281489170468) (lf 15101321435) (lf 15101321435)) (node (lf 16443580601) (lf 828752495148040214) (lf 16443580601) (lf 16443580601))) (node (node (lf 30239724216359) (lf 15301927012) (lf 8191327260602071187536) (lf 30239724216359)) (node (lf 17114325175) (lf 16912449614) (lf 17114325175) (lf 17114325175)) (node (lf 57731273252903) (lf 1044959920737026108) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260681) (lf 6789194537325686030362) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 548899) (lf 3227927) (lf 8560262112390119358490) (lf 548899)) (node (lf 8486322024707295297670) (lf 123154362794062) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14295802051) (lf 131956025983066) (lf 14295802051) (lf 14295802051)) (node (lf 13282128667113555558440) (lf 1044959921408114758) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7453250302387237781643) (lf 3457359) (lf 8560289137286418513952) (lf 7453250302387237781643)) (node (lf 130303739076749) (lf 954858790057263148) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192721) (lf 8855446081551400173658) (lf 62128917192721) (lf 62128917192721)) (node (lf 8523735119) (lf 7231952416195958210572) (lf 8523735119) (lf 8523735119))) (node (node (lf 204823) (lf 3359103) (lf 8191291208715307974694) (lf 204823)) (node (lf 12148170915) (lf 1008922876441264174) (lf 12148170915) (lf 12148170915)) (node (lf 123709622509781) (lf 124807723646998) (lf 123709622509781) (lf 123709622509781)) (node (lf 1859763) (lf 7969786151448175050766) (lf 1859763) (lf 1859763))) (node (node (lf 1297089471455625232) (lf 12214902838) (lf 8560145037491505184828) (lf 1297089471455625232)) (node (lf 94905178124558541550665754) (lf 125356540198966) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12986944728738332016672) (lf 1130512369261789222) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 2056379) (lf 936845484885409814) (lf 2056379) (lf 2056379)))) (node (node (node (lf 7158066364012550996100) (lf 3309861) (lf 7305658338692754096160) (lf 7158066364012550996100)) (node (lf 11879653541) (lf 125358553464839) (lf 11879653541) (lf 11879653541)) (node (lf 1035945575395639430) (lf 139654083887216) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 892971) (lf 140752723886174) (lf 892971) (lf 892971))) (node (node (lf 9961593089371192508422) (lf 3244381) (lf 1153018272636338212) (lf 9961593089371192508422)) (node (lf 97318524510375) (lf 138550008840236) (lf 97318524510375) (lf 97318524510375)) (node (lf 14698586323) (lf 1022405085738827788) (lf 14698586323) (lf 14698586323)) (node (lf 13577312605488510992432) (lf 8191237151226128269324) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1270046982567772170) (lf 94567060324396) (lf 7969840213335401267248) (lf 1270046982567772170)) (node (lf 103916265447603) (lf 8043600170231632674868) (lf 103916265447603) (lf 103916265447603)) (node (lf 104576584825607806998102042) (lf 1022424877887946778) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16443416757) (lf 8560181040999756775438) (lf 16443416757) (lf 16443416757))) (node (node (lf 12013854883) (lf 1144014369970962486) (lf 7674728344649111994430) (lf 12013854883)) (node (lf 68723570860077) (lf 8486529194683838267446) (lf 68723570860077) (lf 68723570860077)) (node (lf 1859683) (lf 1022435874480783408) (lf 1859683) (lf 1859683)) (node (lf 141304358953183) (lf 140750105313302) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 204817) (lf 3309873) (lf 7010591498306157215776) (lf 204817)) (node (lf 12550774955) (lf 1080981567373705302) (lf 12550774955) (lf 12550774955)) (node (lf 1794251) (lf 1135030259721961550) (lf 1794251) (lf 1794251)) (node (lf 1958059) (lf 999876089398607884) (lf 1958059) (lf 1958059))) (node (node (lf 3288604689) (lf 3457383) (lf 8560172045895129923620) (lf 3288604689)) (node (lf 8781505959783715651726) (lf 9371927868729675431980) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 134154915848388) (lf 137998238924814) (lf 134154915848388) (lf 134154915848388)) (node (lf 141303419117745) (lf 891790796242731022) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10805797005) (lf 11678031918) (lf 8191246178216592326704) (lf 10805797005)) (node (lf 93696104730989123407855654) (lf 138550545711156) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 69825498701915) (lf 1022425977802244128) (lf 69825498701915) (lf 69825498701915)) (node (lf 16577781943) (lf 792721498568917014) (lf 16577781943) (lf 16577781943))) (node (node (lf 125905692565667) (lf 1736837) (lf 1153035866970128452) (lf 125905692565667)) (node (lf 69823216705591) (lf 1135009369000886330) (lf 69823216705591) (lf 69823216705591)) (node (lf 130307766132901) (lf 882808887701962812) (lf 130307766132901) (lf 130307766132901)) (node (lf 17248952545) (lf 140751447654422) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1384601) (lf 3309885) (lf 8560145022098342395936) (lf 1384601)) (node (lf 90673421238059478307651620) (lf 1026943869403299936) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 129756332327052) (lf 1135030265627770976) (lf 129756332327052) (lf 129756332327052)) (node (lf 1974509) (lf 1153009474932572172) (lf 1974509) (lf 1974509))) (node (node (lf 221203) (lf 3506545) (lf 1153018272770555942) (lf 221203)) (node (lf 132503030849681) (lf 117659421818926) (lf 132503030849681) (lf 132503030849681)) (node (lf 135804653084887) (lf 1044959917650018318) (lf 135804653084887) (lf 135804653084887)) (node (lf 811059) (lf 6493992582353198022670) (lf 811059) (lf 811059))) (node (node (lf 12819062927) (lf 12080685108) (lf 7674701319752812838968) (lf 12819062927)) (node (lf 11511025036863824265240) (lf 8412724202890844700724) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 140202699612375) (lf 1022424878559035428) (lf 140202699612375) (lf 140202699612375)) (node (lf 17248755897) (lf 936838887815544854) (lf 17248755897) (lf 17248755897))) (node (node (lf 88858040197222780681601030) (lf 16107217008) (lf 1153043564356943952) (lf 88858040197222780681601030)) (node (lf 4765294659) (lf 15034122336) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777095) (lf 1022431477373730878) (lf 131407277777095) (lf 131407277777095)) (node (lf 3195149) (lf 8560081968405024210970) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1335429) (lf 3162395) (lf 6789140497428692369440) (lf 1335429)) (node (lf 3825541159) (lf 126452897726542) (lf 3825541159) (lf 3825541159)) (node (lf 1026937276495052932) (lf 126458870415456) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638257893) (lf 1130525566220091472) (lf 15638257893) (lf 15638257893))) (node (node (lf 147337511018506) (lf 3424599) (lf 6936723459416915230756) (lf 147337511018506)) (node (lf 8707655931444491223180) (lf 100067101294636) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12396716473473078722576) (lf 9371981937213971415130) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 17114734831) (lf 8560117989505461846028) (lf 17114734831) (lf 17114734831))) (node (node (lf 270361) (lf 3473791) (lf 1153040263003439142) (lf 270361)) (node (lf 12282388627) (lf 1144030865262624814) (lf 12282388627) (lf 12282388627)) (node (lf 123709622509721) (lf 124809065988118) (lf 123709622509721) (lf 123709622509721)) (node (lf 8389566565) (lf 7674674275065304383502) (lf 8389566565) (lf 8389566565))) (node (node (lf 15100813465) (lf 100060793061383) (lf 8191246184813662093372) (lf 15100813465)) (node (lf 105016045559987) (lf 139650191573046) (lf 105016045559987) (lf 105016045559987)) (node (lf 141302345490641) (lf 1044959919260631078) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304224653501) (lf 140749299908630) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1105927) (lf 3260711) (lf 1153012774809681952) (lf 1105927)) (node (lf 15637815465) (lf 131955623501936) (lf 15637815465) (lf 15637815465)) (node (lf 5436416071) (lf 138552693194830) (lf 5436416071) (lf 5436416071)) (node (lf 811051) (lf 5903597691702104670220) (lf 811051) (lf 811051))) (node (node (lf 96216999387275) (lf 3342687) (lf 1153022670682914852) (lf 96216999387275)) (node (lf 97318524477583) (lf 1035922479140945964) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430134467) (lf 1022418279878557708) (lf 14430134467) (lf 14430134467)) (node (lf 132507192074449) (lf 7969930265536739541004) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1532059) (lf 1008900883457245228) (lf 7305766433879904206896) (lf 1532059)) (node (lf 134702591025317) (lf 9371765743541136310324) (lf 134702591025317) (lf 134702591025317)) (node (lf 120410684874907) (lf 1044959918455324698) (lf 120410684874907) (lf 120410684874907)) (node (lf 8523800631) (lf 8560226076996030562318) (lf 8523800631) (lf 8523800631))) (node (node (lf 55528894275619) (lf 102263641718842) (lf 8191291221909447508030) (lf 55528894275619)) (node (lf 12685107381) (lf 12482887738) (lf 12685107381) (lf 12685107381)) (node (lf 811043) (lf 140752723509296) (lf 811043) (lf 811043)) (node (lf 140203773386943) (lf 1044939574134423574) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 598041) (lf 3473719) (lf 7969822190140798730272) (lf 598041)) (node (lf 11745452171) (lf 1144031962157006934) (lf 11745452171) (lf 11745452171)) (node (lf 14027415749) (lf 1144040757645852750) (lf 14027415749) (lf 14027415749)) (node (lf 2056363) (lf 7674539165976971395084) (lf 2056363) (lf 2056363))) (node (node (lf 10805715087) (lf 3309929) (lf 7969930278730879074340) (lf 10805715087)) (node (lf 62125695688749) (lf 98967723868206) (lf 62125695688749) (lf 62125695688749)) (node (lf 52232775721031) (lf 1130494775464869902) (lf 52232775721031) (lf 52232775721031)) (node (lf 9445818464107209818288) (lf 140747017994254) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 103364831690892) (lf 95666571952174) (lf 8191291214212866113584) (lf 103364831690892)) (node (lf 105015642841255) (lf 1135006070466002996) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232909938767) (lf 1022435873407041568) (lf 52232909938767) (lf 52232909938767)) (node (lf 17249001657) (lf 882793492458504214) (lf 17249001657) (lf 17249001657))) (node (node (lf 125906229469349) (lf 14362402902) (lf 8560226107782356140102) (lf 125906229469349)) (node (lf 105015911309487) (lf 9372080998813587701818) (lf 105015911309487) (lf 105015911309487)) (node (lf 130307497435301) (lf 1130512370738184252) (lf 130307497435301) (lf 130307497435301)) (node (lf 3260675) (lf 1044957166320730134) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1812045835) (lf 3178821) (lf 8560172043696106668064) (lf 1812045835)) (node (lf 97318390292621) (lf 1144037459580928096) (lf 97318390292621) (lf 97318390292621)) (node (lf 43435743043599) (lf 8265123247394833252438) (lf 43435743043599) (lf 43435743043599)) (node (lf 15906676909) (lf 8560027917512914272268) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161240211) (lf 3473779) (lf 8560118003799113007142) (lf 14161240211)) (node (lf 1080961229026328744) (lf 126455514972206) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 9076798002144061571270) (lf 140754333843470) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056437) (lf 1153011674090078222) (lf 2056437) (lf 2056437))) (node (node (lf 104464343318670) (lf 116560313245748) (lf 7674728341350577111096) (lf 104464343318670)) (node (lf 101717107974297) (lf 8486529193584326639668) (lf 101717107974297) (lf 101717107974297)) (node (lf 1144037465621479638) (lf 1044959919126413348) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 1153056760913395896) (lf 846767993437601814) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 96218610196643) (lf 16912449543) (lf 96218610196643) (lf 96218610196643)) (node (lf 13624713411) (lf 16913170556) (lf 13624713411) (lf 13624713411)) (node (lf 135805189808295) (lf 140754334236734) (lf 135805189808295) (lf 135805189808295)) (node (lf 3162383) (lf 1153022670011826202) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 286727) (lf 3195157) (lf 8560145018799807512602) (lf 286727)) (node (lf 127005338427555) (lf 14228168782) (lf 127005338427555) (lf 127005338427555)) (node (lf 8338874188302428700867) (lf 126458199326806) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1908841) (lf 1044959921273897028) (lf 1908841) (lf 1908841))) (node (node (lf 11476770955) (lf 3342661) (lf 7969930276531855818784) (lf 11476770955)) (node (lf 97318390243469) (lf 1080990363332509798) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644899552838074382) (lf 8412724221582542372950) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584211047) (lf 7010555458514021908492) (lf 7584211047) (lf 7584211047))) (node (node (lf 18522472466) (lf 3219847) (lf 7674701309857208188966) (lf 18522472466)) (node (lf 1466419) (lf 1008901980485697582) (lf 1466419) (lf 1466419)) (node (lf 1108007568553951430) (lf 124805710135318) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023651) (lf 1153012773601722382) (lf 2023651) (lf 2023651))) (node (node (lf 122058542629006) (lf 1008905281637974068) (lf 8560226100085774745656) (lf 122058542629006)) (node (lf 12416622745) (lf 102266795671606) (lf 12416622745) (lf 12416622745)) (node (lf 53332690018385) (lf 846767996055027750) (lf 53332690018385) (lf 53332690018385)) (node (lf 1024123) (lf 999890383049900054) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1597575) (lf 3211553) (lf 7674584212968361459744) (lf 1597575)) (node (lf 3825606697) (lf 117661972340822) (lf 3825606697) (lf 3825606697)) (node (lf 56630687948871) (lf 131956697071716) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638241449) (lf 1022439175700070488) (lf 15638241449) (lf 15638241449))) (node (node (lf 11610988683) (lf 3227993) (lf 6789194542823244169252) (lf 11610988683)) (node (lf 26941189349391) (lf 14228488236) (lf 26941189349391) (lf 26941189349391)) (node (lf 131956429430928) (lf 9371981940512506298464) (lf 131956429430928) (lf 131956429430928)) (node (lf 1144046262788341934) (lf 1153024868095590412) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 5973155865) (lf 131950321729543) (lf 8191183127821809025072) (lf 5973155865)) (node (lf 3825639475) (lf 8486511175887282241582) (lf 3825639475) (lf 3825639475)) (node (lf 15101272217) (lf 17181925398) (lf 15101272217) (lf 15101272217)) (node (lf 2007253) (lf 8560136005003482988558) (lf 2007253) (lf 2007253))) (node (node (lf 2617548835) (lf 981884783385329718) (lf 1153035866433257532) (lf 2617548835)) (node (lf 9224227824150620029082) (lf 1135023666544738358) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 141302345441441) (lf 1022420481317765168) (lf 141302345441441) (lf 141302345441441)) (node (lf 1139548161054703804) (lf 999900278654697494) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1171591) (lf 3522861) (lf 7305703374689027883040) (lf 1171591)) (node (lf 3959791659) (lf 981902375437156438) (lf 3959791659) (lf 3959791659)) (node (lf 7047028805) (lf 1144031961552699470) (lf 7047028805) (lf 7047028805)) (node (lf 1941731) (lf 720652908340887564) (lf 1941731) (lf 1941731))) (node (node (lf 1140973581) (lf 3375461) (lf 1153024869706203172) (lf 1140973581)) (node (lf 105015105904783) (lf 1080980470345105452) (lf 105015105904783) (lf 105015105904783)) (node (lf 119311307530437) (lf 1022431474018287628) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507057856721) (lf 1153040261258608652) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14698111115) (lf 1080958477495304236) (lf 7305793455477668479024) (lf 14698111115)) (node (lf 1098981675319574692) (lf 14228553780) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 9224371956382669815962) (lf 1022413883174158368) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023655) (lf 1153043559927758862) (lf 2023655) (lf 2023655))) (node (node (lf 10773348927599102173218) (lf 1026922978548154426) (lf 8560289153779092930622) (lf 10773348927599102173218)) (node (lf 12685058221) (lf 125356808634426) (lf 12685058221) (lf 12685058221)) (node (lf 1876069) (lf 1022425979412856888) (lf 1876069) (lf 1876069)) (node (lf 17249067261) (lf 936857579513495574) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1253511) (lf 3309881) (lf 8560136014899087638560) (lf 1253511)) (node (lf 26941055131685) (lf 1035947770123173978) (lf 26941055131685) (lf 26941055131685)) (node (lf 15906513037) (lf 1080981572541087830) (lf 15906513037) (lf 15906513037)) (node (lf 8389533805) (lf 7010483400919983849484) (lf 8389533805) (lf 8389533805))) (node (node (lf 14026940557) (lf 3539307) (lf 1153043561404153892) (lf 14026940557)) (node (lf 11215841098488869093392) (lf 8412526041208705155118) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 65426780905495) (lf 1022424877082640398) (lf 65426780905495) (lf 65426780905495)) (node (lf 958547) (lf 6936696425724523053070) (lf 958547) (lf 958547))) (node (node (lf 12617777292) (lf 1026916381478387758) (lf 8560289146082511536176) (lf 12617777292)) (node (lf 1107989974287311014) (lf 8043744285419708792884) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 12913288357932669026382) (lf 140752723378208) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 17248985305) (lf 1044923081459761174) (lf 17248985305) (lf 17248985305))) (node (node (lf 8412526040113556504708) (lf 15033171975) (lf 8560289158177139441734) (lf 8412526040113556504708)) (node (lf 17114325179) (lf 15301640270) (lf 17114325179) (lf 17114325179)) (node (lf 9003056068993060733092) (lf 999902478013808700) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3178761) (lf 7674566195271317061658) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 548875) (lf 3326229) (lf 8191291202118238208026) (lf 548875)) (node (lf 8486285992611741450374) (lf 119855693643854) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1459221259681833026) (lf 123159932829786) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 62129454227529) (lf 1022435875957178438) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 13624270987) (lf 3342663) (lf 8191327234213792120864) (lf 13624270987)) (node (lf 130304007577741) (lf 1144046255204073479) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750412305) (lf 9372026971011221946454) (lf 53331750412305) (lf 53331750412305)) (node (lf 8523735143) (lf 8191147079233580695564) (lf 8523735143) (lf 8523735143))) (node (node (lf 84023517546404981246148614) (lf 3441021) (lf 8560181054193896308774) (lf 84023517546404981246148614)) (node (lf 3959873587) (lf 1135002771931119662) (lf 3959873587) (lf 3959873587)) (node (lf 1549287205854838808) (lf 124806918242326) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 2056403) (lf 7231916388498450808846) (lf 2056403) (lf 2056403))) (node (node (lf 158336117121048) (lf 1144013270325116980) (lf 7674701321951836094524) (lf 158336117121048)) (node (lf 34638576050203) (lf 117659958689846) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510288929) (lf 1130507971215212582) (lf 6510288929) (lf 6510288929)) (node (lf 2072827) (lf 846773490995822614) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1335443) (lf 3195173) (lf 6789149504627947126816) (lf 1335443)) (node (lf 11879653543) (lf 123159530479712) (lf 11879653543) (lf 11879653543)) (node (lf 127008023044291) (lf 138553901154406) (lf 127008023044291) (lf 127008023044291)) (node (lf 893027) (lf 140754334449752) (lf 893027) (lf 893027))) (node (node (lf 1417357) (lf 3391835) (lf 7969786163542802956324) (lf 1417357)) (node (lf 34637770711055) (lf 125355869110316) (lf 34637770711055) (lf 34637770711055)) (node (lf 6107586627) (lf 1022395190134030348) (lf 6107586627) (lf 6107586627)) (node (lf 62129722499121) (lf 1153025967607234572) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 118759605141657) (lf 11543814188) (lf 7231970450385677025328) (lf 118759605141657)) (node (lf 7852204085) (lf 819754093462863924) (lf 7852204085) (lf 7852204085)) (node (lf 6107521051) (lf 846761398985261082) (lf 6107521051) (lf 6107521051)) (node (lf 16980549813) (lf 8560172033800502018062) (lf 16980549813) (lf 16980549813))) (node (node (lf 11476967587) (lf 1080963973643681799) (lf 8560289152679581302844) (lf 11476967587)) (node (lf 1548349) (lf 9298140897932261146678) (lf 1548349) (lf 1548349)) (node (lf 1153045214564843680) (lf 1022425978875985968) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 14093884496544902398014) (lf 936852081955274774) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 204807) (lf 3211569) (lf 8560081971703559094304) (lf 204807)) (node (lf 3959775243) (lf 1026938371710943318) (lf 3959775243) (lf 3959775243)) (node (lf 1663051) (lf 1144034160575987790) (lf 1663051) (lf 1663051)) (node (lf 1958115) (lf 855760899175268364) (lf 1958115) (lf 1958115))) (node (node (lf 2214731789) (lf 3359079) (lf 8560145024297365651492) (lf 2214731789)) (node (lf 7010555477762724118670) (lf 9371909854331165917228) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 134154915848402) (lf 140752723214348) (lf 134154915848402) (lf 134154915848402)) (node (lf 141303419314385) (lf 738668406630432782) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12550627467) (lf 819750798618968110) (lf 1153029268558086192) (lf 12550627467)) (node (lf 34638441930775) (lf 125356405981236) (lf 34638441930775) (lf 34638441930775)) (node (lf 1826911) (lf 1022421579755667488) (lf 1826911) (lf 1826911)) (node (lf 17114783959) (lf 1044919782924828694) (lf 17114783959) (lf 17114783959))) (node (node (lf 99517145063587) (lf 1135009369739460666) (lf 8560181070686570725444) (lf 99517145063587)) (node (lf 1135011022429913260) (lf 139650460008506) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 107598678076773038304280612) (lf 1130525564609478712) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 141304358904033) (lf 972891874627551254) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1384581) (lf 3473723) (lf 7674701306558673305632) (lf 1384581)) (node (lf 26941055082509) (lf 1144034161046044762) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062963874826322060) (lf 1080983771564343386) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 8389500973) (lf 7969714092754625363980) (lf 8389500973) (lf 8389500973))) (node (node (lf 7674638256168252850316) (lf 3441009) (lf 7010555472807673069606) (lf 7674638256168252850316)) (node (lf 97318524526737) (lf 102266258800686) (lf 97318524526737) (lf 97318524526737)) (node (lf 122610110882003) (lf 1022435872199081998) (lf 122610110882003) (lf 122610110882003)) (node (lf 974931) (lf 8191075022739054264334) (lf 974931) (lf 974931))) (node (node (lf 12819112079) (lf 1144009971924451374) (lf 7674692312553558081592) (lf 12819112079)) (node (lf 31339772813337) (lf 8265123228703135580212) (lf 31339772813337) (lf 31339772813337)) (node (lf 140202833862871) (lf 846766896543399972) (lf 140202833862871) (lf 140202833862871)) (node (lf 16443449529) (lf 846766893925957654) (lf 16443449529) (lf 16443449529))) (node (node (lf 56628540153895) (lf 15436128358) (lf 8560262142076933308496) (lf 56628540153895)) (node (lf 17114325167) (lf 17046683726) (lf 17114325167) (lf 17114325167)) (node (lf 108203214782563847118798918) (lf 1130531062436134972) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3293449) (lf 6936768489915630878746) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 9518817198302440800262) (lf 3277079) (lf 1153049058291286042) (lf 9518817198302440800262)) (node (lf 1384489) (lf 125353251864654) (lf 1384489) (lf 1384489)) (node (lf 15369543875) (lf 138553095848026) (lf 15369543875) (lf 15369543875)) (node (lf 13282160193960348811304) (lf 140752723689542) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1155085) (lf 3490127) (lf 1153043561135718432) (lf 1155085)) (node (lf 130304812884109) (lf 9297942734051098345516) (lf 130304812884109) (lf 130304812884109)) (node (lf 12396644407632502259728) (lf 9298167939321234718810) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523735087) (lf 7305739392490930634764) (lf 8523735087) (lf 8523735087))) (node (node (lf 2214797335) (lf 3383707) (lf 8560226090190170095654) (lf 2214797335)) (node (lf 12148170899) (lf 1026937274950778926) (lf 12148170899) (lf 12148170899)) (node (lf 14564384981) (lf 124807857881110) (lf 14564384981) (lf 14564384981)) (node (lf 1728691) (lf 8191147080333092323342) (lf 1728691) (lf 1728691))) (node (node (lf 1319065) (lf 12214255623) (lf 1153025970828460092) (lf 1319065)) (node (lf 94905178124558541550600218) (lf 126456051843126) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123710025179345) (lf 1022431475763118118) (lf 123710025179345) (lf 123710025179345)) (node (lf 2072701) (lf 972874282441244694) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1155205) (lf 3162407) (lf 7674593220167616217120) (lf 1155205)) (node (lf 12416524453) (lf 125358553751652) (lf 12416524453) (lf 12416524453)) (node (lf 126458200121478) (lf 139654889193596) (lf 126458200121478) (lf 126458200121478)) (node (lf 909411) (lf 140754334498910) (lf 909411) (lf 909411))) (node (node (lf 81605370723237347941498886) (lf 3342685) (lf 6936804524210208047140) (lf 81605370723237347941498886)) (node (lf 105015240155307) (lf 139649520484396) (lf 105015240155307) (lf 105015240155307)) (node (lf 14295916739) (lf 1022407284762116108) (lf 14295916739) (lf 14295916739)) (node (lf 111225344864161882050265136) (lf 8560172032700990390284) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1270064574753816586) (lf 116559776358444) (lf 8191201142220318539824) (lf 1270064574753816586)) (node (lf 101716973740197) (lf 8412535051706494795828) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610245066955) (lf 1022425977399590938) (lf 122610245066955) (lf 122610245066955)) (node (lf 2023543) (lf 1153030365788028942) (lf 2023543) (lf 2023543))) (node (node (lf 12013887651) (lf 12483338298) (lf 8191246185913173721150) (lf 12013887651)) (node (lf 68723570810925) (lf 9298185933928534933558) (lf 68723570810925) (lf 68723570810925)) (node (lf 827491) (lf 1022439173015715888) (lf 827491) (lf 827491)) (node (lf 141304358887647) (lf 891817184522125334) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 335889) (lf 3375413) (lf 7231952427191074488352) (lf 335889)) (node (lf 11611234443) (lf 1135024762768031830) (lf 11611234443) (lf 11611234443)) (node (lf 1663115) (lf 1144037459110920270) (lf 1663115) (lf 1663115)) (node (lf 1859787) (lf 1044912086343401484) (lf 1859787) (lf 1859787))) (node (node (lf 5436088337) (lf 3506535) (lf 7674737337554715590692) (lf 5436088337)) (node (lf 8781505959783715618958) (lf 8486511174787770613804) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1761367) (lf 1022405085873045518) (lf 1761367) (lf 1761367)) (node (lf 9445818464107210014928) (lf 936826793187524622) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12684894363) (lf 11677319175) (lf 8560181059691454447664) (lf 12684894363)) (node (lf 105015777091763) (lf 139650057355316) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332690001999) (lf 1130512368859136032) (lf 53332690001999) (lf 53332690001999)) (node (lf 16577650871) (lf 828750296124751894) (lf 16577650871) (lf 16577650871))) (node (node (lf 125906229436579) (lf 1736711) (lf 1153043563551637572) (lf 125906229436579)) (node (lf 69823216705583) (lf 1135023666813173818) (lf 69823216705583) (lf 69823216705583)) (node (lf 134705812644037) (lf 1022424880169648188) (lf 134705812644037) (lf 134705812644037)) (node (lf 1157564759124345056) (lf 999917870841004054) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 756688309946728580) (lf 3162431) (lf 1153025968949411872) (lf 756688309946728580)) (node (lf 90673421238057828838834188) (lf 1035951068658057312) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 52232238784583) (lf 1035953272848695396) (lf 52232238784583) (lf 52232238784583)) (node (lf 16175177901) (lf 6493992581253686394892) (lf 16175177901) (lf 16175177901))) (node (node (lf 1812127763) (lf 3359091) (lf 6936804525309719674918) (lf 1812127763)) (node (lf 132503030833321) (lf 119858445107246) (lf 132503030833321) (lf 132503030833321)) (node (lf 135804250415303) (lf 140747018625038) (lf 135804250415303) (lf 135804250415303)) (node (lf 679987) (lf 7231862345302922264590) (lf 679987) (lf 679987))) (node (node (lf 14966546575) (lf 12080701492) (lf 8191210153817619808312) (lf 14966546575)) (node (lf 1405154423445192728) (lf 8486511179185817124916) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 14967070935) (lf 1022425978070679588) (lf 14967070935) (lf 14967070935)) (node (lf 15638143161) (lf 999889283538255894) (lf 15638143161) (lf 15638143161))) (node (node (lf 88859811084653856798556166) (lf 16107044871) (lf 1153049061915164752) (lf 88859811084653856798556166)) (node (lf 5570601027) (lf 15302557796) (lf 5570601027) (lf 5570601027)) (node (lf 135805324288199) (lf 1022435875420307518) (lf 135805324288199) (lf 135805324288199)) (node (lf 3244301) (lf 1153018271965249562) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597573) (lf 3195163) (lf 6936714450018637217824) (lf 1597573)) (node (lf 7046766631) (lf 131950455947342) (lf 7046766631) (lf 7046766631)) (node (lf 1630279) (lf 131956428636256) (lf 1630279) (lf 1630279)) (node (lf 16175145191) (lf 1044959922079203408) (lf 16175145191) (lf 16175145191))) (node (node (lf 147337511043085) (lf 3473751) (lf 7010510435711887654948) (lf 147337511043085)) (node (lf 8707709976289488486540) (lf 8264961094718503436332) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16175079633) (lf 9372081016405773746266) (lf 16175079633) (lf 16175079633)) (node (lf 16175194287) (lf 1153022669072302092) (lf 16175194287) (lf 16175194287))) (node (node (lf 466969) (lf 3506559) (lf 1153043561538371622) (lf 466969)) (node (lf 12550824099) (lf 9298122879135705120814) (lf 12550824099) (lf 12550824099)) (node (lf 14564384921) (lf 124809468690454) (lf 14564384921) (lf 14564384921)) (node (lf 8389566517) (lf 8560117990604973473806) (lf 8389566517) (lf 8389566517))) (node (node (lf 15100813457) (lf 100064618463286) (lf 1153030368875036732) (lf 15100813457)) (node (lf 105016045559979) (lf 116560446996534) (lf 105016045559979) (lf 105016045559979)) (node (lf 123710025113761) (lf 140752723427366) (lf 123710025113761) (lf 123710025113761)) (node (lf 1153060609606975724) (lf 846777889042399254) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 122887) (lf 3309863) (lf 6789194540624220913696) (lf 122887)) (node (lf 15637881001) (lf 131955623518320) (lf 15637881001) (lf 15637881001)) (node (lf 5973286983) (lf 981902372551442510) (lf 5973286983) (lf 5973286983)) (node (lf 1007659) (lf 6493893502061884063756) (lf 1007659) (lf 1007659))) (node (node (lf 11745239183) (lf 3375457) (lf 7010609514903689986084) (lf 11745239183)) (node (lf 105015240155279) (lf 1135001672419491884) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134419) (lf 846753702403866636) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363537) (lf 8191291194421656813580) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1794203) (lf 1026915281966759980) (lf 7674701315354766327856) (lf 1794203)) (node (lf 846777897163571364) (lf 102266661453876) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1126021967331868874) (lf 140752723329050) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 7986798679) (lf 1153035863346249742) (lf 7986798679) (lf 7986798679))) (node (node (lf 55528894308389) (lf 116560715882554) (lf 8560226103384309628990) (lf 55528894308389)) (node (lf 139100906021045) (lf 14228602938) (lf 139100906021045) (lf 139100906021045)) (node (lf 1876195) (lf 140754334122032) (lf 1876195) (lf 1876195)) (node (lf 9445881521099734106334) (lf 140750239547414) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 598057) (lf 3178809) (lf 8560118000500578123808) (lf 598057)) (node (lf 12550758563) (lf 1008926172224684122) (lf 12550758563) (lf 12550758563)) (node (lf 14027415693) (lf 1135039055815114830) (lf 14027415693) (lf 14027415693)) (node (lf 1663147) (lf 6051252709085342334988) (lf 1663147) (lf 1663147))) (node (node (lf 11879456911) (lf 3359083) (lf 8191291207615796346916) (lf 11879456911)) (node (lf 62125695688745) (lf 810743595673223214) (lf 62125695688745) (lf 62125695688745)) (node (lf 52232775720983) (lf 1022413881966198798) (lf 52232775720983) (lf 52232775720983)) (node (lf 9445818464106941382832) (lf 6493947546356924235790) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10738679948) (lf 116559910576174) (lf 8560226095687728234544) (lf 10738679948)) (node (lf 855785096552530086) (lf 963886880570130484) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 69825364451415) (lf 1022439171941974048) (lf 69825364451415) (lf 69825364451415)) (node (lf 16577798361) (lf 891800691847462934) (lf 16577798361) (lf 16577798361))) (node (node (lf 125906229502117) (lf 14630821978) (lf 1153035867104346182) (lf 125906229502117)) (node (lf 12819325111) (lf 1736782) (lf 12819325111) (lf 12819325111)) (node (lf 134705543946405) (lf 936852083230507068) (lf 134705543946405) (lf 134705543946405)) (node (lf 3416479) (lf 140752387293206) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1812062219) (lf 3195205) (lf 7674737335355692335136) (lf 1812062219)) (node (lf 103915460059301) (lf 1144037459715145824) (lf 103915460059301) (lf 103915460059301)) (node (lf 52232104501263) (lf 8412697199984778100822) (lf 52232104501263) (lf 52232104501263)) (node (lf 2072813) (lf 1153011673955860492) (lf 2072813) (lf 2072813))) (node (node (lf 115460667555987) (lf 3539315) (lf 1153022670817132582) (lf 115460667555987)) (node (lf 8855234388183685070992) (lf 131953073193006) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 999917878962176198) (lf 124804904730646) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 2007267) (lf 6494001589552452780046) (lf 2007267) (lf 2007267))) (node (node (lf 122056529363086) (lf 963869285229969460) (lf 8560172056890246201400) (lf 122056529363086)) (node (lf 12416639157) (lf 8855464075059188760628) (lf 12416639157) (lf 12416639157)) (node (lf 1843297) (lf 140752723410980) (lf 1843297) (lf 1843297)) (node (lf 1108019664322756792) (lf 855775192826560534) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 100616656707747) (lf 16912539772) (lf 100616656707747) (lf 100616656707747)) (node (lf 14161584323) (lf 17047388286) (lf 14161584323) (lf 14161584323)) (node (lf 9076870068535266394310) (lf 1022425980218163268) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3211535) (lf 7010609509406131847194) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 548871) (lf 3227925) (lf 1153025968546758682) (lf 548871)) (node (lf 127005875298467) (lf 14228185166) (lf 127005875298467) (lf 127005875298467)) (node (lf 1613893) (lf 131955757547606) (lf 1613893) (lf 1613893)) (node (lf 62129454243941) (lf 140752723673156) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 13624254603) (lf 3162439) (lf 8191291205416773091360) (lf 13624254603)) (node (lf 130304007577765) (lf 1135033558995271782) (lf 130304007577765) (lf 130304007577765)) (node (lf 1712209) (lf 8855446079352376918102) (lf 1712209) (lf 1712209)) (node (lf 8523751535) (lf 7305703363693911605260) (lf 8523751535) (lf 8523751535))) (node (node (lf 18522472472) (lf 3375485) (lf 8191210143922015158310) (lf 18522472472)) (node (lf 3691421747) (lf 1026916379263615022) (lf 3691421747) (lf 3691421747)) (node (lf 1777753) (lf 137999849668630) (lf 1777753) (lf 1777753)) (node (lf 2023635) (lf 6789194530728616263694) (lf 2023635) (lf 2023635))) (node (node (lf 1318945) (lf 1026919680013271092) (lf 1153035866164822072) (lf 1318945)) (node (lf 833265998702641304) (lf 8264979114614571089974) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 53332690018337) (lf 1022420480646676518) (lf 53332690018337) (lf 53332690018337)) (node (lf 1040507) (lf 1044926379994693654) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1204363) (lf 3244321) (lf 8560027928508030550048) (lf 1204363)) (node (lf 7046832169) (lf 117661972357206) (lf 7046832169) (lf 7046832169)) (node (lf 98530627489893313900199942) (lf 138553766936676) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175145129) (lf 1130525566756962392) (lf 16175145129) (lf 16175145129))) (node (node (lf 11611021453) (lf 3277145) (lf 6936768495413189017636) (lf 11611021453)) (node (lf 34637904994343) (lf 117659287601196) (lf 34637904994343) (lf 34637904994343)) (node (lf 1728595) (lf 9298194966416557129828) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 7305766414088694906892) (lf 1974385) (lf 1974385))) (node (node (lf 12416458905) (lf 139646903238663) (lf 8560118009296671146032) (lf 12416458905)) (node (lf 33538930286629) (lf 9298167915131978907694) (lf 33538930286629) (lf 33538930286629)) (node (lf 1008925627905638552) (lf 1022405086678351898) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 2007221) (lf 1153024868229808142) (lf 2007221) (lf 2007221))) (node (node (lf 2885984291) (lf 1008906381015384118) (lf 8191327249606954909756) (lf 2885984291)) (node (lf 9224227824150619963546) (lf 1144030865799495734) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 141302345375905) (lf 1130506872374657072) (lf 141302345375905) (lf 141302345375905)) (node (lf 2089087) (lf 1044936275599491094) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1368199) (lf 3408175) (lf 7674638256163890004000) (lf 1368199)) (node (lf 3154468899) (lf 981902375571374166) (lf 3154468899) (lf 3154468899)) (node (lf 5973352521) (lf 1008926169741606990) (lf 5973352521) (lf 5973352521)) (node (lf 2056429) (lf 738667307118805004) (lf 2056429) (lf 2056429))) (node (node (lf 2214731791) (lf 3391845) (lf 7305766427282834440228) (lf 2214731791)) (node (lf 105015105872015) (lf 1135023665873649708) (lf 105015105872015) (lf 105015105872015)) (node (lf 134704738771141) (lf 1022435872064864268) (lf 134704738771141) (lf 134704738771141)) (node (lf 141303419347153) (lf 1153043559793541132) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14698373275) (lf 1080958476085460999) (lf 7674728336952530599984) (lf 14698373275)) (node (lf 1098981675520925860) (lf 117659824472116) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 8389402715) (lf 1022418281220735008) (lf 8389402715) (lf 8389402715)) (node (lf 2023639) (lf 1153049057485979662) (lf 2023639) (lf 2023639))) (node (node (lf 10773348927599370608674) (lf 1080966174076698682) (lf 1153043563148984382) (lf 10773348927599370608674)) (node (lf 139100905971885) (lf 126456320278586) (lf 139100905971885) (lf 139100905971885)) (node (lf 64328477483045) (lf 1130512370469748792) (lf 64328477483045) (lf 64328477483045)) (node (lf 141304359002353) (lf 999907975236206614) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1384583) (lf 3359035) (lf 1153024869437767712) (lf 1384583)) (node (lf 33538393350187) (lf 1080983766396960858) (lf 33538393350187) (lf 33538393350187)) (node (lf 15906414733) (lf 1135024768069632086) (lf 15906414733) (lf 15906414733)) (node (lf 7584194605) (lf 7231844329804901122060) (lf 7584194605) (lf 7584194605))) (node (node (lf 11879587985) (lf 3285391) (lf 1153049058962374692) (lf 11879587985)) (node (lf 11216124826914795126824) (lf 8486313017503677579310) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 103367511432038939215151174) (lf 1022425976594284558) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 958515) (lf 7010483402019495477262) (lf 958515) (lf 958515))) (node (node (lf 10805797007) (lf 1035923580867362862) (lf 1153043562209460272) (lf 10805797007)) (node (lf 1107989974220161190) (lf 8265105214304626065460) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123710025195735) (lf 140754333990944) (lf 123710025195735) (lf 123710025195735)) (node (lf 17248985273) (lf 140748226035734) (lf 17248985273) (lf 17248985273))) (node (node (lf 8412526040113757855876) (lf 15033491552) (lf 1153043563685855302) (lf 8412526040113757855876)) (node (lf 12819292335) (lf 15435874382) (lf 12819292335) (lf 12819292335)) (node (lf 9003074083391570215076) (lf 1130525564877914172) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211529) (lf 8560009910810986151962) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 286739) (lf 3162391) (lf 8560226083593100328986) (lf 286739)) (node (lf 8486322021408760414342) (lf 119855827861582) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 178127595151426) (lf 125358956118106) (lf 178127595151426) (lf 178127595151426)) (node (lf 62129454227497) (lf 1022439174492110918) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 11476885643) (lf 3408207) (lf 8560262115688654241824) (lf 11476885643)) (node (lf 103915460010125) (lf 1144052852877934716) (lf 103915460010125) (lf 103915460010125)) (node (lf 62127843434513) (lf 9372081014206750490710) (lf 62127843434513) (lf 62127843434513)) (node (lf 7449927759) (lf 8560081960708442816524) (lf 7449927759) (lf 7449927759))) (node (node (lf 10256777044238889312262) (lf 3473789) (lf 1153030367398641702) (lf 10256777044238889312262)) (node (lf 12282405043) (lf 1144009971320078382) (lf 12282405043) (lf 12282405043)) (node (lf 12691792317210438467608) (lf 103360737280022) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2056371) (lf 7305703364793423233038) (lf 2056371) (lf 2056371))) (node (node (lf 158336117121040) (lf 1144013270459334708) (lf 7969849227131725791292) (lf 158336117121040)) (node (lf 32439015923739) (lf 119858981978166) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510223393) (lf 1022424878693253158) (lf 6510223393) (lf 6510223393)) (node (lf 2089211) (lf 855780690384781334) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1597587) (lf 3227941) (lf 7010510433512864399392) (lf 1597587)) (node (lf 12416524455) (lf 123159530496096) (lf 12416524455) (lf 12416524455)) (node (lf 117661100425350) (lf 139653412798566) (lf 117661100425350) (lf 117661100425350)) (node (lf 1007725) (lf 1044959923018727518) (lf 1007725) (lf 1007725))) (node (node (lf 1171471) (lf 3473755) (lf 8191147092427720228900) (lf 1171471)) (node (lf 91277957943850287122169894) (lf 126455380754476) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6107586579) (lf 124803965173772) (lf 6107586579) (lf 6107586579)) (node (lf 62129454063665) (lf 7305793435686459179020) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1269787) (lf 11543085063) (lf 7305757426680649449520) (lf 1269787)) (node (lf 4094074917) (lf 954863188640710708) (lf 4094074917) (lf 4094074917)) (node (lf 52232909905995) (lf 1022420479841370138) (lf 52232909905995) (lf 52232909905995)) (node (lf 16443547861) (lf 1153029266276384782) (lf 16443547861) (lf 16443547861))) (node (node (lf 12013838499) (lf 1135007170581987382) (lf 1153043563014766652) (lf 12013838499)) (node (lf 33539064504365) (lf 8412724203990356328502) (lf 33539064504365) (lf 33539064504365)) (node (lf 9445746397715736690848) (lf 1130512369932877872) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 14093884496544365527102) (lf 999902477677985814) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 335879) (lf 3244337) (lf 1153018272367902752) (lf 335879)) (node (lf 11745468587) (lf 1026938371845161046) (lf 11745468587) (lf 11745468587)) (node (lf 6107553867) (lf 1026943867054456910) (lf 6107553867) (lf 6107553867)) (node (lf 2056431) (lf 882782497342144524) (lf 2056431) (lf 2056431))) (node (node (lf 3288473613) (lf 3408231) (lf 1153025969217847332) (lf 3288473613)) (node (lf 8781505959783715651750) (lf 8265123224305089069100) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1098997070630109380) (lf 140754333827084) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 141303419314353) (lf 792711602964185102) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14698111115) (lf 819750798753185838) (lf 7674737344151785357360) (lf 14698111115)) (node (lf 31339772698647) (lf 126455917625396) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332690034775) (lf 1130507970812559392) (lf 53332690034775) (lf 53332690034775)) (node (lf 17114783927) (lf 738678302235164694) (lf 17114783927) (lf 17114783927))) (node (node (lf 125905424130211) (lf 1089614) (lf 1153030369411907652) (lf 125905424130211)) (node (lf 1564735) (lf 1026922976333381690) (lf 1564735) (lf 1564735)) (node (lf 107598382910851810972958756) (lf 1044959920468590648) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 17249050865) (lf 999913472794427414) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1253521) (lf 3506491) (lf 7969849211738563002400) (lf 1253521)) (node (lf 33538393350157) (lf 1144034161180262490) (lf 33538393350157) (lf 33538393350157)) (node (lf 129756332376204) (lf 1026943874570682464) (lf 129756332376204) (lf 129756332376204)) (node (lf 16175177957) (lf 8191075021639542636556) (lf 16175177957) (lf 16175177957))) (node (node (lf 1204243) (lf 3457393) (lf 7674638259462424887334) (lf 1204243)) (node (lf 132503030849709) (lf 11677581358) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311441748167) (lf 1022439170734014478) (lf 119311441748167) (lf 119311441748167)) (node (lf 974899) (lf 8560009904213916385294) (lf 974899) (lf 974899))) (node (node (lf 14966595727) (lf 819754097288069172) (lf 8560136028093227171896) (lf 14966595727)) (node (lf 11511025036863824265240) (lf 9298140896832749518900) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15101321431) (lf 1022420480512458788) (lf 15101321431) (lf 15101321431)) (node (lf 17248887001) (lf 855774093314916374) (lf 17248887001) (lf 17248887001))) (node (node (lf 56628003266595) (lf 15435874311) (lf 1153040265822011472) (lf 56628003266595)) (node (lf 1144019321196298414) (lf 14363033686) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 108203214782563847118798886) (lf 140750105632828) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3326217) (lf 7010555466210603302938) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138821) (lf 3293463) (lf 6125057710773940551712) (lf 1138821)) (node (lf 2751782949) (lf 125353386082382) (lf 2751782949) (lf 2751782949)) (node (lf 125908377182403) (lf 139652607492186) (lf 125908377182403) (lf 125908377182403)) (node (lf 13282160193960214593576) (lf 140754334302278) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 1206988890464952330) (lf 3178833) (lf 1153049058693939232) (lf 1206988890464952330)) (node (lf 6936768500368374268044) (lf 98967589650476) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12396716465226540187664) (lf 9371954915616207143002) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 7449731119) (lf 7674674273965792755724) (lf 7449731119) (lf 7449731119))) (node (node (lf 3825410071) (lf 3408255) (lf 1153035864956862502) (lf 3825410071)) (node (lf 12550856883) (lf 1035944474205536302) (lf 12550856883) (lf 12550856883)) (node (lf 119311441764505) (lf 138001997414422) (lf 119311441764505) (lf 119311441764505)) (node (lf 9224480056518695862450) (lf 8560081961807954444302) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1319057) (lf 12214919222) (lf 1153029269363392572) (lf 1319057)) (node (lf 94905178115550791936065562) (lf 131953610063926) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 141302345490649) (lf 1022439172344627238) (lf 141302345490649) (lf 141302345490649)) (node (lf 14020088513050675347516) (lf 999895880608120854) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1351813) (lf 3211559) (lf 7969741125347505913888) (lf 1351813)) (node (lf 15637749925) (lf 126458065363046) (lf 15637749925) (lf 15637749925)) (node (lf 1035945575395639430) (lf 117661971955790) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 909387) (lf 140753059471464) (lf 909387) (lf 909387))) (node (node (lf 9961593105863934074886) (lf 3277151) (lf 7674674287159932289060) (lf 9961593105863934074886)) (node (lf 97318524510351) (lf 116559775907884) (lf 97318524510351) (lf 97318524510351)) (node (lf 14295916691) (lf 1022408384273760268) (lf 14295916691) (lf 14295916691)) (node (lf 13577312605488510795824) (lf 7674737324360576057356) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1269907) (lf 963864887183458348) (lf 8560136023695180660784) (lf 1269907)) (node (lf 103915996995749) (lf 8486322028001467220020) (lf 103915996995749) (lf 103915996995749)) (node (lf 122610245066907) (lf 1022431474957811738) (lf 122610245066907) (lf 122610245066907)) (node (lf 8523800679) (lf 7969930266636251168782) (lf 8523800679) (lf 8523800679))) (node (node (lf 8338730055520019054755) (lf 12483354682) (lf 1153030369009254462) (lf 8338730055520019054755)) (node (lf 1423171021246464044) (lf 9298194941127789690934) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 843875) (lf 1130525564072607792) (lf 843875) (lf 843875)) (node (lf 141304358887615) (lf 936853181466918934) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 598033) (lf 3424565) (lf 7305739403486046912544) (lf 598033)) (node (lf 11745452195) (lf 1135024762902249558) (lf 11745452195) (lf 11745452195)) (node (lf 14698504387) (lf 1135032458745249870) (lf 14698504387) (lf 14698504387)) (node (lf 1859755) (lf 140746883776524) (lf 1859755) (lf 1859755))) (node (node (lf 5436219409) (lf 3211625) (lf 8560181053094384680996) (lf 5436219409)) (node (lf 8781505959233624260750) (lf 9371954890327439704108) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48934106587207) (lf 1022407284896333838) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445818464107210014896) (lf 999877188910235662) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12684845197) (lf 11678048302) (lf 1153030368069730352) (lf 12684845197)) (node (lf 101717107957927) (lf 116560312778804) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825498701911) (lf 1022431475360464928) (lf 69825498701911) (lf 69825498701911)) (node (lf 17249001705) (lf 846764694902669334) (lf 17249001705) (lf 17249001705))) (node (node (lf 99517413531813) (lf 1736839) (lf 7969930297422576746566) (lf 99517413531813)) (node (lf 69823216672815) (lf 9298122885732774887482) (lf 69823216672815) (lf 69823216672815)) (node (lf 134705812644005) (lf 891816086956720188) (lf 134705812644005) (lf 134705812644005)) (node (lf 3162371) (lf 1044953867785797654) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1138699) (lf 3350935) (lf 7305793446681575456800) (lf 1138699)) (node (lf 97318390292645) (lf 1080987064931844192) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535523106831) (lf 1135033564162654310) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980484325) (lf 7674584201973245181964) (lf 16980484325) (lf 16980484325))) (node (node (lf 5570256915) (lf 3391859) (lf 7010591501604692099110) (lf 5570256915)) (node (lf 132503030833297) (lf 123156980039726) (lf 132503030833297) (lf 132503030833297)) (node (lf 122609976631495) (lf 140752723230734) (lf 122609976631495) (lf 122609976631495)) (node (lf 111830139851395718072385586) (lf 8191093037137563779086) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14966841499) (lf 98965106835508) (lf 8560145035292481929272) (lf 14966841499)) (node (lf 1405154423310975000) (lf 9298167918430513791028) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 17114587355) (lf 1022431475628900388) (lf 17114587355) (lf 17114587355)) (node (lf 1153056760913527000) (lf 1044925280483049494) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 88859811120682653817520134) (lf 16107233392) (lf 1153043564893814872) (lf 88859811120682653817520134)) (node (lf 5570650179) (lf 15436775526) (lf 5570650179) (lf 5570650179)) (node (lf 128108608413863) (lf 1022439173955239998) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260685) (lf 7674674281662374150170) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1138823) (lf 3244315) (lf 7010501426313609642016) (lf 1138823)) (node (lf 3288670245) (lf 138547525812302) (lf 3288670245) (lf 3288670245)) (node (lf 47834058006599) (lf 138553498501216) (lf 47834058006599) (lf 47834058006599)) (node (lf 132506789404841) (lf 140751447810128) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9731940491) (lf 3490135) (lf 7674593222366639472676) (lf 9731940491)) (node (lf 8707709974640019669132) (lf 102266124582956) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15101206673) (lf 8855464099248444571744) (lf 15101206673) (lf 15101206673)) (node (lf 17114718439) (lf 7010609501709550452748) (lf 17114718439) (lf 17114718439))) (node (node (lf 729113) (lf 3539327) (lf 1153049059096592422) (lf 729113)) (node (lf 12550824083) (lf 8486484154289517969454) (lf 12550824083) (lf 12550824083)) (node (lf 15101272277) (lf 138003608223766) (lf 15101272277) (lf 15101272277)) (node (lf 7852564533) (lf 1153022669206519822) (lf 7852564533) (lf 7852564533))) (node (node (lf 15100813465) (lf 963870384741597238) (lf 7969930291925018607676) (lf 15100813465)) (node (lf 105016045559963) (lf 1080963973643878454) (lf 105016045559963) (lf 105016045559963)) (node (lf 141302345490593) (lf 140754334040102) (lf 141302345490593) (lf 141302345490593)) (node (lf 9445872513900345131196) (lf 882806686598234134) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 188423) (lf 3375405) (lf 6936768493214165762080) (lf 188423)) (node (lf 8560118009301034123428) (lf 138552693268604) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7047028807) (lf 1026938369496236110) (lf 7047028807) (lf 7047028807)) (node (lf 614443) (lf 7010402336126691033100) (lf 614443) (lf 614443))) (node (node (lf 11745222795) (lf 3440993) (lf 7674692301558441803812) (lf 11745222795)) (node (lf 131404458762415) (lf 981901278542774316) (lf 131404458762415) (lf 131404458762415)) (node (lf 14698569923) (lf 1022421578413490188) (lf 14698569923) (lf 14698569923)) (node (lf 141303419363505) (lf 8560226075896518934540) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12550627475) (lf 1026915279751708679) (lf 8191210149419573297200) (lf 12550627475)) (node (lf 9002857885867424759972) (lf 837768491972378676) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1126021967331868826) (lf 140754333941786) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 7986798647) (lf 8191327224318187470862) (lf 7986798647) (lf 7986798647))) (node (node (lf 55528894341157) (lf 981886982274367546) (lf 1153035866567475262) (lf 55528894341157)) (node (lf 12685107373) (lf 117660227125306) (lf 12685107373) (lf 12685107373)) (node (lf 1892579) (lf 846777891659677752) (lf 1892579) (lf 1892579)) (node (lf 9445881521099734106302) (lf 936856480001851414) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 9740205152083657228294) (lf 3211577) (lf 1153022670414479392) (lf 9740205152083657228294)) (node (lf 12550758539) (lf 1008926172358901850) (lf 12550758539) (lf 12550758539)) (node (lf 13624713357) (lf 1144046255204073550) (lf 13624713357) (lf 13624713357)) (node (lf 9224444023323630321834) (lf 6125039685380314759180) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14026940559) (lf 3391851) (lf 8560226089090658467876) (lf 14026940559)) (node (lf 62125695688721) (lf 954862088726413358) (lf 62125695688721) (lf 62125695688721)) (node (lf 48934106488855) (lf 1022418280012775438) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445818463007429755056) (lf 1153006176531857422) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 12617777306) (lf 963865986829303854) (lf 1153035865627951152) (lf 12617777306)) (node (lf 9076653869361651925158) (lf 1026937275353432116) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825364451407) (lf 1130525562998865952) (lf 69825364451407) (lf 69825364451407)) (node (lf 16577798329) (lf 936836688792256534) (lf 16577798329) (lf 16577798329))) (node (node (lf 6641602578041397330052) (lf 14630469639) (lf 8191327255104513048646) (lf 6641602578041397330052)) (node (lf 140200551866551) (lf 14362001486) (lf 140200551866551) (lf 140200551866551)) (node (lf 9003074085041039229124) (lf 1022431477239513148) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3482023) (lf 140753058463766) (lf 3482023) (lf 3482023)))) (node (node (node (lf 5033385995) (lf 3227973) (lf 7969885240535582031904) (lf 5033385995)) (node (lf 95119232770189) (lf 1035953267681312868) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644900102929465414) (lf 8855419057754612645974) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980484269) (lf 6494001588452941152268) (lf 16980484269) (lf 16980484269))) (node (node (lf 151736094490642) (lf 3252619) (lf 7010609516003201613862) (lf 151736094490642)) (node (lf 1080961229026328720) (lf 138550143057966) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1108007568621101266) (lf 124805307432982) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 2007251) (lf 6936723447322287325198) (lf 2007251) (lf 2007251))) (node (node (lf 122058542678170) (lf 981883683739484212) (lf 7674737348549831868472) (lf 122058542678170)) (node (lf 12416639145) (lf 9298185932829023305780) (lf 12416639145) (lf 12416639145)) (node (lf 6510338137) (lf 140754334023716) (lf 6510338137) (lf 6510338137)) (node (lf 1153056760108089528) (lf 882796790993436694) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 100617059377319) (lf 17046741118) (lf 100617059377319) (lf 100617059377319)) (node (lf 13624729795) (lf 119861129461846) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266394278) (lf 1022431477776384068) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3244303) (lf 1153024869035114522) (lf 3244303) (lf 3244303)))))))
set_option maxRecDepth 524288 in
private def p40340 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8e4075812b1c724d9c13182831afe088c9b8861711ae241441681c3034a367c4f49262a6e310fc2228e171c1201249b7c03900e94d9e11c8793079a0be419183391afe088c9b389e926db196c327926300ea4dae02282d6a6cf0a8c3c882bd057233ec6cf81a526ce0714667882d006a056448280751ace20945318547018e4da608d818aa6cf00f403c80c5016207143ff882f91fe20ba9afc70b0c9e1e4c37d862326be1b5c2f0828307994d9606f8074a6c7246c99d932ca6c304ac03a4c438abe310a9afc70b0e061c9c3118779067217829aec24507660e529adc2ef26b31a7416952078f1a481a9abc4b9080210ba269c21f0381132e26586ff09a54d5699785430cbe130425f825526a7094401953518276483e1df920ea69f0c7c18e92d8a5d31e3c35192e8a69b1e3c3a5869f0f7d4d2e3c583d311814d26122824b0381226e480889aa68f12cc29e4895918622528ead1d50b9243929a2c6870aba1ce49065343825608e49a0c0eb00e94cfe43c8870a67b216c99dc8f111a54a9e3c583d3254d244e48988670f571e1c3d586ef07214ce69198906a66f1acc16c82cea66b109470a52ad8b6e4ab2999c2711d094cc639b868d0f514cbe32a87110a854cb621285eca6571c0418e84c92653104c019532788a612cc2a152dd8f26480c1d49205063a0c7c96e481b9206206a992c82925334a6402f52038f26197412e825f24054c8e413886191fe2182432c8b910c913a625484e8a64319cc36a531f8d0e1ea298ec8e30c814c6e34d87bca6331a7416753178e9a1ef296dc7930e2a0c7418f92db0a8924263c989090a7d4c563c981470a8214fc32e89098e2a0eaa3eec7dd12114c4e18b92b68fc71f8c4838796a623096432f530fa5b2197a986c41908d14c2e09d92faa6131c0438a84cca60b1a04982530784a60efc982c0ad053922ae48a88aa8f5f1e1c3d753038e561e82980c6930f5d489e3c9922691831cec3d647e18fc2230297fc6870e761ea297ec3bf05f54bee3c9831707ba0e9297cc4b5096e00ca97bc79307ca1f0a17fc23b05f10bee17f807105f54bd63c9815125a14bce3aa8366a5e323a435b450383f60b5a27ec5030e0e13f2977c6950f0e1cec1eb87aaa5db211c975c7870e6e1a343d545f18b6e17c2974c3e30f7d4b9e1f487bea5cb08c411585e0a5c716fc2e1820ca41b48343d448dd8fc6237432052e18ade16ba96fc641120e245446e48b18fc222c2962c793258922b648588aca5bb116496dc45700654b6622a845100654b5e3d49231a46222b21e0c3c10cfe0a6296ad2b112314b4e2e085c300654b4625c85750a894b3e39c85610f514b363cd865ea597242448588eaa593482447452c78d0249aa962c3c30f494b0e34392c18f0e1eaa95fc5bd0e5219dc2f052bd8f264a8a95dc1b3062e084a95cc5bd0cf649aa95bc75506c14ace056829a908f4a8448947df8b6e21a443687dd0fbe211c46788e305624acc2f852b58e2a1412959c47b0c81212642492b192022342957c3bf0745237e46f8640a55b10942f8489d91a623c444e52ab81c60c02954c0ad053d4a9e1868390854b18cc31f86b7054a120a952c4b90eaa15d428247a98f0e1ea2951c13b07554a8648a8906909723c4425529f84161a84107529d808e082c3509240a5370dd402f88632533239c3f5529786360d8294ac3f908610d1e01b822b0356078a19ec33d0e020d1a949c80525232414412528f897214fa946c0cd03114a2e18883a2a5130c3c1b051ff8ea647fa943c4ed09e61c5a942d285207a08a48265285844a089c82e528381f6131429b84c2a5034a04847844921094a062258447211113e62fb84f8a4ff16fc2fc865ea4fb06ac0f0527b8e4e0d0293cc3410e66175420d526f809249ba93bd06b087e41ca93ac22d04560a6283cd07920f6110484452738cf219cc3145271a4e2420421c907aa4e310fc2229076a4df0ffc217526d8362098283cc449088a41e2935c79304a6197a934c12b24c5499e9339039042e409a933c21d0446405a27cc04709f1499611382232031498e023822f00e94986127868124bf114c32f44f9841e00c421944f789f213dc38b525d809201d292dc61b03c5425e84b86af211549661448302a4af412c3dc904ea4ab16fc3c7874b0e2d494e19d872303c549461c3924f8e4e0d12926c1550689492e19c8386a4931a0414c524782b20d12922c905105948ee023923aa48308ac9205243870a188c5a65241808e06ac107523fa1121dc4845523d808e08bc91dc20f003601d291cc047045a0842443c903110d48de0cc85710b5518b631686330dee0e4491ac8f9120221aa0a7c06f0a4d052e0a5814f006548ce48a8866a4631f7448b5201a4021512917c78707aa1a5412487af242e0e52908c5b50e3e19ac908522d86220d12915c17f057a05f2914c5bd0bbd489e1d283a70e02192c3d25225902623fc3ff52238eaa1c5a910c79108a6150a45ed2091179487e20a8032a43b16f420c85e6a4371c7433683b50f2d48663c387ad0f5e1b843158796a42f245c90ac90b10d1484e1848390a42306fc2e8520f84a60e9a906c641122e237e48588dea4170fe439187250835482648a8912a40f1cac3d252058a861c541d452038a86480625f84c1006547fe2df86a10412180a8fec74f0f8547ee03780730605) (q (ReplayFast.packedGroup 6 0x196c02282d118f631546e68c471b6d31562718c5498f71c0c387804706c6193c32d804505a236bc6238dc698ab1e443c78a0b14b6157c5234c4d808e011466d8d071b263664271847d141530f661e864f008a196c02382d10e061c3c1b18dd11b7a349467d8d9f188f0d3c154894e988b03c40854c3d8f221e3c03a851d0af638d43c78c3d10e321c42a785510aa63112438c87118aa156c6444c3d8f221e3c61e8c97188e158463d4c3d8f221e3c50b8a63990615546264a178aae156461e49cd984225ae60688718aba30022d7c52f0c3a189c30286170f221e3c3c1870f0e06196c32786fb0b5e1b6c438877b139a25ac2518a17094201d428e8a62942f1c0c37d877b142e147425080749a7f0ba41ba8c6f90c2213a3f9d2910fe526c6211929a89471494251807492d716d4022804714d62a3c54382d106c61274346873712d626c453c81f10aa631bc2f749cd8f1e1c3c3818793079e0d8461f48718c9e16bc36d852f0c4e196c43883cf139a34fc1c0807501be0b4c3c78793179635c661a83d515fd34fe3c78793187f314c61a49cd879e1e3c38787030f26011c54789cd06ce0f4c4d848718a5e1dd42d786271c7235c408881270702376c4388c3f1bf638d40bb8d3e9c73193c2d78ded89421b6a6edc70d0e06153427f8a169b1b1c7c6c4c90111f323e437b4d3f854637ec1638d671b7a38b467d8d3f01a600f403e858d031602c4647c82318c3240c3fd4c4b91fe209a61fc70d0e06196c32782d1059e05e427f8e35142f1e443c78c3f193a31842ad8c8e90e31e3c3c98d888b5f14bc30e86050c2e1c0c37d86d110e21dec50b8c4b024e0e042d74d8987de37ea2d7c79318a616bc6164c5397960f4c5cc45af8b6a1e0c386870318a616bc6044c538e6e1a342808c5309fd31be96a87b098a7153420e87b125aa17b22d7c7370d1a16bc3d8891b11e2234c9968bea8b5f15342ab85610b5e314a625c6270c3a1c0c37d877b142e18142da87910f061c3462582f326da01d492e83cf150e14043468737187e362452b4c4b8c4e187438186fb0ef6285c3c98c4b06fa2f2c4fe8c6f185a2e641ea93729897312c6b8c9fd00e9312e2e2879305ee079c5e58793079a2acc5a983af037e35c244ec73d09ce22742f6487190e2285e3c78c3490e314bc3ba86d10c3a189c30286170b6a1e4432c88710a4a146461f8c0918961ce43c18793008e27345438a170d1a36263d89363143d312e03a80e308dd310e48287f2987f30fc2ae8c42987f32042b08c4a90e31e444388c9514d630fa438cc1f0a5e18743c987030e1e1e0c30b85b50c0a1dd44388c3e98df01d41798afe987f14bc368862714c2388c2c78d6694c304a4527c0e700e9285e3878703079e0f4c1af8b9890e3154c02389cd150e0d8c34687371362287c1e987b1123623c4469932d14ae1454520452f8c2e1c2c381864f0df61b5c36a8779149e08e4075852f142e01d493180490bfe21c4543452f8a5e285e01b80391c7235fc2e48e0892530ecc1d889288a5f1c6c33480eb0df61c0c3bc8a4f0b6a14ba438ce391b3e17ac70b452f8c9e1c2c38192630bfe08e403a80490f221e3c3c18793140626dc4f089f10d1a1cdc43882ef26da24c41e78245076630fc1e6837d132e0c3429792a690e31e3c50187370d1a1e444f08793136e1e0c4ab83d50492285c1be897507620c241c8852f90da21ac43888f1120221e447188f9123e190437b852f0f61285e3c78a030f2626dc4ab83d507de265c0f88d8c8c2f1c2c381864f0f261bec30b8a1714c2188c36b86d50bbe1de42f0823901d600e403a9263009217fc4fe89b713e230fc1d983b1126207744ba4c3f9bda36242f58dda94c3193c5308c3f0472189c36b4c3f942e185c9218c270f2637c461f82f718dd490e50b86170cb6193c3c986db184e37c461f80e5053a31be5e283b3155930fe4f489eb00e929ce074807494c3185c6f88a7314c20ec46134a738f262f12530c70f0df60d045a64a178c2e1c3c3c986fb149e188c6f88a171ba20d041948b4c942f188c6138623142d293e38186fb0eee04ac3bc4a17a4860ec45e246178e061bec30b877b149e285c0948d66942f293c37d87030c2e1de4313877b26be309c6b38a610c9e1b6c711936701ce01d492e80451c2e33ec23b8a16949f1bec38186170ef21874313877b26be309c3278c3f14e64dd436d8e2326f24dec527851918dd293e9b3937d00ea497453f8a4f1c2e109450b537d81c64dc29bdc7030df61dec3c8878f0a3e14546488c850aba298a9bcc58f1c454dd63138a6098fb00fc408810a98d3154c63e4a618f2231a428f8a610a8e12845384a6189422982539cc3f0df61c0c30b87790c3a1dec9af80650a4a14745398d2498d34dd42a38c6894e71e443c7857b086a38d470b8a7309c631f2637c58f18dd30fe9af878f1851298e2bd8e3494c3298c530807494e715742af8c3e94e329c45398074a6e707c43c7879307de4dca9bbd2450fcd4dce1088d8c8c2f185c3ba935f184e193c9b986db0e1a1bec9bb84cd0a8e4dd29bbc7910e1a1bec2668c688fd71fac08088e710114dd624e8c6ea6e7185c3ba8e2d26be1c3437d86d126e605646b385b1099a163463753738c2e1b449b8c65908dd4d9e32c882d807200d42364617a6be309c381864f0df61a9c36b86d50eee) (ReplayFast.packedGroup 6 0xecc433909b13fe1f8c953509b8e8629a2433c30d1c4624b41d982450072177c4f4871b0cd21e141e788669c5b018471189f90072177c01b832313d224b41da81bf213638b284ec74325d1426e03082590932426c84e87092545427684d806b064601b424c89f900c200e42ef89e91c4624b40df909d070e264c12c8069006e433c85d834b21464a8c91d87010c3a1de284dc3e100c13db685a8f6d069e426a84ec259062e0f6c1d5814713ba151c42d89e291c72164421c8f11085234e862832b22e121a628f84ca90b700d401c849d08e5018603086550fbf00d401c847080c327e401c85df00c2006c01b806d09321f7c87b87a711c627a44a989b512e616d434a824907aa371c105899307de4dec39d830d13da07c4881909d0b9217bc46788d3121623c4434885b254e0d4c1d6836906794db61dd922d806e1c9c91650f793fe1d0c98d85710aee278c2a389dc91c700dc4b9872724691f7e01c85df00c2006c03688e304164dec3ef936d0f4e01ac191806d070e018400d820b006e0fbc4a989b5132627b41ea81f121ed4db69b689e8a1ef43dc195909ca6db264c4a989ed03e20184036801b041600dc3c1892d037e428a3efc4990fbe27fc3a1931b02e229a23efc06100da006c471820b26f627e401c85df09324db44ff87850e8629a41e789e912a626d44c989ed139e19a41d8824924261a4439f81f10fbd484e1249212a6db12644ff874314d200d49b6839f02b94dee30e874513414de613c865e91c700e42ef88e313d14abe9bb81e905b20aba471c74913f20c8c034806d0932238c17c9377255e0f3401b892d076a06fc86252af80d201b417c86690b6a1c7418b92af13fe24b41da81bf12a627b434a82430e6e4de41e792a30ca61b5c30285cd118a232448a8901119a21042f782a704e54de601b83dd219d4dde30e93678d321b5a957c3df14d1238e4fc86690b6a1d243c28035007212649b38a6913fe254c34a92af136a0ec4124830907aa0e4443688f111c61904950c44d08e1244e3cb92a112254dd69ba9192912723c444953758b924622957c31704a64aba9b9c55d0f514db601a8164a6cf27e41e786690e3a1e144a98783136a0ec4124830910cf0e443f1c7e310cd4bb63c292ed0f2d4d8e2778716a6bf1974238529186421c5a6e3c7271b8d490e3c5824907a20e423c1c035006e1e0a91ac31107760d1271cc3311197232c47888589c5b0f348624e23806a00dc177824f0535385e13988c912022102704c6530db537ee425886c91f3240425388f89bb748d437b4dc7806e0c3c1be83429b5f06fc6b74d7f842e366a61ecc3d00bd33c602f8c3d013933a634e825907b60b5a3c1c2530f0529a634d87be93431a642ff48d18af24c6a452ca690ff712cc26845df8b7a177a3f4c8d1120222422efc7230c46177a3c1c3bf053d126624c803500721bee32c84708c2f145427d45af91e2232a297cb9b15d60f545c244a38d1a17b224dc8ff0fd2017a24cc49b0df61c0c29786270c9e128c36d86170b5e2684683861d0c0a17143c1870f0d4e388c6b384990eea1fec03a851d0a4633c470b843b1b3e349401f8dd10242388c06a864f0db633a413182ef114a00c40d1841b1b5e35fc110832b1b6f017c9bb81c09b5f1964142846c9b3f1c6c33485b506860d040dc83ad0b9a1e5c6c9c8c912022432674c79319d133c606a870f0f261bec219803107f2382422088a505de07841a18ce9879a32246f848a59a4a00fc6e88121041a367c1a7821b25351fee6e881211c46035407180dd199e33ec03c803d01661fec48188232519126671186fb0e06341c6b380d51c5a111c09185910932226447f88a50a21126e37d87030a5e189c32784a30db6185c2d789a11a0e18743538e231ace03546748e2d088e048c2c8849b086a385c0218cf11a49126e7118e2d088e135428788a511fe226424d4ce99c46364c28e807501ba33ec674847909e238d26c9ce230f221e3c21a8ce91c2e037423a80751c6a14942bd4d1785720832685c4f10305341e53089a50ef533c607884df0a1e042c450c8a1101f240c4074a4f8a4a01d24d2c127149d268630e86050b6a011402489a10eea349467489a491ef242c47b86f699d3388c70b847719f5269638680490e0614045058e2d09be385a4d0c0470f221e3c38787030df61dec1b189a11a4a26941a78dd0934b011c6cf49a18a0e26cc4d289ab133a1a342af8ce90a3226842548425113933a62a389a88b0f11dc26f8a0a8947185c29784a30942161c669c6fb0e1a1332644cc89153e0ec454b4c8987660ed459e45878e061bec251877b0da2187431385c51b7a38b4644807502220e1409383811ace349407880d3007e334c2c3820f068e00c46bf841b043e382422187eb8fd6017a2c3c03f1b7a034c32d864f05a20b3c0bc8e3509ba161c6228cdb8316312e625881299a71e3c3c9821107de367c6fd8351054e2baa644ce2d1b7a1c34381865b0c9e011402380491a4a33ec6cf82d11c2e1404641c2a909be257a63dcc4d18ab0404451c8a3100b24144024c4d88861442623c05f012e30f662187e692b7209c0c944a389421dd436886270cb6193c61e85250b2a1464251925d008a011c1688c4d188e342c68f8cd31a2e0aa423e895a988f01146238ce918aa33c2623cc4d0e061c3c02383630c9e))) (q (ReplayFast.packedGroup 6 0x14f29f2c74527c94c7630d931ca7e71d2c34f87bca7e31a04056846ea7df18143bb53e58c3617f430086430d424b949f2820aa7db211c3cb53eb8d4217f29f4c1af03bd4f9e06f82d2a7cb06ac2f053e387f210ba994c313265213429f0c79726720e4a9efc4b109914f7684184771de14f6e43e840aa7b308c410553d78366082a9eac409110a017a9e9c6770e521e729e8c8f7122d4d7633b935ca79f1c8497353cd847a18a29e5c25307514f261dd83a8a78f08e41c353c585a60b5412b820e90a7214c3f353c384b20e8a98ec67926390ba63f3885305d1470e7de84df23854eb62599397883213229c9c7d90ff94e2e3979228a6bb1ca49145355883212c4289872f09914c3633c930ca68b1a8c996c7430f794cae33c872f263b106491452e78cfa1e72954c22525354a0e3908778a4f308ec31448919122496e44d84e6a4b3090c46d525387f210da925c7d70fb5484e18f932a9b3f1e146cf52058f224d52900c78726890a9634b82a49a2f00e493c4c45846a496a4d2c2ed275924562de9396913b16dc44e462f8f224802316c62f0c59242e39e932c920b08d492949038f2648122f7c5b70bdd24063aa939291ff1e449c548fd8f1e4b9a47dc78b242523d601f8c44894716dc25148d18f1e2342478c0471a2d23be11c89a491cf1e2c9ae48e58d024aa2281c2570a0523063c388c091c313b494148d9846a492a466c0e324b10e563c583948b9716d42e545ed8b6e17b2086c03f0219042e01f810a821f00fc0874109807e0422058c03d016102d601e80b4816700f405940b9807a02e205bc03d016d07d602081f483ef01040fb41f3808207ca0fcc04103f110a602184288857010c21544278086109a3d6c7870f59231e48588c68fdf24543f748c3922a233200ac8e70029220647388809077239c41d483191ce20c23fbc8e70fed222e47388d890a3239c428480191ce200243fc8e7111521e647f887e907323fc41c481391fe204a403c8ff100d06a643c81a8908b21e4422489f9186227a46dc8f12639232647888ee90af240442b48bb9202232243bc877117522d643b88b4910b21dc44248a990ee22a2446c877111922e645c88da90e722e443948539172214a41ec8b9107920ce45c88328fb324143ec487d920a21f240ec90510391f5e48187d690eb240c43a4835920620d237bc8fd0ded20ae47d86f68fdf23d437b464191ca19023f6c8e10c8106a641581a880bf1fbc02f47e78fda017a3f2c7e700bd1f6e3f2805e802b1f6c00a47d98fb200529e0c1b90ba14c063c3930087231e2c1c843998f160e621c9c78b07250e5e3c583968f631e1c3d845338f1214ca2e6c5b50b99173e2da85ce8ba316d42e853a980924ea284dc78f213529a63c78a68934316fc4d053078d024c1a42dc67310b512663c68498a6af01249ab520f8f26483a9a8c79326a14d6e127935aa6371e3c98d53178f1e4c5a95dc04725754a76115929ca53f011c94f53038f1a4c0a972c5bd25c94a5602492948783094c1e052cf8d264b3a968c79125a14a3e3c8928ea5171e4c945527d845649f227cc23109f1082e023820a841b011c106420f808e083a109c047042510de024843688630124218442f809210ba21ac04908691f063c787c08f7f1e3c3df47bd8f1e1ef23e1c78f0f8547f63c791fc8423011c10841e1806e07822a0c7910a8114fe3c8853e87571e4c1d545458f22151229ec7910a79150e3c88542a68f1e449a347a18f1a1e820dbc5c3036d10162e084048183011406046038b7e180a2f0c5bd0bc117962de85e48c0316fc30045ff8b7e17fa2fec5bf0bf9077e01b81de83cf00dc0f341e3806e078a0f2c03703c9106e01c841a87471e4c1d143a58f260e921d3c793074d0ea63c983a8a4371e1490d45e38b7a178a2f3c5bd0bcd1e963c687a48f471e343d1479f8f1a1e7a3cec78d0f394e8e3c293a2993b1e1464e53278f224c9a9c1c0372705177e33785de9c4719d4711532f8f224cba971c04725c5482e01c920a9cfb09bc1358e7c8faf1f5c00a53bf81a6035c82c53bd811a197a9ddc05f01fe20143f353b9a23e1abc88b53b798622bfc16d8ab2886710cc2e084010e2d4ec638b80fd27614ed632b825f04ba1c5c9d9c4bb097a00ca9d8c657276131ee08f8c7aa763195404992d2a75f43ac890834f1f1917be34685eea75b093c06f80e505a24eae920829aa7530ffc21853a78dfa1c143bb53a5808a011c168537b8b7e08249bd53a38f121e2c5ec53a18e4616f42f08779046a4e329cfc7230c461dda9cec66b037e09ca9cdc31707ba4bca64ec7890f0e32723c0c7812733012427e53978b86195c0f1829a994f16d42db8ca6a72b1c94291877aa72715bc27f53919e520aa4884538987024e229c7c7470e4a14543bd47818e8e13f427f840108611dfe3bf86f90f014e363bb877902560e1a9c5c72509661c5a9c4c37f00e94e1e616842518114e163a4862706fe1de29c1c0670046078a9c0c04706cd4dfe3a4838106c11f8e3c287e2a6fb482446251038b6e1a4439f9102a5d319a438d92a3849243de1ea90f6a20707c42f750f78d2a244e3c28912a177047494d50b5807221a2424c849055d38b638d86690f2f1e143cb48678b7e4dea030c9f90f0a00e42ef849900c2388c71689e912e624b4334871b1b8e264c9b689b5048a) (q (ReplayFast.packedGroup 6 0x44a5e54cb81e20402a5ed27720e61114a654011a99a41bc3b494dd203e08dca66906f00b601746a68d4f002241ac21c9069098a17643ae8717035e078c1918335020e414c41bc80b10ca0dda008d4cd20de004438385f509ea494c2684011a9ba407c11b8517006e4974a66906f1a9a353c008832329ce41a4220906d01be3b9c41b94e90e2e0c3ca5e82a30552082c81754e9880213bc21754bd8646537480f805b066e4184a5e8107100e213aa73c049046e00dca66906f00b6015c6a68d4f098a17641fc8717020e06bc40481e100661fdc1318077012d0046a6e901f046e53348378d4d1a9e004483484c50bb21c5c207c1af03c50046a6e901f046e145c01b925d088241b406f8ee7106e078c0ef82630b8a01e402d8057012e1fd4403887902020044207483780f2537480f94cd20de015c02e8d4d1a9e00c40d181ab035e40bc38b82a909de10dc2f48099106e07d22ebc5d703c553964308376906717a421a47f980b6015c02e81c11066202c3fc94e381fe002404b54e181e23f8aa6cc05b00ae002c00794d8a9bb09b402b94dd0fea0272a6ec05b100e537408054df8e461782a6ec0f11eb1536e02d8057020220243fb809ca9735334a5c906ea9b3025ca6bd47b020153560798100916f200445b4837988620daa69c4310c321292a68c811100a0402a67c0090131145e28b906f299b10f48358443299741a41fc842f2993135402d8f59298f03c4a62c1011006203c47a41c580b601740e28107298320cc40554bf869e06940fb54b780f252eaa57cc430ff93f8e02d805708c6399403c810128f6026228bc517295e41b47f19069088a10e4839906b086a01bc30e94b709493f8ea5f80311eb203c4095905300e6016c20a8fe30fea201c07f83230656078c80f4fe38a2e52bc83684631cca52fc20a803127c641ac7ac80f10256414c039805b00ae026404e807900f6098c7738fe303c205d480f90710656138ca43c0ff290e042aa5fc51727c649dca57906d1eb203c4095905300b6015c02e84631cca148c20d85c50bb2407c19580ff10121fdc418809900160712a57c43b088241ac9f190688a2f5304834851709aa3d64078812b20a6016c02e94af20da10ec224906b20e60fe494a841b0bee17142ec902f203e0d3c0d2832b021a07144198816a95f5304834851b0a2e04ac037807308b6118425294bf24ee13d427883f9252a106ca5786990bfe53140d8806500d601cc38085e1298e082c18d830f006609540ef54c780ca01ac039824f04b6077c18a8032a98b06c41b0820b0586060aa61c3f90a09530628d806f088a1104839906d094a52fe3669074a97b015c02e826f05c952ee05994b10ff952e63b79074a96f168483a54b381ea04d40858813103d52be6a68d4f094a19cc32f86bb0d3210c493b45d59a9a353c21d8447089241ac837907300924a541fc842f0bea135427784f11eb241c423c8ee70baa1c5ca5794b302fd52d6a588810a96700e402d8057011203e4060803301ba03640d790411cca407c13680970fea204c47a54af9a9e353421d906b088e41bc1fc842f09de112483992950bea175438b8f5909aa012401c805b00ba0a8ca598fe3011203e401981a3295e20f440b88f48bab1754263841aa96710ec835844720de0fe421784f1025e05faa58cc43013152be21d844920d641cc94a85e90bee07d481754ad8e261c141b147ab8f1652ac46d886d12361eaaa55c6eb0de652a696094a7a42e0e42a52c23303c5528e3998341068a08d40f054a18e920d7aa4fc7930f1a52766448b5318e32acc1d78bca98d730b4638854718d5526e25c84fe9923155c2ae8c909b27364c2e546ef8dde0e42a4cc0f50211525e06480c7208d525603e80b2a92703540658ee0a9234ecc27f548f8e2a13faa46c0fd0065322e0d281c0990b0a140f04c69991631a4642548b857a037417c5477862e51daa44c0ff290f201440854858d2a1ec2a41c307285952061958e62a8ff0c5c1b0544584b25112a36c223253151ae18b83df28d651b2a3ec3a5074e1c2432987bea8f71fdc404547980de0c02a3bc3db28eb09641d5547391421432a2bc74928ad51c61048366a8df0df4a2d546d8e9e0f7c3df546b8ca60eaaa34c3170e2d515e3939456a8cf1ccc38b546584820ea2a31c1bf0e3e1732a30c63f0731517e1d888faa8bb1a543d7545b861e49ea47ec74f0d4623f2a2cc3190419515e1be877aa8ab093c14e5453849e0b4aa28c24f0cbd513e066809ca89b06fc198544b8e86512628f8776a88f07741a2544587764a2aa15c3bb2855510e18893b5251551061198300890b113c34b8484a87f1714205543d8cf250ee3989228a8731c8c9f254378e861f02a1ac081006550ce3a28602a8630c1c38e942ca85f077419e533da5aa440a1a9d33d06a550b62db873f1b1150ae18883a4a4b31a5c92c54298e66133aa13c25f074d509630285fea8471fbc4835325a64a0622a10c65d0539507e1868392a83b08bc108541b8e661332a0cc4b10999505e3998340a82b104c2645413815a0592a08c31106814f2e1df93caa81f20143f2540d83ba19ec2f3540b8cf2106aa04c14725b9501e22993f0a80b051c9105403848a0c241cb54018cfe4ffe1e587a4a7fb1a040568472a44f0f0c91353fb84ba4fe612f92f8a7ef049c03a53f588a6) (ReplayFast.packedGroup 6 0xf4c5c855e982724b4a6b5d5cd1ad60cbc6e055e7818e33aaaf2c6af1aad578e08f8d5aa4eb49d410753ff8cfe1bf49ff55e181a20272aefc329023a03faaeec1132b9703c40844d7fab9635fc6bd55db865e322aaecc037006a0a7aaebc07b012d57562de85c32949574e06b80c919d557460b782d6ab9f0cbc5af55cd86520cac6b755cb844608746b455c9834a36daae2d5c50fc9571e06680d51989538e24d87e50fea2014a7155c5900a041aae1c041007a3362ae0c081018156feadf8db90432366aadfc227043a3602adec815021556ee36893ccab7303cc63d55b791b621b41cb4c3788ea136c61b55b58216228428555b3819a01ec04b87f38fe6062aad8d4ed1045091e2de85c3048d56be2e48d50ab5b045408555ab91022052ad4c043007e3452ad3c7050e2216fc2e084310a0156962de85c3046e078aad1c5bd0b824b9c20d48b991721f9aad0c5bf0b8213c421b559f9886025aacece2b1c4216446b2559b85ea08f436b5599869e33faacbc7050e2616fc2e1836106c60f9c10655958e0a1c4c1f58360ab27017c4428410ab2354842e5558f8b7a16fc03386289c4b1c1438985bf0b8601cc095820d06c5091e11a81e283df383c71284df1a3906a612381ef03760c2c0d4558d8b7a16fc0398628ab171b4480f55898796561e39487a4ab0b00fc76d55838c86192c1695581868e55c4abfc67b245155f61958efaaaf72204204557987f2106aabbc881114d1dfe118877eaaeb0644412880501fd55ce117820eaae306ac0ef52e78e564b9aab7c2ad21d52b9638e871b15c955b60f18347046e17faab5c31d04ba0e8a9ecc60327b217f2ab4c5e7046e48a2ab3c679082a179aab2c681053d430675190c104da44d2ab1c0e301d611b2ab0c75b0ece1c5a365c6cb0d82197aaafc0450309557630a88b91015556e22985408c5f054431783aaa5b71c5496d462f8cba097412f862eaab312a429955578e764b02aaac23503cd554e34c861d0da9519e2df875128cd55464008820a8cf12c4a3346dfa7da1ea236ec6df0c861b72485c5b7121514de38a853724060eaaaa7c90f11921ac296dc54508b24b6a9b9c73926e5256e24d895aaa9b1d24a34554b8c0a1ac2aa4d2f502a219741d555478916113c23f54698f2651a2aa2d33f123e4b0290ec72f2439550e11982f8909b033c172809718862132aa0d2c10c720e42a9fc7510bf90e3e31d838f11ed20ae46d882aaa7b15a43de553b846e079aa9cc61b0ef954de21292cf0ac2246c449847eaa6b109444e5533848a0e42a98c553266154be30282d90d6554b620c85deaa5706ac10553f98e2a53dc9fc83a8aa53101c238552788261012a92c709067d548e2ec84ceaa43231c475551f862a0d02a8ec67908d211c491480e50c4a01d2a8dc2a1053a074412a8032aa3312cca0d55178c0e172aa8ac7070ef9544e3a4837d2511544638e83b10f2d543e96487a8a783101c9e0550d828e4c9aa85c41909a1542625c9220a8871e4ca214ac7a5921ac2560c62127ae180a55fcac1157e151c56355078c4e018403a55058ed21d7438b5503805a009ca48550180b60174a7a54ff86560702a7ed4ed0fb553ee0788102a867190c328846c88e750cc314446b88e6192423554f986260c641c354f7863a09741d454f581fe53ce1b78865101553c621c83f3020241ac20454ef80020262a76c80f0211539e2fa84f5086d5386066803f29bb03c43f554db8c96197423746c5824e036c9b746bb8d8a1aec32f41bd837a1032a66c7310bcd53264468818a97b010c01f8fc6a9771a7c3e154b981ca1292a3cc07328f1003e084800f03e55146180823904761dfa9a3c453268d4fd637c870709994ad6321865108dd49de3409450a0d7221440650698d5e47e2829c071094940be21f849aa03f03ac2524f59861e5282773c755256a4bca732c7530d4208242ff4d4f8e5a1e9222ec45d08ca197a1b2c221007e045c94c435d86ca1c241ae4835823e03c426f810c8c13014c02a85d590ca0dca28bc5270e4a1d1438b44c7898a131c38b41c5822603c408085dd0165004602b80112082071407580dd01c641b47738e65088201e483485d5297507160089041038a41a4222844120e641b436884a50a2e0714834843920d611148398011208208ec92e801d088241b4a66906f0b421654217843120e213bc289934d27ea290c0faca050abe28a20e2c0112082145c01c81c520da10ec224906b20e608ec92e41c5807200448208517038a08ec03a80451eb2538477341c5a4ee004482080390a2e012403a8233203e08b481781a50472414c6a78e6520e6016c02b805d0656071408386091006202441a87f703ea0264151807700f20304773401180223994a5c8d4fa0e61124222906d08c641a22eec8070ffd0046a66906f0a2e35346a7809529ba407c01b8011297241cc93b8449088a0124836906907f2106c2ee842f09ea13bc38b81af297a3b9ca73803301120572a5ec05700f252d402d84d511ea3d627f1c5d908350046a6e901f006e0b6428b8011005a008407794bd046e01d47f18ee701be41b422090690bb2536c13181e09fc7008401b8517046e01d40778095015e03b4a64906b08723f8c83454c9a99253a2a75c0f90e2d53a6017842ea9cf009c01080df018201d49f192950d42080427a85fe8023)))) (q (q (ReplayFast.packedGroup 6 0x3bc0108019021a20d440888150bd221f494c80c300ea04a481f80d5226257f43669138a47b0c540de9133188b1dd493d4835821a1daea64842a8baf009c0108019005a00bc6d28da71fc6176497c81e3062a54120dec11301de00b441a8811100a06f489685d92d0e078a0dec8351022201408993e529f6171419181e2832316440c84059837a448411491370442429c10d90eb042a00b40178da51b4e1dac7f1912d188a078c2eb85c5247a083c106831b28ce54141518349037a448410d90eb1f1a016402a80ef0e0e03ec94b8fed058e3c24afc92250211519e10a81bd2242086c875802d041e0c6c1a48f8d00ba009c0108019005e36946d3913327ca44bc21b93b30eaa13dc27f53e587e620d4ad5840ca47b06f48908221214e08a489b802d042a311430d81e298ab04a4b114c45837a241618a927a8ed706f43b58315282d1dae0108019005a009c97c81bd224208a489b8221214e08540f185d70677176426841bd8ed644dc11190a7005a085419d81e3265606f219dc2152d0a00b43b59137043a43ac1078223214e008400c8027037a4be402c80ef1b4a369c19183150676519c2fd8103225e200c482923d226524164078f8d00b203bcb0f476b804200640168027037a4be4b4282151b4a369c3b5912f2d1e43ac10b90a7120a1d7c19d49058eea078c2eb95228ed73e343ba913309be1dd4899805d00b203bc286cc550a1906f67c68905225e06f4191876b188a1dd48994c4589be017402c94fb101a22a4286476b805a5a144828c45037a0c5438381ed826e03f20dec9052d0a0854016876b037a44dc111821d214e43ac0f193e5041d06f63b58905225e5a147c6805d042a00b401787752266137c0de85c529d2083c8758217214e3f8c89683f3081a21ec443880f085607b441a5577aaee142aa74d68527c906f67c68215005a00bc0f190a7042e43ac10785e92d1a0fcc02e84df08562224402887d03791dae4829685005a1be43b58c45842a44dc10e90eb041e4a7c2fe4905842a5a140168c45226e0874875820b0446429c48294e903be078c33d824f053a02acb2454e9842a5a140168c45226e0874875820f0e8a088c8538da51b4e0cec25e94e8988b5a147c6805d00b2085400c802d0eea5a3c89990eb042e429cb4a8c45064653ec40688a92d221432b4ac02f0861241648296938ee244e2b47c5f7041d24161c29685042a00640168da7226e088c10e90a721d624140ef81e32d16083c105867b049e5a3ab48c02f09aa10bab47c29d08be49fa0dec05d00b206f4a7d568d883644b2b42c3492d095a26b449132ad17077cabf81e2ad131dcc89c5687864603fab42cf8d01de572aad8d5b1031129ce010801914e55a0eb3280feacd759ac78456819f1a04a4b3e967fa47a149ab3ec0f102261354a6248b7818a02622b2c0cb08f2160429580b3116e1592b3dc07b0131596e08d965aacf310ec2134cdb822a336c0855677847a01d2b3ac4b30a8559ce08b8229021259861ba965390ca205a91ecf8d2ca63fb4b3081972ce644d40b781711e1201f4b3a912b069a44841a890eb045e0d2407a81290e4a48f409987750ec21dcc40f938d100e0c8c0825675aca63fb47c680f52b97044ca6895caa47b44ac1a4834d06a20f4c89090eb0ee6498c91e934d13fd59ceb3081972ca63fb47c680f5025214acb39803502260404401880f1036572c09a807d1e1205b4895834d06a2448493190eaace7594c0b15671845e0e1ab37c0c508f252dab29d6611f1a044c07887252ca644b426884b529e25942b29c11301e20404401880f11ea594c0b59134acdb01e406280b2aca7138cb29566b858e44aab34c6230cde1b5a991c18926460dd2b33c1012ccb20144128188acc714ac6065661acca44ac81f9661226a160c08d8165006a598c0618f8d01e20404401880f02120d341a8912124d243aab32d03f2cca031c784817302bd599681f9661226a160c08d903f2cc7596c7c65661a07e046c89c87732242057c7c680f10202200c40795cb069a05dc895565f8af6426e3e4909aacbb20940c9565b81e25802b2cc4e3084d595e1f095c0acab08dc92e5653a7c644bab28c42f225d593e3a787c0ac9b12cc29f564b89c65822817c043205d592600c802100e9591e0d78320802f005c00f807486770cec19a871686ab01bc038835506660e1ab22c03f2649590e47b88cf0be15906278842eac7f1d1c3a28436ac7b010c1f993d4ac77017413694d9038620bc41887f51012025c0048100ac73010c21c895aa9ab046ca6a4087810a021c32f563781e2201c40980ff021a0c8c1a48320ac6b064c4128827100a126c0018100ac6703540658ee2ac630ab40585571845655c2b17c827031158b623b80b2ac57047c22387eaac530a2c17d562780f2025ab12c4b10a09588e01a80e100e9588607994f0ac3f137c085561d81e6586e19580feac3317dc9d4561780e2106c01881e2ac2b046401f844b28d9584e08a80f519b60422b08c1011146142ab07c221069a0dbab06c02b0181582e25885150e4a133ab04c113298d581e25296058ce611c2b01c08b056e0302b00c18b25260402affc2bb041a00a406055fda87e18a2afdc443253157e603e80b0abef231c46755f59832181c60d55f386fa091aaf8c047295957be022806305ae0c02af6cbc32bd7) (q (ReplayFast.packedGroup 6 0x555a0a2c11f2c21050605685bd08a64814238865f0282051420a9352a8ab0bbca2a47a387961e8aa5ac7432969559e0cb819500e9077639881dd11ca559c12a825100660c541a256898c5618cca5456858ea6180ab40c57929754d8611c9360acff08cc1428302acf31fcc20d566b8e5e1792b31c67d0f49594643e88d6ac771d44300543b83be50ec0f041c3843a17240d281c2a77b03740609603277958e63a285fc816b003405a561b84b60b249de560f8a3213f2afec5d903c5572e079811f020156ae33a86d890f321e424d800708115366a6c87f8ab0f0cac08355778b06598aa91c2a92bf1545e32186530531540e02d80572c7521464288828a9d71d1c28254e981be0302048c23b2681023e048808f0cbd539e1898032a9a709b43fc54d1aaee1022a5ac7c9263552c635183ed0f7d49ae9e5926b28cf050ca1fc13f25a51ba637f87070ef50b562e085bf0e221c1421884fa859b0b5432982cc8c831bac3748640a8170f74a1553c38c36399291ec6772b0d487648f87aea3bf1c7436f5133a81611ba897c317278544b62e085bd08353cfe33195169d074c7c45e85928c5f1c5429b862e9b4f1994a884da5814a09540494d179e7e47ac23b91de988b150c0b5853c94e715dc3e048b781e2572a086c1132995016694c88a70a1d004e0098f8c803319bc2f040138226043489980130eb244e2009c8b72242006402c80ef002608c411b93af214e0cac1b994ed10b9004e017801309aa10bc45b801309aa0064039810d226644bc271913514e6004c271913509aa0064039810d2266016401787250e46149c20d857d0b321654896903f22620354b1c4a738ef2165cb3f48b7821a5a2207dc0fb29d521ee03c88b68027004c899811901de53122fac6792439004e2fa903f0026168cb4048358a5604d2009d1310226004a3f9c6790bc11cce13f865e802717d481f801900e20164077802f0fe603440658e831e1257040b3816f02da0a8c0858fed226a44ac40b8811102a20f4402887f0e6643ac1a881f903e617a40098431225e11d4b3c47f3807e23d44088815100a016494c801901de112489b8237047a429cb0d91208ac7160429585628e670064117822b2242587485345f5822a03bca6895ac8be706940f945d38fe6026228dc07d2c590a5e08a964480333e3400c9133021b0a5c07794c5005e135426f965081f344ac1a69120803303e489b801922621124086903f0a3644bc14b8059005e10bc06a84f11f1a44d42c4803f12b5006628d912f021a03e4013802f2c82006406f842f0862030427a86a10bfe0b1c010c13702fd0066086903f0a3644bc017802100323c242e980750a3a10ba2e9cf8d01ca3a0c03c80c7005e03bc21784d5296a56b228dcf8d021a40fc2f99131052e03e489b805901de008400c802d1b4a369c28d80c3019a20d406380751d060424784812b102e2044890883d100a03fc191832b214e077c13f95c10546117416485d28be7043481f80d50a35174e87585eb03f1146e021805901f244dc21f8297021a4c9481f44118b1e062a086cf8d007e03e489b85d722621124094829700b2008400c962300ea3a0c06180db0fca3c246218079013103e601080f9021a046c08f903f18aa44ca086c10d2d2603bc080880b10ca429c02c912105430cac1bb40f981f21d8c89c40f981f20a5e0898f8c81f33a0c077802f020203e406680d1018a40fc8988f090bae44cc208912f05420a5a208cc451f190a5e0108019005e10bc0b7950281f33a0c08690a7052e03bc02c87eb0202202c43288090fee008400c802f1b4a369c04c807b00f23fb478480fb01f23e3438b84112266539c897843b2262037c03a812b22420cacb078173225510460778101005e311489782a18bea10c214bc03f1f1906f614b864b054104367c6805901de009c00c802f1b4a369c089810d225e06f489684110886110489991312c8244d42eb903f10f6497409585d3102e20f428d8f09086203042f485f7054643ac9d781f88a37044c2219133003203bc01784412262590489a85d7207e21ec92e85d3102236946d387331d06006492e802d005e10bc218851b0be6534c0f0827f08b91cce03c873290f7110489880570226037c0728f091d0601e439988250ffa20440c580b30aaa56b2399c0572961175e0948a728ba704a481f812b01de56b408484d5069213e49d74411822600fc02c80ef004e00b42eb85d30822077c39987eb015a3a0c14e80c5049e03047844733822600fc02c80ef01861faa208c5d70b8a369c6d281bd225a044c19194fb1012220420845d7821a44bc089803f00b200b40f18323062a53ec404929924f60064061925d005a0e140f141bd804e008400c802d005e3f8c2ec92f903c60c543998d170ebe1c5a086c02700420064016802f037a043489985d7225a3f8c2ec92f92836078a2ebc11301de00b41f98c4529f60c8c0f185c5081a175c43d4c4581de200c2ebc80f2c3d04360de810d005a175c0f18315188920d61a48021003200b40618075025604a489093af207e0d3410580c72cd5175e1a4802d0c36083c3ba93ae837b10f421c91330bae44b2086c113007e01640de91330bae44b41f9810d09c644d441a805f110a50fc016923d03c520d60108019018601d4094903f018e3c240ba96211fd904361f9803f00b2) (ReplayFast.packedGroup 6 0xc64b7e5791827a54223e3c6710f8e1e72bc7c3370e2d5e369d48504af1700dc1a257898d2a4fb20edc1db03aa0832bc3c3e7030918d63c38634a6170f0c98555418d2a4b02944c1472ab51bde1f392888c771c0418287a5075a0e4231ac6350dee362499f89192a8118d631d8634af0b060c0bf808901815e0e0ab846ea6231a74988540b8276502abc0c079018a025ab4fc69d2d3d5dfe27f84fd097610c2bbec22d05f15c0e2db844f2e055dee3c786a326215de63c786a324c15dde2bc87c0aeeb0fac3a787beaee71d3c1f58a68adbb15dc1f281512db95dc61e2976aaedf15dcb7b570d88a6488499784bf09825c3432f482d807200d4034960710595db6369846caed70bbc127930483a30f14188825324d623940e89556a3fb0fac8fe51598b1e4562bb4c17b0f7205f2b8bc0f102265c5aa94c0952a515d9e1e1912eaecb5bbc23857638d3e17f263ec7d9022631f2babc74d0d465d5abb0c5790f855d5e2bc9756aebf00e401b85e6aebb0f94ba6575b87ca4d42bacc6a32eaf0fb43e15755814e0592ba9c06300655d462db868f089e236a25ec4bd01f950fe382831707ba5ad40a69381287d5d3e3aa93b49133201c44c574d827650aaba5c41b08e15d2691986f2ae8f195438b57458e8e1c9c18893b527915d0e1f39336ae83539c38b46f38c761bcc1c8549b8a321d1ca4d573f83d20d9aa97c2052a5d5cf63a4872706fa1df2b9dc03502b95ce6224895aae6f1c8cab455158dfe54529e4c31127915cd6224849aae670544b5a573187c20e9ab97c0ad05f55cb634b88daae57011c0248602ae53197414d572783e65c9641d8814ae470efca04572183560832b8fc257036d5c761dd9408adbf051cb6f571b8166323e647818a8ba701ec06685d2ae3319e49145717a9120422b8ac0f301fd55d6079811b2ae95c4e949818aae2319e42f148c391861acab87c6890d655bd62db96f4ad570c64b555291805e00c4948570d84b6095c019547187ce51c2b85c3e7256d5c2605e80ecae0f0f1405694db260914fe09e856b0a7d5c1625c8716ae071a3c46e57018ade05fab7fc031082a55a2b7ec31b00655bee3a986009a9f19f46a75521aa421ac2b7cc56b2def04f4aad56f58e7a3622a12c86d1096232415786b303d25092ab2c0ad2de25592b79c69f0e9617fab78c3c5033e504aab2c6810ca64ad4ab295d903ae5a5ab77c6490cba0a7ab76c40708d55bae12b8205036d5ba601b803503795b9e35183e923f9511e3989446a88b0f84a22525f8ce6497ab72c23905f15b8e0e8829eadc30f8c12c83a6adbf14fc2a087150cba0ea290fc731243d5b761d586530cba1f0c3838544adb7117c233865ea8eb0f8ca3a56d98e8e13fab6bc7ef11895b56321865108d15b4e2038468ada3186cb67c7450bfd487e33c9229243e1782897c3db225d4a2e1f0928a8fe71c8c30d87f2ad9b01242168032ad9719442a256c9a4fa0b3c16b82332d755b1e243846a9187230c47456c59e2e11f48aa54718ea651c2b61c6a1040a06dca9d85fe898703ac18144038806130a484c9090cba1502646c55b19195b06972820cad7f04ec1d356bd88d611bc01c92d8ad77037418156b982765ad290fc1d5243d55a62f3956903bd5ade09d9476ad6b0c5c1ee83aaad6709641f083aaaa4b1be4a9256b18b5e23242e6826b0d6554be35082cf2a5e17fab57c6050d654a2e12c928aad5b02b40cc8160ad57095c10181b6ad5347fc9ab926f0a855a9e334871b0b995a96b52814b0a7e1504260845900655a9625f84570a795a8e22980ad0d0211c2963c453258d5a8609d831127954f0624e80ad29b611ac9e088e4ad2f127c03a484983e22124b4b55b78f1656da99bc6a11cca08243029336a55f4abc433569f849e19d432f569d885e47faa52c6812aca529414e569b876a090c16d921b273a21164228910a7db4fb496043538e7e07c41a99696ad33544499c945ead2f181c881553386120ebca994015802a208409a56438b6e590ab1bc1132c6d58d608d9634aa3b1c8ca8e45178b7e145a909c71524254d4e3329352a9a3110ca68450d823e1432b1ec4392c7957be03395eeac03046cb0054f5823a53d2560c70915814ed63c993b48867012421955458e7655120eec3c503b9336e07a8cda8acb01f42b253e5887a4f92b4ac5832cb554de08a818aa9c30454a70463d8d2654da1c7c63d071d52ae398950a8c6b18d4a5549158c8a2452b08c30d2c214f6634f93d8ab0f0474ac3561d823a587228dc0cb0a3558b6065962cac3f0464b0f55db842e576a0d4c5b5035157fe06e95feab3719d4acd569382360402a5bc0c5296d1b1611e86c4a9ff0884a7f544b8f96512ab40c74b2d0159fe071967eabfb08dcafe4d4f8792353a6d2c4551b49595e06c9656ad1f08c4b474c8b842e322aac4c6772b113d661be8f5892171a3c4854c8584663212a4bc0cb292d524e06b9492a63b1c8c98e53ad8e5e4eb22f7c7370bdd23d608988f489471cdc25148d18e9a2342478c22d11e123861fe88e0919b08e446656918fa24f3aa95c22b2a55580e06e9602ab0b00f4ac255c181b25702a5dc74b29755036398940cad1b19f490344998c8e126294ec1ab253949f601b927caa8b0f4caa292a6ac2309141e98390a7b31d2c9ec54e7862a539aaabd2d9269e04fc1d45353a7da))) (q (ReplayFast.packedGroup 6 0x5b763aa83190e2d5b2e0a896dd0e121c54b6550bb8e9223fa4e9c9d313ae01d269fc0792e351f7e32e864b0fbd22361128d3e816b245c90a891910ae246c42185af0cd6091418483af0e3e06fca3192a704e60cc4c3185d1088a089c85d405f80be126c44687ff016a10a2157c691055d626637588dab12f0ecc122989587aa624e34a86e68c6f1ce431b5891882e10121ccc55d095218dca308399122e18e43d852ad8e7a4ab2ba0c7270f22195422c9740ae8f1e44ba38544b11f1cdc3d8588da42e5efabcac5b52f29622e06e8300b113028c23857498f161e5c48789072e92616a96fc5b50cd24b7c71647e38fc60e5aa53c5d11176243471649138b5e518a373c91331121b9ca535889a5821b84489588787665842c42c3c9067d620e33287969bf749bc30142af87a2490c0f88dfb055d6206393952b041608bc19f587f846e078212ec31d04ba0eaa7b7c26d1edd61f620a8470a55b1a3c956587b8e6e1b7ac3cc7390dbd5c16118835cad83020c01952498f225c1237ac6f50dca18e431587e30721298e39380370685213e09d93c8905f21c453143b983565b020e0c25307724922002c21f05ca213c417849b000a0702ae4c0412b914c8634d9320ad033024b408c2cb0ef113c5ee56cbad961f0ac3ad7fd17b961ce34092b291cf0ecc4739861a67238b2a2ac5b530c1099633a9454834f087c13281a7038161c60d68260b0df1974234586da29a1724859577d81ba0aecbbe586b87aa0f5c5c25869875a38b2c33c55f177561962af8bdcb0c709d40678272b0c319ac92c4847908e1ebab44c3b32d11617e1ea87aeb0bb090c46f46ef8f5e1eb431c86eeb0b70924b96531b893a16c23e6c7cd0ae24c6ac2cc6752a2e1b6a9bad3752179522607881132911615e2af9300b0ab19ac46d4ddb8f0e0c346ed92a6b0a71a1c3d758518c0e242ab41c11b2d05601e39d9688aacb1a7492f41d18d0255940e8553d80860104bcb45698dfe1be42b498072a794c463399310b09f1a4c2af87a88f830f942b887c0961f1a243458b0ea6871c8c9a156698c461b729a1c69b0e864d0a45cc8b90c294e7e3a3877c958f1a1c563931ea68719bc3119669273e1b549a18778b09b039c181584ba8f60432c24c4771fa5611e2bb94b4b08b19c43e7982cb087155cc20c739263d60fe09e9220b07b04f4993564f87d6593ac1dc51f0b6160e6259853eb06f1814a3158358a2612c448058338962145427f42b3845a06c4159820ab0631d0c3e155c9842e5722007c8131072003ac17c079016160b6390879cb05700e402280dd26c160a60718302b04f04ecb59582588a620b2c11c1f1185d5cc612c813b2e614d3e33996b30e264d3c98858218276057ac0fc13b2795607620c84caaa972324aa5581b919221b2c0cc12f02b960163399804a6070f249815207879219c49035817a57e55c42ff5815956a06fc5aa581387622d52acdc2f52b355c0e3c49702a6231e4c98852618f224982b7fc6792dfd497e3c8925eaf7f1ce4bdf482d90b620b2bcbc7372f2d5dde3a69776a937159ca4d543f8cae50faa31c66b28c51b1602286c4a8971c94a2557ff8786051c1d487012ffe240aa7ec04129f94ca63809328b02306642b797d89c730ebc3359463037e38e2c07c6730dad19fe1e5867f240d603630c932ab017046c3f558098ae24d12c03c6510a791e8e33f87a2aec71d2cbb15805893a1b6ac01c6052ff91cb61e4872cb00319dcbaf4141add21e440a057ff8c921e92bfec68909161ac2bfdc07d2965490e1869242aff304f40be548781e2521abfbc24907215fd65f9855317e15fce3249206afe30bbcad55461a42a22b4a3055d182e25742bf7c48b0d6d5fb634386b090a321440c457eba6be4c12adac1192b695186a308532afd31944238472d8e5a1e82bf3c78b048a199c46d57e58ab24c02bf1c12f02f95f8620384d0952b2a541e28ae8afbb5f745a957df849e1a7417782ce916312c4289941a8c6f4cfc48f886f116212a42ae87b10c6e14cabeec3c515655f6e34e82d08ea312c428984fd09fe1be43a89295099d5f6628985aaafaf2f8cbeac55317c15f4e2b08bfeaf9f0914be757cb8d26157c3d857bf8d2615843d857bd8d2a5f2ab44c30d07a65a243cb97bd2f7d5f4612782d0af9f1a1caa257cd8c92194436b428784ee0a1c32f57cb8d262c32be4c49d0db95f1e24e85ac830304e405f81808e63028c09c816083db19e43989229082a17840ea921f2766539c0f657c58146115423757c38cf24b64019841508d15f0612982f8af7f5a249f657bd920e18e491992a6aa7f1a84a9f57bb889a1fb2bdcc82303190506bcc8140af6f0944afe482d8ce620b2bdac4a525695ece343869318a15ec6022817aaf5f0914aa2559b846a545cacd418f92321ec20c6c18d00a6063aa97c2572a5d55261188210a5b705442ba92db2a915eb62ba8c0ca46348c49b954438e5a0ef4a2157ab8d0e4dcaa54c3d50d2a0924a5457a98d262f8abd3d23311895e9639683c90f3d5e8e34e87910ce65c32b96c44f2e595e86625810ea4b7496c48c579f8ca60a72bcec67505355e6e101835eaf33194c98257978d1a17c287bc3b3048a19b487b41db8e62076c1a154238612508ca8857958cc6236aaffc22d2bfd0bf611682fcaf271d5425c857509fd548e0649522adfb) (q (ReplayFast.packedGroup 6 0x16f4614879f0e260d84a5683cf31c60f6c5e698df28c65e9ca99407fb17a18142de8c29002a4ffc55a866b13fe280c37e87cf0c8a1e7c1d6807f16aa385c9c498f69bdb16f42e198c285cf1954322846e80ff1914bd2401580fe0eb461a85bd185219a44ff8a0324d60b9c00a98bd0c9a19141be838131521dc45aa8ded1c2f0b6417b82f3156a2c040df94630486385a03fc9ff186a280c2de8c2924d60b9cc5e95f306fa0e04c548b5530260bdc03f581385ce49ac3b889ff140662f41c098a90c9a19146f6526b986a49ac17380150b7a30a455a9813048e63b2c09c37d05cd49ae32686550e26191450189ff24d60b9c1be8bcd14060b9c00a98bd0cae191412398131bd663c469d815731ad63c600a8bcd302637ac1738247140662f432b864531fa35840ac98d78536635cc7858fd802a03cc6f582e7048e27fc50182630692046c6909869021263f44088ccb1886513ac7fcc3530262f32c7ec0e30512055c1e694772dc963c6322806131f1635e32a86d327e1541e1c087712a0d5d4e6598d4504da3502b7ac5c30b8201a4ba942e785ce1c4c37e83432de96326118820cb0d31c4432b87130c8a170c2e0829b0142055ca4656f585ce63dc32b864525662d5461a85bd1852005455a95f1a8c622ec486921aab2f2d544ff864d0caa1c4c3229813076a2f349358ab498df08b497149118e261bf41a183cc86e30eac1e642e78e0a1bf4173877d0b7a170cc3f95a50e260f141a042e785ce62f4326864512221934322876f31ee1b6a173d8bd13620dc417349b18e0a1bf43be86cd0ef50b9ec5e801505ce0d2438287130e1616fc37e8c6f1b9e1de43698db9044a2ff428a89b10866384a637c1b90b7a56946148c352d4e22ec4869869097b1c4c37e834085cf1a9c1a485bd0b8635846a395a50da2189cc3f83231a8a098c11282e705464b8ca564015802a565c25e4371806e57c4382871301d204a403a822b06c50b9e6a38d4506e231bc17355978e0a1c4c2de98c90e261bf41a083c50e0a1c4c2de927d06c536be2688526897b005437e8713068662f438286fd0c0a00543bc8daf0da612f4acb8e2583fe08fa03fc07f156912f625e87050c0a005437e877d1c4a62f438286fd0c0a00543bc8daf01d21b4caf889ff16aa01d4a1f8d6b047e0f340ac98f0897b2d543828605002a1bf43be8e251ad61c1430280150dfa36bcc5e87790da6195c32292b30e0a1bf430280150ef21df46d798bd0fa657c43888713079a5bd42688527317e00d40ab84bd01464b4ac5fc6550c8a11c2b7ac03908c6519c0ae4dafb17a181400a864d0c8a2446c7b86d88a63163c70543f78bd622e20d4d467075501fe1da8dae802b181432298bd0c9a005436c98bd140627fc2509388802b280c4ff85bd185208e4c5e8c3506fa635c17792e30cd20df45aa8b01317e2f34c0995110b7e30bc48881a9120e48cc486890f0d22280438d86690f0a1c4c2d98309049223ec1cb88db079e01fc07992f318165bd41fb85310029635e16c836931ae2d5455a83b511c650fc5e658fba8ce0ea2c7cc64d0c8a1b540759388b1ef1c1438985bf0b860d8447894acab5f56bc6a058f18cae191414d82ef05ea4b8ac44c32b29e9329632a86453111326e6528547193563562e185c131a9316e342868918b563ae32286fd0f3962f661998f1317a1c44c7587710ee62404c6985bf31ee384c92998dcb1ef302c2df8c2f084a2fb2c7ac30907620cc2c79cb55048e634c2de8c29156a06fc6bd87711af963c6c5e8c330b7a63ac3ea93ff06fa57cc3b88c2931a62ad4c76d8ed16a963be32286fd02b21e92c76c1bf1af563aec5e8c3331a6630471b58e9837e2ad2c60c5bd0b7e4f32c5ec7050e266304c5e8362b1cf35f46dd826d1999639632a864508d1638e11892e2b1c301c431458df87922d52c6ec7110dfa13245fe58db8b7e170421858d582964cbac69c5bd0b7e634c61458cf96020b6c55a49b19b72010c6e785bf0242034c61789b11815630638986fd31ae6354c608d7b319e2ad40df98d986862d52c6bc5bd185132662a78c98b1ab30cc2df98d38c0e30bac68c6af1b75633638286550c8a1bf43bc877d0faa1684c6658cf8e0a195432286fd27fe1de43be87d50b42147cc66d12d08d1632e2e48c28b1831c1438985bd318263261a38362b1831c4c37e98c10681631e38286fd0a3e1df2c60c7050dfa63043bc58c58b7a170c14198c384660782c60c3c9318157966b095e51a89630638286fd0efa1f5428f8bfcb17f193432a87130c8a49aa471c3090e3e09140df939d11c60cc2b49c0092d2562f62de85bf046218a2c5dc64b0ca61b5ac5cc11b031162ce12f814d2d695e5e872916704da3b1aba7d33125aa5e5a9cdd0291ce609b4827535f95ea0b6c5545313a6be0f749898317273608bc3aa9381027609741d598b32e9e097c37f876d0a0212f4b6658b781860262c5ad15f21c209b476058b3ad66097410642078062081c21858b18eda4a1a9afc13b26bd62be33d861b29bd62b62c7858d23dd4d7e01a803907ba0c5c1d5864b26bd62ae28a8776a4475bf491158a98c4e01d2c53cf3d08fa4772c52d1f323ce11dc7a258a38e9a12e4b8d58a186ba0c82c4fc69f0e965caac4ec61d2c716176336985cb1372e641e88afeacab00dcb2a571b809214129c9d3930165) (ReplayFast.packedGroup 6 0xac607b807f079e005c32b871314c60ac41e88bcd140606a2158c2b1160117c6136884c856316cc03f83cf002a193432b85bf0be2490416782d71bda0bbc17582ed008a2634158876f2b1a4dbcc6e46f58d664b2cc4145f1802e1c4c37e83428b67005c38287130b7a170c37e93ff0b6635ec3bc987f068516ce2d985f107862f322f8c07f079e195c38983a3179916ce6bd807f01ee0f449ff83cf002e193432b87130b7a1bf458087cf2d92621207bc015173501fe00a8b9b00fe2c0407b89ff06d912f62df8c2f31a617c207bc5bf185e1cfc2de8c29220630d438d86690f0a03dc16c84bd075a16cc5e6830d1c5a243c48689071192362491986f50722091455a82ef1866634c359498d802e1c142de85bf0dfa49e43bc45cb8b7e170c116820e86db0db402385ca829b05346a345cb8c9a195c1f0936b06d90ac63ea801705610db638989b281ef1c4c00b80f70b9649ac1b68b548b97298c4c6436d802e005438986fd06da0d0a1fac107008610fca07436d8cae19349d287110e2616fc2e185c124820b4416780bf02e6523207bd26b01ee195c32693a50e2627fc4d98bcc8563631cc6640f787120c8c32b864d24d64e9488184bd002a16fc1e680f7274e30bc4ff98690b7e170492095a51b360d3c21882b081ef0e241919103097a0f3407b926b075a005432686550b7a19142df8605186a30a4c69871d0cd230cc36c8e2d134a243c2d781bb03720a3c2e884072c0d06ee32b8645256503de07b8605002e1c1437e98d30ef21f4c61940f787120c8c88184bd079a1e2c183926b075a16cc2de85bf266a1f4c9d3836b06da30d46178c29140230cc38e873f0cd238b434293e1121e243448385af267623246c492330b9a172c2f686b10d6603dc1c881bb07ea10e406b824d24954e9e32b864d274a005c3228dcf2b4a0a6c01a9868a66b440c25e83cd002e1c1432b86450dfa1de4ad292b2a4d701fc5805103897a0f246bdc6450dfa1e742e193ff0b7a07943888d810f9e30ccc698d7b0ede13345fe498f8b7e170c118820e897b12f44c74d8196aa63a4614498f802e1c4c37e8341131d32a64b680b0931f2d5400b80150b7e263c6c392411ad5263e00b8dc1069e34424b6cc611046062225ec0170b7a12f44b693831ad6263a4b6c4bd0d224ffc4ff8b55156a0ebc1ed8bcc8d23565c61a44bd802e12f22f8c6850d650ac66828d210bd634520a6d5991a8501fe00a85bf0b860a8c109807f07de4cd46c5407f802a0a8c32b8713029a01fc1d498c50b7e170c10985bd185249ac6b483bb279660520a6ca0313fe519a03fc2a3002a16fc99a807f075a1c4c0a6981f0b7e30bc39f8691002a16f461482a30b86084c6c08ca9156a52b412187cf186a38b496f890f10964cec15885f108f62fb20a6c5bf185e16f461485c3002e1c1438986fd0ef2181488188cf118e053455a987f28c663620a6c713303d01fe32b87130b8617041d4814d0292280c4ff8032802f01fc00b896d318644b428f93a6ab47357466494e11a3952b6c678c3292db25b49ff80172b4663043e794acb183353c4b64c9bb196382a544ca891aa525b661a807f0c9a1914c6098d712da1dcc36a496d802e6304896896d00720054c09807f0e0a1c4c38585bf0dfa326ac6bc017318244b44b68039002a604c03f87050e261c2c2df86fd31ae326e3ea8515086663546ce8c9ab1af193432284a126c21dcc36b58cb9c3a17ac6ca4a899a8617ac6b0496d802e0054c09807f0e0a193438886570b7e01140248a8914fa44b46ce87730a02296c5118555084a151c6c88e0f14de25b4993817705ad36766ce8e36b1871dccc60c017317b1c4437e959d899a44b200bc0172b3a0ce41235823888a112c70058138b7e170cab957a5886237f2addcdfd0b9235d200bd8dd025656ecbd2807f002a193432285bf0b86170437e87730daa1b5c3cf823901d6083cb24801700c200cc92e8a891b3b36742f58e14ab7701fcadd8e369367519cb59496d93662a240f8896caf4b170c2de959d046a07849ff8247064601fcbd28e051c6e1f543b9857d1c52110c08f81072f4f228c28857a5b1a630caaced59d2b7756ec5fe57478472130aaddc7110dfa1dcc26455afab5e3582acec07f0b7a38dc70398cb1af952b6c798c32a66b49ac580407f8b7a16fc03f93cc8f0356e469543db8cae1c4cc7d407f8ee21dd403f87050e2216fc0248a890a02288c99a8a5a80ff1e043b8823d0e0a1bf403f89ff1a0d01fe3c0877107b601fc3ba85b0a4d7608c5cd478180fe1dc4326980480ff01fc61043db8b7a16fcadd407f80fe1dc43ba85bf002a170c11e820f07b6193432b82d7059e1c1438887130dfa636cac5959d2ba2059cba384fb24d50f6e03f87710eea16fc00a85c3047a083c382864d0e22195c38986fd31820f6c36882d102f205cc3c094ac87b71dc43ba87050e221c4c37e959d02e205a41ed94adae8e49ae4178e329c2f2f341e88b9a80ff01fc3ba8b1b8e221bf426643db8e0a1c440b884fe80ff1dc42df80150b8608f41078d9d07b601fc58d43db802a2e9a03fc5bf3045005600a98bd0e0a193432287cf140627fc03f86d731f24a0a03fc01527fe2ad44ff8a030b7a170cc5e86fd0f9e4e140f0864d0c8a01fc36d83db27120394c7343dbb17a191400a86fd0f9e1c1430293ff156a))))) (q (q (q (ReplayFast.packedGroup 6 0x4acca5b8cc28b0f04dcaf4449781fe16fc94a80ff092e19542de86570e26170c37e93f105ce61fc0a9815931de35d49238dd90752161a24bc8990cae1c4c2de85bf2566384c1738153015a0564c778d351bb20ea444b849718b22f1c1d98aba912f315c55c83b3179d125e22480cb0c0e125c44b8c61292923c63fb8096913316fc24ad2951c150ba607f849511322a6459f8e1d087e107432680af0cae16fc4788df305d2049c58380e716b2326c6ca82d7055a2c225acc03924c52c1e6f98e1d015e193432b85bd0c8a16fc36c8db105a60aac5838b090c0e2c2a174cdf31c3a10fc32680af007a195c2de8dc9045204745ac8db105a6574c155805f05d2181c5834b599b9200e438287130b7e1bf44288d7706860cac5ac8977319608b4530877c91e31c4c2df85c30dfa32fc4788c9b198a37244288d7706860cac5ac4cc58b7e286c01c88ee997f387401e80af1b62574c1138c6f1a312cfea5b8463007a332c21f8b3f197203241138463195e31be08994dc967f118c6948cb100fa31bc0298b3f016531be2318cc5054631bc65b82ad197e32c403e8caf1a5e05c46644d2f8a56138ca594d2988c61c1432686550e2231140b5816919921f0c0cc8daa998b118c658807d01722cfe3ff8807021a32ba54ccb3f018a032454c846310c232e259fcb3f0fea1ffc43d8a9908c6218465c80b705460aa4c718cb6967f52dc54c8463167e1b346664b3f900e16f42df8629279a08dc65d958719692a6666286550cae1c4c2de85c30dfa4fc40a998ef02b261fc1d483451bbe161c6bb48618b7a16fc43048999aae118ca5b8cb290c31b4493c44958caa1074243843b01fe195c38985bd0b86380c24a82e702a663bc0ac83a91a5e4fc489694a303ca34a42c3c32f167e2d6c1d98a98892b349c24a848705cd125601c86450dfa055c3d28495143e04dc430449599fe121c06585c30b8235942c3814b17c2151c08688990929161e2df80470b0e286c3b78a889c07195424380390e2219142e185c1025e01f42a192e31c72151c50797c5006603bc701962c9c734b8c2c587110caa04bc243843b01961c4c2de86450b7e170c37e92cb092e11bc9f8933518ae316461d8abd0c0e13349b5815925da528c5ad81e52b9a0c2438f8e38a6d735943b78d60a66b01f42de86450b861bf46a7879d31de07946ad8d412c5a1ffc40395870ee6351a976c6570e260564c7783a917a54b8e21d80cb092a4b2e44b8c610a354af6334871b25d94ace2df9294a4eb38dcc688e20a4d7489447a524b869a59ca6d5c0150e0a1c442df92950a0a21c450bca1712d5136e70c84771c1d07be0f78dab09b6137468a4dab9c1a138c68d45879aae356c0248dab19fe161c6a9510388f211f47054e05a95e025a701d5510269375623b94b69b87203cbdc4dab8e0a1c446c7c0490a01361e5328a750a8e2a1a6b9c0452869354608a80f52b6120ee1558aec83e7045c1a781f306ea20ec4314d338b0654da689c5bf0b8210da430c5c30b8200d4b6040ff81fe639225ec22d05764b8a07fc8611a6603cc25e8dc301fe0c8c38986fd068649ac2df94f5069249046c7834f1a2533061368ce481ff218469980f3097a370c08e8cc101fe202c432926b097a440c6e14ce580f6033c04b4cc190c234cc25e8dc324d604742de85bf0b86170419583291ae6375442895a503ca0a3c6d58e0504c6330406795d724961fd2430c6550c8a11c443081531aa1218625e8dc3023a218406980cd018e36ac6608ce510a2055c0ba8d6b1c06344c6c3948690c312f46e1811d10c20622935c5bd0b7e085411482251c0a36ac368862890c312f46e18827054235cc935832310c149ae25e8dc310a236ac112811d0b7e1704ad28e05249740bcbd24861897a370c1508d7310a236ac112882710c2440e08e83768543209c430811d04420a8225ecd13097a381e402810c9c03089c8174dff85360f326fec0351b5f1c443898d818b8617040228081291935ee19780fe93670d24aee44bd902212f46c09812897b363c0208d7b1a26044c4d984bd0fca36bc6ff80d119821c4c2de85c301ae03546d58d51047232140ac812724a136be689881101e21c14389870b0b7e1bf46d78e012b4e10ccb0f8dfc9b5f344c40887110dfa04ac47a84d51b0e380c2ca8dae897b16fc2e084bd0eea381421f97a4897b1c14389870b0b7e1bf4700843d2b4e12f26e0c0c5305d26ce10e89b31c0935ee1a488111af5361e26a85bf0b82138c21b8dfc9b030d246bdd5dd1a25298e020821d0fc926ce3b88e06934b002c04b498d8b421292428c7130dfa63141a095d48e7f03c49dd469185120bea2d9c23b0d9e18a225ec4331bf90ac61388c8a83e7086c1a781f28353303c0df8aa881ef034c42882e480ff031c0698cdc802f193432b81ba802b06a4158807f079e00543268657160203dc00b81bb808a011c16b40f78c9a195c2df92412baa0b3a00bc5b305621a4407b807f002a195c2de86450b7e170c00b834b037635bc6c392751b0106ee158873f179a06a458085b30cae19141e692b30b6630d42de8c290cd20ac425e8b54802f16cc61a85bd185219a4158869116aa1cfc5e681a91602005c6e083cd037612f616c82ef1866369c96584bc8e7f01fc1e786570e264af20d4c0f700fe0f3c32b871307a22f3450189ff0351) (q (ReplayFast.packedGroup 6 0x12f466b45b3a56603fa298c0ff1172191432a809b08de218400b81870b7e160c2d99295097a60ac4288d7f0a6205d47178e0f087e568a298c0ff1172191432a809b08de21842d984bd305621446bf85bf252a225c2be80eb0a62005c08d86450caa026c23788611c6e333469e8e15019a349a2d9c5b3122933f606694d519d751ecb3d4915802e160c2be86450caa026c23780eb0a6238ca2d9c0ff1172191432a809b08de21840758017007256842d98cad19e6339c668843f29c208a410e8cdf24d233622d9c57d0c8a195404d846f10c203ac00b80c70b6621ec3fa8807094a04343698d228b6756a46658cc3195e10fc45b8c6f069208742e58cb68a631b4c252409b99fa005c2c7801701fe118c68a809b023633f448a81570b8616f464288b91aee33ac69b8583007a386471095a10b6614c470e82231a4f10fc61b4d15922a055c07f80391b5d33f648a815701fe118c00b80390e221c4c67e8d81013533f648a8157002e358467e898981e6580248ac0e30b8616f464280ff08c622e400b80390e261bf41a2891530564d8404d80491312349c6b08d1519a2340c6888477065e25da6b0d65b002d349e00b809b2cb634624c4c049002e046c37e8713068a16fc2988d271aee377c68c832f290e262421289769a4f163c00b4915802e349c2c789149a9b10ec94c4915802e046c2e185bd190a03fc45c8d6b020e202c4328d27122a20242318dc91aee160c110836f1c3238841a495a10b66172c44b8e0b1c3a34a621f9298922b03fc231801700aa035404d8dc9097a0dbc6ca834b122a37ca693c0170236170c2de8c851ad6041c67bc805198b20940c64cbfae26041a659c5bd0b8656fc6428d7e99374894aee4c459c52088c6bc4c3781e61faa5acc5bd0b7e2d625e7c23d26dd2d664d88628967f193432b85bf0b8608bc106820f24c60d6407593e6960f034c0668cb8917362f407f4897808601046c842e99912307a04dc0d52bcd005e07f82e9013622e444b80169577181c6164897912e62f255ccd21087e345254cc0810112058a44bc129008a00e406d8075042a1694c6a87050c9a195432285bf02da05bc44b87c308de4a54ad484a51b561b4c7078d1d1c5e33246da84db887e033c63740179172026c174801709b603fa27dc34d116d136e38287110dfa136c2d385a50b3e33ac9598ced099a33bc27d8c3719cd136e55c8a992566136a55cc7110dfa04a4ace44db9572019c02384db19a233646a788b706920d3c1c38cde957300e438287110e261c2c37e8587157205649d84ab980721c443898163014603f49694a998caa1c4462248b981fe0ba43b798bc8b6716f42df85b2813703fc174801719aa16f42e0809b08361c4437e876f0999125e38286fd0ef9026e45c809b0da644b406f87110dfa2634266409ba25a118c24b8d410e221bf4ba9809b0999245615e95c0917335846ab8449117232cc06889151532047408f8d473056356a54cc4971a8212f46a180411ac2088c01c87e518862a64b3d8d26953312f46a180450b861704044803319fe03bca7e835102e6353248acd57117232cc0688d610892125c6a082230c9a195c32295e50db25d4c14d894719fe044c67848b99172047408f8d470ee6356a45cc0450b82170c01c80810066355c24b88b901ae3514ae082bd1a9a350425e8d4301de1c443898cff01fa0d440ab94ed1a96200c6bd48b99ac2125c6a082231aae112445c80450b82170c01c8081006603bc3f548b9807e33fa24bcd61008a19543228497122a351c1148851023a11bc06c8a991ab644b46ab8d4501ae57946b08449007216fc28a852324a601d46a9822b00862a2445c4a998e0a1bf4283877c922b358424b85bd0b8608d40f0865527e1125e02280390e22037c8968497046a091c03a812b2835125e2df92951aa610fc2318cb30b7a170c6a3849704c637b40f2927d1a8a0c8c6a180cf023a041c4028a62892f351c11485bf252a354c21f804308c632cc428811d1a8a033c67842e9802e0ba46b2409b9966125c40487f71062027404d80cf00163514a7f982b1a8d2266c688e36912f170c2e08045010200cc388871302ce03f2174c2e901fd136e2df8045008e339c6798cd90bd6361a174c19919ee011432680390e0a161c0b7932f0f7a36ac719401781fe0ba444b80ff225a03fc00b87110dfa13342df92952206136c01c86550c8a11bc0a987110e26195407e864508de04a42de85c30b825f149f881590066528c2e180670b7a078c382871302e24e041c38d6b12e9005e07f86550e22311438886fd099a03a42d184a5002e1534a5a8daa802f118c2df929500721c143268a99002e058c0b4816b027634743e18df7136e22dc1e98014802f019c2de85c3002e078c1e281e0802f1c4437e84cd0b4603a402384a5002e1dd46bf889902e21454b2f4899807a347444c8e0f1c5e031421f8c6e802f011c00b81711a3a372c6cb8911869e22da00bc7130dfa0d0c38280e902aa019c32b83ab136e005c48a88610da61de23e3c113290d005e00b804700ce1bf448882f90f8e00544ab83d51b520aa46c54a998e221bf405780390e0a1c4c3858587276125ae2ac896a9133330c23e8cc8912f16fc94a8d5308ee355c2318cb310f61fd44038497821a33fa174c0ff0b7e0ba424b92951aa5125e07f849708c6) (ReplayFast.packedGroup 6 0x1d4a4896cd02520082240d4bd0902266c49183d32d9a24944dc4481807a00ec02184810d26224c48d87a90e76248403a851d2921245648a94bc924b052418f96b2922b24941ff961900764ea421785fb0402081473294bb00ea5244b6689ad151a04a41e9817f0292272244cc03d1dae01047c294bd000e013468f8d1d0d4e1abc7e78fdd094a15f42d08fd511320b0c164865f24de116c26a94d11f81226644c80c10bf21154045865e91731a9c0208f85007a3b5c15d822d3115226606f960d086116cea7f94c12c3912f69f9843487330c6c07e414d80fe005c20387110e2616f42e186fd0386053467f815302b2134407e8d1111ae334406483991a1234846428d03248e25aa1ccc14d0196032468c88611a110d161a79672829b070c01a807f002e101c38886fd029a054c0ab84d1068a35140648cd5008a161a1a2c07f1a96070c00b84070e2616f42e186fd190a0e646a08345122a33520a6c4bd038601fc00b84070e221c4c2de85c301fa235c44c8cd5019603246ab8d45190a2184ad780c3038600d42d9807f002e101c38885bd0dfa134451a88b726c2053244cc7110e2603f425e81c3006a014c00b84070b7a170c37e812902b2134444c80c90c26168c29384d5117232149238017080e1bf438884d1194a4b4c024801701e253c44bd8dd9065e35d245ccd2b01ea531244cc711002e101c37e84d10252235c2de85c31132321466e95d30b4659f4293489991ae056467180350e26170c2e086fd248e335c197897b014600ca25ec713038612f445c81590e221bf42e185bd190a491c00b8407099e184c43088991c5235e46f1896b8b92573a44cc5c3038616f46428711002e101c37e84cf2b4e344c4308017080e16f444c8e131bb235d4add95ce913303c444c48b980fe22e248ac32f01962d7c6ab88612b5d0e661cc81c2897b01fc25e88b99ab603c4c6d8d531133137c45c44bd83861954388871302a663bc2a180fd11ae226448a8ced09be12f248ac4d5019236cc68984df1b59226602b8915097a0324ad38898897b12f467349158e22015c382841d0a02226406480f1117233b246bc0350b8617046b948b980ae143244cc711002e101c37e84cf1b6603c40a28c670a8e318a3b5c96b141112f6ad38d128387005c20398be80ff015c0618017019a031c03f81c32b8e32b443084bd199632dcc6d8cc307e617ac657876b196203d444c842b299256b244cd8db1986005c203865509c6137c6648cc70b2a581a3b5c01731b6330c1f981751992138c3b588f48387070c309c017080e63920e1c5c300fe16f464280c7002e21841cc8cf319ae1724c6d88990386172c1a48ced19ce005c9f28cd08387031c1cc889931b6339c00b807f10c233cc2e185bd190a335c2e4805700aa1c1437e8cd90bd6125c309877711ae1b4c922974704c6070a44cc0c70732636c673801700fe218467985c30b7a321466b85c9006a030c2df8cd10b6633642f58a7f26c263dc66f834f176516ce02385cb26c263da1cccdfd008a00d4040813725a50a8639d830d073103fe1f9842681375c9c084407f81a62c1c03f8d09008a00d404092d301de1c44389809b1b6a05d407e409b8b060634411880f2b5a13542718d131b59005e07f801701360a84583846312290a8600b811b0312209407f8017100a0a8424a810d195e118c2c78d188543005c08d809b01fe0a842318b07113216cc45c8825104e125465c8e01198522e600b80ff0542118c04d8b0726d1226600b80ff0542118c04d8b07023622e444c965d002e026c583811b100a12540838cbb06460cacad28cb49133005c07f82a108c6026c583811b113122e600b80ff11720a84231809b160e046c3ba88999996597424acc43100a5a4c04c42a1813624541508899092a38746dc8ab9044a373a24ac899013612546518229044e368224ac0ff0b7e112421f849499472454b1a801695732ae4021843b18de348255cc8b9002e384cad08ccc913322e43b98e210b7e03fc45c912d0a2a494c32287730a3e04ac326809b05421b6432a846f0072226465180a924c63672150c8b90eea245407f88b9225a16f42df8cfd0c52145410a823724a60a8400b811b032658d4412843b100a33ba150cdc91aee0a8455c4cfd813622e432686450ede1b6a677cd752b0e371255cc91526d2005a48ac09b002e03540698db0912f034c0c94531887e256a04dc53101fe22e43228655013611bc430912d002e1c4c2df86fd112e03340638ccb195a4a5425e982b198632dc4288343197617ac65a832b0a3e2dd244bc6450caa026c2378861112e1fd4403810d1a42225c3fa88070b66005c08d8107064657543228655013611bc48a86d31c2a35f4111902e922b191407f88b90caa026c23780eb225a147c252489781fe026c2df8d15122a225c94a8cc2912f345448a8897002e046c07f86450caa026c237886119fa21ec04c800100121fac67796950b7e4a5455c4cef917203fc2df8cef252a348c69a4cef99ce56846774d238b7e4a540ba8e0e9a2b191432a809b08de218400b8ccb19fa21ec69d8cf302ea333671796951a41245602180170236026c21f889718de1fac0048099195d225e32280ff1172195404d846f01d600e41148223043a225c65d9269196d225e3228655013611bc430801710f6513c1318ded1afe))) (q (ReplayFast.packedGroup 6 0xe42fc4937890e5fb248ac6870d651fee4bd89f88ed72324b6386b6800b1dac4bd899913f21c9401c80050ff600e4b05897d0e4a24f433289371b8e24541d6912f1912093caec867b13d1245685a87970e3a26042a3897e800b25f439280392c16371c036806b00d2001433489371c5a42d41d684cb09a244bc38a84b31282171448a87a7006e00e40368c891c4618a43ea857b1359250673282090eea0f9ca50493780da01ac0348005122a243c48388c924124cc44a0899f0d0e6104c298937079e093c99b499fa6f627ca4a0c915128229447119841150925f601c960b00da01ac0348005122a25f44cf933114a24b3c50c499f9b8e245c4c5c7dd140925f63368dc700da01ac0348005122a4dec9e18e650c0a25f448d89170fba486c4c589870d0e1c6cb588e2c92fb267caf8898b308225f24cfca81308229324ccc97b0ed6371c036806b00d2001448a8979147e266449a921b121e241c2d79209266228dc9e18e65306e28c24ccc76b12f628fc4cc8dc712f21c74036806b00d2001448a824f1c4628ec34386650f2e1b7c48789070e6e23249048a3713ea1eba4cccdc712f20eb41d8912f137925ee240969112f51dae240876b13d200dc2fa493d806e00e449e85df0bce19ec4a24923807e31ba3b5c06b00d201b43b590b513a522963a2861d0eed1dae3b5803909021c9445289a709a212cc4d1897b0a8e26ba452c9e3122a1cec01c960b0e4a1e1c4918999122e24743f0899f12f61c9401c88a50072582c52a8915095200d401c84cb08d6141c2438593030e5cec097813b13960f4c1869460933f16d401c871b1c5a151c1d684d1094e1c5425988f72f160c1c4bf4999922a00e4b058923122a1cec3d48693139d1dae24090b5122a266439d87250072582c4839209133e28244f986870f521fec3b5499f922a248c48a873b0f524cc43498a188ed7267c3b54a098d3a00e4b05801d085e62724cfc5570aba29724ccc0392c16241c9048915133e4b3c4cc4a05a43625ca4a3c6870cca1b7a49ec947127927d61e7933693b31cec6ed49c9a4361e5c1d989709373273c96789d8935b47548fc484d80d221324cdc03700721cbc33785e692f701a401a803925ce11ac3e784a492d716d46c6494b84de42ba48ac481122a27fa4a3ce23150124563a1891529625d642b887c513ba278c2a389f89287198433486652ebe2a0249fc0390ff5249e80d832f20a1248638a84d08df31be438384d0922b00e439287fa9133088c3a8c44529c11ca6340829a8bf70ef4916448180d601b403489d285fb01e40628e05305d07d62da88dd107e4e72002c00500ea153448a82fd09021ca43a881f4890315340028075003a0f9c17e85fb254a226421842fd922a001403a854d2dce0bf449084809247248c50485571421248e2ac8561149124862a68921268e2812490c54d0ac24d1c5124915800a01d42a696e71486288448a82fd14b229b42aa84b30a7e29ea48ac00500ea1534b738a21148660d453d85512f2229b2394c72914ba156450648b9833205fa426c4a51099226673282090eea0d72426c039006a11aa394c5530abe28422fdc75509fe5dfc38a94708bf319e42f34481948a158450642fd8902157417e448194b2157c50443ff827a057217ec55b144101463aa8727061e4922027c72930010136393830f2f1500162a696e7000a288c024854d2dce0014023804507ce060c7738a5b0aaa066453e404b808e1c5438383668043011c022865d0ca20b5a002c0450a9a00141f381832abe0084505855d027a283a010c5590ac2066452540058092011c2a687550a0a1c541f383668007010401e94bd1f0a3b5c01080030096394c02686730cf249f40028f751fb6013c7cb826d128e24fc24085c91f9e11847e0404f81ba0bf2026c6810041012e001803d2b823b5a002c2310bee18a2001c0030096394a001c3ff04c601340028349007a3b5c0208f8505763e5c001804f04da3dd4ab88323067253d47d2404b809a00840258051009e11940ac8fcf1ec617c62c79634809b3ebc0208f85007a3b5c15d8f97009a0ffe0208f85000a0824b73802100861a044a5974f1285013601080411f0a098c1358f750cf249f2002c03d1dae01047c282bb1f2e0a8c025804d00a20ffc9208f750be2098c2fc8faf065e00122fcc5f100420a547298263007a3b5c0208f8505763e5c1518001009e21322f8c0411f0a0ffc9208f75007a3b5c15d8f970042000c02585f104da09ac7298faf08ca05647e78f630b1e58022f8c3ff007a3b5c0208f85058e008432189430be260c44a545f18082010cba743ff804219cca5e80411f0a17dc7ed803d1dae0aec7cb82a30042192c3218001009e347c68e89f50d5e3f3c22e86810cf2394c93e85f11ee9008601e8ed7004202f401e8ed70042037c7e780d91ca603747cb807100823e14a5e83ff04160844a9581b10bf217dc7ba829b1fb61b641368481128d0ffe01e8ed70042037c7e780dd00e201047c294bd040e08342fc85f707fe3f6a010c03d1dae01047c294bd1a3e0084045448191721abc7cb43ff9f2e1b6435789f481170304015808b011a49fc2184021807a3b5c0208f85297a00ec68f8d1d05860aec16382c92c363e5c7dc865f089a58641ff8fdb1132245436c8487275210bc2fd8201040a3994a5d8481124e) (q (ReplayFast.packedGroup 6 0x11dc7e749818b16421a2d9c1a50b650d0e393834292ff1d3c1b3497b800a4a5c987497988de25ce06f84a492e31a4c2ac84a9089e139c2c5847e92d319cc0e088670b7e12649bb9553056649bc365461f8c3e4d9a4b2c26f19c9258e002967692c3138c66d495d887e51b24acc0c71311109e400887f01660034213495381e2587a4a8c6630cca2ed22f9c21f054e17ca4a6c3f3087210323edc0c50fb525163a4877c8c2f12c43a3861692871d5428047e98bda1fa423f493f800a1c1c3bb86e9047a4fda49ec35d28b20d8249dc725099924e6066967a925b110422491cc91431a04b8393f1015a0d1cb94484da78650e23fdc3752ca6043a3f9c7470e4a62aa3efc66704860b6c13947c1875e091418481bf0e3e19ac487890d120e16bc421885724664844139986331ea0e5c2228225023a30da3cfc44308111bd63408255014a0a6a315c119021517e612c82ce8bcb06f414e81ad03c5178e3e997c886a70014b4b93f08683001403a936104761de214fc00501d602449b08778816f1a84b6895710fe501b6337862329bd013608f84dd0a1e228447a4039819611dc05b4037869a577201ac02b08aa5d2a00ec0050e4e0d04a8f87152651006e3218653053d001601c8035009a001400d806d1b8e082c2f1884d13fe254c4c9830d07a200dc1b4835313da5bcc3b8801c806f178c0028953006a371c4c987fb007200dc19e83ad30c2490a2f1c62b136900e631589b5006a00e42f1940d13d1178e01a80370072178ca6689e88bc724b43fd83b3006a371c3158727006e00e44f485e50cde186c2f189f2803b001400d801d27b217e49f9462ba6da00d2034c7cb0f8100d64bd89f9006a24b4002895312e601a4302862b109a5a6c4f440698f3e27cc4d1897312f61a2c4fc871d0cca00d449683b505b61bd201ac00500d201b43cf8301006a00dc34087df053524d67a391c9055a447a495d0b3065e44e2494c3d12d3121363cf89f290971814b7947a1865640623cfc97b009a27fc3e489988bf744e474882712165178e0028953125a0b6c2f145f98af210ba2f1c00512a627b44da8993055f092415744818d1650921e3c72107831efc321879c83eb1c7ca26406186560cbc8b7404f8cd607d2026c787000a01a401b806d13461a5402685f906021c844f9806107ae0f544c989b51b8e0f04496824305b6013a030c9a3009a17e44f98721000a01a403683010d2a1e9c3c38035006e0184496824305b6013c2fd8dc7136a264c1f797af266642a2027c04f13d20014034806d060200dc4b981bf2166598c1d6879b0f3d01864d1804d0bf25a444f189f3000a01a40368301006e0184b7483c112e60eb44da88fb267e247cc298559139d0ef639087d10f41013602689f9077a0eb41e343bd8f9e178c4d18695109625cc24083bd136a5ebc6e389929097013c4f485e3006e06fc862884b078626d2425c6711346178c121869507aa54cc416886d0e6e212c95789ec905b0c24a54479f809e00d401c897313d219ac95081f48ed70f0c1e345e38bc601344fc83c78ce21c841e345e3809a178c4fc45f9809a27e22f1c3cb125912063388727078f1f3c3cf4061800a01a403683c706025ba2026c9a30ed6120403083bb0099018603086870bc60b6c2fc462b806e00e4b8845f98cca00d401c846b090e1adc4c588ea8bc701843538481109a24b2240c76b0c5617e403086650bc6268c4168929090224aa494c0610cca268c494885b136924a6340876b134620b40308665006a00dc01c89710f060eb4bb2485b87621e0a2f1c62b000a25743b5862b0bf201843328687006e00e487b82db105a25c44e4969b121e271446486792d5e178a3b5c62b0bf2018442d8929126a43dc16d876b132124d6494885b0c5617e40028951127a2532494c62b000a25744c9862b0bf201843438035006e0f5c3b5935305b20eb40de892c90b70184353884d10b624b22fcc7190e3617e4518485b80c2268c16d89930ed701843328687006a00e4977876b123521360028069006a00dc036868104a60c0414d482d80c2199402683ad136a1e0e1ea89428c5742d403086a71099120649492a280d71ce42ab86de80c3120403089f300d6216cc12893880d701ac42d98250f060f5c1ea862b13591e0e002893a8c57094c4c989e30a8e5ccc4ee406b8ce601ac034806d105a18ac334897913a60014035806900da266c42d8965142a29c42ac87af122e48544d38783138920b6416885b1302151cc12897e905b00d401b871d126a256448b87dd0f2e0eb4b77882c926b00e43ca80050e721cdc4cc87d3126a582c4ae8a2d146e5a642a385bf0d3226f49638a28926b00742178a5103831a64c4e40618902070401b80390ce61c9c3ca8035126a0f14b7496ef2eda018249dc9630a8e258249ac935127e216c49cc9390a8e24ea4a1c24931250706240800500d201b44a28301147600dc2fa8a810e361c9c4a1800512d200d40de81c1075a4a8c4e34481930e27cc2408727006e48d44d7885b127e26b24d7c66d07660914c4a89a28dcf0ecc37349ad9382151c4df498780d601a403689d312e600e490d89072412582c4dc497992f2266c4c34959800a5504960869312b1269e1ea945e934700144a9499f860e25aa4ccc67300c125f605a93309283246c46497ec927b1cecb4445f9806e) (ReplayFast.packedGroup 6 0x1d146904963824e03a44b146e7848a1b9a711d21b13ca1f0648785af0f82518a710c44f0d1227e270ec6871c1d3866393978e9c2b19b4c4b4e0f848a0eccaa24e0ba67a4bba702c04519a1380e06285849c031d8409598b1098e149a4d2c23305060c0a0e3c9e310121fdc41881c9038e01544d24dfd8876596213fc27f1bf706b40ef4df781ea111cada4df38e021c542644ded845204748174ddf9cce09b48104ddb81e256b2267c42f27c612d42674dd989be03c42864dcb8252149a6e4c785284524fe392893f1275371e31e86af19bd37160d9820e95a710cc64b8436959f3ba481a82a9208d2b2e3d38ac915952b368de90c90b9246ca565cacb159d2b2656685530aae2b22566cad30a9e2b325d4c73b0e6e1ce45d44db9888e14426dac0dd00e936c6023835c9b5f557c0c2817f16f3036c03a4027836a0984013832096e3011c118807496db06bc0f24b6b8d161a243428b08959715745654b6596d6154c2ab8b6496d72db42ae8b6692972de45b8854f16d5232e86088cb04d609c474648cb929639e2461c1f5119648422f6c8c30bd936b63a398329b573fd480886af202936a605a98429b433cf46e08ec083e7444c8c190dd03e63f3a0ddc64b0c8606ea6cfc2ab05f921c63a2861b302d20be438882e992f00bc0188320942f01cc293482f942e20bc64b4d9d865645da0f9c1a503e5365e38e83b1300d36563939417067a1c24189987f0ef1364685e832b22d53636ae0817a9b173d6493e8d609b0f115c22c80329b030c4c0f04d7d8e4e0df43bc4d7b8aee4d1a664c457199135de20380169a97352ca0d4d7580de0e1a6b9c175264d3586187837d0685355e303946282930c7c0a483a49aa335441054d538d1623726a8c22f04621de2534c74314d24d3431487789a9b08dc11e8342936b0f744da4d4b877629b26a2c30912d534f69bd8c52992b155c2ae8c949a77331cbaa80749a6f09ac1938a969a6b0ce40ef4d3387fa106a695c0cd1aa1349e07998889a4703c4aef4d1d819e4a6268cc0d12cf518ce1d88632991f61ac57583d315d9317607a8134816316f43918716813719eca6f400f861e0cfa004c219001e1ffc05880090016026a61cc34d021d2f4607a84dd02152e7e0628c8f1b812c2e1ea948492e308cc19f47ad8c72227c44a842512e118e62a9891d0f5a154c48e86390f5d21be3a2861b0c771c8c3bc46398e721cec2a9891d30a6151c68e8d19185621bc31c869316161d142df8c5d173e310461c878d0e425d9c33e84b117a218ec38b4b0b8aa62474c2985471a3a1a4c34a8b0a9a3b348cc22891d0aa63472691d8450aa6247468c8c2c9a3b4c043d788c11a393486390861d26ee554cb9592830eee04ac14f4d1daf7a4dec5d04d198d1a623a68ac22b2e41342605696ef27e1341e2c6858b20f9340e23180a3196d00b601681de99fb0d3c6a84cf38e4633be2588515272d33b63e5923699cf066498d4ce39cae3b1426f8eb8833b08d41c3419b8336067403a4cdf92164b549674a2987ae28a266ec1ad2db5336633b879d0ee24d7266bc0f5026533561a79716967f576c19788311012278a029c0f518c2203cafc80530211224639e84250d1e156c22784a9112211fa002c005167d161e002858699a300149b2436d800a0db2666c00528cd0f6e00283da99970014c544cc9800a5d02663c0052acd330e0029222997700149a141d1800a074265cc005269d07b600281ec996f0014be14cb5800a5bf2658c00525b532be0029442995b0014bd14ca3800a5c32637c0052e45318e0029744976b0014b8e4bb3800a50fa587c0052d992c1e002921e95730014b4b4a8d800a5a92542c0052aad077600281dc95030014a734a7f800a4d8253ec0052811052e002814a812300140484537800a14da53dc0052a3529c600293fa94db00149fc4a61800a547252ec0052765296e002932894b300149da4a55800a4e22527c005149d29460028d06949b001453048ef800a23ba524c005240529160029204948700149094a3f800a4b7251dc00525b128de00292f8946b00149694a31800a498a516c00524b900ce002803280eb001403a4a2983e22882512cea504da4312511c7112fc2005a510d2ad25aa5efa50cc211283a1dfa50ac5b50e3e0c1c47b4847908e620a508c6a30d3e0832506c0052681282608b81089373010c4dc404d888e013224ac0cd092928160668d3283e7086c0f949ff8f0a61724fcc78525bd20be2be882e93eb1e24c2d495d80862572471c3af11c527ce3288dfa93db170cb6e49e98e4e49324f1c11329f503fe21c80fe80d31d0c03449dd818e57e24e7c3e52d95272e3438b0e93931c9ca08433f8e4e0cfa4c9c4b11325000e01f80028ae715ccc5141418cf205024e3c2572d8521263428848938b1c9c6cf49c18f125cb24dfc0472bdd26f6002823b14c126e606a8d4c8b0b044c07884e3084e56f2026c585009918ce3ee9215061254443198390814b19ec39784190bea074c2688005083212dc97c92d9014a11c24bfc31907d6080c4bf49b5800a1c94a1f98b30276553412e92f88c5f001431749139226246a4d7c72125891e9639087a4935b0f0c91e49a39456151c520499b8962145449d499981e2044ca784993809214543a3850093234f4c3b7935c9317137c68b4989809212e4a7549879f8e)))) (q (q (ReplayFast.packedGroup 6 0x225a923c0d301ae42220d2c6a7034a03a4923924b8b461292923c1a501d21a9c25281a527ea1c9c2d38776a48b041c4f1811f1fb13ae672b922d1d7148d608389e3023e3f5a902c26d01393d861c180749da700f47694ceb8192033c71d41a5832633ac19c82d90d4e06948298f610256381425280c301ca1dcc9028f67273639cc7188ef0a40b0c8c83fc11b020e201441280c303113d8635381a5032633ac19c83232836132c258846327c612940618e2712da3fec0838f6110113fee8138f651ce2087c13694d912453d864b682271a5241fc7b08f5c834b22c42be819319d60ce43938323093e3fec90285a1025628c49148897034a033c73941a5a4ce06948418f67245b10fc49141a5a4ce347c8138e7120720694a695229a7c610bc909c40109a148160c988b11ff61c9c2be8ceb06720f1419184cf240a034c06782e31cda391473484df154d48169028227112e25b408388091a5241fc7ae96152045481644b90271eca4204847821f087a248a80dd75901813fee24f819319d60ccc19c872702ae028c23184cb09a204ac2ca8a3102fa0114060971f146d3e1e55682db15f13d8622589229c6301e47ea496d823e044c7b040b392da02ca675c6a719d643ec3538ceb1c621c9c2d193f50eed3c6e393920308c64cac05684d10e2a493ca51823500463152718c0e90b4e1292675c19302ca0394675812b1b9a1c5499580ad249e528c11a8d59804601d2675d20302c92a661368aac8327484c6ac86af0646064c7188a9902b2055474b8ceb1fed2a666ac86af2426064c7c380c91e36011454c801c9f0f064c9098d590d5e45b41138e311f0e3a5c13781631f463f5403c81671e353e1e39394170e2a134419181531fee03cc4cd81051f4620240898d2927c645fa718cd590d5e484c0c9832320b24efc7134d29808634a20c9ce3101d2064c8b74e9995560b6c57b4e31a4263a641918e3120bd3a6635381931f0e0f249098d59244652e474c86a7044e0c8c7fd8e27240a0cdc80d8f5504da248c30681c6a40b1c9c51187d50f1e1d0c263905ba0aa487c7aa48978236041c94988969ff7389c7314193832606646ac86af242615f41919059277e32fa0c9c1990afa484c1918ffb1d32064c82f8cbf823632fa0c9d2131ab23fec74c857d064616840c948f1823e112c000c10729c6202400088f09d33034c0678e628327089c74c81930236047c82d4193820e202440287f7104a064c82d844b29de4a6274cce631d32112cb1a4ffb9f0e15f41918157240a417c7fd80d32ae9489635782d91d8246944b28daaa4471c9c9fa877ca43f11144915213864635641138836a40b1684901c4630995475635390faa2ef1c1c3bc516f8d4e129287dc0e9094943c606184a49ff3151c5544f87a82e1c546e64ed98f6e023a6e6c72702ca118c2684d599ab2373482e80d31c23046c1918e109c6b53944134837823a20da718c0d31c4f046c708d665020d35661918d591b9a38440ac81551d363fe4675c0cf01e633ac0824e11808e505c19e916f0e2a08ac7088fa71d3609bc0678fd500f201ec78e81671ff1386e72a8ce51e99384662a941a9b9b089408e8323106f20dc0834d599ab2384487d810d100631841918dcd22ee05a40b68ff92a463c72708cd59021a202c432811705b243a419183769b9b0d44b8b4d599ab23e9a6ccc5dd0209357e6478b009ab33564191811d020e200c6308d5f1f0e3eec0b4816d1e9a548c76c4d5f86963e1a6acc2d921d20c8c7d3811d29e6041a68fc9231ec930de51d8a6096cb19ec4a5c7232451001e08d94d5186e2024003957a8e07440c3fa465996ca252a27fc4ff0cb2160c2c08d588cb313fc6af858f1c3513fe2be84ff0f221e3c41787030cb243c2381ce271c6a1c3c381864f0afa1dbc3b98e311b9a4754901804700925cac68f8d9906c638442f5834f1355480e52691cca3ab38d43b98e270afa347c9018df901e24752901c78f0e1e1c0c3c9878d0faa473411682f106c60fba8eac7731b9a1dbc9258e309c4f13fc3c8878f1bcf15f441746598b16389a27fc4ff21e219643238de702b211ba27fce3509fe1c34381971b0f1e1e342be91d50faa039c1d6870f11de01d417a8233067e527a8eac70d0e065c6c3c7864f0c8e1e343ea86d90c4e331a8e6c78f0c9e191c3c687d50ede1b626f3c5811bcd38d671a90f089ff1c34381812909fd38d62c08e34a1e343c470d51b38aa2156460b50f1a1e215442ac878f0f22305a878ce1b0f225f543c78beca1d343c48748227043243ea874d0f121d2087489350f1843608a411290f0a25f43f410c9128a05b0874114902ca23f40e410d905ca0d741ac4a6510384525cd287bc22d04154376b8a838b101621cc1db436f82260d3401b965306dd43260a4816b2183509c01950b5882e00ca857d1ff2d3a4f8c018956880130aa4004458588fa1612854c2ab06a20022828c6510125405621d84750b093f56c2580969f8304743f54e0388fa380a73ecf1908ee455a3ded8a508f211d479a479d8f7a05c43df43c18f8a1c843a183c10f8a1c843a1879d0c8605c43de4a258442089485945fb8bf639f45124fa5a2be43848c38d372349354e1248d529eeb104c0194ec591da5ff271cc68f2a6938de38487010ef2189403a4e338a324b82717ca15122d32ee3e48cba9a43) (q (ReplayFast.packedGroup 6 0x6962868523034e1c54a0b83c500160d0c26284b703264c0c3028d931b2a06940ea8c369b27069c38a83430a1a12cc0c9930300160b643538d9302ba3f34031809f01b238c27e6c51f0a46353403a8ec393ce27f472dc54713c1364e286851f034e1c54a0b800b0686131416c86a702ae04e46c98063017a38c651b81ad03aa06ac16886a131c1364e3538d77894a11aa19dc7110e0e1c3435086a9146e021c047815c834f064c981800b0c0a1c9c353833b075a0f142688407034e4edc332864f29563e1a672c313062a296c51d94db0125145e28b84738c8e4dc20d3c50d00161d740c9938f0a3e1c9c19d81a709a20554094815905b21a9c0cb8ce508e60c546bb464f9c5a1c6c6c9447396e20d0c6a685170bb25954327847299cb096c0cb80bf16e2414416841a786760f14286819300160c8c35381a71b2a147c291938f19ca145c18a8a5b07ea374609c815c8a2f1d746a68517016218a20d3c00b0a1a064c39383230d4e288c0d3815d027204dc3ae8ce52a0a35dea558d7714b5069e39384d114460cec1e2800b0a1a064c98183230d4e1d7467281a729560fd46bbc0670d5218a2672cce51ba10cee00582d90d4e505c19e8709046e35dc19d942f0c52331c70dd7992e5536564ab82db126135de0b280ad0677002c0c9833d0e4e0cec6ca4d079f523a747188f1e99cb089441b46a98d425caa286c1930e4e1ba4266419380161dc4005876f03260f141e4800b0c0a341c19b850d034a1764265450d8326341c19b86a90f1e002c3ab8ce5078a1a8c25882370d4e132c2ec927d0a19341e1a189658e2a506a478c11b12d91aa60c983c50792002c30286a70faa22c4a0d84cb0e2a0d0c6a685d924fa18a40d286a10a1b4f8c23941a58d4e0692269c0c91dd10fd618a87150146296a0d3cd4d0686181435385d903c218a466e86a1034b4edc4e28f868327002ca0b87150ede506a005c2d90646064c0d2800b034e36ac1fa84d30d5e3b0407980cf020a20243fb92252bae0ce4c5a44d386463b2406780f3020a20243fb95d712ca09b4873833923610fd60d2800b05b2069c6d5819307ea049c191815901c2134c3578227234a03cc082880910623f4c089850d046a28b48ee8d2901920b8c86e8f3d02da46fa286d1a50a1a4382269c3f501c205640d2800b05b2069c6d58193024e0c8c0798105101220c48fa80d71fbe1aa411a8a2d23d210ec491821909a51aa68d890e70a1b09acaed84d394624ee20d3c50d09a6064c00581a50646058c1e483c506724434259877302c61aa411386af11e2069c225860d1d76540c86d41a7821a20244188113007e0eb44918d1d05c6396c73b97dd155207240d3852d13f123c61138e511ee6033c13688f08a1b064c3b983f5032603840ac84d3044e1abc0058127034a0c8ca0d8715249e08d45168d0702260434404850d233e402c8eb8d2901920b8c86e8f3702da46e2286c0f1044e112c49180c91bb2143479884dd02de4762683c19307ea049c070815928361c549278235145a089c357800b034a0c8c7a58fad1f9a3f1408f844b2b96010c40287e501920b8c86e8ed502da3eda672c727285235dc38b44d39a0e134c0c9800b0646058c19c877301ae48d440487f71c363b0c491821f05c23fa46728e7a9d87111c7618d192025386e70d8e5504da3dda886c7732835341e0c9877303260fd426980e102b2035c093832328364fd491a87151006493c4078235145a341c88a8219221a28c488c510dabba254c1a4910d253a17f4920511581e200fc491962b1faf10ec8f04d07a46a20344548fd7112f047c2c58db889a7002c0d281930646403c079810510121fdc2698ebf019e2594aeb91a304da0ce486f44d386460694005900f07ea05648d18fd10226134c06482e321ba3cec0b691bc89a706940c983f51fa2038409387732836132c8f684b109a6248c10c8a312229134e21e93e323b5002e0c983f5024e06940aa81530016134c35782271d824694067826f1fa6248c7ea843f0c1a01e48ee95031e7a012444b90e089a70c8c76480cf236209bc04e87f5100e278c7ef400b83261dcc00586af07ea054c0aa81a52836132c25884d30192033c0b38e4089a7089c19184d311e2248c225843f27c6475a478cfcd11e23942269c22709a6248c225919f04de3aea269ce5104de3eb2005c1930ee6064c0d283f50016054c0aa8323246a202440687f71152134c01f80f11a0e491c761858b2351491e06b809ca353044c6dc8ec29a0f035c170962b1d8609bc8d444d381ae3ec472a826f2499002e0a98155024e0c8c75f91a3019e09bc7e8810d1faa202400580791062134c79d90df008a225e06d823500e90fd60d29247212e341c3938323112e497435783f50b0647748f984f1245149762c791f4912f225c84b524d813a3952923cd070ee6064a7fdc235249d341e0c98d0702ca0ce4a0d84b10996069419193e3249a4a047fd86af20fa3d7c6ec90849ff7491c7fd524d81a6499c357811b07ea041c4048fc523ae585486a4d07a4d21abc0d281932836132c2588d071ebe4a048428dd924b9341e357838507060c8c1fa924d1a0e0124941c0a900e949a60d28323246a2034454926721124a04847896d0b1614421fac22701a6046c1fa4d079a0e475a933c89724c7163c2c691eca4bb4f8c83e524d8646) (ReplayFast.packedGroup 6 0x457c8278f9b1ff703546e6c58f2cb530de06c84a481771a9c005809f03263b0c5289829064630dc0958dcd02ae0ce405d80e5145a413c8b48f192166455c08d80c712b137360c98c3702561a9c005809f1d862944c148323127e37340728fcd8e2a04b60968074986f1a9c005809f03263b0c5289829186e055c05d8007813e002c393846309a21c54995834324fa413c8b4914d1fea3c648748445018e001a528cfcd0792055c3ea852314a13fa62c7858322b53f363b98c36961317ac5844ec38a3e064a70dc0c71e793766a4b94931e2136e602283f4986f0cf4a0b831312db4cac0f04193813e002c39386a728364fd438a877d0eee5cf41c18385186e0f2419c81930faa36e40ae896d008a02240ba8a3702e65d64c1894bb0422194c0db496d8d4e0c8c005809f28364fd4393877d0eee0e0c1c284b1186e0ce40c983c90faa36e4265896d1bb2386c2ea89e89c37376419189e9094a030c08d858d22c242b44ac93e322a137668248ee11cc23d4c826926508960314491496d8d4e0c8c005809f27ea1c9c3be877707060e1461b833903260f243ea8db905f6130c18182a301863b0c6ec896d020e20243fb8e1b0b1648fc7af96152049376608d8107100631842c6858f1e6e370475d4db982ae29462d597688bab16348ac4193a7ea1c9c3be8383070a30dc19c83bb283612c4b9e87770646512c7e6819302ba29442be85d513d23764932904c8bab15f42cd89e920923d4c82584dd0f8d064e265846302ae064c2d5c04501b201d20c9c57d02f6064c9f183ef0b560a8c07a810510062014630880f104a1754a9b89dd1b713f36261830301ba2334061857d1d870c8c65f928112da041c404880d0fee22a42888e1b9dd621ec7364dd993d24a047708f53292e248a6dcc0d51e2133761198239068533467fd9416986f506c38a8165025a4a0a5e7c0cd197d2946022817519a216a24f4c11b020e4a4c4a94959820e2574404495383161d7e06680c71c7917568248f5312a641122d5cf5312b23b3a0c9cfe11fe23d24a49965a825b008c99594a2813f002c353809f04c60f140568165025a1dd43b785230eba50bc19e82370c52064c4de80750186036c0d2cf9b1d223f5403c8f1883270f140318e1b0d520c02096c3c5015a0594393941b09964fd438a84191a9a505c9e681930ee2294407386a928a1027e00586a7013e1dc411e8775025a61344cd84cb0646458c7cd924501e2200c407961f27c6455a096c09f070a1dd4265877100160c8c35381a505f6027c191800b0ee20e143ba84cb034a1d7ca58812c834b458c82781230b1a49140d2880d008a22a45e78db901be457a096c6a7013e1dd4a0d87150e1a132c3938a2319ba23340ae823d0606018c261832300161dc4a8c899b025a0ce43af8139146e5bac2198c36825b15f42d585b12e8e118c6ec81a4813f002c19189e9025a1dbc04f85d5066e3b0c118823b14f53b0e353984d2252289441b45d593d2027c0aa8159025a1d74291876f0e4e288c00583230d4e3534c2685d49ba30d8c93e861b03b517566de91291d223fd4263811d00f6453408396211012455c3fb98b71459027e096876f00160c8c04f8215046208ec894904f21e604840838f9b0a2f202c1a785d4813f3744096876f00161c9c19186a7013e134438a834324fa145c17d8a7a8a2f04b46e88727013e134438a834324fa1a9c314875d13361a849148602813f266c353800b0e4e288c096851f0a46131428b831506261dbc1918413013d38c61a697168a2f1dbca8283431b7a59fc26185169ba3189409685230ede1c9c00583230832134438a84b5096e0d0c0ea86a7013f3744019809f00e937460238063060629ee89490f319aa3e6a096c9e90792266c39386a72836132c9fa877b0e2a35341a185d930fe49f43148023025a066c53d412da8361c541a184cb0bb23534353862924fa1c9c9fa877b13d20f244cd812d14f71f5434f8a7a825b506c38a834309961764c3f80231a9a1a9c314927d27ea266c6e882fb025a01d455c80a901da16a46ecc17502b937463508a7ba7c6180a4f4c727067a505c38a831309a21764c3f493fa09e0694362c58f22bd069678c904f018e32fa0d0d1571f36592c8b340bba09e457c2c78f19209e25647fa400b8d4e0b6400581a5047a1d7c3ba80bb03270f14a0d8715096a12dca238629015a4c1434086532e5629ea05dc0bb034a002c3ba951903264c0c35386c5276e365449f81a11d32151c9af46c5834a002c3ba83850176132c362875f047a064c16c86a70996506c25b8715083218a435086a9127e588c07494db05a249f410289e91476024c51b4d939ce63f547b340bb81760cee1e294128177064c98181a500161dd42658407070a08f430286a701764edc6ca866500ea0cec1d6864f303a3e1a19dc0a902c902ee0d2800b0eea364c26583850e221c54386875f047a0b643538cdd0672374405d981d0c5102ee38a86a92dd60cec03a8a3708c202ec0764dd18e1a1c5438887750996337419c8dd0986f15ec4178c369ba31064233833b279933760b2924f0bb24f34a5186a119b9364e0d2800b0eea506a61bd1e71fba47dc8f989498876376204fc09f1ba11436332866712910cee38a96eb0675069e5878404834b064c981800b0a1a069c38a84b31a9a147c0d28ec3198d))) (q (ReplayFast.packedGroup 6 0xe40948007078a0c8c0a980e11b5603cc0828d3b10060114630819293d30cec01c8129000e0f1435380e70602093c056816307eb05a469d92b5137d0cee00383c503ae0e0c19e40bb8072001c1e2867f0d4e1f543b98759067a075cb8380e70602293413b86a3008e5744bac40398676001e00381990d4e001c05d80db094a00e400380bb01b6011404f9223024e3d8201cc0070176036c022812900ea001c0cc803886e70d3c1b940398072085400389e90176027c00586a702ce05bc0b6816307ea3a448af91691f36034486d43f587920c8c1fa87730faa00a403b80bf2a2652ec109811f179e20243fb809901a236668918f9319aa43ba4f4c0070176036c35382fb060602fc4f44ce599ca47d421f91dc99cb112421d91e892933c6c72088979e223c5c86d8ece8177001c05d812d8332475208fce911c9239fc3b98cd51d0102ee3538007025a613405d809f00160c8c4a4811f00160c8c6cc8809101a1fdc454887b1e26225c788411f9d1e3a247458d990892162c08f97a69293002c3538007025a613404f80bb1292058c672832302d23bf43b981c49e3703140688f109dfb2f3c72088031d9e3c1c785880f006d07160e287f5100e04347cd4e59889238f6114892299cb3a3c74888b104521dcc7404949800e0554353812d309a02ec005832319ca06540cb8a2d1c7a002c1918e591e263c4476789491e1d39668868d99821a041c08f8f9499cb055404f800b064604a40cb8a2d1c7a33940aa800b064636ac0798d990325339600583230ee601d40238ce49c7b396471e8e891d0e03cc03e8d992c59390643d87f5100e2f3a096c00703321a9c829812c9c4f3c64a5b8e90825b02ec04f800b025a08541918383067a08cc11588b119cb2f3c8868efd1d9e33547834bcf821a041c08e8f8a92db1fdc43d49658e4e0e0c3be41c590f63c62096c00702aa02ec04f800b025a085419181c501e6041440487f7116221ec68c8f10916338f47478e891c92032c86d41c59dba3fcc7a48ff11cb2031486d412d80ce02ec66e871519c902ee0038159013e1a9c05d8f1b21f6505c2d189648177353c01c800701c2056404f80bb033e04b47e6941a825b001c0cf86a7309a038400585a50b3228b40d040bb8d4e001c01c984d01c2054c0ac809f00160c8c05d8dab01e604144018c610326506c38a9417024e04b20c9c129025b28b48af8f190a36455a05dc0e102b21c9c3ea87430176506c3be8715024e04b205dc1290ee6588c19e802312d900e600381590389001e00587270646064c05d800702ba00e404489e91c4e05d4720857d1162168487392290236041c401880f179e440e7248e8d1d0e138c6ed50e78016413a713c09f0176001c01c815d011227a410a800b1c4e41442be83232205414682880cd01aa3a22828ce6101a2411a713c09f0176001c0b2803902ba02244f48193001641441fac0670e4e288c3af83f493d3019c66e875f8e2a0c5452d4039800e02ec0c9800b064600e43af8e271c8215f44f44e418d4e414a713c0bb000e05740338cdd0e2a0c5409c8a5a8ebf1a9c2d090528bbb1d7c77080c51cc100e605d8193001600e42ee493f9c82446488a45dd80e601c40338727064624fc66e8709068100e605d8215013e002c19180391bb2439a01cc6a70326266c3b982fb0546001c04f8727064600e47208e26807300e488c85dd1dd1446606880cb1c75445673580c51dd1390606680d5018e39026dcc1cd068515262958548800f02ec0038db9010207140ab80670e4e41fc0e68343045e06dc12b95c0a0ff28dc26880fd1ee90fd666e80670e4e1dcc8e6875906861c5c0e68a36800f002c05d81c502ae0fd483f91150706001a88ac323127d41fe0c9851f20fd440e65f90dca0ff02ec0e2815707921a9cbb487d48987448c1a6913c87eb02ec03383f519b9071603383f519a102ee0c9809f00161a9c05d816502ba071483f84c32d764146191915f209e3e6c06a905113c5130e35384c302ea413c7488f9b22ce0334b4a507f808a027c00587730a46381403a80c301ba41fc823904d1ea64a1486d507f8646148c022907f00e938468ae8d29229d071605d800b06460714708893f06461a9c17d8303018644541519102a22b39cc7b38ef113c64436a3d887a9afb1d246be51038646046c083880318c232fc2c78da09c23071405d86a70986002c827800b0646046c08388090fee3c6443d8e90838b02ec0c9809f00161dcc0e28e110a4603b403a804721d2376419190e79c4e4376823904d1ea6436e22489229c230714353809f0176064c3b982fb0606030c151872713360c8c7088039807230da381c03d1c8a3d947aa887b023a1c0a01cc5dd21b6278c4018c611b8200e49148e68a1b700f47228f651eaa370408e9013a2061ffa761c07919510716353809f017605941e48ec303261dcc4cd87270faa002c19184c321b61ee425280c31c4e3b84730904b1ea601e40e2847d2025436e25280c31c4e3d4c942903d208203c4491834d2a0142b65cc8547171d4146404811b22be45a47488f9b089200fca70946d045242cc19c9128a02748a4822500b845210fc3f54c379dc63ba47658eef023a00fc4f182290892503a528ce452cde3d8a2eece6b1ebe37042ee89e293d327a482740bb813e02ec353800b03263b0c5289829186e) (q (ReplayFast.packedGroup 6 0x4f8c86a45eda50a1f8c81245c7844a119e1948836813f027c06a833b08ce37347bb44678d5e112411489231ed10cee11087e2813f4a143f190190d5e409a000c7c50a46001c353809f0b8e0cec00084670ede148c3e2833b0ee6147c2f6901f1f4646148bd90b711323a5a2f6c5230676145428f93e3203e45fc7d19185216e3a5c21f822329c1119e392876f0a461f1419d87730a2a038c06884670e4a17b407180d10e4a13440af8715010639fc033860888cf5bcc23193e30bda45b48c2917f21f242dc19785eb169d0ceeb3f82330676059461b815c87eb2d3c3038b4c839332245a941c78b921114ac940018b8e048404f87c50a46145428f876f0e4a1a9c23381c709a212d480f80011ee639dc86890df007e03c4066844504521faa0e2c1430065000611081210ff2098c0e28fbf1fa23944222832b019a00020e2c1c9045a0cec0e2832b07e9072621781c923a226648ed41c984420cacac388091062072464585c922151fe60ae8165000e04ec1e647e3865620da0e3c7590e4a288c3c7846702ba03ec0b285c70242027c3e285230a2a147c3b786a7098e0c141d0901f27c6071c7b98e7721be435401f80f1019a402a0e3d76302ca001c1e6828b04c6057409783ad256a4fc43f180630186071a3f1d76304c61e3c35387e306024ef4033893f038f28ec0d181c71f8a3f441958958838f08840e38ebf06561fe449141c78442071c9168eb68fc70bac1f6802100e9119e3e285230e4a001c35380e301a217b40af80831cfe019c23384d10e2a182651b81b704a2095c17d446781c61a9c00387250f8a17b43ac852302be288c3c780fb01a21dcc26280ad08be119c17d86a316f517b64908ed48b8f1a9c003809f0c121f14291816502ba171c119833b186d171e353851f0fc61dbc2f685c68fc71dcc80f90588b8f1c9451187c50a461d643b985150ede171c268966b0e2a12d43f18047045a034450680c316cf41e44918f5e8fc75bcc1b1842f16cd171e09783ad0a2a147c3c786a7098e0c141d083cd04c6407c84490251cd64f8c7af9763038f0cac08681c71012198c2e3860710622e045e393490fc51826291876f0f1e038cb3f80d12de618225bdc78f0e2e5dec32f82b5036a6282304c52301c603443b787731de61d6428a87250c121344b35871506c610cc5b38f5520aa415c6c98e4096cf2d9c7b28f4f1eb63d447ae85c9065617ac5bd4b67822e2d9c69f90231c8303c4a784d3f822e0cac0868809101622044328373207240cc2e4894c96cf41ec810903120ee0cac1a785eb166d18269f1846320fa3d7c82c9089204a40d421f810d12460cac1a786091015260e02180411f0117c606a84108bdb08841149026820f00fc72040d1808e08b403a409f8f8a148c3b985150a3e1dbc392809f067608b41198215000e364c06880d5020e17b42488441089210ec2f890d327c6435a2f8c32b2cb63e9a2f6c0d50be1041e06a80dd020e17b440440d1987a260c5b38d3f01a2248c7aa8e5986563d3a69fd4811cb92d9e6c98107101620144328d3f01a22d9a69fce451cc60dcc72f49839b26001c3538921124e260a61ec48720f2112421d93e32101249e4938329065640724c1c107100a260c5b3c9231a3e298c7a84983800e124c5a5492194461e3c0ab828905f60f3435182b728ea5b6c49047038936209c208436b987a21ea04fc4870f8a148c3b9876f000e1a9c6c9809f130605940ae893f0e0630dc1b58491089212245b3832b1d3634fc78e4b679cf634fc77c436b96ce0dac7238fa704463daa723c10d100a2094208436b844208a41b588b71eed2d9e4918b6706563b44725887b007a30f261bc2330506077c17d83cd2ae2095c351839f05ad2d9e4918e471d9a00f424a87e48e07121c49f8703021a20243fb8b671cb2398c43d8ee296cf2d9c7774703890e24fc3818eca93071f14071967f1daa260c61b8e7f042a17c42248edd80c242e419490c29cff038cc1492ab00ea09ec35183ed137d30de7798c37124611240309026986f3d3c7aa83271ead260e065963301aa0ca4772409f8ee6121c3e285230a2a147c3b78983127e027c5bac58f197d027e243893f1b26041c40487f7186e2dd473f887b013d2dd62248b6790f639c24c1cd93020e202400380e31dba3bf42f6c58f05b226144c18b7716ce01d43328215045a4a644dc96f308922dd4342873d0bd93bf66c980071de639fc2488b4a9de708540968d3a9dbb015441b96329dab0a2417d9829079a1a8c116825907c60b5a04bd5d7012e01e476e4eb180aa3c6c4584e8b950203f2744d00f13ba3cea73fc9232b8a390601e8eca9c3703440628f3c9b770ab417e4db581aa386a6c9c11d0236044c7aa4d3ba05a447a668cdbd1b761c5a1b2cecf1e2e3c1c7798f0d088a0d925e7d15d228e448c05d8f9293d33b04b138f3c8ea33bc473980791b250fd6090810710121fdc1fa809700f23cec7958ed504521d421facebf1d6202ec728433b808a36d20e2c0c3127e011403a41938892248c5318f78825b011c03a40bb8452487a04fce710452398a01cc351116d002e8028d292001001e01c812d000e0f14005941b0e2a493c6688039282e049c35380ad2e0e0f140b1827707e9002e01c8199001602ec4f4809f1d22001c1e281630072059c0e2409f8016027c05d89e90676) (ReplayFast.packedGroup 6 0x1994aa78bd896df11c4a5c846896d32d6c5c08b6f11222da258ecb0d163a2ca44488b2097b31c74c414bd7978e2f5c5e9889117b139de85b832f22d939a60218041007a3c02733d5d504660a0c9f487169cbb160c75e4e5585060bea6b9c92d1ae61252233d68b081e119a728c13b026e0f340e980329bbf08bc1ab8dc49bb3377c6ec4e4fa3b610e48e84e4b80863b4a008d06d20b240947af8fe5044a0042723c043007e3f12720c215042243a241bcdcd106d377e06990509bb3414406b80cf1cd535ce06a858900064c9269fc5831e7134de2c7858323e1349eb79925506b706cc1ad83209a3f56bcba98aac86d70dac81e4a519ebe2944765492d887624b2511c6fd144532a665491731f6e0d3c8824ca999523e8c1a58f8299530d341a890f8991722dc7a54bcf916e3eda5b3cfcf2306403467e9112927b192cc37474f8e9e24f2059c07d016528d607e8a3494c7170494849fb87d6060a4c1d8b9104a201408694d51e990b7e17182df15212486a6a810d1e95244606c8081203521e67a986af1ec9217e81e8f53122240aa3f5d079250a25645b344d381aa5ce224ac0d50316209c414849b137224b2219c03f13050dde0698dd8813f019c65a400d801a376204ccc89276d01de08a97a10311016e16c86af0fc63d948138fe720e600461a68d26801b035c2694001800e1a9c392876f0a3e14543b987590a461f14000809f0fd624845e78dcd08d6003400880770132016c2228e9b195225cc78e40998132046c68f40999c9600fc08a93d52c7a0fc42178e9480ef4cac003917d1d263e7c08a892319520262008c0071b9a0484008963d00ee11141bb812108d6001c3538ca912e64cac3c78f3324de11c434084951df22db41a396f3086512561368d3715562acc7928547079a543455443778242283472a41a99c0e209203bc8792c5d00469958007002201dc090846b0d4e32a404c89731e590266235860b0c1a308cb799763068e49bc2388681155a3e1c13682011c0a3bd203bd32b1d6a182c21f860d1d5e30646138c2324de160c2a3869f08e23acc607864b0d021ee47c38d7305a50046003932b0242004403b8fc3013209b47b883471efe1254531409999e224bc4f289fb2d46151c4ef407782425912008d6451c9d00363538bcf001a416c82e400d88d64cac3538bcf19160034938844524de3d9473884710c86192c340801110be310c04c887b240a01dc777902729d20fb4b64401180b64cac1bb8375069e0d3481c8011068e1ee4813934704da06a45558547156500360068e45023a347e43c8d3f1a3d003601f81172c7a4f5443c83f1001a1fd404c842f1cd1322e7ad907b191649c4305860d24de11c43408aad1bbe308c1a396f29917045c01f8e6719e2098c6ef957119164a6a6e6c227043e089422090b8995301e49468ca9104a0b6cacf4d1f89361fd404c800d27a9322e1a79030979f030c06980d7019e1294735436b9cc2410c7a9904d020e3b8408b844506d524863f5809f00021dcc28a851f0ede1c9400386a7191624847c591271a3e088c5e749218e4a20dc49081211a3e39247cc8f91092a111443c87e51a7f1fd4a774d1f8e4a248c9148b7a991743c42354bcf888242925bdcb7b229610e48aa4b7b888a10fc8a24921a0863d4c90f904c906f11040c947eb813e00043e287590ee6147c3b787250f1e001c3538407002e05940ae84c7074203ec3f583cc8ff3048499147eb880e005c3c7932b08261a043f581af2c8e0d1c9c1835d1db200ca3f5c6810dea0a6c12894db0066018c25245ed96da0794233c5c30e2d110610a958121d1064e11082292161027e00087c50a461dcc28f876f0e4a17b404f81930d4e110423380d30fd61a9ca5c47eba2f63e8c8c28445044e248a233d4b92245110635384410d4e1344a5c84b30e2a0cec0698225000e1a9c23381570fd60a3c1e69475186d1fae7b990df243e4342220d4b91f262f3c6ec833b0b5642ac45b822b069e43ba0c9c5ed00021f143b9851f0ede1c949428193207a417482d84d105c612cc0568aab1ff22aca0c9c09f0bda00043e287730a2a147c3b787250d4e064c94286a7088252e45b3444189a21c5494280070d4e0b7c171833b106e0ca422087eb2972418a3f5c157051e2a44a3a83cc8883364c8108f4f01e248a4a789022832752e4823409f8bda00043e287730a2a147c3b78725000e027c3f180d51b2624843578fa722fa00fc07884410fd6085410f90e92b0242e204fcb7b0242001c35384d10ff21c5425a84b302ae027c1479571079a43a42179475032630de9af93b70a8e3a620c9c1931fe64554b10914a83270354224819312462014a6a8f4896f7134425a848720f24a146c9842f12b2035c7a990431c8241124acc4871a3e1abc86e45ed80021d643b985150ede1e3c2038463002e131c2f68959224641647d193bf16eb0454506d665021925663f180d51b2624843578e471f4d248606a8dcd1f151f8e81e86af20b917b63f185ec88cf0484233822501a620dc1948fad021a5a5440591a110ca1ee41ba834d2319119e8ae91310452119a3f1c1af0fc522664f2895a8ff3048406a87f911320ca45ba489981aa391c7d847f981aa1abc22482291246119c7c647e3800e02b4304d32b03c917b6231809f0bda0cec8558f7321be08940698923087e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e3c35380970e4a0f0425282910d5a0d840098061195248ec08283a52e624aea082d241008e141c00382df05a6140c12d8a3714c600cc0778e77020a2da44018c89101e3eb48b6803723190b7e92085070426170c0d984c72cd61aaa030c579078215dc0b58507000e0b7cb70806085bf05ac00382df074a09741d392bb0c9618249f48b6d00ce5cdc20b90c88c13001c47942df8a0e001c03040f98bda591c058406199162f3c0308c8907162f5a030c8b71f59004e00085a5080205ac0b787b90f661ed42bc876f012e1c941e082910d5a0d8421a878f000e004cab882cd00c203e41d2825d02920e9c9f48b6d0c96097c03390b5271503e699595710d4e17b4262892d01f232249db8aff184e2f2cc4d8c2d0492212207cd0e9275e0b7c35789231f6101860b5873300c20e9412e83a7219229b45b6865d31210186653932b0c11004e00085a5080205ac0b787b90f661ed4094876f012e1c941e082910d5a0d840cb878f000e2284023923b042a0184b7082d30a06096c51b8a630066329c0098c8917d6122c60f40618426170c0d9825d098e59ac4948ca700c23a4c4a880f91f1924a64948ca686c31e3c003959506ba0d846d892fb063255c438a8cc71c4a058c26880a304c25b6a494c0611d2624a44a8d5f51912122c62b860718b1018674c82df0d5e12440304929916e3e32356c0010b4a10043dc87b50aee15e4094876f012e0f0414886a7032e12940b7816b0a0e001c06882fb06060b5c1ae96e10466192ca6f86ad195239dc59b8b2d1666224459846ad86ba169400386ad194e24a44a4cc8918e124a67b6833b11633e748b5835121e91ab665386098c12122c5c44609975e2e1c54e8e2317610a460b7816b032e04a400383cd04ba1ab4304825905220b4a304c6a7032e12940038213116232a430488f38d4e0bec11f8cc71b2a39fc4b748b1a6561a9c17d800703ca228611f8cc7112f274424589e68e6726a4245899c8d5b36c44da409780021694200876f0f6a1ecc3dc816b012e3b42149c2930e651aae73b8ebd16562b6c59e83d11599025e0ac809685230344ae840978af210d43538197094a15dc33f975b274605bc0b5854d02521e3c00383ad14461aaca2988a1012e1ab414885071db249043f8cca9172a2e3c5c6889117111ab6392957f0136074c0ec84c72c920c82148c6ad0d5e2dac511867f000e11ac9f88407098e11341828949194e2aec3278bc5112e2be204bceb1012e453c8ae8f93224610fc71e40979d62514c51183ad0cfe098c0038ed904fa0a44920865f21d2113445880970fe23184479932b2dda24a2479cf0b2276146c7f748a18e9e0d74115809b11411aae51183ad0d4e129433f8129030e141c00382d901a20a0c145827905ae0d7404d865f16d611342358407098e0c143558ca912a21adc47987e10b262e42355cb6b274624a465386ab15fe2bd42a38af6925324a455dd89b179524a65b58665194e1c745ec890f0b5e24a444b8af91e7e2bea494cbc71e7e2f1244bc249125227e45c945658c925ca2200c7590a2a1dbc392878f000e159434f976323fa4bdc217840114c5159635380010b4a065c2528d090eb25d641e085150f4e001c21a889715763a840a989112c9a06141f28565186e3fc4788807d1da915963538c371d7e1594644832916b6122c5bb4565a26a3fb42b28f089dab3fc48a78f932246456c08e8d2e9d433a84769c16902c53a8635381971da52aee44b80011a121d6455d4e03a332468c7d691a11e463a8421f8e0295772aec0b48ed1815a058a55dc7c30c86194c768829c912f1a9c00085a5032e12943ac83c1000e056444b83cd256a4bda44bc00102b214542d281971a120f043ac876f0e4a3b543db932b000e065c0ac81552c9a5d6c76a816d079e4e8c1318a23075a5d645b586a7094a1e3c2838ed903720d1c13e8291270643a432f8cc7089a072c23597c520fe101c182889712923b2c75e8abb16a62d0c56d8b3d16921c6cba4494996d61abc3568ca70d562be43278afe912f101cb2693a316d63ac445888971292443417e86ab021a3e4a76cd4db0e513b563538ed3894a3b3695a87c29a131d64bac8001032e169435382fb060208cc76681970d4e12946844ed182a624440c24ecd8eb25d64353800105f61dbc0cb83010466026c09480d12de60f0428a8ecd00020554b269759075a0b642838b6b1d7a3b2c35b88eb0fba38b45f58c09185a224460a4ecd890e00040ac846b0eb25d643b78001032e04a406896f316d6121c35382fb2eb60f040aa964d2746288c0ac83ad060208cc04d85a50f1e001c20384c7060a5ed49f89831089a0f3c7658ca70d562be457f8afb0c0e193a653cb4309162d2a355cecb0d56329c5e2864f17953b2e3328663184d1aae3558ca7178e181c5e24ca784925fdcb4c886d194e236a749d0b1226e0c9c893406180c2248c7bb401380261abc7494ebfa24a3fac2b28f0695771c7c2e888bb11da24343588bd915753af66118c0317ca22446074405806628dc2024eb7888a10fc8e54eb5815a0f32759d38717d5017e7349089159e416483e8ee91d2e003481a811d087e17ac02f4eafad8a459274dc1b304253a56c5c929329a939de74a8e77065642fa3d0c7a120793a5e8438ee908fa41f274ac3291ced3a4e03090c29cff448c19590aa9cf7) (q (ReplayFast.packedGroup 6 0x288c3ce816f02e202b447086430ca251f45b7930d080e131c5b686a7094a0a4241dd0f30bd6455a148cecb0d4e20ec653892b276e32241484c5981522da60cb816096b71d0c5ad84a525ce2da40b883e5187b3ad40ae4b69a9621efc95a81591b192d6e054819702b92cc6340825105350dde32197e8801b0ddc0064ac1aa560a6a55dd2b50f7d217608b837510ba203caee436fa146442487e8f8906560dba4b7c0c9001124861a8834f22f123f67de8f8906963ea2473caab076a2d2a470c0e32556019c1a048998682019c180483b9e7a40448d291bf22be0e2c41d487581c60d023f5ce911d921abc760474f91fa1d3a3dad86d22d11e8638b877906664e32016c0f9046e00b239fc23727d11cce06e83408cc3422c7e99011222e33f48c345978c4201d2281d097209d017e560805e891f288c4b74337866e4fa2201cbbd17f62a944738bf486c31c541b1433d9d0252dc78340118f960042107c7270799020e7cc91371a46449a02fd52b068500461b084030002053c247805f0106055c3ac801112221dcc0b48d930f6e1f143b786a7094a285c1818c8b0f1e5d641f583e50b0e5dbc5ca8211086a43a4219820f06ee0cf40c48829186e384219ec3770a05083e00687eb0e7e61c4b6d405f80021dcc0a78361091e05a46c986a7094a100c50b83031bb21f143ac876f19160044bac83eb02e60f9409b976f02722e54108843521d210cc107805f0a06380c0c488291c224edc6448b070679140e6c9848880bf43a4281805e841f10d4219814f0d4e285c18190e91b2612946ec8c8b0a0e0eb41e6846b06462c1c203820f0836114423786610b2e366474c8c3d1a6d165e1488fe90e66256a281cabb041e0ca43f1448f8002053c3ac80110f86372c3519784841f364c874820f00bd100689698e486c3000400887591b962da45ad427f801a1faa030c46b0056115489940118f720044000859704fe544c20187b50ede1dcc0a781750d4e285c18184a519160d840ab806108d6536c9f182d32ec608441eccca917150d8619e890524f62cc4a1e83131a05018620180010b2e053c3538a17060600440b587b904fe544c19187b30ede1dcc3b284a50f1e055c235912d27c6238438b831300c10a46353850284ff00042cb87c5080600443da876f0ee61d9409d83cd029e1a9c50b8303094a1e3c598829106c2079c13f85bd2db65c621b0c3cd1cee2d12148c59706c25c640f3829086c31ed42cb878f225a5b6c13f8291994e0f346c086af1db9083e6ec8c5880c3364cbb1820f06c1004620180010b2e1ee43d987b50ede1dcc3b287c51b96057c0ae80a3029e1a9c50b8303094a322c3c7976f2ed2249cae08291064650aca8983d9171632a4200806105865b6ca1e96c9044e364c00880d303125a0c0798e351fed0f6619186a7091e24f4a1e96c900b62afc2c78be3181a307c60c86091785016e942805b07b1123e6c9878f27c65b6c1618361886643a462d8493091e2f8a148c2a30f1e1e9c1e6838906c2097412c81df2db620dc1488d931716018400880d303122094402892087b321e43f187a11c624102148cd93194e367406a8189104621d41ec82910b1e112444c4d9d80b61e82049c455012536064a484169aef17d4986957113e530f675e8607178e2abc5f38c2d0c12304219ec33d24f52aee55d9064880b28ec7ba8404946b55ac0a490c0867b360419e4403815a100a493c7130e2228d239fd0e91b26003402f8c3d124e1cfa684c417065e0ca48524c8b80ca149a201c7cb080531c61a7800898b7122462ccc3d0e7d100e0008c590806316c0b2473f90f200fc39f4c5b8d4e053c50b8c5b1da660c262dc6a3060229b262cc40316611226992849109122f8a598c16502d6058a201c0ad0f96100c000912d0caa1914353814f1661315e01f8e4a979f125475b895a97630c4c1a14baf808600fc7ae4b6992225da2201c7cb0805126e87484330935100e5b4815708052e1e1fe967888071d6420197590d4e00040a78b690eca1d643e284a5256a35dc0a786810f1e023c35384a5142e0c0407d852700ca0f1408293f100621594728841a8e6710ec224915488071e3c0008b690eca1d6407d86a70f721ed45c3824f02ea514c16b977924ee26fc51d84030e652e1e3dc80010eca1d645b48a170ee61dbc0a786a706021a0450b814f0f1e12945d78b65170e11b25d7c6810f1e03ec47093e30e2e5d8c1d0874f078a591c2b2846e972b5d8cb79842f0062082a5c3c0fb0a7215942018acc96d302b45ad4a118356284208fc11f1cea0cac7404b5b80022cce6e5815c966312942364b2d85164de241bc8371b9a42941119126959b3864233428d845a371213dc27b051a197a55dd03f0d5e418a54ec649284129b6321979e92f739c417e8eee92df131c23549518f1e5bccbb1926f24fd24a6340846e91e7092471048a1863225ea424c2452b6d1aae1ae95710d551cce0d987168d5b1a1c62d40018ee60002355cdb11c4a01d2304c24507663882200c4012379140e35793b70c9e3e1a261cc89075e2aca20bd0a706564482200d185069a3f421b0c3df28fd0b7ebb18d2709e252ea148cd9d2199041651d93f0800310042bc876f00025d8c04bc725245101862618f9280273fe45554001800204a42d284010af21dbc2bb87b50f661ee40b7816b032e) (ReplayFast.packedGroup 6 0xd7a534d09320961abc84349839fc23f9c3578fe49293252406a80d322b5252682580d7210d1f8e3f1905891c30bb4175807490bb361cb3a47f1a8d229c4b5a47bd9a0235549168d628a7b391c9928eb7130507660ec809a8a5f30845558bc32f9e2e42262d50f0d6d100e331866715590686654852f03410d561ae9647064208fc6ac41a199523edc42e917280bf03a4925402d8f7a629cc5240118022017c9a283550d4e5cbc0d0805f00224d141aa95c102fa04bc9968651286e0f941e786a7005a52e423180e50a3e1494b4884c50eea2dc4056815714f636545308402898b068402f8011268a0d54ae0817d015a00b4231932d0c86252c35394b92d22147c097943707ca0f3c20141c983a6179a016c05f00224cb43a181a1268a0d54ae0817d0f1e14f43ba8643286e0f94b2793f32daa60b42d680a9015a5dbc0ab87f1005a285c1088a7a805b1da43ba8523098a001c5b8802d03911fc62d68b948a7b00440d0850300be4d141aa95c1001a05f499686510c8650dc1f287432daa60b42d688e1142e149c09587790dfe1c9c391853d083600c4056815703be1fc2470d34702ae02b40038b951fd225220d0c1a114d112f606580d71e31068602f801106aa4b9c9a38129268a1a9c3a187250a3e12f447080ad172a068261ec0d31d29226609b81390cf22c1c24f845130f9127e09d83cd026e04e424f44c383962cc224fce51166200ca1c9c9231f823ea21aac05f00224cb461e874300be0044996864d09860d543c7837707260df41fe8d60872722643a1805f00224cb432684c30e4e4ad424f852506aa0ddc3c787190ef22dc41c947198e4e1dd41c18339170e1e821c9c74300be0044a1b932d0c9a130c39386a706aa32fc9a283c505f622640ae81730bba04bc95a849f090e14942be83bb279e0ddc20383ad06464fcc5b58435079e1e3c3bc8d930c0a0ff41a183050e32062c4118825101e310c40283931c6e316c9db8f870cca193a62dd10313c6143643d8ece872726dc2868d950726606c35a43fd9c320ff431d48998d4e004402f932d06aa053cbda47199b261a9c17d80088ad311d46fe44c386aa1a9c008805f265a0ddc261934528f2149cb4882fb05b2101c32893f316d61d0c28393f1090e03ac44c87190e4615a47658ebd18b6564435a4c5b8c0e2fda31dc41b1fc618ea261c05f00224cb42618c3d86aa32fc0b244c38022017c996837700be004499686530c8630f4c1694370a0e4fcc1aa86a7197e101c243815d073e0f3414d81b9025e130c1d683cf0e861e3cb2796f919ca106c1fe8a630e32316a61ec05f00224ad499645dd987a177262dcecb1d7a1744462923318b60e4ca0f8309165533962ec93a0997f372c2d192b498b72f1c5dd8bbf11222f025e7ce631c7639146388e5e94f744e4894832914f52dbe874897b20720dac1548eee9577111421f91ce94d306646e548998a4a22621aac05f00224cb4353851f06aa2aec0b243558d4e004402f93f30e8650dc996851f0f1e29a439286510c862dbcbda841906aa63843bc4abba56a03a4bda4a698c9a131c1bb49359bf6197a3f8cb95179d017e2b8805e810733946da895a80bf1a9c04194b900bd145e06380cd1c85017e353808300be130e0a784a4882f32242618b5280bf145c3ba872501061d0c02f80110d4e05dc829934d0f7e29a493984168e9f24d49c882ab05ba183475c94e11db5145e04186a700221d0c39287790a46017c3c78177094a414c9a687bf00c610d432680fb0a2e53e409c840486670e8419945178c9a38041bb44178ca210645b740839576020c3b487750e86017c00885070d4e05dc0b58577296205d49a687bf0e9e364c21a8c57082e285c9558a69042200343f880092daa176462d441780be020c3ba8abb02ee05ac2bb8743002252c49a686a70a461da44708175086a315c28387430f7e00343288d930e9e4d349868a69042a08c43f88489001107266c081c92242105c7c690eb214e0884ac3811d0a2d1d3e9a697050e9d00268278ef11a6e3d9c004903a979f140c3628d0916950cce19983cc89371de438b812b29f1020e008805f02ee4d3421a874302ea52c42bb8bcf0d4e2aec09d93cf02ae02b417d800d0a062e5408d86c5031620944138805197e285c2938c6b02561d3c04182110c16126a65fc0071293596c65f89491f192aee02f801102ee1d0c55d4bcf82d6017e2b8805e892b12544ad8bcf1c9d34de82f8f67069e40ea691c11b12b503e607c96789a07248447e4cfda25a5b6a675c46b0cfa4f4c237829188a2106a02fc6a70522053c252805e994f2fec61bc54717e120ee73094b71dc102ce7fa80b31e31017e148805f0f7704ac293466198d62e5404cc83b22d1017e0088291279e329c3a194b12b82372c2bb854d02f61eec1f583e5015a1a9c0a78a1706020034008874301322db41918661042213e402f46618cc2079c5cac6a7186d079e8278ff50b1e55d204cc6a7029e285c180800d0e8600443bc8b950e4e1c8c21a8211079a079c62b90e90131329e1488b3280bf017c3014c5b891228948974c59ab1e249a61ec0d319d52db661e815e96b71a0414e40998d4e3e9404c8489022a04847d44099a0ce026492b492b99ca0a5c7ef8f9b0d5e3f4a148c6a70022001c5ad8c59094a1d0ca5885230e4a4b9c3c7815f02c6))) (q (ReplayFast.packedGroup 6 0x98c5ca436fa2be39f471340f7831203dc4128c43013a390c1558eac8013002413180bb0d4e129407480c3297213541b78183073e0b721b2d1671f363a448278ddb1896281216ecd9306ca0a8c1f7834907720b742108f67105223d2210c0770ff23ea21dccf9b00ee413a1b2cd9306ca03dc77882fd1ce503de0c480f7104608946308e9d1b823c7a1b2cf191d22413c1b28b9e86df05dc6c9836f09f625ec2988d0686df064c4bd8189104a310c04e8ead1cae0d3474e4193a2863e6c1a69128801300243b480bb0d4e4f3c25280e900c61d1c0fd839f0326060a0fdc3ad079a07ec0c1836f03490e863e38f9a86df0f9c1878dd11ac10d961b5916683f705dca8981a597162afc5fe86872f5e2ef2004c74701761de439187270e021bfc35393cf297204ec00483cd0a0a1a04391872724160ddc08f8471068e3562004c13b0d4e12940749053017613c40bb92b7079a1a0400482cd27d6093c9d5400984c600242fe963b0ca62b02004c0c30422390400496171716340c1b740099b26002462b81a5264a2e2c07b8abb18d6382c5fe40bb8a2a02ec0b981750d4e07ec3a687c31222190c328897883f71a9c05d8167011205cc0ba8045025e04dc0ab813d0276161c4b986a70eca214c67287d50f361e343ac851d0ede01141d683650e2a297495b81fb0a1a29a20fdc6a707425c2412b807503f65ed416743a18d4e214c1d6852f08423fa21b2c6a70a0a1c5c1b28b0f06425e341ae8c910cbe0b243524365806206bcb3c846a8177055409e85150e8e1d9405d43559cd63ba474b94b6867b110441b40bb82ae14743b780bb06aa47340bb80ed256a11ac19e8715097613bc5c3841b0bfa176c1b283e707720d8a1b2d4db256a1dbc076839f24820b441f787c51132019c4e9433dae36141403a83f906790d561aa836189e6060a1aac765017604dc0ab813b0a3a1dbc0c1857909da1a9c67280ed0802536c95a84730e2e0d5402381b314764b343ea40bb8a2a02ea19ec067026e04e42c380330e2e06cc0d7823e85cb0d841f740bb8d4e135482984a52972018c06187650ede1d6405d857909e205dc6c9819305ca0d943538ce510a60cf21b2d285209a3d4c9169044867b0d940c4882518860cf4305834906be0e82305cc8f17f90d9616683652ae20d241d0c07707423e6411487f885cb1d940c984f11b2605dc2bc854d0eb21dbc09786a709aa0eb42c38ce510a6182c94287bd250e4fa46aa928518ae0a8cac183650bc20d241728829021e39141368f4e9053205c43283751cc632fc771460b8c160eb46aa460b859a0d94ab883490a620e860c4807710523e847d3895d1ed5064e3c983a1199a4a1a08fc6810aca11c2083d1b318e102ee35384a500c6161c09c813b026e1d643b78765018652e482984d501764a140c18d93020e047c0c98505097620ec4a983ed13f61f14bb18b9511320844635826308362f3c5b7860b19e1254e35383ad10a60b7a41dce6f1dda3d8c65f88f485bf0b7c1f3850d8a5e0dae5fe85592fad0b7e3538e99295a154c9af411f8ede4a143b284a50186018ca5c836b0a1a4a54abc84ef023e2c1c16f450d9dc2412c822847d107502ee05d818288431a9c1d688531aaa160c74c4365859a4fac9e2929f253a0ddc0189678867b3a1443d8f0a817704ec353876f0eca129406194b920a604bc26a8d930176064c62b836507da27ec3e29763042231ac720833d0b06062c5f1895b1046182c210880f11ea3f2219ec50d067a23d2286cfc71fb617ac7c243658d4e0eb442983650b063a641f3852e86cb3554151833d11ea3b5c7618e52867b203c41198b883271a9c25280630b0e04ec09b876f0eca52e4277811f07da1f145ca88990d020f14abc84711a4e4ea208fc7590ede1d94a5c90530faa3394429878d0cfa358a05dcd93094a018c2c3813b026e1d643b78765018652e482981930f1e0fb44fd87c51132047c62b85052ec612ec720841b16f602ec2c1895a823f13bcabc8717159a02ec2c18953104a20a4621836510f64f5c08f40bba24a3e5c8b280bb2291064e6c987590ede1d9425280c32972414c26a87d519ca214c3c6867d1ac60cf475781930b06254c4118825101e310c6ed850d2205064e8a991251f2e10fc0c989229ac713bc38b835b27d2537cabc847106ee35662ff93a8997f204440a8c4310025e0416d8dc098e35f5c5f647f5ac6e1fd2059ce7d016531767788f67212a422c80a908293bb01f462e48798312208c6308827044a1fe41a483ef05463a248178f3113ba4022357c6af10f23bbc63890389307260c770903d208e411401e811d08ee32fa6aac6a7295a2ef49178af092f73bc47398d9f20e913ee894914309f63e6a298c2250ff10cf62ee833d032620ec62b897b1e2a3c3c78b85830a6125eea5b8e8d1c923a3c743843f0b09064e87495710325214ea0087d485cb2ab44bd82e50c1a214a684c7250ef12ebe6c9905f21163d9c83a8baf2106089406b834d08764a6a059cd93001a02ca680cef1296e39ca61ed08b187a4042672c3c90fa932fe0068ee1208e41348099494994347cc834916695af58fc1fc86f8959754842e64ac995962b2456b4c998e5e542a648c2c324d931a61f39582813f027c9f44c5b98d2324464c8ca094f7101c00b82cb058a5b6a48ad2c3259224521afd57127d2) (q (ReplayFast.packedGroup 6 0xd20e8c3c503a1027e187809e86d71e24ba843658cd2193a1adc72119b10d5e3388d208247048c5e8433d81ce550a19dc11518710cce33297fc807b00f43ed42df842e52fa13fc113021d07ee11a8d3483b318940ec41e7845628420d2c577139d03e61f3817e81db1c5452d40d98d1e1fa2059c791194502be32e8a8481133b1c13690e480ef3dbc726402f9b76450a004c077001200bc0b3816f02b21a9c26a87730eea25cc6d587eb194203cc03d852b026a207c41088130fee23d468c8fd280ef145403b802f001204ac3ba9791015e140c044815701b216ac6d58a31042a4f3c0599577194102ce278963b18d60264069892a8113140c08d9791008a13546ec87eb02ba04ec0ba8ca10b06062c4128c4301660e0c1e483c500ea5c2404440b3a79e0f34131944e815f00bc040c6a712e501de3b98008805f1454004802f02b204ac3b987610eea1db48ea9791032e28c404082e508d6536c95a807505220b442ff82350cc20fe4b3c402f815e01dc004812b0ee61dd493a81572f2202b40bd802f05ca02a403a8383079a1e4c1cd98b102f902be0ae807701da002409587730ec21dd493a813d027600bc172846b08e601d452a82910e320f32040c02f001101de35394b90102060c0ae8009010204ec09e812b005e1dd43b0877305ca22641d084d506ca17741bb81fb015e0d241f38b9504c61d445f9807706d63f72057c3ad11b2047c0d240818d4e057409b8139094a5bd4031905302ee13b409d813d001200bc3b687750ec21dcc26a8899010236f47488f191f36334424d87f510f502063b984d50102333c6b38d2519f603c41b7408189e213b42ee876d0eea1d843b992870f420ccc1ab8263059a25ec030874f17e901865898b190a8e2c42017c773279d0036279817c8013145403081590e8e02040178061001254240578579268a5ddc1f289110d4e52e400680ad172a2db419181e722bd02be017806100120f04057851d0b5602cc281905f046e0cec81440b397e602cc36240f798422f8c2af8c0c8167163c61e40af80125424017808102f601841d680ad0166413c0578b9481670f040408009005e018405683ad02fa54240bd84f1015e2e54059915e815f0f9c1fd4081a79e00be3a38061015e0204488802e815f02040308159001205f2017c6a7005e1f52040c02f0d4e15e43ea405b9f8a3e8c6f68fd0805f14543e2802f00c205641e087990f361dbc02d80af00c20f24200851d0b561d1c3c6800909de05fc38b839b079602044c884690bda4ea411f82012b810206040804507f229ec66183ee815f0f04030805b0012056428e85ab042a1dbc0179509075a02bcae083cb078605fc16383e701ee217c16f8a6881ef10cc6c9852f1ae60dac4a48b66815f1e3405740ef94c603e2057c17f14f6570202dc06102b200240be802f80c205641e080090ede13c427984ed0f321e6c3c683ad080202b41e483c3014600bc23496d513220cf422684510bfa17b42bc86ad080613b42a680ef008a02bc0bc8cc30a5e2ff45c592ff1236224c46480f70b1e016a07bc4832fda2f9c3038be481df364c2788c57001a09fc24a858f0a7900be05480ad0a3a13cc2768579005e05e42d595c1042a1aac531841b25ca14bc5c58ca90926163c2488958805f028c05480ad09da13cc20087171b2613c42bc854d0a0e13540bd800d079e00bc20a85e12ae206bc04f832121d203bc2978bfd06b61f8c4c186af01ed0d6e62b81890912208c1ad880f10f256b47d1402f883617b4017435b9f26453c916915c805f0094017807506b608fa1e0c6a7297201821b7ccbf2b590b7632386fa83f715e498b40618a2a01820d0c74d2ec1018628e82dd03420184004846b03f605b40b781ed1b5d0b763a382dd034201840049509075a057495a879d08d60b9466383c12af2106c0178031020a5af41b78b9518d2560c1fdc3e103490f0639186250ef10b760308ceb034300240d042d382da05720f6c74707721de431283a083431a9c87d815c81ef164c45e985280c307ec35390fb034205bc0b680610e9a3b32030c1fb0342036c0b680450d4e43ec3b287d50f36331ca6d92b501ee018497282cf018106860fd81ed0d4e43ec8e6876f0eca00240c285790faa3394429879b135e13c423594db08024ad4030846f250e0b4c1fd96792ae2027c0d082dd0c163a1489d8dd51e150b7674c848b17b9068687481a083db1a9c0fd90fb0ede0024a84817105ba1f543a687b725ee11ac03082e5198e0a441e681ed0743106cabc84bb0a090a469f881d905210b964d18a2e85bb07ec1e0879b03f61dbc35390fb02e21d943ac89af19ca214c23594db256a11bc1fd841b2cf221c4ab8843105a20b9428241fb8012057207bc97312f202ee148846a8013055c28a800881130f341918b950741002600480bb0d4e25cc67586a7001202ec4b9808902ea011409d847329b611ac200874701ee0f349f8868105360fec31d40f78e8e0ff41a1871529862a02004c51502ae02ec00486a7027215e498b8643305a1d349f997b506ee01c403183b9252a1de428286290e2a12ec52e849f03aa0d0a004c13d02aa055c00480f7017633ac0c1839f001a1d1c26a846b07721de40fd826305b90ee63a386ff2416141207bc009017613c40bb8157279e364c00694db256a0b4c1b78baf01ee) (ReplayFast.packedGroup 6 0x59d22bfc57f0c9d1d8e2c5858d1cd517562ea8763208d1da656785d50b1a44441548f368ec7162c82447578ec61d5c38b47519282614a3a7c74513e51cce104835c8d5f1abc2c5858d20d91c6621f91d68df73aec2c78e6c8def498c844858b211d15fe2bf858320dd1b6e38d871d16bd1ab661d86ad163102c633680b08d6f197c04398708d5f46e42c7906e8d5b319c5d28a2918ed1aae715858d1ac91a4634392310a6519862da878b06125b5c90842a18cc20a82338c78b1a89198633e87a48c9f41c42c691c08c8f2a941d98bbc83a7074c036463b84ae559231bc3851ec118d61c283830c15189637f87070eed14f66658776879714f41e5460b894201d22fec3ef02f5178612880328bbb089c94c42a18542176e09e815e8b6762b4848858b211514c63929414879714c44c0908c87730f2c1dc453d8afe160c2c090848a6316342c791ea8a5f51e49e345038e361b7a150d821054113ce5a483b515510ee684a858d23ed0a8627983b909e614bc15044178b6a198c90043cb8afe160c84842a1994e305461a8c09192a1ce425483cb05422d4c61a85030faa54b461385b5061220b438f8aff057e18d469e8c2c8797305460484a9186a1ce464a8ca7193a14c41e584a90e7254b461384170543057c097946f18a60a845cc4417882e2d4cbb5830915fe25ac48c8b0a8a634c7c0038919122e105c5a988ad0d0202b4184816112d604bc613853308324a82297c4f30772151c60b8547194e2ffc2ab87390a5e140c3ea952d181e19a438d87830dbe601c57a868d171e4dec608452f8766504c5544503a356163483344f389e6140c6008c2117863034a37815f172200340978637283d140e2798b4b17e62f0c60f8c0118421ce44168af70a061f54bb5952d1556388c60c4503939a15ec8d744f39786307c1d99413155513be60f8bc307622d2a201c6bd080513b637a8404892b3a2c2024313862636e2249c45d0db5124635e96d4891311bc35e865e8883005c20380ad317d109e48d85af08235f8490844038d8e197a1ecd1e723f217ac88e40ed8ce65f1407643cb9826151c61843b99796151c5e043a1802e111421c8e1286e31d5437b4361a67e4872179c7c521390bc617882f300e90bde17a82f700e90d561e98b968683188c9d0433783060e7c0be42bf8f0e1cdc9e8933085731a7405e9452856b19cc3118ccb094202a405d4291a56a1b62107c20f308a1454bc8828d97f60a2e5f8854717e5083e28a800917f107b62a38c12820b2f241ea8afc81df485c58540b18cd22ab202dc54718d9002600486550c8a14c4b698016801b57b461040098a2a0034004805b01621a9c1e582fb0f8a5df415e8773078614c41d6835d01de14bc2458bfd17162eecbe78aa281df0d741ec405b8d4e002400680b10ede1e6c298805b01ce05644d292bf017702ec237405b8d4e002400683cb01621f143b782fb00b613c4a9f86ad001a002435383cb01621dbc3a3878d0e420f242768e67257e4a1c278854d0f8a1dcc3cd83c30a620eb40828157026e05dc2ee85db29b626fc45080ee820b1a9c17d82d909aa05ec0ae83cf057e0ad41f3982919fa0854082892d0a5e315c6c98493253220542c788f50911041620186b711d248243d78bfc80b714c400483ad001a0f0c1e483cb0d4e1d1c058879b0ede1dcc3e2810502ae1c8417d82a309aa11bc23592b508a2106cb3c9817046655c494a833706c6016c297893f0922163c5288d3b1245016e6c9893f06aa07b40c58823104e203c6ed805a83db397469f81d990f652bc6e041058d4e48ac17d40dd808a1cca058d3cf0019026e8849179219e16cc803400d8a2a14c400486a7001a0114b01809b05820aec15e97570faa02c427995d102ea057405691fb01ba21d2058c6a70faa0114298800901620564235982b03da331a058c6a70faa14c400480b102ae05fa06ec7010e4e0dc2058c0dd008a11ac3a3851d07720d0204dc0dd05f60304180828b03b200ac22a841b08d10036bc8853100121a9c04d800d01ce04a40ac97b508d6536c06880b1137e0b5c66389bd05220bea058c1290e8e039c0b883b905ca0d0204dc0090d4e1f543b797571caa0bec9f88289013602ea006c0090a621a9c26a800d1a160d840bd81570bb6177409b893f29b626fc10784ed01620a8c277853d0236110420840b188e624fc00486a709aa395417d828b27e20414228841b0e46178405898af13da1dd41468d93092a109a107c5ed005a2f8a006c00d057205dc0ae400d80121a9c0718157015a60a4348800d23f6019c1f0820f06810ae629885ed0012135449f92b508d6140c15c874707425b4494a8c5d023617f2281c46b256a4c5c49f85ed00121a9c26a96291caa0bec281846f0eaa11441d083b92cf262bc3ba92951b2631742fec441031517b62f6908b0b0647ca2f6c5810b1e42522eec15708d5176e32886432f0514f684593dd1a0114c6353901f0011143615a82bf0cbd140e97e83ee89f74e4415382ab1e0913be6d0926b1fa5127e6478e171abd126e1f9843908551256220818889133d74b1e8f5a8883208c412880f1886110443d83fd1db5110647a8e56886749f41e28346884f417c7b390291a6e0cacb8b442191ea109c40a43fd904620944078c43299e042a1fdc0f52b590f06063818a86df1a1c42340358146)))) (q (q (ReplayFast.packedGroup 6 0x1dc458d8017080e16f42e182d527fe07ec12395af17e9091e58d8017080e16f403f858d188a34e47148d7901e6608c2e4824685ab03f49978b1b194d091e519980a847756bc5448c7484630f942bd40fd802a057c0ae823131d61f3c37e9401002e101c382864d0cae08ec07e893f274a087a118d32f1636005c20382e5043f329449340fd8f02005a02cc017080e19142e182352875005600a84970c262d6411882150afa0534ad387e71a2631b4453401581fa1f4c309801508825d1a00ac0fd0ee21f4464e8017080e00542be85bd0b7e170c02c8165043e091c1be83c5067255cc68f8d7f029a569c68995a90742256a123c6570c8a091c6ff405981fa1dc4309859b0fa232742be8017080e1c14388870b0b7a16fc2e186fd029a569c68995a9074207bc16a823508ce57cc191957319661f9402c880513c6346a16ac0152b4e344c1d08157194204ec64f421f873e325207ec21f0c250056309857d0e0a195438886570e261bf407e877b092e2d643e887cb0b3608546a68231002a15140ae8b6d0756595cc6d82d52b8631b44538ac100fe357207ec15d01fa0df41c183850c2615f4382864d0cae1bf49e4815f043e1f4c3e5823b191e4e9455c421f8e0a16f42df86fd0eee12749e640fd82ba636c10f87710e221c4c07e83a12b5215f400b84070b8617046528033008e32cc651421f8c26091c388857d0e0a1c4c37e877710c203f4c6d88d72b5231b40bd8ca3043e0d644c74c6d98da005a651c14d114d32860a68deb1ade34441118922993f1c4c92786570c8a0a64a4e4c7b802e31ec6f14c4d936e25d41d889fc914f3274453421f802e087c3c0c7811b65229e00b895b2532356c4538c4c991f323c00a4c95877633340338065070d0e7e3828713199a0e7c9c04c8f87de323c64a4c9d8236578a64ac0171bea56e46984c91846e18a24d8c9b120a62d623f3c041007e341235bc28f03f5087e10f82191ad10a4e14986b68bfb57042fe42df9a8633fc0a695a90fce20f454482de97632ec46a3811719fd2ec608a81211a1923f612b82f8916323f41a688b084c361c45d882608417192c0d8820a98f328dc2664837906e44ba249c69b092531de3c989490d92197a490d10912423ef2596c6bf165931c68d5858b234931b621c84431c1931ae20d88d898d311242238fd6801300240084baf8eaa0d8a14ec1bd2f6e0a7251ac1c514692dee5d78b7a98cf172464f4c5d843a34a261dc0c921510cde060833691630d4487e4207840e30ea27dc3d715e10d2e1a588b11f560d3c87f421389f6450c87982ad1e31082e109820a9897192c70442138c3e084a61ed29512850d2e458834d06963dea61dc5f7319114062588500975f0a9c5d74c39a1fe44ac1548f208ff7045c3fd4295afa20fba140c281052a197a5e8c47929291fee1a687fa84770a24466823b305113d627a936297671d545d9451d8a3a01d25e7c61b1295041e20a943281ef041c07b4bb3a91e4ada5d7c2ab1dfd2c1e5838ab4974b08bc94f4b9f8b2237da5c3c3e521352deeab78f0896e701c46ba45e58d02179249ad53b046e19e449a4b6194522d8213ac1bf0cd609d25b7c3ef238d18c695886311d8927b638a92b113d90d5e3e7869906ad193e0a8864e96cf60345a84b658e4a4fba5afc435221d0d861ea83612fed2c4e524973295332a6461a4b118f0e1a54121920c96174d7c6094acb8cc62b2a348c4a90d212c1e54d83d715212b3e16d8af0959b2b342af855d18812b36624856118fd2b06560855f0aba2f7a560d7d317c12afe3a0899e957708143a74a9d8e4a512254ccaff07ae2e620c7c69507ae0c1ca16818e950b19b492c446f893a19cc2374a7b8d4258e2517d69d18550afe2db82be939b194432e83e7145e5b241f396ab139928be1f38a2f139929863938a60812351e40484a69861e0d0a100c2010c425b3a530c6370ef5296e1e98b8e890b0ab4242473386d21cca528c7230eed28be0ea96aa92bb186c4ae943894231a84102860293f71c745a249cf8cf2273a4f6d73f25590db61b683e12622008465c41d383a6177c20a803293a712d4a0a49cf88321cbcab447f5862e2ecc3fa87492701273622c8457004200ca4dfc54d079e4c524ded1ab1f6613748d740d9884a03624d2c60519bd268e0bc97d093071c74c3c49818e3a37224bdc40706c925769f18b6492b31c7438d8b7292a71d1439195388fe32ecc3f8494984b25f024a0c741061a362249fce99183903be1ea80ef11f524b620c8a609257156c62848d988a658120d9c1b31aa122868ba88a11f711fae38a87ea917b00c421748a1869e441a44cc4c708e121e65e18c2107aa2bda324c6490ca21b5242fc7090ef1214e37f91768fc71f8c8954847886e494c909483b9a12285a41bc21b044a43ca414c517018a3bc2413d1fb05f60f34a3b93c68feb1c94aa683170fd729c41d545378a6e150a3f4c23503bd01be03784a4847708ec3be405b80b631e2323c64717f51f8e9ba90bd15323a7a025c04b14a91b6632486510db1024e12d80928fb74f8c9379604852319cc14847c3819e032471f47bd8c96194c36c47a1869a28220e5c1cb036d19ee51b94150065072633d81c88ed319a438d94a68bab17543b4858f0b163bac15490368f3704540c447998d022a74982847104aa09447ba464fafe6) (q (ReplayFast.packedGroup 6 0x20c72c48299eaa3e9c2698fa28db705ec414813b02ae127ca4e8faa81630f3c1f79821075a2e6405886db174e2ea49f6482b96722cd459d92bd166d20a60bd813b02ae127ca4e916b1b22335487f47e780b24e7a3d6c6a30f7d1e961c58cd68f2f03d41a881088f030d4464d96308e673c141a78eda8e2f146400846bb8f0a2a12139c66d0d76211413944d789c2135c7ec44d9a3c613647e546418f8a4f3a242c73d090915163a3854482a3054458946198ade1864bd985750af215341c487170f022f8c60e8c190c821f5460f8bf30a2a1c9400387f327be13bc302897a8c8316d4227872128022aacbf3864112362d2c3cb93008c831c7c18486630b6a279412280b5075e5ebcbf381bf0c824c049988b9110b20cc41e7873318351e062b797ac8e2f30343c087168f2f0f3ca8995ea8f0330740038bf28e2f307438b8b4b2b125ecc1c484ef0f0257ac43c8c1f27861c74332987b18351e063919853122e18cc6778c728eaf10649ef471796965ecc5f18aab089e09141d786670c822fcc28a84b10e464f7caa28b91278630f2320c38915ee21e407788fb267e190230cc56f0af2308200cc619134255c400c4483818e035424141818a3206640c04713897233249684711affe192c4d7470b827a5aa2382c3d70e765e2237ec7cb0ae250da373c30f28ae1b469bf85268d971d1c392862d89620e7a242c4250b6e1e2c254844f11ee590c415888f090a18b235dc66d0f2d1aae39c93730aba12a492d46918d122372330c44f0511178612a85e088c3118422d83a08cbf0464a63465797820ecc55446458c8a2a5a27dc4fb1715195652d8bc08c8b2d0c56d9455169906062b789010e2a1d541f381810c8919361ea8af48c8b297410183668c7704fc0e246138e7a0362002c0050d75124e00284928b97001459645c3800a31da2e0c005126913d600284f48503001414045bf800a22622dec0050c75169e00295648b4b00143ab427b800a09ea201c00508051686002956085270014149450d800a1432244c0050911166e0029310850f00141434051800a01422c3c005217515160029248811f00140474537800a4982298c00524bd13de002969e898f00149de4087800a021a07dc00501f5125e00286ca88cf0014a34445d800a49da220c0052a0910de00284c68803001422e43db800a23fa1d1c00509ed0e86002865e873f001438b43738c0a4c820c7c73b031d0d863399552867f111c28888a302190ce632586530da90ba634e97f085cf2bd41eb8b8e85bf242c58f42d5aad628d215cc71d0e362d32159c005062255844e442898aba1a42123c69506c1087e29b8908841f1c7c330420b8566082a048c6d10121080604a8828838f12d429841c385de0ae201dc11700750536350820081075614041407f8cda1b9a01dc21b06e5005e39e87ac802b03ac53f4005802e101c32a864508e2191400a87a5007601fc0e180050b4a05320e1c6550076005c203861300c601fc00285a32c0e01fc00286130b461914c16803b029b054c511814c80ff00ec0028017080e1c4437e807f0992070c0a998ef029b4cbc172407f80fe001400b84070b4e639203fc005002e101c38286570e26191437e877b305a62fc220815902a60ea4389803b00ce170c2de81e1249e0194928949d069222dc688403b8b0e005c203821e802b001400b84070caa19140ac8470800b005403f8247038e018c00286d31319001603f80050e26083c01d833f0b7a170c64282e6807701fc0028015048e1dbc0e38047051201245d895d500760e841448bb11a8e0b7c6a0403b80920e8401d814d26490a261448229043a360a144cdcf0436366a0e3c015048e1dbc002807f041e195c389864510a20d0c3d283db11ca05345d898f70b9635fc3f3949d002e35bc0e38dea848f01fc38286fd000a1de44308612800b083c03f87130b7a170c002924f047732140b240058c8a1bf400a877300fe08e40958017080e1c1432a956331ca001414f8e05088216f411c8303047204ac1b482d9278e0be44f58975126233a447189b680ff083c389807f24f616f42e1823b0882079211dc20f00fe288c6b58b4480ff00543ba86450ee6193436b8017080e6394c5f94b9002a1dd40958017080e639400295bf0ee616fc2e0857d0a3210dcad483a100fe3592107c20f002a016400b84070e0a195432286fd14461004c5f956310c20a2411d87790da6168450b830284771eec24e88cc841f005410780591446322c00b8407317e055c10f420f802a005c203820f0b426392107c0150a4a147c2be85bf0b82016421b8017080e1c142de86fd0c26083c3bc8247074256a400295bf047601fe03f8d22841f193400a851f300a170400b84070caa16f4322974b194a055c62c40598a32083a00ac01500b2125c4d8861283df598ca4e40fd97862aac1d98c1e80b303f416a816503de1dc4174844100b10ba630981ef05d208e4369844130510ba607e81ef05aa569c6898c6d0ee2328409d86450f4a327a123c017080e1c14388870b0b7a1bf411a833908cd07be07e82d50d5603f430980150b7a1c1437e877710c21914c1685c32b4e091c68981ef088261fa0f7c6570e261914927829905d2051c1ed83a3046207bc52542d58c8a005c203865502ae11c2123cc7b01e234420fdcd9513ed03f60af80fd0d56) (ReplayFast.packedGroup 6 0x1740268127225220dc2c28229144a455c8b481ab2d1e17dc5d9843480873e6c26e80432252049c026c1692286059c78c8f9b09ba141c2a6802f009a457c0748075025a4e6487982cd055a257a021c16922861fec7cd402f805e01cc7fa8043013309a4827402f9f3601cc7fa802f06d205a40aa8193020e44e2039c0990087010c01780731f3504962a38b4880e70da4039807100ce0b2c0928a1709aa016426987c6824b1c9428a8ad7108e165c68440999f3600bc8b18099209e049440788230b1a0632092c02f01ea0da4504834f0efe43ca04cc0f5024a0a94408810b0f42137404c914281e701ec697409982e2459a021d157005e36f47cd81170132413c0798ff50086459c2c185d312c23a4406a82c522bd010e01783691f36045c82780f31fea010c78c80f5042a05e48a181932cc21e8208dc86506e9010e7cd8215018e010c1fd8cdb10221b14621963d127245342318e9080873e6c07a8043042a04344018c610726107ca4a40f3a09e3e6c0178369042a03cc8b3817502ee3c640c980c70ff103ce827802f022e160c27180f31e3205cc8a18dc3067503ce0d4815a813300bc7cd811722ae0da404c8f1901e63fd40b4816b0326459c271847d021e2054400966d06c103ce04c8f191f36455c01780f500fa03cc0b891430f422044621881d10f61e9420a8e9081e73c6403e802f1f36045c2d64099805e3e6c08b915706d205bc0b6816722ce064c7fa84e301ea043c4088819103a21dc04c915f01e63a442319621229903ce7fa807b099102662b18041a2ae39f423a816f22cd00be894802f209e02648af80d5047a03cc2d8807100e628c48798041042a046c3814099a25208f407985b1005e413c11a807100e628c48798041042a0b2c231914d0f6a52e423286a7301e187c34e95c11e32031c04c843107e2102c43e87e5022a3e6a04cd16922ae02641f986112ca2102a2d8d16908921114292d15f08c64532079d1291f3600bc079904e826b13747fa817522cd03ce08a8e91019a2832017c07100e628c4879823501e6059c0a9816902aa3c6474885fb005d03ce2928f9b00e201cc51890f31fea16c40ac8e91022601ec2e8916701e614ac78c813502da207c8a188130f2d17467cd816f02e23c648a180c50f0116c67fa8f9b046a42cc0388073146243cc89c832f2e2e278c1a888032286206c0b8816d22ce3c6429589dc8b5b34bc8b3452581e23e6a269c329227113267fa883522cd03ce7fa807d01e60564748852b026a25b441042e785ce305a237c11b209d0b2e1658f9a88db2b0460b855b18150b2e0cc82ca88d3085421783f127a910560ac91388783535c43d436182a63a421a9c2c308010b2e827857d022a33dca6542c582fe05f4ae082c505961002152c8052b9509a68b1858d054a3c640638268854b05d48b38f9b09ba197a134d65b1f3507162c19166833f12f45e8415b8b060f020a1ce1b2bc227a209fc9871dad041e1949716815f02bc1df8468815f02bc18f813f279502be1df80af260e1a043c98107241e14340e24107815a0efc12994a502b602bc95c88e5260e08cc3408143020e00ccbb58415203e11b20adc3bf015e4ae412988e5260e08cc0568353033e0ddc0b084150c75041e09f814302b600cc3608106838b0efc05780ad04a6529495c88e5260e08cc340981f063e056c36093f082b702bc18080e72ac6056c20a81c4840b60f45a2419b83362d120e4c71719d9066ec1c8b49033612c45a3826916aa15740e48b4f2662246c0418b51040a4cec5a78b4d30a22d0a102d32b0c0a337c5a141c9ad222d4c1028adb039219a43328b671699081635098391692066c2588b4704d22d542ae8739096e12d438a870d2d222d4c4ba8b432d3a113cc278b2b122e22b490a9559025e5acc59e9887152e11743a78205147507260cd84b1168e09a45aa84b70e0e1bfcc1c8b492d222d4c0cc897505461a549b9891b122e16bc3ee82a503922d3438d8e2d075a1cc451b836127823224234c13b29ed0d865a8819b09622d1c1348b5530722d245a1844f051204bc1b041c9a61a10646bb81c914750d86b488b530f0a2d343228e2d075a5ab2152c69526e6246c46488930aba121c24e8b5116861ac422782a50c0a105c9958b4c8337066c5aa82698f9615c4c1c8b4903324fcc91b97d90b5a2d3c2838b47090e22445a1419b8a3e1c94264840730722d24b488b530f0a020c5a886650d0e066c48d89170b5e1f745a1844f08322d3438d8e2d2f2a17441d68241037209a44728a9683375eac5a3890116561cecc278b4281071f4c24e80830c4e0d8428c8e330ade4e640cd43618fa612741b080830c0a339c28f85250a0e0664b7c82b52f8e15344e88a2714721a3c212889d09522fc2058c7430f99020e0cc85e30fa61274324846f01c619cc23486d50d3a16c428f808300ce009420d806d050a0be2041c5e30fa61274324846f01c616c429280d1149e29fc0418749270a1c041b140838bc612743e985b10a4a0bdc324846f0ce611a428f80e3149e08cca6f8a7f042a034428c8361252a101c36a869d0d06194c99096910afa020c393884f10ea17f40ab9524810757047348d930db60fbc0589821075a020c4148aa5168a0c1c46181bf069e427c85084d3202d20a66148c2315f2300c5148be48107364c4148b451b26))) (q (ReplayFast.packedGroup 6 0x98c4cc8f2f08c626dc9e4894904b2312c0fd802e8133022c39689fc8117014c0238f051db6022c59f80988117007c78f802304c61fa477d832f12e9014e721801f1e3e012479a80471e0a3b6c032802301163bec029809f2bfa3d1c2f5819d2df627c204fcedb008e3c140458efb004600940338cfb0646278c40487f7013e078420d8263000e027470d80cf08b600bc14386c113ed027e76d832313c6202444580471e0a022c77d801f1e3e0cd408980431de20eb40248f3500ce56142e294470bb23d1c10e85eb087e3474308802f0d4e6132029c0531e5d0136835810080870eb40c38165009a010c04ccefb00ce008c05681de80873b6c08a80491e6a011c782821700a63cbc04c80431012118c4dc8f3c8133011c7828edb1c86022e1388b3e80a73b6c02489991e6901360248f351db6013428b8db508c62664797404d86463b6c4f1880911021fdc4028115030e0eb400f8f1f00923cd40238f050046561462e8f4701163bec19a80990fca0864017809f1e5e01342e2894c809b011c7828219005e007c78f80491e6a008c03381e1190a098c7218143009a014a04fc5d9047502660248f35004a33ec21c843d1e5e3d047f1875d086d022e1918edb13c62024418811500923cd40238f052b0a085c15889b92532390c79e843908c63cba01dc43b0e05007e0238edb0e66007c04c802300ce0c8c1958efb03be00ec14783291e4d00ee033832300460cac77d81df003e011c3998f0504363b6c08b80491e6a5614721827f065220547938283005e033c68e8d2908723d1cafe8f2e803f022c76d80491e6a137c7a084e31e8a16540238733003e26a4243803b06461384272811706d2008c0338cf519f256141958329065a0c9477d8f271b124e0c0ef88bf10de0a0c1478593135600bc28b84232551022e00f8edb008e1ccc782821b022e027c4318374803f041c045803b1db6012479a84df1e820da402380250e92147c1b187010ef20cac00f8efb1fc63cba083c08b00760c8c76d80491e6a137c7a084d506d2019401185270e92342400f8f2f2bfa55f204fc0491e6a3cf421d80470e663b6c2718f4509be3d04782821b022e56144dc92991de216644d4848d133900ee0238edb19aa3c1200fcf3d008e0da41ae8edb00923cd42718f451e0a086c08b801f0076218c4dc81711de1007e0248f351e7a10ec76d8369008e0d8c18787331e0a086c08b801f004a561408383271df64a6c04f8e1b097a0a14721410780923cd41f9843b0e2a1c040238f0504363b6c08b806719f65614793832b1df6103c73385c5097a4f6c3f2408b86d2011c3a483630e021de40248f351db6137c7a084d509c63d142ca80471e0a022c78f811704361ccc0838f2f08720fcc204811b1105041e0328527008e3c1476d8419021a202c432803b06460cac9c18efa8133522413f408b89be014e3ba8f40809b10f410c802f1db6137c76d80f1028a15f4ac54043865e278a020d34d086900be020904f005e010c1348ff480870104827804d1d22010c6218938809b013426a802f22c63e6c26f915727c64534021887d085e0fc43cf404d809a2064454802f22c601048278f9b022a014c7fa8b9f22be118c8a684430b1a143a029c02f0131013647a8f9a8087204404591431f36010c1a890f3009a209401791630082413c08a80531e3236f4ae082c3059210048af80d50321010e01791630082413c7cd811500a63c640218135021d022e01791631f36014c78c8041209e05cc0bc8ff50246459a026c041209e3a440668825009900be0458041209e1b140458041209e3e6c08a80531e3200bc702812b2252041c8a1803710222014a65410780a63c64020904f02f20712045cf9b00a63c6401782cb1b7a041c8af8e05025644a408480372bba450c1a790f3058e022c47a817922ae138c8b3408b81be25cc339808a82133e6c07891290082413c408880f100a208caef913902120334748815729aa3fd2084cf9b008254dc82741079f3603c4020904f01aa580207fcc43198902e6191880f13660e1a04cc041013101ce02c852680a73e6c0d48041209e031cc5c404d831201042374043822a5262020cf9b0086459c0b89143009a43cc1a88c9b1f36010c8b3816f02d63fd40b8914300820134879805322c604a478c82ad059a01f401782cb2bf2370405c80c3097a3a44516915f22ae12942128c5510ce259a029c3511e320ab426a811909be1e5c8ab8817102a20f440095f900aa20cc0fc404d808e00bc66340418086459c7cd816b1fea03d4020804d22c501067cd804322ce05ac7fa8171228605bc78c802f02520104074812d21e60ab41a8805310060432020c02f01fe010c8b3816f22be12f47cd8f1922ae010421d8420808700bc0219163025201cc78c804516f101ce7cd802f00e6138c8ab80ff8092331a039c02f198e01cc7cd8ff50092455c23e80ff102a23d207fc80110fe59b428d80ff0a4a3a42039c1671e3201cc8af8479097a05a48a1804322c604a47cd802f022603c480a9157009228b462a8e912cda1ffc40388130f42042489483492d0e2dca039c1692286059c78c804322c604a42a68f9b005e03a4516812d00ea455c87982cd09c60ab41a8895f1dce253a021cf9b09ba010c7fa80f5009b18ac152881080873e6c283854d02ce05a478c804300aa) (q (ReplayFast.packedGroup 6 0x106c2ac91d321c217243a8418993d6008c03387a303c205e46a7897482f324c40df889721c105064e8804b004206ec0c88049008a007c0c489f7008a0124016814102f2279c245804923ba011400f806300ce15e41f68011060200bc64191ee837727dc0dd8011246d06ee024856d2c1d06ae1e183bc832306441e786fd025906464fe83cf0e860f1a09fc2db005d00864e88021027e012c0c881bb305a27f20c8c049009604fc022801f031205e415689568283011400f80490281008609f804b00410506c248fca8043064484d8179008a007c0248189055a00b401081992f6204ec4ab869d03761b5430289b714060f4c4ed899719be05044f840218af6255c09e80212cea275a0c8c045009200b42b78045009200b42ba8e5b13cd06268df8477236d04fe02481c1009604fcbb983ed13a205e44f8899703e2255a09fc13f140505e6022801f0092011c8878477222d04fe0258049008a04fc01693cf143e020c5098547140e4d1c507413f8f4e012c9e7813f1482020c096413f81060622096c9e70a8e2784c1e89d6809704fc096804b032215d40bc89d6832315ec06cc99313ad012e09685770f9204b43dc80d9027e019403381ab00960d241c3819114ee151c53341918f2a001c172404b825a04fc06c87b90f9215e40d587670f66627c0318191143a26745078a1b14161994a89804b08ce16dc39e84a912ee26044dd4191825a04fc06c87b90f9215e40d587670f66627c02481c514ca291c0c88425116e3f120e2d89f038a151c53a41c593b616dc031873d0952151c53b89a90cca544c0258467130a26044e141ab9b62265c0238ca913a207cc0c8ca5f0916299a0c6c4b11b1d03660c680d913ee1f140c841938e4250020c8c12d0e42153403180670cfa353cb3189af28020eb418189d1136e280c3448931008e0114bd78975132e0c24123895707ce0b3206cc18d027e04b42a68a8b14f20644c4f8a870aee29ac0c98579143e295c227873d01b218143038a4126562a0a0c9c48b143d064609f87d4831b04fc09687cf0f9229040c4c99302f360f42bd414585a2365209fc12d027e05143e887d313ee27f40bc86050c0e27ac99589d682f31534998891b267606244f089d71326276c66f81788313159c4e8890b13b505160968571140504fe4f8812d313e1534024804714061f443e9818d0e8a27f44fb86030c02199432886050c361dc44f5871b027e265c6d88363079e0c3c18b8c4d06dd04fe4ab873b07ae24549f88d94825b05143e589d1028a01240968191027e15540c484fd2ede291a0c4c1910aaa52d40e28188827f05140968191032606ac245813f038b00442b989e0827f01248ec80451e7204fc27e8d170232137c52397fb027a40320d5ca671af628f20c9c7c902890646bb78a5e825b04b42a889e6825b0514c4f812d009201144f381ab038a345c0fc848b000247643b78a39032606420fcd4b50092294c3a696251479071609681450356012428384fd13b506ae4f38045009204fc26a81ab091600444c591d88357279c2a394b5151505160968145038a06ac0f9c54713cd06ae02481ab2c1e276a0d5c14513a2280c2ad844f008a06aa0e2ca4113a22a3c0e281f31326295a0f9ca79151e157c2278049259e12a448b88ad0a6604bcaaf83cf0faa005c0e08a86838b157c22780450286295c0d5d2cf0952245c45681992fc614ca0a2c145132626245154145828a07140d5934714bd07165f981a9145505160a296f7145505162be89d1008a01249a38a6f105e291c09f92cf0e72246c48c933b113605140228049027e291c0238d170eb21dbc3b98601032229940c992ad09ce46042558344835727840d4c04503325fe20bcc0232f56281c48b80070fba25dc90d8da717b224cc4dd83ad015a094c2358419294904b609681788327011c02285eb1e0611dc8894191809201148f28f4308ee47c20c6c7450d510626529857314cd05e63e28a02825b1f444eb867f13a2056c4f385590f9e24c44f3802300ce077c0328063008e011418189f7025a122c6ca82db059a07cc1f3838682b70f24b46414589be162c8ec412d8092011409691528287144c9cc41418092011c34c9684826b1a24bf7412d9e2a11dc8ad412385f652b4017411b8276489a08bc1b904e504563938a81073d043e17d802e8213001c5de40938126043a083c6071595024e08389fd293a15f41d6813d08a61a04056940701260424522410f821e13ba083c10707623134a4e83ad08a61a040569407022a2f24084813d14890456a4e8c4d075a1a9c049810f875a06642ed41098d8229b2083c0b9040a2d2205ccb530336151c277409f8492121204cc66f0681024ea0380ad20a6407c0a085e4811714b41ca40538d0a122cb8192f08087145400840398146024a00fc0431e4e007c78f8edb00ca019c0298e43007205547788201022603c494696830172208a01ccedb1dbe014c72180491e6a011c782808b022603cc7a2817100723ca2045cedf00a6390c00f8f1f1db601940338ef1040204546958189069220941c388050646278a029c0431e4e007c78f80491e6a011c7828edb0046561435b81591df63bc4089821713323cbc2318f3d1b6a00ea021c0530132010c1d980ad1261010e0218ef100a63b6c045832313c6202c439815300923cd40318067076e) (ReplayFast.packedGroup 6 0x10b469680f51bba0f5c0808803101a22d42118de50b021522216c42d1a1e03c41eb83c102ce3382222c1671a5910b60a98cbc8817102c6ee410b81960fec6e98d0f007e0f5c2dd85b90fb2110c4088477021610862168dd688170fec6e98d0f08161082221c5bb0b724e4a210cd0f088e23d440c88a90b16108221cc3fb1ba6343c205c4d509be10521fdc3fb1bc216d42dc844308151036b0f94c908710fee20683fb1b7d10362218d0f0b7216d4206894d116e58242228dd706920d3c26a8de909f23612214c5b90b6e11dc2144443910a203468783d7299510161128227080910e626f849a8847343c01f85bb0b7205ac0b78d2d19c203d4211442d89aa4f8a215c0e50091108e03e87d688430f5c2854415a7c6375a205c443081910166df87751bd108b6116812c87f71dcc6f743f3887e10aa1ebc1131a1d0a66343868917d9075e3578177079502ae142824f0d022d6c14c80ab03ae01221e4c75306360e7a1e3c41913210ef69ef92950a010b5e350820923fe51c416b842d017e07ea1dbd2c1137e1ea21cac5190b510b5626080328293052416a4393826a0de44744391815a5f7c1a3838686db04ec1b6438785de093cbce43798f12113c34841238faa048a179c24913f1011e0238f370b1e3baa12cc18502fe036c060413f87865a3409f876b17f104fe0c9813f135a2fd20f9c6a705f600bc0d5cacf154904fe0d58bfd154a1a9c3e282f305f604fc57841ab97e206ac2a981f312364bfcc218b8b26262fba0f9c1ab17e207cc552860717ee1d1434386630b6a1e34464867d04b22bc412189c117b9096612c892507c21a84a97806307410dd639083c32cc507ce2a9866330ea23b447488bb24124c7cc2998430e6a0f3c1ba81f317dd0dd65529463168906ae0d58bf2857f122c39b8559158d07f6254855d057d072e0fe81ca86c307ec21b435d84a25b8a007c37903ae003a1a2c1b9068e212cb5341438e4e0c440a1884e868307043a2861d0e4e22943bc84f1142e053c1c28a2c8677312c19298ba83a307440574335888e112c8ed432d8d2a617a186c3af01dd04561868390803f007c08a40af803e02ba0c0c01f0301054600f81508657007c3894329803e178216ac01f05a9005600f8014864f007c5304325803e258a181c01f18f10c0600f859685ef007c28e41d3803e074a048c01f01210bc600f892c85cb007c3f5421f803e087a168c01f0c690b3600f867a8597007c24a42c7803e14f2162c01f0c6d0b0e00f860a856b007c27642b1803e1e62152c01f05e10a7e00f82b481db007c0764287803e0bda142c01f11c109fe00f885c84e7007cb5e4271803e21d2134c01f0fe1099e00f840484a7007c6a5423b803e26d2052c01f0149007600f801c843b007c14f421b803e541a10cc01f1995085e00f8cc683a3007c0e84205803e32ea100c01f196d07ee00f8cb483f3007c65841f3803e32ba0f0c01f195902ce00f80b283bf007c63741dd803e318a0ecc01f1769071600f8ab88377007c54641a9803e07720c8c01f14fd063600f862e8313007c53e414b803e052a0bcc01f14e1056e00f8a5c828b007c3af4143803e29620a0c01f14a904b600f8a4c81b3007c47740bb803e292203ac01f1489019e00f8a4280cb007c51f4063803e28ea025c01f146d00ce00f80328093007c03a40478b1a162c77440458ec61bea012cf670b223f4a011c687098900867c4910f09be446a00fc9d70042018c02280210046009400f838913fa27dc33286870322001c4ba8c4d1b2e01244cb89db0eaa144c0c6401f8e4a264c010851f008a008c012801f090e019403389fd136e27dc4ed86650d0e0644003873912ea012402393cb241e1c2418b83cf070e4b0c3be954b1235012639c93ed0dbe0f3c2a6955e808b00843e892e6805b135c26c4023805a008c09689fc8047275c011854d004a04bc0ad867f12ea24c4022813b136d01160248309075e0914917839712ae4cfc48f9331269627c48ff89968047275c01689e7009627f4012812f00460114033815b0cfe25d449881df268e27842a9968d139e0eb41e1815713d626dc0df922f1cf2076477b404b8a8e27849a389d6805b04bc012801f0096275c0a189db0176278424e802d13ed02ee0d4804b81b25a444fe854d0096018c4fb8665004a1a1c4ba871d13b61ce436f813b1899018e24e801e8097007c025849d13ed012e00389d6805b0a2422789d0804b280c01287cb0f9200b2023c3b5126100b603184a5003d00960108a03016206ea010c12d13fa007c03198450949007e025802113ee008c0a0801f13ae001c20c93fd139d007e4fb8063008e00940228067003e25d4003841b08d624f4b6a80ad06060514017401f93d60c8c9c1801f009201144e8802d00c6011c0338681015a4fc405d92b529b61594c1d95d10601007e022801f009224c40df90d921c211dc4e841418282280c025802113ee05e40c493d313f906264f3802113ee06442a3818913c1064638e89d7000e25d20c4c04b004205044fb866513ce280c3438787008a007c0318049008e019ca038303126200bc6ca82cd13a2225c1e785591c3e4774980836f08f6246c13388da82f3279c0c489fd02f2151ca0389e082f327ac33189e700c6011c0118025008a019c18181e1005e05e46ca8975059a001c4e88897079e))))) (q (q (q (ReplayFast.packedGroup 6 0x305c122878b0cd616d4390841107af2fb414c83d6893709143c5866b0b6a1c8409e84b3053259d420897ba892f19c4556449587a6584490b88c0891b12c420843d7889e1fb219ac5f52dfe0cd2198c33106d21be41eb929700c619f4238441191761042213c5b5123223e421344858c9a2f0223ec7550c5911ee16d8aec88f3113c30943158d120de418a447585f62c2c017446f8dda22ac29940238e7215840114469827200e605f803888cf157c1b54465b0a257dc6ab401b8d46510400d41a78066056c0d3445f80fa24ea195c7470655116e2898010888b09cc609435d800e2cf2139c0071691003e1e2800f2de21a0405681c506ba09ca221cb7b18710a060af815d0502132a21dc65303ce57fc14d43538d161a2456e41ab83562fe2140c45f05010b26164835286d70dac48d933088730ebc01d97e6885b54a413a4429ad4202ba211d21b155910869f880ad0ac91016580840508421564577442195ee10142108af30ac22bba210c40515de157ca4d8af4880b4c0457743558e4a16843a485a50ef9058635c86c30741038e20080e318960c441aa40e38622101409d83a91292038c0b0441f8c9e04fa205c40908162fac20ac54717c1102e2058bff0a8e3022205c40b186a151c60b440ba15a102c57a854715fd102e5148c2d0a8e3042204cb9118422bdc60d8be314523002118c57b0462426a200c311027610040728b68880b08e44b84401858a49ea119c23329150ff610c86dc82030404a3891ff04ae096c18d8b0e87f706a45fa43f98e2230321f8c6a700dd0f5e18c979a872302b41c843c1824e06721c8c13b02c50d5609d83a886a30d44624854f18810d462aa855118fd0d3e91c90f7117a07021a6c49f16dd0d2e20c8679261a52e423843458cd6140a19ad57105610c5647486b485e3114c178852327590b5e3a18a5085970f34a4e80548583107435542bd8d26109435542b38b1618f2158c42f0c0509de5e4835518650896380885e844317141a241b38e0206ca0f5c78b1281072e3c58d52833f5dc41c841758f260aca0b3c389187d040e05682b081db0c54076410187ce0b5a079c0bb12050356228952681a710f419a40cb84a2072a063c1bd0fc5031602582ca812f1c1c4f6407d8a46012202ec8b11241015602e8175006e08844de80f3006e46ac7d9822109be46744de84d500ba015c02a8113019603248d291390b3a43ec21a958b0d4e17a4a65955d2361017601b805d18e23ecc078811300fa599c833407d80ba15f403e919d006e46ac7d980f1022600fc6f880e921f619cc11084d50a124f8c217843524de465c1f8869908d24f5420483a100922214093880d22e2040c11282290646234c89c91b104ee170203ec03723563ecc26f822080bb088401b91ab1f6603c4089803f09aa137c8ce810110120174afd81ea80bb3ecc07881130202203445480372356017428840379f6601f48d780c71ffe00dc8d280f1022603148338101116e200c4048c61101e025c8b887a1069e4654880816d045a067c79340c79f6600dc8d2807d235e03148338169232a03c40898101116e20241a6809722e1031607880d50b12580203ecfb301e2044c03e80c502ce054c79383c11d4901f601b91a51ffe01f483380d51d2901f601b91a51ffe3ecc0788113020222dc4018c61103605bc0b88f27232a01f406383d119ad031e06595f8818b00dc8d28fb31ff6419a04bcfb3022600fc06c8775005e46c406b84490bb900de063815f018e3ffc7d98113006e46540b681711e4e46bc03e852b1a5e5fec8ce84d5012d00de074812900923ecc0898037002a050451882c5033a00bc88090c5187603147934037842a3ecc0899171006e0d34b3040c7818e135411040c7818e05ac83380d316ea3eca063d1af1f66031c8ce84e30441031e0638097812e00f2063cfb320ce160c063965a844358247d941eba7c6465a0bac0d320cd042e5608bec81a703548d280c79be2034c06680c722723a9479395c105820adc20040f382de3c9a062c16d02ce46547ff83510f2e5c942f9403d8b46372a01dcd0f01e200ec6f084390c5620447038d0e807700ec0858164807700ec67081751bae042c65e8d0f07ae059c696816f01e6379201dc5b90b76343c078803f021632f403c87d910221ff43eb81751bae00ec1eb80c511ea57746e0841f06920a8c01e81eb1b0a54ac6b684050442368c00a8dbe818b343c078803f021632f403c80c5088505d60858cbd1a1e03c41fd8dd3007e16ec2dc83f9085e13540ba8ce100f231f20bac2bd07f6374c1fc810b197a59046f2842f09aa05d215ec10b197a00ec1fd8dd31956033406780c51a92368c670845b00be062eb01849682eb343c1eb88f507fa20445028c431a9259ec222410b80760fec2318dd2807737742118d4901aa0fec6e98d0f07ae16e401d8de50b1203c40c58823110e203c2b484212b5900ee08581750075042e68780f1084635246708ddd07f6374c1eb85f11046221c40795ad09aa105421d8428807737746878d2d01ea00ec670807d021500ee2118d491a1e34b46ee80d507f6374c216807b197a163c66d961309aa10546ee84231a920f5c06a840b1bc2343c01f803b042a10142d58da32b8204ac15e82bb069510b668780f5007e16ec2dc87d9104a108c6a48d0f1bba03543cd44239a1e) (q (ReplayFast.packedGroup 6 0x2deb4896f718190256011824b2d2204c405b809503de306c0fa8dad180107d6b4881931556611460e8667048a15741b58be283df5a440c98aab308a30744f283231b5a300439c855d061a2bdc350887107e6306204ac0b7308a04c4011824b0326154c04a8ab10d0e07bc557832d1236246444981f50c2e1074aa38aa283eb064c553931d0e7212a424b41ef8262064c05b9845012a2ac42a9802304961cdc998891b12324cec0f78aa7095219c4556932b134a2a8a0f7c1930c2e10740f784a30c0e2ab204ac131016e611412581f5012a30ac6d69845180e2fa422782b3057902560fa8023075e09140988553016e6114184878b0496064c1918dad180e1ce425480ef15fa1a844388c250b6a1c7c0df896b041e27643f78841080e2e5c42a827507ce025419841f5804602dc098824b03ea36b498e83090aa60ebc12397cf308a4f3c15f8397049a10b215fcb9315f20936732969d0ede071a0fac1f5004604c43338553016e092c4f78dad0822246c05a88c918462f9cc01932a83eb04c401185530d0e199c12280b7308a5a442db849d06d64cc448d97e7089a0d2c5f240b783262a94b48852901ee611409880230612064c19183af03ea09145fa8bf917ba199c1b580b683eb0ebc12283090b6a19ac9e784b1092a091c0fa8bf917ee27545c58af1016a0404c218bee83eb5a4460d8b9117c6307457b844f240204046004131b08a064c55a80231866093461485b50cce0ebc1228a0106121e2c5f6829907ae113c45d8857009e2124a3181f505c20b8c098860d1f8109365fe81ef17fa5a446198c210a52302c6f3931d26562fb46178605091611e20f7d23d0e420164a0c413f82821f9a011c023179a0f0c20f8bfc80475a44011813f183226b45e1413f804609344d68023049a2ef4c22931d097a2f1a011c13f03de008c388930b091a2e3a011c1ef03262a7c5e0848d00462e120f7d69107f22f0a09fc24b2d2214a407b969109561c840c98323027e0afc1d681ee857f04fc1ab8bbd308a2f2424e8bc70e3e1e1c3908375057e0c1c39d83bc86eb0dd448d98431b5a2efa1bac1bf0b5e210ca3187df0c0a3994576413f8a5204fa1abc529032604fc54f424b8326092c1ab8375153d0d5e1e383a30496109c9858357308a2f221abc3c70746092c213930b2d220d5c2a6824d00462f043c387210d0e12745e384c515da090c16d9663075a013c2278bba80474c2c3359791027a61145df8bbb179211942458bc700465aa423d448d86ea1cec3c38bc1279e5e44c1f87cf177e129c5e48e2f3085109e2a6824d057e1cec183871f0f0e1c849e783750f9e2ef45e483bd884e4bfa15fc375170909361ba8bc484970e8c1e3854d0e425a441849663075a091c1258495049a14a415f83bd15f22e4c2628c22877b1c84b31824d0a525a442bd80590e8e0f1c1d1824b057e15341d693cf092a091418482470f9e1e1c2da866b077a126c2628b9717121a1c227848d1715126e33585b50f0e2bbc349844f15e2123624687ec877b0ef45fb442d95e62bf44aa83f3816a5eaa1cbcb97132a36a45c642bf8a9a4f3c12287cf2662246c99d953d016a3094333836b17c909362a683c70e42598c1d6824b092a0914184824707460934998891b122e4cec90a953d072e02d40978c0f264e4884a8484a517c909362a683c70e42598c1d6824b092a0c24123867d0746064c191969107e65e44c1e983f006a1c5438384bf098200cc216824d057d10b657c89c718450fceb488c11171e131457a42bf97fe2bcc5c6870b1809093638f85b5048a0c243c384d50e7215ecc1f8453094e1fbc107883f0859092e0c9849b03264f3c3e78ab107462ab433183c706ae092c30382bf1545092e29483c72d22064c9e787cf15621a1c1d18aad0cc60c243909663075a15341238a91125e0d5c3c38aaf065a246c48c89171126232490a84c515361cec953899f0c7e093412584ad095e12a43ec8aa31112122c23f83f32ff91316080857a865b610c9a5832d154e2a6c0808a90893b1cdc6ab937d263d04760df866b10da21ac4218857273a618c0fa811d11190d5e2a681932d2227945558c1906ea2f0c05a849d18360d5c30c8c1d3082300224ed69103262aac4f2897c87475a4424e83a309570dd45e143a38646064c25583a3093a13144d68bc6898b611424e83c7135a12f65dd8193153e2f2433382bf0c0a4cac5de44ab893a19dc1e381932d2215ec388813d308a2f0c5e48a9f177e2eec33398430916246c01188c905b65ff4576860512964f8c4268bc71b8e1134b3a8bbc893b5a4424e85290af6064c25e84ab0a2a2a92255c1930e421d5c55243a38e8e1c843c6861b09564afc1d184f1035e1fa44a944bd893a0c241e3819306460ebc25e899b0a9a02de1238bf7016e2bc225ec72119de091433b854d305a12c63e78bf917ba199c1b5449d893a5e446798bf0893b0c241e3854d0e425a44b3183ad048e127424a857b0e420c8c0c996ff307a60fc217870709562f741e3854d094a2fda255c61b0c0255c495f44a5a66224645c58bef15e20f9c04b449d8326126e554983d15491046c21933118090f1e5fe83c7307a305a1e3c4112d222ff4390852908320f1c9ef857a88232ff41ba9691308a30cc0c98ab518522f3424d8411096215ea208c193156a61146198bcd0936) (ReplayFast.packedGroup 6 0xe8418d84a9112238e4243837281c70eec0714095827a02521ffc99b085d0e760e087250a2a48a21a8c0e728a10cde3be80270eed0806be28200827f1c8c311813e840f1d1cb9e830f06fa14045d7970b040d06364178011296a063216acac90cb20ed46f382748377379c222418d86a2324c4958c86808f1d24023417b821e11d40a5c547127d043e1ea810e811f06f4c2c959b085500763399417003a1c3c07680a30d7a023c0b141278d1216bc46485cd0d625c3c0dc848705b21082065c681015a11c4235806301960712083c13b02f902ce095804880cb2dac0834027adee009c0ec8027029601943e4837d024e0fbc2ba80b2824f049c0a580650f9215d409e83ff02f602ccae0406582960f1c3ad81270aee04f403283fe8297049c0138383070a1dcc2b581c50b51007e3c882d5003d049e01380338706085a013c0270066125c38a818d073a0f7419b812702e2052c0dd4337804e00cc24b818d07ba2dcc09e87152d660efcb7284b90f2212cc3b9839d079e06940ae9357066e595c2a0856b078e0704201941d08b20cc424e89072412101224ecadf24362a4a24dc785286111662ea8408866f116429a8336892f00cc3c880270b420e6c205c13d0221005e00b840a8247005c091448d802e63fa049c017012502e600b80b888f7005c415428d802e0a3207ec01701f911e600b8d7088ef005c54c4167802e059a232c017104d016e00b805a88af005c3564447802e5272222c01709dd110e00b8ca680c3005c0304431802e3aca216c0171729109e00b8b6c883f005c5eb4411802e3b2a206c0171639086e00b821a87f3005cb4043f7802e5ef21f9c0172fb90f5e00b8a9487ab005c9db43cd802e314a1e3c0170fa90f0e00b8c26877b005c55943af802e2eda1d1c01717310e8600b8bac872f005c5904375802e2ca21b5c01715fd0d7e00b8ae886b7005c5e94357802e2d0219ac01719010cc600b8b18865b005c5bb4321802e30b218dc01717410c3600b8bca860f005c59342fd802e2faa171c01716190b8600b8bda8597005c5dc42bf802e30d215ec01718610ade00b83cc8567005c5c14281802e2e0213dc01716a5095e00b8abc84a3005c56c41b5802e2dfa0d6c01717f5029e00b8bd4806760fcb7b8017097e009c1e684c106521c543ad8791027a1dc42bb856b0a6a1f5420184f70b9656ac34c803302ba06b40b883c11a2a0d9a019c329051e029c0508033036e0504a0e41b1819e311a0d6c5cb2f39052e0ce9671036d044605d825d043e0eac22b845901e70c7c0194065922205f2013c13d004e556c2bb80170faa167c0af4027804e0194042c37f042d019601387732f261f243e982a0804f02143e987c90ee61dc40138065028e1b6407940c78892112c38c406596e61afc11c85c301b204440324027810a1e443ad87670ee2009c07d80c701b2057a063c4c10db2150a013c0270b4e031a088c5390a765b6415040c7802e009c04980850f921e443b9877107de127c8c69193231e111c063912b01ae089c08883210b423eac01f81190a621a9c5d2935721fe0fdc8c54111a32646345b98031005214c434c80c1283a10c479090ff0886462c23b8b08818f009c3c886bf0d92114c1d0402796e602143b887bd0472009c063825111f9009e00b80850ee21ef49e3811101b2197432980930f921e443ad87670ee603ec26085a102960fbc24f8027231a463c7fe906104c609ec2c895b31d3d052e32e864b0a1a0adc0bd40c784722dcc3c883210b4212fc194803304b60be2042c13d03121af43638453050206d43b3879102960e8436987c90ee61dc4c1f84b3098212fc04281ad0362095cb3c842f07de127c8c49193231e3eac87f8ffd231617ac07a840c810b0ca401987e904b60214036967907de127c06341b5802e0624049414b85021b1c3c886bd08a60e843b38545036a4b4497a8c9702950a063b99793028203a43e987c90ee60a8213fc37d078a516a13ac017183d093600b8c1481970c64065424b82522dc2123c0170c8d080e34e8219054a1b5a0fac749272a086402340b38d3a19cc059857a83df005c16541dd802e3022059c13d0165064e39783348047012c00f4017802e353c0118b4713362d120adc3e725e6080c0ad8139017e5e1a08dc13b03b9022e31f808a802f07d401180171a9e2d1200bc023048e005c22292071691005e00b811b03de1f14973411b800e4c0c90387c51865005e6a780231686005c1e7819302362cf20c9c0231686005c0c98a97048a0f4c1ea8b2b15b6008c0c98a9716861ce42a7872b09aa19f4c278917049a199cc22824a849b008c5a18693089e1e240c9836b11be2d3c2da90af1699005e349844f0046064c54b87390f121cac00b97cb169e246c48b92152cc60eb41e1931d167a2d34379824530a9011e0a08d08808b011417e80468497008c5a84247b07a353c0118b44841f60f45fc41f59a9e5a440118b4a83df008c5aa41cf97762bbc1e88b888263195460b40b78a0e162c1e5816d237502d66698280812b161c18d831904fd008e320824b012a008cb7b8c1680470254125819300465bdc5544023849604c49a3824b0046025405b83af026236b4c2281930646277c5ff8c130e725f3cc21882d171e02d457a8749181e0f9c2fa8419139e073c1ad835e8263092c04a96f717e1))) (q (ReplayFast.packedGroup 6 0x10402b9457236e00fc02b803d2eee1d0c3df87ad21364d3437e804100be00bc1a8901f210616448ee405f8e860a9c02f910f03de06ac23a92bb07b5015e3a187bf0ca6015cb5c874314e64d34bbb84350022141c012803f007a50dc2a687ad21361bf403b8be9084a01e488740578e8629cc9a69777086a00442838025007e00f4a1b854d0f5a426c37e807100ee015c03cc1f10596151c5d540718e8629ccbbb8011007e426c02d8743007a1efc3d6909b269a1bf43c78071061e35f41be8f591a9a076c314407183de194432180ad0b7e24a4bda8979063201c203bd549283a20ec1084057a212443c21281ce804b4d3484d9777004a00446154025807e1d0c3d6909b0dfa01dc3928777004a01e40174025809a01dc01094570e861c943bb803f007a1eb43df9437269a015c15382ab00f6021426f8edb1f1205bcc648025005253a2042c6431e82446cae081e70876338c871826d155d01ee3a187ad0f7e4d3402f83a103dd00863a1803f007a1eb484d934d0dfa286402b807b005e0a9c010407b8e4a1ddc03cd58b06a216ca03bd34d17ed00fe37e934d007e306a02fc643054e0aac8878f352b8210ea026d777008100febbb934d086a1bf45f18743009a4d34a1b854d007e017c39e803d0f5a109448588d5113e24ec25384eb116e0d240f88a19221d017e37e8bf2809b00fcbbb94370a9a426c37e85070022314471c84a90aee324a01fc03d2eee1d0c3df909b269a1bf4302803f084a10d48db804d00be34245f9405f80221e3c3a184350c861db40958bf300be443c6ef81e7086e179c86c8c67239d017e15382ad005e037479a404d8c0a1d0c3bb872517e500fe3028c510022181c16b8c4e807b5ddc01e80110e861bf401f87ad0f7e190c3288307269a2c94582804d1216233c46394370d06199495888ed0d62121c02f8b2321360d2c2bb806080bf1c6cb698f3e809b181430382d7164500febbb803d00221d0c3df8683286e15343d6934d007e2bb4026805f00ee0164302860705ae1ddc3928b1480ef122c1ba8ae707622c5c5b28e7a80bf01343a187ad2eee00f400894370a9a4d3439387770c0a2bec02cc48b0c2618c4485404d8e861eb4026943680af470c8db404d85c6151c2bb8b02807f00f43a187ad081600fc2458b030a8e0b8a01fc40b2eee00f40088743286e15343d6934d007e01342a38b02809b013430287770e4a30da026c33311da4ac42a382de807f0dd41718397089e0cc45b28612807b1d0c3d6909b15f900de18783710eaa4bcc0ad822f06f6060c28280bd145900ce13d83bd037e0f0a00ac19b0a8e2d2a005c19906d204a401b803301d20c9400a80491462085411a87730eda1d840a082c500b200f402f86a70932426c036833b10ce4c6403c804d007e0eb40aa82b7108e0444172838907561344182840700162c1c02b857b2f2d015e32c88c318b5002e0058f8f1f763df403b8fb50bd6094456a854715a1002e078960902260434401880910361fdc005913b218e3a9c66090008017222c271800b00ae02148a090ed0bd61852005c00b1a5204cc03d8eaa810b1f0c067816f1d5100feb5f849f088e2b4c8c98fab1d3e44ac01f84db2315013601e815902a6118c42383a7093e111c7d5918926ea462c0788113009901e63b98033002a017c19d80e90252012411a959b02b25e7202fc05f00650166019805f006e1dccbbb803300b213540748141058a04a402487610eda08d4518801509320cec047807909765afc531407982921202019c085025200dc3b980b300b201e406c86dd006600bc3f9819d01c205c405681ee82e34d44b9881aa81c300bc0de81ef03f25cc40bd40c988f20c32059c77300f202cc36e80e7032102ce0648dcb01661dcc06c802f006e04a40cb8007042e28c411a8421085a07bcb9885f902b24ad2059c0b30193372c993816b268d02ce15e81ed18390226603842517d101e611e8197016500de0cb80e10ee600dc02c815902da04a40b88155009208e411a8a17005e59340c68f451fba0224763807901923f52070c03301c106c61d98ab081c31dcc07081b101ce00ba0d8c77301c204a40a093c7005d03860cb82d902da04a40b8876101c209ac04981b106920fac1ac81bb1e8a3f7488e811312dd06c61e09671036109ae1d6839107ba0f94b6f83c12ce20b547ee911d21ca09ac59f40e182e204a43b08775075a05b426a82f71462050411a81b107ca5b7c07b80e083630eb422395170f3a0a52070c0d902da561401791f91e8a03840a083c1065d038611380e901c247cc7638fdd089201e4137811303610cbe7ee90e5065e1f1a240c447090205b4bed83ee89034c6424f96091f5500fe01f8faa85f7091417d42f9829e0be222cc19902760eec0af442b9c5a2ab2201c723066e1dec31183c687bf001c0f743d195c22b8c2a3835e817302e45a4433595e651dc5c642f9942e0be2180cbcf27c650e20f5c5b50e3607aa17dc3d3311a4a9a132c2e908c60992109c74506021de2106c633122e0ec437793392431052e087847505f6052c01741158aa6155c19a40eb8de21bb490640d387a2120408a409f87621c74184809e80e301c4075820d0425006e00d8a6c818f31a406380d323d90ebe4738274874304ec1ef80690fea04441464373827651aa17fcc4b05fe0ce2165c2cb075e) (q (ReplayFast.packedGroup 6 0xfb41f5828b021e1edc00380210e860ef4053816f048e0dac1d182450cce0abc069832085175dbc00381c905150a7634080ad053a5faa16bc7390aba1c744a342d5982e2f046cb8b8e806f5f6c01b42d1970e00da033c067006d0086353802080af1a9c02b40418d4e0102166c36d006d006e353801a827f04fc01b426584ca00da165c39d006d007600e8036821f1a9c08742c78d4e622a0fac1f5006d0b0e17480368407080c01b418b831600da118c231006d0af6c23803682c3058401b42ab8d4e0d2a153c34f006d0a963538c90853f0ff401b4083810600da14ac339006d048e353812285230d0401b419f833e00da143c387006d006600c803684ef1a9c30c40b1816200da002c005006d082e105803684df31ac01b407180e200da136c6a70a5d09ae35389cc83a7074c01b425f91b200da128c7db006d08f63538464846f0a4401b422f8b7a00da10fc2d1006d086e9ac803684330b1c01b4211858600da04cc099006d083e2488036840f0a9401b4205853e00da0e1c1c3006d03b6076803684030a1c01b405f80be00da0fcd669006d07c64b4803683db5f3401b406d80da00da0f3c59b006d0786c5d803683b7086c01b41d5843200da0e0c1c1006d073ec078036837f081401b41bb8d4e5ed20d9d7df006d06c60f0803683575dac01b41a5aee200da0c9c531006d0646a5a8036831f54b401b41838d4e407a0bdc6a728f105c69bd803682df1a9c1ea41658d4e49e20adc5df006d054e84d80368297234401b414990ce00da0a3d35b006d0506311803682671a9c1e341138c3a00da088c7c9006d04163e9803681ff1b3c01b40f38d9a00da078c6c9006d03a635f803681cb1ae401b40e38d3a00da070c69b006d037634c803681ab19d401b40bd8ce600da05cc627006d02ce35386a4813b0bbc01b40978da600da049c4a1006d023e17a803680d31b5401b40618dba00da029c05306d604ec030405380a6020c57b4067ad42213c071819705fd01862a38af5264e2bc2029c0532e9a014c030840b15e901860108b01006e0dac56d813b00a6483c548921b120e4824bd58af326262bac39d984f15dd014e0108037079e0dac20289170fba014c56d921b015e2a42029c00715e100fe18e80f2804306940348021006e0f8c01f8009051a04ec01c806728e90086010803700c2010c0e383e502920efc01b802100c2010c0e383e5029210b4577836b15ee0eec029403faad6008401b813b2dc20e9c1d2865304be1c0418f81a100220b345784021806e00fc16d80210f960a8c0d2975b127e3fe41ea403f807e0f940d2803700421f2cbae975b027609740478b4b15565a6c14689cf1831023e20a80538cca04d447587dd0a8e2aa490d8b48807f00843e58037034a0f94bae975b04ea0bf412683bd0486199c029839307f20c842da81ad09aa00fc1e1402187ca0082044c515040d01c63c78070810b024c05c407b8e1206ca03cc4b501a901c6339849280df1e1c0c7405f8ce6122202dc67903aa080201ec7dd0f0a2854211403797d22fe4038805b007a604402f8571186601bc01b405f80e200f40cc805b156260442be807900be156c6034079815a425476380cd01fe027202dc05b007a01be2148ab080b701c401e806f006e017c2af87cb00b6615c99881051856040413b405b806e15bc02f86930abe113c48d889303320e54243847f083a185c5fc403780be0af4349855f089e01e448b87dd00b62b1455081b1006e10aa03cc69300be4dcc603405b80b600dc5fc405b980e017c15e9373122e22b4aac812f2d5a0eb47168c24807b01c402d803d00df1f2c619403d80b600f40388afd301230ca02dc03d00de01e403d82bd0cda017c2af8693010a016c39c8c06810b0af4632898316c5016e15e866d0dbe0d1438e805a80f700f402f869300f201bc15e866d089e01c43c28bf9180e2bf428f9445283602145e484b5048a0bec3f68b9707ce025c517406f84c601c415e83ad036201dc57e928b179100f65fc8079180e01c403c807b00be14a4037803d057a19b42278739162202162da8037184901ee0378c3280f3266c5fc4077876a066a038c05f057a151c60e406f8a3e33b202fc20f1825016e01b8b7c80b304f4195405787420f1c0a5404d828e087a020d0fb125100de052841910d24cac01b85f5046e1064265807d015211ac87d816502ba04ec15b403f8e961a7c0c9403d959a323462f40378bea07549958237083219e464c84cb096e018c986847101ca0124290806e805b15bc0cc83e7006d009630d94392da225749f195712e2100860109777286e1bf4600857703ba151c5ff40218e8650dc2a6803f004a015c02d802100b21814303877705ae1c945fa4021aeee0084020805728ae016c012873d0b6e00f417e8b430cca00b44c0403d80420dcc5dd402180ae009401e87430f5a4d3450c8021009a07c488d84df1f1101360128021084a2e22010c0570e861eb49a68a1900b6009401f803d2eee50dc02f804d221e07c40108b9c80bf153402c86050c0e0b5c5c981f116bd016e02b87430f5a4d3402d8a19004a00f4bbb909b008200845f48425221e07c45d1405b80ae009401f97770e861efc3d6909b269a1bf4020805b00be02248f1405b8ca214a42a3805b021e1c94056834b2f6a63843bb405f804a5ddc84d80892eee) (ReplayFast.packedGroup 6 0xbf43448605000e09ec12684a9089e4cac1e1871f0c0e183c19087450efa1ddc09987a90512105c2be8919122e152c0978241071e2afc4b588b3061a0e8c182830b107202bcb5b83ab075207dc11e80332aaa05bc1ac909881a3141c28f983d04ea610c48c889b1236224c39c848b1d061a24302824d0d5613a4227932b087e120c1e1860f052d0336995931d0c0a0c8421884a281970444082824d182e0b340658bc100ba2d2416a81711822033407b9330819b093448b87dd243638b45548bf1014a303a065cc0d049a069432b80cb122e1f747168bf1031e303a065cc1701961954bf28be08197305c0b8837d18220dc46f39330818f09d419095310499019e075806681871c741d8878724360914336890f31321b7a05bc1c9016102763bd81610ef9026e4d181b281231f9c2bd408581c204443a1879c810335344b2407b8f1e1a8c22e407588a61a0403a4065815a1bd4598830280bb0ec40424055813a5f42015c74b0561000e001928f11720172001c0551f72400c07a8185000605fc06d8199032a00ac032807b01222fca032c1991f7203d48dd80651f72002c6e5807d116e08544508081049611248e2402b82fe065402a8fb9200603d40c280030056002c8ba807b2376471c3b791c5089208a4040c00b22ea3ee445b8fc11142035c116913e80f7002c8ba8fb91c0a043445b880911421fdc116822b227e432c2e3919102b23304754402b830a01547dc900301ea470405b817f033237e4015807b236900ae0c2842f086a0204015814904a20b2412c4091a3821c9403d84cf236901ee08c961f087a137ca394065a382046419f405582fe066402a405d9b5a0a3202ac05502fe061494780f701b65d5c0d095c10376038202ac17f030a036c02a983103221d0c48881ba80ab556c417404587f62a92018c46d021500be15b84472321006e88e91c7055a3d12004c0ad0012006c203846b10d2060a00dc01b075a06d4017860506ca09ea017c009005e015401882eb05da01f439281210eed00c600480550e4a02b4340817b008a00c40008779043a09b49f8846b2f8a11cc2288360808b00bc00482d900360eb405781b50c0a02449f8844d13960112018c1c7015e00240bd802f003601541d681b50e4a02b434082630efa1ddc11c826d01b204cc16381c50b525f14239842703f605dc032830306ce068c018402f8036002413c82d9075a06d4340802f13360d4c331805d0d6623ac3ee8e2d04f50176302860712a22d3a022c6630b6a0d94359835706be072c474403182f6034407380c3018e315c478827b0ed20d941118db6805f006c004827900861e3c14180550e4a029405682630d46117422a94b10f9600bc3be82a309960c0c9848461036e036415d8045169500be22a872502ca266c55d83028013002402a801b075a06d433180a5015a1a04017824f029a1a8414d81e3081e06e42198031142217fc302805d080e1da42e788bb11da01943c78473126e0aca032c6cb085d017605682dd0d960ac2017c00900aa006c1d681b50e4a02940568681005e10cc02e837708e20b74ab6860313e606bc27a93de80bb06e420380cc805f02bc39280ad023e1ca459884210dea104c32d832900960f2407d839f099a109c00085d7001601ec310823e8013015400d83ad015e1c9405280ad0012047c3948b310dea104c32d824f0652012c07d839f133613341cc84271d360044000849f07de002c02e847a8013015400d80af036a1c9405280ad0d02098c0dc843304fa0a9404d80d306ee11c423596a305ba113422a8451090e07ec1cf86cb096e0024000877d0702032c099802f07d20b3a017c353005e0f5c572806515cd00be1d68b3d05e60fca000c0010a3e04ca004c725153a1ddc0178009010215ec32c97d11e8a447415483d081a7101c00d81b9075a06d4066c76904f5026e05282a5003606e402a83ad036a1c9404d944b00861df45b983c122de132c2038769065a034c37b409b80aa029415280cd01361894090c19b02650336152893b01371c9428f8523026606743bc4055b07a066c9fa87470e8602bc099805505b21d143a4801b014a1d7404d849f07de0fd48e4409b8cb202940568681049e0a6c2bd843508660f645a740558e861d24383801b015e1c94131805502aa1334094800b0eb200bc1418285045a127c1f7809a80ab1d143a18749003602bc0da80ad04c60154099802f05064fd429187610eba0a1424f83ef24724424756917920ea47248678121019a1834ae440558a3e4fd200dc0af0036066c0998054820702b4081813702c5006e39280a5015a1d0c021801b053a06f42f282350ef9006ea0980ad01ce006c0b1816902d660c20dac0a51699015604280548213029c0f740eb87761002069c2810c0e06d2016c02d177a2ff45528e1d171500b6069802d01d62fc41238bbd17fa2a945f786870aba1ce49b9894712361b8cc3b97e681d715ac29f813d0a82130413540d3821219940038af1048e1e0c5fe40a7814e034c075810908b204cc00381f281d7034c1f0810881a7029c07580d3071204cc1ef81ac81d7034c05382bf055e091433380d30f160f3c34396f9049a0bf4227855f30ae1eac0758917075a22b40cc8533025e057a157c0d307790a2e0038aa481a7029c069810f800e2ff2069c3cf000e1a1c03f8aa4814f)))) (q (q (ReplayFast.packedGroup 6 0x305c343800900561994989940b2d6e015c5ff819b09e61ce438e8ac10dbd00262148007801e001c0568453027a5be4020815c800f003c00881ef000e01441ef81092df21b9a003c02b000e00441ef868700122a947078b8a800f00440038025002a0f7c5fe4015801e001c14c80150e0e60fa00ac007002a0044007802b280e5a8c0568537049e121c20383f1030629b4c3983ad078a06e45aa87691cf630a430282f10e4601cc3bb4025800e0054008800f024604f401280b300e90096b51983d2f2260fc0698d32802b5be40074011801e001cb7c8132801f001c00480010056305c00a8133001e0b54008400f800200ac3438be10cca00b45a4837d004a193457a807f0f062aa41d68905001d009601283e70302246c7ac8bff267607a410492ad182100b642d951115ea241c9048be1004b4b3c0c08bfe802b001c00080090056009401680150002305cc2992c30e722ffc28c80f6805b001c0008c17001200ac33283cf02621934016803326626104608810117fd00ce48b87dd2a22544c5a4402d8062060407b4025800e000460b8009004a04c43269457169207bc12780d117e100960008007182e00245f88001004a266c5ff4025800200ac39c92c3002b245c319801184e62fc2003c02b0cca0024bb78001002209cca88890f000e277c5f08689002a2aa41ef82b70f821f2c21c8c0f089a0aaa00ac8c90b5e00ac00082730e3a001c33280a5181e049c302860728961c940218c11181a088409a82d900c90046bb7802c80132ef4000983d1781000600080ab00222f0c0048bcd01b600040088bbc801300540158687015600040088bc3001219940128bbf0e721b7c5de83ad000e111cb568bbb025e1982012c0ab000200445e1856f1b5a2ef200ac00130ce0046008899b004a02bc01580150d0e0044055866513f64c4c5f98aa5171601dc39d98650dbd005600a80258236004200ac021015630840e88ab500562d5490d802101563084008890f0b5e2d540e88ab50f26146400a8c2917fa484436584071be500569aa8bfc80230084055802b0f0a0a640088bed1842113c0e88ab5002a2d5438e83b517fa009458098cf0486013c61481170be900960108011005614a40188bed015630840e88ab5002a2d5460584a9089e1e1490d890d120e22ac299812f28ee2e6c24d8abf185e30a43508024802b00840878011815600440038bef17ba2fcc22781d1051204bc053942a802302bc0088015033600ac010829926e6245c3ee891b09521ce4057878524362f645518aa5075a113c144812f29ee273c01e8aad15365e5418b9464802b02bc01580210a5200c414c8bdf154e2d1c227871d24360ed4061890f128e04bc375873b0d760cd2008c02b015630041d782d716950026015871d06ba2ef2000c02b0a8e00040758045002a0e2401586650d12113c0048263056e00ecbf3890f2a2200ca004c0f5008a0054000802b001202dc55580a5183200444798af68023000405b80a5183216d401586652eae01ec600845508a212a40088b910e822602008d75700221a8c3c7897f2eea07ec02583548013002454b40f5800214a401640eb816e2f8a055c547005501160008529000e00b605b828c802b00ac000838900ba001c2a380b717e500061c4802b008a000402e800717b900060008263002a0114015802d0cca1e0c577854717c6601cc418b89120e4824bd5818117bd0116015802d0002098c14c8665089e157c05580c3002a620c1b78947120e0e343758378802b00ac38d871d002a001c02240c381861b9437092d70a65030ec41894708de241a055c02b005a030c332800104c60e2429483ad00ba001c14680452de216d44fa80ab15e1030e2af844f115e243c48d984f30ae1bb437085330716620a016c389005a043c246402d97fa00ac2a38c2117da0004332800700120294392851f0e3a2f6461489d3121e16d409389f50c0a181c5808c2f07fe29ea000c02b005a2fb41c48ab50c1230a45fe83df08320004265402d871200ac01683b305160172016c02b0a8e0e24016813307be2fca016c02b05320e240758bdd005a2a94227855f01862d12075c02b0532151c1c48007002a0adc5ec803b120e4824bd580eb154e09dc6d640eb80562f6448392092f5648cc0cc8665048a01fca018379079e04bcb808bde81b7116c676406b981a01ac5ff40d180561994a8889072412243c464885b15ea1a1cba18c11266215346d680308067066c5a5402b835a035c0ee802b057e034413a98431236155c01940d38e8a0bc4391861b10de1eec3bb40d181a200ac15f80d703ba1a1c9b9891b01a606b4019c2fd267616bc06b81dd00560afc0038033019a09ec1e184110e3e518c09383bc81af266c0d6402b835a266c010976f049a010c00381dd01ae029420883c30b6a09ec676827509521c944e9830d0f160bf4344844f0ab600cc245861306421a7c015834700ca0b6418a86b5049223b41b58abf2d3a0e8a06bc0432ede093417e855b01ae33b413a40d7800e008422382b700760c341de82450cce09ecbb7824d05fa00cc245844f06f2184c462832128c64c741e140d38a9a1574b7b824c81a35be412640338c0a135401982bf00224cac1e186070642071c217976280670bf406887250c0a00cc19b87450642181c99583c280671c9439c87a70f0e) (q (ReplayFast.packedGroup 6 0x185c032809b06d5019670589430745018e000810500c3151c0064055801a151c02a405780020414065824d181e2d2460882b915ea19a4346873710b6382c5e08b8f0f2610a418b84f300d61b7c36597f480ab0f0c1de827b1226031a029c0390015012690d8ab6807f00041e294130206039c04780d9025a117c00e86e880670f3401f803280130e041bf8725042200240138773009202f4be289d303f615f40548473046e11f407380390795002605e800900d202a495a4051812a15346d6804280431214022401380260082027c0130121013600982d48097004c201404780260322022c013182d010e0098de68083004c23b403f8026059a01ec013054100ee00983ee8073004c2bd403380260b82018c013057d00b60098bfc8057516c1878a6908660d8a005c00b2dee0a32008c0130059002e000800d0e4a002c1dc8195032e4fd410c400badee000405e800d0a2a148c008818d0016024c00482030055002e0098523000217b40cb800b042e0a7c0048203011e3374016c3ef093e00ba015c013069900a60718054803302940cf400d8026006400082cd178600346108029155600ac1f381710366306c5f181e925d6288448b802d180100ae00980291556006400082cd1786308413a8b911b2e06945a540298026006400082cd1786003461082752f5201fa006c013005230346108275003200040158bc3001a05c460d8031155619b4122846717c500c60098031000200ac00683cf0052006400981b303fe070c0d5819f027e15ec10b80f8806300041e78019027204dc01881d3033d00c6009812f184200ac006800100322f0c1e983cf00520a8c55580fd048a0a340c78c191b162d2c184811d280500ae00c8001059900a600c8001027a06c200cc0292f22004c0158019081100ae0158151005100ae009827518422bdc5e1802b00262bdc5e18c210032306c39b8029006211145a580ef0a9a5bda018c0130052006409e827f0656102200cc001005204f406e8075002600645e18af7184209d4015ce1515550066000802903be2aac00c8c190b6a004c13a866d15ee090c014813d18421a543c2802b121e241c46d9209089a0edc9688739180100ae13a8029243607645a540198e8a052400c806d281654aa00cc723003100a60158028805b09d43198b4b01122fca015c99b17e500a6014802b178610a455540298052004c1c4887904ea30046068af70e7212a42ae86950f62246448b9215134e2d2c01680fd035209fc60c81eb172100b690a827524861bcc5c8827f1556022c4ff402b802600040148263000e1a5413a8bc30cda04ec01583ad075e502ca7b831131020524204402b80523034600855d0e7209d401591df169500ae5f980110276094a014c01318410096234814480270004088814b0025006e000812b0106149a009c01302a5005e05684c28027000407081110e860644012872707da02140bb801b0026148c0ae80a904e207540e740138002021416880170025006e0008111004a1d0c19380850036024c2d940258002064405882bd02ee02141188426803700040c8854d02220fac05882bd05a20fb40bb801b000207c45e18af717c61a5c606827518022d2c04f8c1a80370004042811105a21d0c070878f017a07c421a8013002e01e40ae8087015205140628327058a0d0c0e6807c802f0f1400080bd0e8606fc08880b1006a0574054832705f21eec130807080270004042815e8017065c0058012802b13cc126401180020b44008401383aa0892008c13b00020b342148793006200543b9876102561dd40058067001e00441188013033a041c9e3817f0a4e57040f688cb017a0e6c2df40158276000416684290f26005401281050eb21d9407880e904620be42638269020e08b400d401580020054082801704760f7418b86d0802f000400a81050a0e0b340298017081230846008c0d03821a541604017802a1d9400082cd020a110c00b922903810056214800f002a004e00983bc804b003c000842900220b34153801b8292005a00ac429001e004400082cd00ce006c04c81f90e12024c00a401b8852003c0088001059a019c00d802500521cfc11240298002003c417823102760b3401282250172085c0bf817d0736570446540258002003c118813b005600540be80df0bd900560158001001e20bc1188015004a10a41668067027605f4ae080c100520794bcb402b8002003c2148011059a06540cb8dcb00161c941098016804b10a400082cd0276056c0368141046200940308463031e2cca012c233067a05f200dc00f00020b34033805303e2009200ac429001e004400082cd02761e4c1d5865d0416005417c82e50882006c14a4025984209d46008b4b1722306c60689590aba12a4037401b80020b3400780530f26062c118882f0035008660b8547057d005609d81e10172085c118817e80230004166823b07ba5ae418b82f9029e4dfc0ea81e0801f0004041400983ea076c023400780a62bb2000c02b000e008400480110002114ca86818925120134b7c89fb075a15341e783e106de048a000c0070012004409d8021000200ac3328c1715521a1c0078b8f0e7613cc5a4871d24361b7c9f6890f079e0b9c2d7825d0072609c49280630e0200fcb7f8c0f1aae48446088407034e2b02008c0a72e99003e00380210002) (ReplayFast.packedGroup 5 0xe000801b000a001c009800d031e01043ac87730056001400680070026006c01a801d00821dcc3928023004a051401d8139009e000a011c0010036001400680070026002c0188035007e00741e280410ee61d640218313031e0eb431c8895022a1c941a18433009e0524914802d00f21a4c2278023090e10c423f4023800202f4be284ff0045010e0008523042201f407680a908e6123a020c00128364c249fa951501020b1410f82170152075c0ae401d8002006c002801d0ee60e0c10b803c807f001c018824c806b00040188035059a0daa01ac00b0062077439c800708520ef4126800d022a006c34a82430f52246c99d80cd078616d433589c105f900c6000801b000a001c005800d00c200c4214804317fe032c57a8aa90e721a543d489170fba486c5a483bb02ea05e4427403180c2006c00380310cae00fc02e8bc08063000400d8005031e0184003800b0002032c57a8bc125d2303a010c00101960082013c001075a0074223801f8402040a00dc28d000f0004005878708a660f400d838903b20544a029289015e079c00384a726ae153427d945d0382246448b84570fba007c0138b5d16c22cba013d21b0e3a2a6ca418ac2803f01245ab401b80020014c1e8027307e1c5426080310a4e04a409e81b1084e057400f801b0686118c02d40318002114c00280270f221bfc38384bf2a2a012c04e80f3083624f200fd83f000202f401a81d9000a1c5438384bf003e08bc20d801a805b0d6c18d849504ad006e00080bd0f22009c229834304be083c149400b80620034016983d0a8e0112002c001000a002c16680668017014c020800b307a001409e85750002488400d86e9070a0812029c001001601042ba813d307a014c0d88527032a36340ae40538002014c020813d036200ea029c005001601042ba983d06fa0152002c05300ae002c0208575307a0f74000813d0f22114ca0280bb0e0e006c0c98005013234ccb6a40578082102c029c1ef0002002c0208575027a60f402b92210282006a020c041001a30dc4cd805280ab00041488749061e1b9c1b183e71a2a0d0a020c05501ae014a019c00100660b34020401b8c4a006c4294057800202b4c1f84bf04dd0156c1e81ac80270004082800d00260004082800d0ee2044c0a0876f0c0a015402b80630786031c48d85af00ca110c19184cb282e0d0c20383f3037219ac2e74065800203cc07681ac80af0004065824d181e304457a8e0b171e0c3c4e240558002044c0a0876f01fe039430280570002041402a842900c60f0c13d8321018e0c3438f8737123624641848671267607f425384a30bde06b40ee841d03d2))) (q (ReplayFast.packedGroup 4 0x112c8d08097226a089c9018ea3019e248c7d7401780020994265401180020024071801d000600d400d82b700220a1c0ac8157016900460048003006a0adc00d828f0022000400c816d02e60572008c00101aa051c01483e7068e0c049204009806a00c4023801d0006001c006801b000a004c01c8011056e000439280ad04a2005c004857e802f00043928195099a085c10084b72a2a08d400b82b48023000400e8003003600f40ca801f00210026004803a802300040038039006a002c0068031022a001400d872500260044004c0091289007601a8003003a111c15b801b000e002c0068031022a00e401184350862466a011c00105950076000801d0036001429187730a0e000c003801300460b0c000852304020004127818f003202b4128821130e6005c1a38267006e04dc16940238002080401a80050036009c0568001000e002c0068031022a00d4023800507ee1ebc48e87e10026094411b81c1090e10342c9841f245e061cc0c401d8272007401180a105a63692011c03500060adc09c80a302c5007601880350036148c00e80010006001c005800d0062045400280250142008c01c808d1bf2095402f4025806a001c005800d0062045401c802e804704e46d2401d80020f3c023820704b602fc10d40038062000c1e795130065) (q (ReplayFast.packedGroup 2 0x4c4c5c7401180c20032003c0031336000c00380590519001e003800d835a266c0014009af22000a003c0032f22001c0058005001a00240308021009a08340288c3680130494006400780060184bc88bc0800700040018035000e002c0068031022a001400d8013003a002401c8011002e111c8d391ad0b16) (ReplayFast.packedGroup 1 0xf0006001c3a381430002002c0048011000a032c57a800d0006001c2148aa90cda2d2400a871d0e0a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40340 : (runProg 6 (evenMask 217) (s40340,get4 s40340 0) p40340).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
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
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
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
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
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
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h10 h32 h42 h46 h64 h74 h75 h78 h79 h96 h100 h102 h103 h110 h124
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u15 := (R u79 Z705 79)
  have u38 := (R u102 Z1924 102)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u2 := (R u10 (R u4 (R u1 Z37 1) 4) 10)
  have good : Claims4 f s40340 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3386,Z7363,(R u1 Z8 1)⟩,⟨Z950,(R (R Z4467 u32 32) u96 96),Z950,Z950⟩,⟨(R u65 Z1700 65),(R (R Z5618 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2663,Z6610,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z202 65),Z3637,Z7472,(R u65 Z202 65)⟩,⟨Z1110,Z4678,Z1110,Z1110⟩,⟨Z1999,Z5794,Z1999,Z1999⟩,⟨(R u117 (R u102 Z2789 102) 117),Z6818,(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨(R (R (R u10 (R Z462 u2 2) 10) u14 14) u42 42),Z3861,(R Z7596 u64 64),(R (R (R u10 (R Z462 u2 2) 10) u14 14) u42 42)⟩,⟨(R Z1233 u96 96),(R (R Z5246 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2239 u75 75),(R Z6176 u75 75),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R u121 Z2934 121),Z6964,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u79 Z755 79),Z4286,Z7715,(R u79 Z755 79)⟩,⟨(R u124 Z1430 124),Z5410,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u46 Z2456 46),Z6402,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨(R u124 Z3104 124),(R Z7220 u75 75),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3446,Z7403,(R u65 Z25 65)⟩,⟨(R u4 Z984 4),(R Z4550 u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1771,(R (R Z5637 u32 32) u96 96),Z1771,Z1771⟩,⟨(R u124 Z2701 124),(R Z6670 u64 64),(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u78 Z262 78),Z3725,Z7499,(R u78 Z262 78)⟩,⟨Z1128,Z5111,Z1128,Z1128⟩,⟨(R u102 Z2072 102),Z5842,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u117 Z2845 117),Z6842,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3915,Z7633,(R u4 Z563 4)⟩,⟨Z1282,Z5290,Z1282,Z1282⟩,⟨Z2281,(R Z6226 u75 75),Z2281,Z2281⟩,⟨(R u124 (R u121 Z2973 121) 124),Z6992,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u78 Z799 78),Z4336,Z7756,(R u78 Z799 78)⟩,⟨Z1479,(R Z5462 u103 103),Z1479,Z1479⟩,⟨Z2497,Z6450,Z2497,Z2497⟩,⟨(R Z3207 u110 110),(R Z7241 u75 75),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3530,Z7425,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1023,(R Z4584 u42 42),Z1023,Z1023⟩,⟨(R u4 Z1831 4),(R Z5721 u103 103),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2736 53),Z6725,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z330 u103 103),Z3762,Z7528,(R Z330 u103 103)⟩,⟨Z1165,(R Z5150 u42 42),Z1165,Z1165⟩,⟨(R u121 Z2128 121),Z5998,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2895,(R Z6873 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R u78 Z632 78),Z4170,Z7658,(R u78 Z632 78)⟩,⟨(R Z1337 u74 74),Z5338,(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨(R Z2345 u110 110),Z6294,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u57 Z3015 57),(R Z7030 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z885 u2 2),Z4394,Z7788,(R Z885 u2 2)⟩,⟨Z1535,(R (R Z5513 u32 32) u96 96),Z1535,Z1535⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6494,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3260,(R Z7269 u75 75),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3583,Z7444,(R u68 Z159 68)⟩,⟨Z1070,Z4626,Z1070,Z1070⟩,⟨(R u102 Z1962 102),(R Z5752 u103 103),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2753,Z6781,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z371 68),Z3805,(R Z7556 u64 64),(R u68 Z371 68)⟩,⟨Z1195,Z5200,Z1195,Z1195⟩,⟨Z2204,Z6061,Z2204,Z2204⟩,⟨(R u57 Z2914 57),Z6934,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4222,Z7680,(R (R u78 Z702 78) u110 110)⟩,⟨(R Z1390 u75 75),(R Z5377 u42 42),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2418,Z6342,Z2418,Z2418⟩,⟨(R u124 Z3088 124),(R Z7197 u75 75),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z913,(R (R Z4440 u32 32) u96 96),Z7825,Z913⟩,⟨(R u79 Z1593 79),(R (R (R Z5600 u32 32) u96 96) u103 103),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2608,Z6549,Z2608,Z2608⟩,⟨Z3337,Z7295,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3417,Z7377,(R u1 Z12 1)⟩,⟨Z961,(R Z4518 u103 103),Z961,Z961⟩,⟨(R (R (R Z1734 u2 2) u38 38) u42 42),(R (R Z5623 u32 32) u96 96),(R (R (R Z1734 u2 2) u38 38) u42 42),(R (R (R Z1734 u2 2) u38 38) u42 42)⟩,⟨Z2669,(R Z6628 u64 64),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z212 65),Z3644,Z7477,(R u65 Z212 65)⟩,⟨Z1116,Z4708,Z1116,Z1116⟩,⟨Z2036,Z5801,Z2036,Z2036⟩,⟨(R u53 Z2809 53),Z6823,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z514 u15 15),Z3874,(R Z7604 u64 64),(R Z514 u15 15)⟩,⟨(R u57 Z1242 57),(R Z5263 u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2247,(R Z6186 u75 75),Z2247,Z2247⟩,⟨(R u121 Z2938 121),Z6972,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4296,Z7733,(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1447,(R (R (R Z5432 u32 32) u96 96) u103 103),Z1447,Z1447⟩,⟨Z2463,Z6412,Z2463,Z2463⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7226 u64 64) u75 75),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3472,(R Z7410 u64 64),(R u65 Z29 65)⟩,⟨(R u4 Z990 4),(R Z4558 u42 42),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1788,(R (R Z5642 u32 32) u96 96),Z1788,Z1788⟩,⟨(R Z2715 u100 100),Z6682,(R Z2715 u100 100),(R Z2715 u100 100)⟩⟩,⟨⟨(R u102 (R u78 Z269 78) 102),Z3732,Z7503,(R u102 (R u78 Z269 78) 102)⟩,⟨Z1135,(R (R Z5119 u32 32) u96 96),Z1135,Z1135⟩,⟨(R u57 Z2095 57),Z5903,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2866,Z6853,Z2866,Z2866⟩⟩,⟨⟨(R u68 Z590 68),Z4126,(R Z7642 u64 64),(R u68 Z590 68)⟩,⟨(R u10 Z1300 10),Z5305,(R u10 Z1300 10),(R u10 Z1300 10)⟩,⟨Z2295,Z6238,Z2295,Z2295⟩,⟨(R u121 Z2977 121),(R Z7008 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z833,Z4344,Z7761,Z833⟩,⟨Z1498,Z5476,Z1498,Z1498⟩,⟨(R Z2502 u110 110),Z6458,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨(R Z3232 u64 64),(R (R Z7247 u64 64) u75 75),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3539,Z7429,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1038 53),Z4594,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1837 4),(R Z5728 u103 103),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2740 117),(R Z6752 u75 75),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3778,Z7533,(R u4 Z340 4)⟩,⟨Z1174,Z5157,Z1174,Z1174⟩,⟨(R Z2183 u110 110),Z6018,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z2900,(R Z6883 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R u79 Z637 79),Z4184,Z7664,(R u79 Z637 79)⟩,⟨Z1341,(R (R Z5344 u32 32) u96 96),Z1341,Z1341⟩,⟨(R u46 (R (R (R Z2370 u14 14) u38 38) u42 42) 46),Z6309,(R u46 (R (R (R Z2370 u14 14) u38 38) u42 42) 46),(R u46 (R (R (R Z2370 u14 14) u38 38) u42 42) 46)⟩,⟨(R u124 (R u121 Z3029 121) 124),(R Z7176 u75 75),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R Z890 u2 2),Z4407,(R Z7796 u64 64),(R Z890 u2 2)⟩,⟨(R u78 Z1545 78),(R (R Z5517 u32 32) u96 96),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2576,Z6510,Z2576,Z2576⟩,⟨(R u124 Z3295 124),(R Z7276 u75 75),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3591,Z7453,(R u68 Z164 68)⟩,⟨Z1081,Z4642,Z1081,Z1081⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z5762 u42 42),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u53 Z2758 53),Z6786,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3826,Z7567,(R u68 Z378 68)⟩,⟨(R Z1207 u32 32),Z5206,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2212,Z6076,Z2212,Z2212⟩,⟨(R u57 Z2919 57),Z6940,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u79 Z734 79),Z4238,(R Z7687 u64 64),(R u79 Z734 79)⟩,⟨Z1394,Z5388,Z1394,Z1394⟩,⟨Z2430,Z6350,Z2430,Z2430⟩,⟨(R u124 Z3092 124),(R Z7203 u75 75),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z917,(R (R Z4446 u32 32) u96 96),(R Z7832 u64 64),Z917⟩,⟨Z1597,(R (R (R Z5604 u32 32) u96 96) u103 103),Z1597,Z1597⟩,⟨Z2613,Z6561,Z2613,Z2613⟩,⟨Z3353,Z7318,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3424,(R Z7387 u64 64),(R u1 Z16 1)⟩,⟨Z968,(R Z4526 u103 103),Z968,Z968⟩,⟨(R (R (R Z1738 u2 2) u38 38) u42 42),(R (R Z5627 u32 32) u96 96),(R (R (R Z1738 u2 2) u38 38) u42 42),(R (R (R Z1738 u2 2) u38 38) u42 42)⟩,⟨Z2689,Z6644,Z2689,Z2689⟩⟩,⟨⟨(R u65 Z219 65),Z3683,(R Z7482 u64 64),(R u65 Z219 65)⟩,⟨Z1120,(R (R Z5060 u32 32) u96 96),Z1120,Z1120⟩,⟨Z2047,Z5817,Z2047,Z2047⟩,⟨(R u53 Z2819 53),(R Z6828 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z546,Z3879,Z7618,Z546⟩,⟨(R u121 Z1268 121),(R Z5269 u42 42),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2268 u42 42) u60 60),(R Z6194 u75 75),(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨(R u121 Z2942 121),Z6976,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4314,Z7738,(R (R Z783 u15 15) u32 32)⟩,⟨Z1469,(R (R Z5436 u32 32) u96 96),Z1469,Z1469⟩,⟨Z2472,Z6422,Z2472,Z2472⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7230 u75 75),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3493,Z7415,(R u65 Z33 65)⟩,⟨(R u68 Z1006 68),(R Z4566 u42 42),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5648 u32 32) u96 96),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u53 Z2724 53),Z6704,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z302 u15 15),Z3739,Z7510,(R Z302 u15 15)⟩,⟨Z1155,(R (R Z5123 u32 32) u96 96),Z1155,Z1155⟩,⟨(R u121 Z2112 121),Z5966,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2880 u64 64),Z6857,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z618,(R (R Z4140 u32 32) u96 96),Z7646,Z618⟩,⟨Z1310,Z5318,Z1310,Z1310⟩,⟨Z2313,Z6258,Z2313,Z2313⟩,⟨(R u121 Z2981 121),Z7016,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4364,(R Z7768 u64 64),(R u65 Z849 65)⟩,⟨Z1507,Z5492,Z1507,Z1507⟩,⟨(R Z2506 u110 110),Z6470,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3237,(R Z7255 u75 75),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3548,Z7434,(R u4 Z147 4)⟩,⟨(R u117 Z1056 117),Z4602,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 (R u102 Z1903 102) 117),(R Z5734 u103 103),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u117 Z2744 117),(R Z6758 u75 75),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3787,Z7540,(R u4 Z347 4)⟩,⟨Z1178,Z5167,Z1178,Z1178⟩,⟨(R (R Z2187 u74 74) u110 110),(R Z6034 u75 75),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z2904,(R Z6906 u75 75),Z2904,Z2904⟩⟩,⟨⟨(R u79 Z641 79),Z4198,Z7668,(R u79 Z641 79)⟩,⟨Z1358,(R (R Z5348 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2403,Z6318,Z2403,Z2403⟩,⟨(R u121 Z3039 121),(R Z7189 u75 75),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z895,(R (R (R Z4428 u32 32) u96 96) u103 103),Z7806,Z895⟩,⟨Z1564,(R Z5538 u103 103),Z1564,Z1564⟩,⟨Z2585,(R Z6532 u64 64),Z2585,Z2585⟩,⟨(R u124 Z3302 124),(R Z7281 u75 75),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3596,Z7458,(R u68 Z169 68)⟩,⟨Z1093,Z4650,Z1093,Z1093⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z5769 u42 42),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u117 Z2781 117),Z6791,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u10 (R u1 Z389 1) 10),Z3830,Z7576,(R u10 (R u1 Z389 1) 10)⟩,⟨Z1215,(R (R (R Z5237 u32 32) u42 42) u96 96),Z1215,Z1215⟩,⟨Z2220,Z6092,Z2220,Z2220⟩,⟨(R u57 Z2926 57),(R Z6945 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u79 Z741 79),Z4258,(R Z7696 u64 64),(R u79 Z741 79)⟩,⟨(R (R Z1416 u32 32) u60 60),Z5396,(R (R Z1416 u32 32) u60 60),(R (R Z1416 u32 32) u60 60)⟩,⟨(R u79 Z2437 79),Z6364,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨(R u124 Z3096 124),(R Z7207 u75 75),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z935,(R (R Z4452 u32 32) u96 96),Z7840,Z935⟩,⟨Z1659,(R (R (R Z5609 u32 32) u42 42) u96 96),Z1659,Z1659⟩,⟨Z2639,(R Z6568 u64 64),Z2639,Z2639⟩,⟨Z3372,Z7337,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3430,Z7399,(R u65 Z21 65)⟩,⟨(R u4 Z976 4),(R Z4534 u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u102 Z1755 102),(R (R Z5632 u32 32) u96 96),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2693,Z6662,Z2693,Z2693⟩⟩,⟨⟨(R (R (R Z250 u2 2) u14 14) u38 38),Z3691,Z7489,(R (R (R Z250 u2 2) u14 14) u38 38)⟩,⟨Z1124,(R Z5077 u103 103),Z1124,Z1124⟩,⟨Z2055,Z5827,Z2055,Z2055⟩,⟨(R u117 Z2833 117),Z6834,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3883,Z7625,(R u4 Z555 4)⟩,⟨(R u121 Z1276 121),(R Z5275 u42 42),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u124 Z2274 124),(R Z6210 u75 75),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z2946,(R Z6981 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R Z4326 u103 103),Z7748,(R u79 (R u78 Z788 78) 79)⟩,⟨Z1473,(R (R Z5441 u32 32) u96 96),Z1473,Z1473⟩,⟨Z2487,Z6440,Z2487,Z2487⟩,⟨Z3197,(R Z7236 u75 75),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3501,Z7421,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1013 68),(R Z4572 u42 42),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1822 4),(R (R Z5713 u42 42) u103 103),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2729 53),(R Z6712 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z307 u15 15),Z3756,Z7520,(R Z307 u15 15)⟩,⟨Z1160,(R Z5142 u103 103),Z1160,Z1160⟩,⟨(R u121 Z2121 121),Z5982,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2890,(R Z6868 u64 64),Z2890,Z2890⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4158,(R Z7651 u64 64),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1325,Z5325,Z1325,Z1325⟩,⟨Z2336,Z6274,Z2336,Z2336⟩,⟨(R u57 Z3011 57),Z7024,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z864,(R Z4379 u103 103),Z7782,Z864⟩,⟨Z1531,Z5504,Z1531,Z1531⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6486,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3247,(R Z7262 u75 75),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3568,Z7438,(R u4 Z155 4)⟩,⟨(R u117 Z1064 117),Z4618,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1917 117),(R Z5745 u103 103),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2749 117),Z6767,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3797,(R Z7551 u64 64),(R u68 Z361 68)⟩,⟨Z1182,Z5185,Z1182,Z1182⟩,⟨Z2193,Z6050,Z2193,Z2193⟩,⟨Z2908,(R Z6915 u75 75),Z2908,Z2908⟩⟩,⟨⟨(R u78 Z692 78),(R Z4210 u103 103),Z7673,(R u78 Z692 78)⟩,⟨Z1372,(R Z5368 u103 103),Z1372,Z1372⟩,⟨Z2409,Z6328,Z2409,Z2409⟩,⟨(R u124 Z3084 124),(R Z7193 u75 75),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z903,(R (R Z4434 u32 32) u96 96),Z7820,Z903⟩,⟨(R (R Z1577 u15 15) u32 32),Z5564,(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2602,Z6542,Z2602,Z2602⟩,⟨Z3319,(R (R Z7286 u64 64) u75 75),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3620,Z7462,(R u1 Z176 1)⟩,⟨Z1104,Z4668,Z1104,Z1104⟩,⟨Z1986,(R Z5784 u42 42),Z1986,Z1986⟩,⟨(R u117 (R u102 Z2785 102) 117),Z6803,(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3837,Z7582,(R u65 Z430 65)⟩,⟨(R Z1229 u96 96),(R (R Z5241 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2232,(R Z6099 u64 64),Z2232,Z2232⟩,⟨(R u121 Z2930 121),Z6957,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4274 u42 42),(R Z7704 u64 64),(R u79 Z751 79)⟩,⟨Z1422,Z5402,Z1422,Z1422⟩,⟨(R u79 Z2446 79),Z6382,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨(R u124 Z3100 124),(R Z7215 u75 75),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z942,(R (R Z4462 u32 32) u96 96),(R Z7852 u64 64),Z942⟩,⟨(R u65 Z1689 65),(R (R (R Z5613 u32 32) u42 42) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2658,Z6592,Z2658,Z2658⟩,⟨Z3378,Z7351,Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3412,Z7367,(R u1 Z9 1)⟩,⟨Z954,(R (R Z4468 u32 32) u96 96),Z954,Z954⟩,⟨(R u65 Z1703 65),(R (R Z5619 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2665,Z6618,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z206 65),Z3639,(R Z7473 u64 64),(R u65 Z206 65)⟩,⟨Z1113,Z4688,Z1113,Z1113⟩,⟨Z2001,Z5795,Z2001,Z2001⟩,⟨Z2806,Z6819,Z2806,Z2806⟩⟩,⟨⟨(R (R u10 (R Z464 u2 2) 10) u42 42),Z3866,Z7597,(R (R u10 (R Z464 u2 2) 10) u42 42)⟩,⟨(R Z1234 u96 96),(R Z5260 u103 103),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2240 u75 75),(R Z6178 u75 75),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R u121 Z2935 121),Z6968,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u79 (R Z756 u75 75) 79),Z4287,Z7720,(R u79 (R Z756 u75 75) 79)⟩,⟨(R u124 Z1435 124),Z5417,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u46 Z2458 46),Z6406,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3105,(R Z7221 u75 75),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3469,Z7404,(R u65 Z26 65)⟩,⟨(R u4 Z986 4),(R Z4552 u103 103),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1773,(R (R Z5638 u32 32) u96 96),Z1773,Z1773⟩,⟨(R u124 Z2703 124),(R Z6672 u64 64),(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u102 (R u78 Z263 78) 102),Z3726,(R Z7500 u64 64),(R u102 (R u78 Z263 78) 102)⟩,⟨Z1129,(R (R (R Z5116 u32 32) u96 96) u103 103),Z1129,Z1129⟩,⟨Z2076,Z5843,Z2076,Z2076⟩,⟨(R u117 Z2847 117),Z6845,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z564 4),(R Z3931 u103 103),Z7637,(R u4 Z564 4)⟩,⟨Z1288,Z5292,Z1288,Z1288⟩,⟨(R u124 Z2284 124),(R (R Z6230 u64 64) u75 75),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R u124 (R u121 Z2974 121) 124),Z6995,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z811,Z4338,Z7757,Z811⟩,⟨Z1495,(R Z5469 u42 42),Z1495,Z1495⟩,⟨Z2498,Z6453,Z2498,Z2498⟩,⟨(R Z3208 u110 110),(R Z7242 u75 75),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3531,Z7426,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1027 53),(R Z4586 u42 42),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1833 4),(R Z5723 u103 103),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2737 117),(R Z6730 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z334,Z3763,Z7529,Z334⟩,⟨Z1167,(R Z5152 u42 42),Z1167,Z1167⟩,⟨Z2131,Z6002,Z2131,Z2131⟩,⟨Z2896,Z6876,Z2896,Z2896⟩⟩,⟨⟨(R u78 Z633 78),Z4171,(R Z7659 u64 64),(R u78 Z633 78)⟩,⟨(R Z1338 u74 74),(R (R (R Z5341 u32 32) u96 96) u103 103),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨(R Z2346 u110 110),Z6298,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7034,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R Z887 u2 2),Z4396,(R Z7790 u64 64),(R Z887 u2 2)⟩,⟨(R u78 Z1536 78),(R (R Z5514 u32 32) u96 96),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6502,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3263,(R Z7270 u75 75),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3585,Z7447,(R u68 Z160 68)⟩,⟨Z1076,Z4628,Z1076,Z1076⟩,⟨(R u102 Z1963 102),(R Z5753 u42 42),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u53 Z2754 53),Z6782,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3806,(R Z7560 u64 64),(R u68 Z372 68)⟩,⟨Z1198,Z5201,Z1198,Z1198⟩,⟨Z2207,Z6062,Z2207,Z2207⟩,⟨(R u57 Z2916 57),Z6935,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u110 110),Z4226,(R Z7681 u64 64),(R (R u78 (R Z703 u74 74) 78) u110 110)⟩,⟨(R Z1391 u75 75),(R Z5378 u42 42),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R Z2423 u15 15),Z6344,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨(R u124 Z3089 124),(R Z7199 u75 75),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z914,(R (R Z4442 u32 32) u96 96),(R Z7826 u64 64),Z914⟩,⟨Z1594,(R (R (R Z5601 u32 32) u96 96) u103 103),Z1594,Z1594⟩,⟨Z2609,Z6550,Z2609,Z2609⟩,⟨Z3341,Z7298,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3418,Z7383,(R u1 Z13 1)⟩,⟨Z964,(R Z4520 u103 103),Z964,Z964⟩,⟨(R (R Z1735 u2 2) u38 38),(R (R Z5624 u32 32) u96 96),(R (R Z1735 u2 2) u38 38),(R (R Z1735 u2 2) u38 38)⟩,⟨Z2672,Z6630,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z213 65),Z3647,(R Z7478 u64 64),(R u65 Z213 65)⟩,⟨Z1117,Z4716,Z1117,Z1117⟩,⟨Z2038,Z5806,Z2038,Z2038⟩,⟨(R u53 Z2810 53),Z6824,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z515 u15 15),Z3875,Z7606,(R Z515 u15 15)⟩,⟨(R u57 Z1244 57),(R Z5264 u103 103),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2264 u42 42),(R Z6188 u75 75),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z2939 121),Z6973,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4298,Z7734,(R (R Z780 u14 14) u15 15)⟩,⟨Z1450,(R (R (R Z5433 u32 32) u42 42) u96 96),Z1450,Z1450⟩,⟨(R u46 Z2465 46),Z6414,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7227 u75 75),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3486,Z7411,(R u65 Z30 65)⟩,⟨(R u68 Z999 68),(R Z4560 u42 42),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1789,(R (R Z5643 u32 32) u96 96),Z1789,Z1789⟩,⟨(R u53 Z2721 53),(R Z6686 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u102 Z270 102),Z3733,Z7506,(R u102 Z270 102)⟩,⟨Z1137,(R (R Z5120 u32 32) u96 96),Z1137,Z1137⟩,⟨(R u57 Z2099 57),Z5914,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2871,Z6854,Z2871,Z2871⟩⟩,⟨⟨(R u68 Z592 68),Z4134,Z7643,(R u68 Z592 68)⟩,⟨(R u10 Z1302 10),(R (R Z5314 u32 32) u96 96),(R u10 Z1302 10),(R u10 Z1302 10)⟩,⟨(R u46 Z2299 46),Z6246,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u121 Z2978 121),Z7010,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4352,(R Z7762 u64 64),(R u65 Z840 65)⟩,⟨Z1499,Z5484,Z1499,Z1499⟩,⟨(R Z2503 u110 110),Z6462,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨(R Z3233 u64 64),(R Z7248 u75 75),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3540,Z7431,(R u4 Z144 4)⟩,⟨(R u53 Z1041 53),Z4596,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1838 4),(R Z5730 u103 103),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2741 117),(R Z6753 u75 75),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3780,Z7536,(R u4 Z341 4)⟩,⟨Z1175,Z5158,Z1175,Z1175⟩,⟨(R (R Z2184 u74 74) u110 110),Z6022,(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨Z2901,(R Z6902 u75 75),Z2901,Z2901⟩⟩,⟨⟨(R u79 Z638 79),Z4187,Z7665,(R u79 Z638 79)⟩,⟨Z1346,(R (R Z5345 u32 32) u96 96),Z1346,Z1346⟩,⟨(R u46 (R (R (R Z2374 u14 14) u38 38) u42 42) 46),Z6310,(R u46 (R (R (R Z2374 u14 14) u38 38) u42 42) 46),(R u46 (R (R (R Z2374 u14 14) u38 38) u42 42) 46)⟩,⟨(R u121 Z3036 121),(R Z7182 u75 75),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z891,Z4414,Z7797,Z891⟩,⟨(R u78 Z1546 78),(R (R Z5519 u32 32) u96 96),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2581,Z6522,Z2581,Z2581⟩,⟨(R u124 Z3296 124),(R (R Z7277 u64 64) u75 75),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3593,Z7454,(R u68 Z165 68)⟩,⟨Z1087,Z4644,Z1087,Z1087⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z5763 u42 42),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u53 Z2760 53),Z6787,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3827,Z7568,(R u68 Z379 68)⟩,⟨Z1209,(R (R Z5209 u32 32) u96 96),Z1209,Z1209⟩,⟨Z2215,Z6078,Z2215,Z2215⟩,⟨(R u57 Z2920 57),Z6941,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u79 Z735 79),Z4248,Z7688,(R u79 Z735 79)⟩,⟨Z1396,Z5389,Z1396,Z1396⟩,⟨(R u79 Z2431 79),Z6358,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨(R u124 Z3093 124),(R Z7204 u75 75),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z922,(R (R Z4448 u32 32) u96 96),Z7834,Z922⟩,⟨(R u79 Z1598 79),(R (R (R Z5606 u32 32) u96 96) u103 103),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2623,Z6562,Z2623,Z2623⟩,⟨Z3355,Z7332,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3425,Z7390,(R u1 Z17 1)⟩,⟨Z969,(R Z4528 u103 103),Z969,Z969⟩,⟨(R u102 Z1743 102),(R (R Z5628 u32 32) u96 96),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R Z2690 u60 60),Z6646,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨Z225,Z3684,Z7486,Z225⟩,⟨Z1121,(R Z5063 u42 42),Z1121,Z1121⟩,⟨Z2050,Z5819,Z2050,Z2050⟩,⟨(R u53 Z2820 53),Z6831,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u10 (R u4 Z548 4) 10),Z3880,Z7620,(R u10 (R u4 Z548 4) 10)⟩,⟨(R u121 Z1270 121),(R Z5270 u42 42),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2269,(R Z6202 u75 75),Z2269,Z2269⟩,⟨(R u121 Z2943 121),Z6977,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4318 u32 32) u96 96),Z7739,(R (R Z784 u14 14) u32 32)⟩,⟨Z1470,(R (R Z5437 u32 32) u96 96),Z1470,Z1470⟩,⟨(R Z2479 u64 64),Z6424,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7232 u75 75),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3495,Z7416,(R u65 Z34 65)⟩,⟨(R u68 Z1008 68),(R Z4567 u42 42),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1815 u100 100),(R (R Z5649 u32 32) u96 96),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u53 Z2725 53),(R Z6706 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3745,(R Z7511 u64 64),(R Z303 u15 15)⟩,⟨Z1156,(R (R Z5125 u32 32) u96 96),Z1156,Z1156⟩,⟨(R u121 Z2115 121),Z5970,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2881 u64 64),Z6860,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4148 u103 103),Z7647,(R (R Z620 u14 14) u15 15)⟩,⟨Z1315,Z5319,Z1315,Z1315⟩,⟨Z2321,Z6262,Z2321,Z2321⟩,⟨(R u121 Z2982 121),Z7020,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u65 Z851 65),Z4368,Z7770,(R u65 Z851 65)⟩,⟨Z1509,Z5494,Z1509,Z1509⟩,⟨Z2507,Z6474,Z2507,Z2507⟩,⟨Z3243,(R (R Z7256 u64 64) u75 75),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3550,Z7435,(R u4 Z152 4)⟩,⟨(R u117 Z1058 117),Z4608,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 (R u102 Z1905 102) 117),(R Z5736 u103 103),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u117 Z2745 117),(R Z6761 u75 75),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3789,Z7544,(R u4 Z351 4)⟩,⟨Z1179,Z5171,Z1179,Z1179⟩,⟨(R (R Z2188 u74 74) u110 110),(R Z6036 u75 75),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨Z2905,(R Z6910 u75 75),Z2905,Z2905⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4202 u32 32) u96 96),Z7670,(R u78 Z680 78)⟩,⟨Z1363,(R (R Z5350 u32 32) u96 96),Z1363,Z1363⟩,⟨Z2404,Z6322,Z2404,Z2404⟩,⟨(R u121 Z3040 121),(R Z7190 u75 75),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z897,(R (R (R Z4430 u32 32) u42 42) u96 96),(R Z7807 u64 64),Z897⟩,⟨Z1566,(R Z5540 u103 103),Z1566,Z1566⟩,⟨Z2599,Z6537,Z2599,Z2599⟩,⟨(R u124 Z3307 124),(R (R Z7282 u64 64) u75 75),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3603,Z7459,(R u68 Z171 68)⟩,⟨Z1098,Z4652,Z1098,Z1098⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z5772 u42 42),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u117 (R u102 Z2782 102) 117),(R Z6792 u64 64),(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨(R u10 (R u1 Z392 1) 10),Z3831,(R Z7577 u64 64),(R u10 (R u1 Z392 1) 10)⟩,⟨Z1218,(R (R Z5238 u32 32) u96 96),Z1218,Z1218⟩,⟨Z2221,Z6094,Z2221,Z2221⟩,⟨(R u57 Z2927 57),Z6947,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4262 u32 32) u96 96),Z7699,(R u79 Z745 79)⟩,⟨(R Z1418 u60 60),Z5397,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2439,Z6370,Z2439,Z2439⟩,⟨(R u124 Z3097 124),(R Z7209 u75 75),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z938,(R (R Z4454 u32 32) u96 96),(R Z7841 u64 64),Z938⟩,⟨(R u1 Z1663 1),(R (R (R Z5610 u32 32) u42 42) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2645,Z6578,Z2645,Z2645⟩,⟨Z3373,Z7341,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3441,Z7400,(R u65 Z22 65)⟩,⟨(R u4 Z978 4),(R Z4536 u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1762 u100 100),(R (R Z5633 u32 32) u96 96),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u124 Z2694 124),Z6664,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R (R (R Z253 u2 2) u14 14) u38 38),Z3719,Z7491,(R (R (R Z253 u2 2) u14 14) u38 38)⟩,⟨Z1125,(R (R Z5089 u32 32) u96 96),Z1125,Z1125⟩,⟨(R Z2056 u38 38),Z5831,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u117 Z2834 117),Z6837,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u10 (R u4 Z557 4) 10),Z3884,(R Z7626 u64 64),(R u10 (R u4 Z557 4) 10)⟩,⟨(R u121 Z1277 121),(R Z5276 u42 42),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2275,(R Z6214 u75 75),Z2275,Z2275⟩,⟨(R u57 Z2951 57),Z6986,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u79 Z791 79),(R Z4327 u103 103),Z7751,(R u79 Z791 79)⟩,⟨Z1474,(R (R Z5442 u32 32) u96 96),Z1474,Z1474⟩,⟨Z2488,Z6442,Z2488,Z2488⟩,⟨Z3199,(R (R Z7237 u64 64) u75 75),Z3199,Z3199⟩⟩⟩,⟨⟨⟨Z88,Z3503,(R Z7422 u64 64),Z88⟩,⟨(R u68 Z1015 68),(R Z4574 u42 42),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1825 4),(R (R Z5715 u42 42) u103 103),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2732 53),Z6716,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z310,Z3757,(R Z7521 u64 64),Z310⟩,⟨Z1161,(R Z5143 u103 103),Z1161,Z1161⟩,⟨(R u121 Z2123 121),Z5986,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2891,Z6869,Z2891,Z2891⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4162,Z7653,(R u79 (R u78 Z628 78) 79)⟩,⟨Z1329,Z5326,Z1329,Z1329⟩,⟨Z2339,Z6286,Z2339,Z2339⟩,⟨(R u57 Z3012 57),Z7025,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z873,(R Z4380 u103 103),Z7784,Z873⟩,⟨(R u78 Z1532 78),(R (R (R Z5510 u32 32) u96 96) u103 103),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6490 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3257,(R Z7263 u75 75),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3577,Z7439,(R u4 Z156 4)⟩,⟨(R u117 Z1065 117),Z4620,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u102 Z1951 102),(R Z5746 u103 103),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u117 Z2750 117),Z6773,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3799,Z7552,(R u68 Z365 68)⟩,⟨Z1186,(R (R Z5195 u32 32) u96 96),Z1186,Z1186⟩,⟨Z2194,Z6052,Z2194,Z2194⟩,⟨Z2909,(R (R Z6916 u64 64) u75 75),Z2909,Z2909⟩⟩,⟨⟨(R u78 (R Z699 u74 74) 78),(R Z4212 u103 103),Z7675,(R u78 (R Z699 u74 74) 78)⟩,⟨Z1378,(R Z5371 u103 103),Z1378,Z1378⟩,⟨Z2412,Z6330,Z2412,Z2412⟩,⟨(R u124 Z3085 124),(R Z7194 u75 75),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z905,(R (R Z4436 u32 32) u96 96),Z7821,Z905⟩,⟨Z1590,Z5586,Z1590,Z1590⟩,⟨Z2605,Z6544,Z2605,Z2605⟩,⟨Z3323,(R Z7290 u75 75),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3632,Z7466,(R u1 Z180 1)⟩,⟨Z1105,Z4670,Z1105,Z1105⟩,⟨Z1990,Z5789,Z1990,Z1990⟩,⟨(R u117 Z2786 117),Z6804,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3839,Z7586,(R u65 Z431 65)⟩,⟨(R Z1230 u96 96),(R (R Z5242 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2236,(R Z6100 u64 64),Z2236,Z2236⟩,⟨(R u121 Z2931 121),(R Z6958 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u79 (R Z752 u75 75) 79),(R Z4276 u42 42),Z7706,(R u79 (R Z752 u75 75) 79)⟩,⟨Z1423,Z5403,Z1423,Z1423⟩,⟨(R Z2448 u103 103),Z6394,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨(R u124 Z3101 124),(R Z7217 u75 75),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z944,(R (R Z4463 u32 32) u96 96),Z944,Z944⟩,⟨(R u65 Z1692 65),(R (R (R Z5615 u32 32) u42 42) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2659,(R Z6600 u64 64),Z2659,Z2659⟩,⟨Z3382,(R Z7352 u64 64),Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3413,Z7368,(R u1 Z10 1)⟩,⟨Z956,(R (R Z4514 u42 42) u103 103),Z956,Z956⟩,⟨Z1706,(R (R Z5620 u32 32) u96 96),Z1706,Z1706⟩,⟨Z2666,Z6622,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z207 65),Z3641,Z7474,(R u65 Z207 65)⟩,⟨Z1114,Z4694,Z1114,Z1114⟩,⟨Z2003,Z5796,Z2003,Z2003⟩,⟨(R u53 Z2807 53),Z6820,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R (R (R u10 (R Z465 u2 2) 10) u14 14) u42 42),Z3868,Z7599,(R (R (R u10 (R Z465 u2 2) 10) u14 14) u42 42)⟩,⟨Z1235,(R Z5261 u103 103),Z1235,Z1235⟩,⟨(R Z2241 u75 75),(R Z6182 u75 75),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R u121 Z2936 121),(R Z6970 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u79 (R Z757 u75 75) 79),Z4288,Z7721,(R u79 (R Z757 u75 75) 79)⟩,⟨(R u124 Z1436 124),(R (R Z5418 u32 32) u96 96),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2459,Z6409,Z2459,Z2459⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7224 u75 75),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3470,Z7405,(R u65 Z27 65)⟩,⟨(R u4 Z987 4),(R Z4554 u42 42),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1782,(R (R Z5639 u32 32) u96 96),Z1782,Z1782⟩,⟨(R u124 Z2707 124),Z6678,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u102 Z264 102),Z3727,Z7501,(R u102 Z264 102)⟩,⟨Z1132,(R (R (R Z5117 u32 32) u42 42) u96 96),Z1132,Z1132⟩,⟨(R (R Z2081 u100 100) u103 103),Z5846,(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R Z2857 u103 103),(R Z6847 u64 64),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u4 Z566 4),Z3959,Z7640,(R u4 Z566 4)⟩,⟨(R u10 Z1291 10),Z5293,(R u10 Z1291 10),(R u10 Z1291 10)⟩,⟨(R u124 Z2287 124),(R (R Z6232 u64 64) u75 75),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 (R u121 Z2975 121) 124),Z6999,(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨(R u1 Z814 1),Z4340,(R Z7758 u64 64),(R u1 Z814 1)⟩,⟨Z1496,(R Z5471 u42 42),Z1496,Z1496⟩,⟨Z2499,Z6454,Z2499,Z2499⟩,⟨(R Z3209 u110 110),(R Z7245 u75 75),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3534,Z7427,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1032 53),Z4590,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1834 4),(R Z5724 u103 103),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2738 117),(R Z6749 u75 75),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3775,(R Z7530 u64 64),(R u4 Z335 4)⟩,⟨Z1169,(R Z5153 u42 42),Z1169,Z1169⟩,⟨Z2164,Z6006,Z2164,Z2164⟩,⟨Z2897,(R Z6877 u64 64),Z2897,Z2897⟩⟩,⟨⟨(R u78 Z634 78),Z4174,Z7660,(R u78 Z634 78)⟩,⟨(R Z1339 u74 74),(R (R (R Z5342 u32 32) u42 42) u96 96),(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨Z2347,Z6302,Z2347,Z2347⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7035 u64 64),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R Z888 u2 2),Z4398,Z7794,(R Z888 u2 2)⟩,⟨(R u78 Z1543 78),(R (R Z5515 u32 32) u96 96),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2560,Z6506,Z2560,Z2560⟩,⟨(R u124 Z3291 124),(R Z7272 u75 75),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3586,Z7451,(R u68 Z161 68)⟩,⟨Z1077,Z4632,Z1077,Z1077⟩,⟨(R u102 Z1966 102),(R Z5757 u42 42),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u53 Z2755 53),Z6784,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3809,(R Z7565 u64 64),(R u68 Z373 68)⟩,⟨(R Z1203 u32 32),Z5202,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2209,Z6070,Z2209,Z2209⟩,⟨(R u57 Z2917 57),Z6936,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u110 110),Z4230,Z7685,(R (R u78 (R Z704 u74 74) 78) u110 110)⟩,⟨(R Z1392 u75 75),Z5382,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R Z2425 u15 15),(R Z6346 u64 64),(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨(R u124 Z3090 124),(R Z7200 u75 75),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z915,(R (R Z4443 u32 32) u96 96),Z7830,Z915⟩,⟨(R u79 Z1595 79),(R (R (R Z5602 u32 32) u96 96) u103 103),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2610,Z6557,Z2610,Z2610⟩,⟨Z3351,Z7301,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3420,Z7385,(R u1 Z14 1)⟩,⟨Z966,(R Z4522 u103 103),Z966,Z966⟩,⟨(R (R Z1736 u2 2) u42 42),(R (R Z5625 u32 32) u96 96),(R (R Z1736 u2 2) u42 42),(R (R Z1736 u2 2) u42 42)⟩,⟨Z2678,Z6634,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z214 65),Z3651,Z7480,(R u65 Z214 65)⟩,⟨Z1118,Z4719,Z1118,Z1118⟩,⟨Z2039,Z5813,Z2039,Z2039⟩,⟨(R u53 Z2817 53),Z6826,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z517,Z3876,Z7616,Z517⟩,⟨(R u57 Z1248 57),(R Z5266 u103 103),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2266 u42 42) u60 60),(R Z6190 u75 75),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨(R u121 Z2940 121),Z6974,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z4310,Z7735,(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨Z1461,(R (R Z5434 u32 32) u96 96),Z1461,Z1461⟩,⟨(R u46 Z2467 46),Z6416,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7228 u75 75),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3489,Z7412,(R u65 Z31 65)⟩,⟨(R u68 Z1002 68),(R Z4562 u42 42),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1805,(R (R Z5645 u32 32) u96 96),Z1805,Z1805⟩,⟨(R u53 Z2722 53),(R Z6688 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u102 (R u78 Z274 78) 102),Z3735,Z7507,(R u102 (R u78 Z274 78) 102)⟩,⟨Z1146,(R (R Z5121 u32 32) u96 96),Z1146,Z1146⟩,⟨(R u57 Z2100 57),Z5954,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2875,(R Z6855 u64 64),Z2875,Z2875⟩⟩,⟨⟨(R (R Z595 u74 74) u75 75),(R (R Z4138 u32 32) u96 96),Z7644,(R (R Z595 u74 74) u75 75)⟩,⟨(R u10 Z1304 10),(R Z5316 u103 103),(R u10 Z1304 10),(R u10 Z1304 10)⟩,⟨(R u46 Z2304 46),Z6253,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R u121 Z2979 121),Z7014,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4355,Z7766,(R u65 Z843 65)⟩,⟨Z1500,Z5486,Z1500,Z1500⟩,⟨(R Z2504 u110 110),Z6466,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨(R Z3234 u64 64),(R Z7251 u75 75),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3546,Z7432,(R u4 Z145 4)⟩,⟨(R u53 Z1043 53),Z4598,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1871,(R Z5731 u103 103),Z1871,Z1871⟩,⟨(R u117 Z2742 117),(R Z6755 u75 75),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3784,Z7537,(R u4 Z345 4)⟩,⟨Z1176,Z5164,Z1176,Z1176⟩,⟨(R (R Z2185 u74 74) u110 110),(R Z6026 u64 64),(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨Z2902,(R Z6903 u75 75),Z2902,Z2902⟩⟩,⟨⟨(R u79 Z639 79),Z4194,(R Z7666 u64 64),(R u79 Z639 79)⟩,⟨Z1347,(R (R Z5346 u32 32) u96 96),Z1347,Z1347⟩,⟨Z2401,Z6314,Z2401,Z2401⟩,⟨(R u121 Z3037 121),(R Z7186 u75 75),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z892,Z4416,Z7801,Z892⟩,⟨(R Z1548 u96 96),(R (R Z5520 u32 32) u96 96),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2582,Z6524,Z2582,Z2582⟩,⟨Z3298,(R Z7278 u75 75),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3594,Z7455,(R u68 Z166 68)⟩,⟨Z1088,Z4646,Z1088,Z1088⟩,⟨(R u102 Z1973 102),(R Z5764 u42 42),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u53 Z2762 53),Z6788,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z384,Z3828,Z7569,Z384⟩,⟨Z1211,(R (R Z5222 u32 32) u96 96),Z1211,Z1211⟩,⟨Z2216,Z6082,Z2216,Z2216⟩,⟨(R u57 Z2921 57),Z6943,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u79 Z739 79),Z4252,Z7691,(R u79 Z739 79)⟩,⟨Z1397,Z5390,Z1397,Z1397⟩,⟨Z2433,Z6361,Z2433,Z2433⟩,⟨(R u124 Z3094 124),(R Z7205 u75 75),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z926,(R (R Z4450 u32 32) u96 96),Z7835,Z926⟩,⟨(R u79 Z1599 79),(R (R (R Z5607 u32 32) u96 96) u103 103),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2634,Z6564,Z2634,Z2634⟩,⟨Z3357,Z7333,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3427,(R Z7397 u64 64),(R (R u1 Z18 1) u2 2)⟩,⟨Z970,(R Z4530 u103 103),Z970,Z970⟩,⟨(R u102 Z1744 102),(R (R Z5630 u32 32) u96 96),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R Z2691 u60 60),(R Z6650 u64 64),(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨Z228,Z3686,(R Z7487 u64 64),Z228⟩,⟨Z1122,Z5071,Z1122,Z1122⟩,⟨(R Z2052 u38 38),Z5821,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u53 Z2821 53),Z6832,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3881,Z7621,(R u4 Z551 4)⟩,⟨(R u121 Z1271 121),(R Z5271 u42 42),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u124 Z2271 124),(R Z6206 u75 75),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u121 Z2944 121),Z6979,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),(R (R Z4319 u32 32) u96 96),(R Z7740 u64 64),(R u79 (R u78 Z785 78) 79)⟩,⟨Z1471,(R (R Z5438 u32 32) u96 96),Z1471,Z1471⟩,⟨Z2485,Z6426,Z2485,Z2485⟩,⟨Z3158,(R Z7233 u75 75),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3498,Z7417,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1010 68),(R Z4568 u42 42),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R Z1816 u100 100) u103 103),(R (R Z5652 u32 32) u96 96),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R u53 Z2726 53),(R Z6708 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z304,Z3749,Z7512,Z304⟩,⟨Z1157,(R (R Z5126 u32 32) u96 96),Z1157,Z1157⟩,⟨(R u121 Z2117 121),Z5974,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2882,Z6861,Z2882,Z2882⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4150 u42 42),Z7649,(R (R Z621 u14 14) u15 15)⟩,⟨Z1316,Z5321,Z1316,Z1316⟩,⟨Z2332,Z6266,Z2332,Z2332⟩,⟨Z2999,(R Z7021 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4370 u32 32) u96 96),Z7779,(R u65 Z854 65)⟩,⟨Z1518,Z5497,Z1518,Z1518⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6482,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3245,(R Z7258 u75 75),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3563,Z7436,(R u4 Z153 4)⟩,⟨(R u117 Z1059 117),Z4614,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 (R u102 Z1907 102) 117),(R Z5737 u103 103),(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u117 Z2747 117),(R Z6762 u75 75),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3791,Z7546,(R u4 Z352 4)⟩,⟨Z1180,Z5173,Z1180,Z1180⟩,⟨Z2189,Z6042,Z2189,Z2189⟩,⟨Z2906,(R Z6911 u75 75),Z2906,Z2906⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4203 u32 32) u96 96),Z7671,(R u78 Z681 78)⟩,⟨Z1368,(R (R Z5351 u32 32) u96 96),Z1368,Z1368⟩,⟨Z2406,Z6324,Z2406,Z2406⟩,⟨(R u121 Z3041 121),(R Z7191 u75 75),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z899,(R (R (R Z4431 u32 32) u42 42) u96 96),(R Z7816 u64 64),Z899⟩,⟨Z1568,(R Z5549 u42 42),Z1568,Z1568⟩,⟨Z2600,Z6538,Z2600,Z2600⟩,⟨(R Z3314 u96 96),(R Z7284 u75 75),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),Z3606,(R Z7460 u64 64),(R (R u68 Z174 68) u100 100)⟩,⟨Z1101,Z4656,Z1101,Z1101⟩,⟨Z1982,(R Z5774 u42 42),Z1982,Z1982⟩,⟨(R u117 Z2783 117),Z6794,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3833,Z7578,(R u1 Z398 1)⟩,⟨Z1221,(R (R Z5239 u32 32) u96 96),Z1221,Z1221⟩,⟨Z2223,(R Z6097 u64 64),Z2223,Z2223⟩,⟨(R u57 Z2928 57),Z6951,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4264 u32 32) u96 96),Z7702,(R u79 Z746 79)⟩,⟨(R (R Z1419 u32 32) u60 60),Z5398,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R u79 Z2440 79),Z6374,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨(R u124 Z3098 124),(R Z7212 u75 75),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z940,(R (R Z4455 u32 32) u96 96),(R Z7842 u64 64),Z940⟩,⟨(R u1 Z1668 1),(R (R (R Z5611 u32 32) u42 42) u96 96),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2647,Z6582,Z2647,Z2647⟩,⟨Z3375,(R Z7342 u64 64),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3443,Z7401,(R u65 Z23 65)⟩,⟨(R u4 Z980 4),(R Z4540 u103 103),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1765,(R (R Z5634 u32 32) u96 96),Z1765,Z1765⟩,⟨(R u124 Z2697 124),Z6666,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R (R (R Z254 u2 2) u14 14) u38 38),Z3721,Z7492,(R (R (R Z254 u2 2) u14 14) u38 38)⟩,⟨Z1126,Z5095,Z1126,Z1126⟩,⟨(R u102 Z2070 102),Z5837,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u117 Z2836 117),(R Z6838 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u10 (R u4 Z560 4) 10),Z3885,(R Z7631 u64 64),(R u10 (R u4 Z560 4) 10)⟩,⟨(R u121 Z1279 121),Z5283,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u124 Z2278 124),(R Z6222 u75 75),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u57 Z2953 57),Z6990,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4328 u103 103),(R Z7753 u64 64),(R u79 Z793 79)⟩,⟨Z1475,(R (R Z5454 u42 42) u103 103),Z1475,Z1475⟩,⟨Z2489,(R Z6446 u64 64),Z2489,Z2489⟩,⟨(R Z3205 u110 110),(R Z7238 u75 75),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3505,Z7423,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4576 u42 42),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1827 4),(R Z5717 u103 103),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2734 53),Z6719,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u79 Z315 79),Z3758,Z7522,(R u79 Z315 79)⟩,⟨Z1163,(R Z5146 u103 103),Z1163,Z1163⟩,⟨(R u121 Z2125 121),Z5989,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2893,Z6871,Z2893,Z2893⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4166,Z7654,(R u79 (R u78 Z629 78) 79)⟩,⟨(R Z1335 u74 74),(R (R Z5327 u32 32) u96 96),(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨(R Z2342 u110 110),(R Z6290 u64 64),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u57 Z3013 57),(R Z7026 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z879,(R Z4382 u42 42),Z7785,Z879⟩,⟨Z1533,(R (R (R Z5511 u32 32) u42 42) u96 96),Z1533,Z1533⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6492 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3258,(R (R Z7264 u64 64) u75 75),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3581,Z7442,(R u4 Z157 4)⟩,⟨(R u117 Z1067 117),Z4622,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u102 Z1954 102),(R Z5748 u103 103),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u117 Z2751 117),Z6779,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3801,Z7554,(R u68 Z366 68)⟩,⟨Z1189,(R Z5197 u103 103),Z1189,Z1189⟩,⟨Z2196,Z6054,Z2196,Z2196⟩,⟨Z2910,Z6920,Z2910,Z2910⟩⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u110 110),(R Z4214 u42 42),Z7676,(R (R u78 (R Z700 u74 74) 78) u110 110)⟩,⟨(R Z1388 u75 75),(R Z5373 u42 42),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2413,Z6338,Z2413,Z2413⟩,⟨(R u124 Z3086 124),(R Z7195 u75 75),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z908,(R (R Z4438 u32 32) u96 96),(R Z7822 u64 64),Z908⟩,⟨(R u79 Z1591 79),(R (R (R (R Z5598 u32 32) u42 42) u96 96) u103 103),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2606,Z6545,Z2606,Z2606⟩,⟨Z3331,(R (R Z7291 u64 64) u75 75),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3633,Z7468,(R u1 Z186 1)⟩,⟨Z1107,Z4672,Z1107,Z1107⟩,⟨Z1995,Z5790,Z1995,Z1995⟩,⟨(R u117 (R u102 Z2787 102) 117),(R Z6805 u64 64),(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩⟩,⟨⟨(R (R Z436 u74 74) u75 75),Z3841,(R Z7587 u64 64),(R (R Z436 u74 74) u75 75)⟩,⟨Z1231,(R (R Z5243 u32 32) u96 96),Z1231,Z1231⟩,⟨(R Z2237 u75 75),(R Z6170 u75 75),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R u121 Z2932 121),Z6959,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u79 (R Z753 u75 75) 79),Z4278,Z7710,(R u79 (R Z753 u75 75) 79)⟩,⟨(R u124 Z1424 124),Z5404,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2454,(R Z6398 u64 64),Z2454,Z2454⟩,⟨(R u124 Z3102 124),(R Z7218 u75 75),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z945,(R (R Z4464 u32 32) u96 96),Z945,Z945⟩,⟨(R u65 Z1694 65),(R (R (R Z5616 u32 32) u42 42) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2660,Z6602,Z2660,Z2660⟩,⟨Z3384,Z7353,Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3415,(R Z7369 u64 64),(R u1 Z11 1)⟩,⟨Z958,(R (R Z4516 u42 42) u103 103),Z958,Z958⟩,⟨Z1712,(R (R Z5621 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2667,(R Z6626 u64 64),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z208 65),Z3642,Z7476,(R u65 Z208 65)⟩,⟨Z1115,Z4704,Z1115,Z1115⟩,⟨Z2030,Z5798,Z2030,Z2030⟩,⟨(R u53 Z2808 53),Z6822,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R (R (R u10 (R Z466 u2 2) 10) u14 14) u42 42),Z3873,Z7602,(R (R (R u10 (R Z466 u2 2) 10) u14 14) u42 42)⟩,⟨(R u57 Z1239 57),(R Z5262 u103 103),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2242,(R Z6184 u75 75),Z2242,Z2242⟩,⟨(R u121 Z2937 121),Z6971,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z758,Z4290,(R Z7722 u64 64),Z758⟩,⟨(R Z1441 u96 96),Z5424,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2461,Z6410,Z2461,Z2461⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7225 u75 75),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3471,Z7409,(R u65 Z28 65)⟩,⟨(R u4 Z989 4),(R Z4556 u42 42),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1787,(R (R Z5641 u32 32) u96 96),Z1787,Z1787⟩,⟨(R u124 Z2710 124),Z6680,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u78 Z268 78),Z3729,Z7502,(R u78 Z268 78)⟩,⟨Z1134,(R (R Z5118 u32 32) u96 96),Z1134,Z1134⟩,⟨Z2083,Z5855,Z2083,Z2083⟩,⟨Z2859,Z6849,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z589 68),Z3971,Z7641,(R u68 Z589 68)⟩,⟨Z1299,Z5296,Z1299,Z1299⟩,⟨(R Z2290 u100 100),Z6234,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7000 u64 64),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u1 Z817 1),Z4342,Z7760,(R u1 Z817 1)⟩,⟨Z1497,(R Z5472 u42 42),Z1497,Z1497⟩,⟨Z2500,Z6456,Z2500,Z2500⟩,⟨Z3211,(R Z7246 u75 75),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3538,Z7428,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1036 53),Z4592,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u4 Z1836 4),(R Z5725 u103 103),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2739 117),(R Z6750 u75 75),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3776,Z7532,(R u4 Z339 4)⟩,⟨Z1172,(R Z5155 u42 42),Z1172,Z1172⟩,⟨Z2176,Z6010,Z2176,Z2176⟩,⟨Z2899,(R Z6882 u64 64),Z2899,Z2899⟩⟩,⟨⟨(R u78 Z635 78),Z4175,Z7661,(R u78 Z635 78)⟩,⟨(R Z1340 u74 74),(R (R Z5343 u32 32) u96 96),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨(R u46 Z2351 46),Z6306,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7036 u64 64),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R Z889 u2 2),Z4406,(R Z7795 u64 64),(R Z889 u2 2)⟩,⟨Z1544,(R (R Z5516 u32 32) u96 96),Z1544,Z1544⟩,⟨Z2575,Z6508,Z2575,Z2575⟩,⟨Z3292,(R Z7275 u75 75),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3589,(R Z7452 u64 64),(R u68 Z162 68)⟩,⟨Z1078,Z4636,Z1078,Z1078⟩,⟨(R u102 Z1969 102),(R Z5759 u42 42),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u53 Z2757 53),Z6785,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3823,(R Z7566 u64 64),(R u68 Z377 68)⟩,⟨(R Z1204 u32 32),Z5203,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2210,Z6074,Z2210,Z2210⟩,⟨(R u57 Z2918 57),Z6937,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u79 Z733 79),Z4236,(R Z7686 u64 64),(R u79 Z733 79)⟩,⟨(R Z1393 u75 75),Z5383,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2428,(R Z6348 u64 64),Z2428,Z2428⟩,⟨(R u124 Z3091 124),(R (R Z7201 u64 64) u75 75),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z916,(R (R Z4444 u32 32) u96 96),(R Z7831 u64 64),Z916⟩,⟨(R u79 Z1596 79),(R (R (R Z5603 u32 32) u96 96) u103 103),(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨Z2611,Z6560,Z2611,Z2611⟩,⟨Z3352,Z7305,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3422,Z7386,(R u1 Z15 1)⟩,⟨Z967,(R Z4524 u103 103),Z967,Z967⟩,⟨(R (R (R Z1737 u2 2) u38 38) u42 42),(R (R Z5626 u32 32) u96 96),(R (R (R Z1737 u2 2) u38 38) u42 42),(R (R (R Z1737 u2 2) u38 38) u42 42)⟩,⟨Z2679,Z6642,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z218 65),Z3682,Z7481,(R u65 Z218 65)⟩,⟨Z1119,Z4732,Z1119,Z1119⟩,⟨Z2040,Z5816,Z2040,Z2040⟩,⟨(R u53 Z2818 53),Z6827,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z518 u15 15),Z3877,(R Z7617 u64 64),(R Z518 u15 15)⟩,⟨(R u121 Z1265 121),(R Z5267 u103 103),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2267 u60 60),(R Z6193 u75 75),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u121 Z2941 121),Z6975,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),Z4312,Z7736,(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z1464,(R (R Z5435 u32 32) u96 96),Z1464,Z1464⟩,⟨(R u46 Z2469 46),Z6418,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7229 u75 75),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3491,Z7414,(R u65 Z32 65)⟩,⟨(R u68 Z1004 68),(R Z4564 u42 42),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z5646 u32 32) u96 96),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u53 Z2723 53),Z6702,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z281,Z3738,Z7509,Z281⟩,⟨Z1151,(R (R Z5122 u32 32) u96 96),Z1151,Z1151⟩,⟨(R u57 Z2102 57),(R Z5962 u75 75),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2878,Z6856,Z2878,Z2878⟩⟩,⟨⟨Z599,(R (R Z4139 u32 32) u96 96),Z7645,Z599⟩,⟨(R u10 Z1305 10),(R Z5317 u42 42),(R u10 Z1305 10),(R u10 Z1305 10)⟩,⟨Z2306,Z6254,Z2306,Z2306⟩,⟨(R u121 Z2980 121),(R Z7015 u64 64),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4362,(R Z7767 u64 64),(R u65 Z845 65)⟩,⟨Z1505,Z5488,Z1505,Z1505⟩,⟨Z2505,Z6468,Z2505,Z2505⟩,⟨(R Z3235 u64 64),(R Z7254 u75 75),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3547,(R Z7433 u64 64),(R u4 Z146 4)⟩,⟨(R u117 Z1053 117),Z4600,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1885 53),(R Z5732 u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2743 117),(R Z6756 u75 75),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3786,(R Z7538 u64 64),(R u4 Z346 4)⟩,⟨Z1177,Z5165,Z1177,Z1177⟩,⟨(R Z2186 u74 74),(R Z6028 u64 64),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z2903,(R Z6905 u75 75),Z2903,Z2903⟩⟩,⟨⟨(R u79 Z640 79),Z4196,Z7667,(R u79 Z640 79)⟩,⟨Z1349,(R (R Z5347 u32 32) u96 96),Z1349,Z1349⟩,⟨Z2402,Z6316,Z2402,Z2402⟩,⟨(R u121 Z3038 121),(R Z7188 u75 75),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z894,(R (R (R Z4426 u32 32) u96 96) u103 103),(R Z7802 u64 64),Z894⟩,⟨Z1553,(R Z5536 u103 103),Z1553,Z1553⟩,⟨Z2583,Z6526,Z2583,Z2583⟩,⟨(R u124 Z3301 124),(R Z7280 u75 75),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3595,Z7456,(R u68 Z168 68)⟩,⟨Z1090,Z4648,Z1090,Z1090⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z5768 u42 42),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u117 Z2780 117),Z6790,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z387,Z3829,Z7572,Z387⟩,⟨Z1212,(R (R (R Z5236 u32 32) u96 96) u103 103),Z1212,Z1212⟩,⟨Z2217,Z6090,Z2217,Z2217⟩,⟨(R u57 Z2922 57),Z6944,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u79 Z740 79),Z4256,Z7695,(R u79 Z740 79)⟩,⟨(R Z1415 u32 32),Z5395,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u79 Z2434 79),Z6362,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨(R u124 Z3095 124),(R Z7206 u75 75),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z930,(R (R Z4451 u32 32) u96 96),(R Z7836 u64 64),Z930⟩,⟨(R Z1601 u96 96),(R (R (R Z5608 u32 32) u42 42) u96 96),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2635,(R Z6565 u64 64),Z2635,Z2635⟩,⟨Z3359,Z7334,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3428,Z7398,(R u65 Z20 65)⟩,⟨(R u4 Z973 4),(R Z4532 u103 103),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1746,(R (R Z5631 u32 32) u96 96),Z1746,Z1746⟩,⟨(R Z2692 u60 60),(R Z6652 u64 64),(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R (R Z249 u2 2) u14 14),Z3689,(R Z7488 u64 64),(R (R Z249 u2 2) u14 14)⟩,⟨Z1123,(R (R Z5075 u32 32) u96 96),Z1123,Z1123⟩,⟨(R Z2053 u38 38),Z5822,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u53 Z2822 53),Z6833,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3882,(R Z7622 u64 64),(R u4 Z554 4)⟩,⟨(R u121 Z1274 121),(R Z5272 u42 42),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2272,(R Z6208 u75 75),Z2272,Z2272⟩,⟨(R u121 Z2945 121),Z6980,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R (R Z4320 u32 32) u96 96),(R Z7747 u64 64),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1472,(R (R Z5439 u32 32) u96 96),Z1472,Z1472⟩,⟨Z2486,Z6438,Z2486,Z2486⟩,⟨(R Z3180 u64 64),(R Z7235 u75 75),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3500,Z7418,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1012 68),(R Z4570 u42 42),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1817 u103 103),(R (R Z5708 u42 42) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2728 53),(R Z6710 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z306 u15 15),Z3754,Z7516,(R Z306 u15 15)⟩,⟨Z1158,(R (R Z5138 u42 42) u103 103),Z1158,Z1158⟩,⟨(R u121 Z2119 121),Z5978,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2883 u64 64),Z6863,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4154,Z7650,(R u79 (R u78 Z626 78) 79)⟩,⟨Z1319,Z5322,Z1319,Z1319⟩,⟨Z2334,Z6270,Z2334,Z2334⟩,⟨(R u57 Z3010 57),Z7022,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z859,(R (R Z4372 u32 32) u96 96),(R Z7781 u64 64),Z859⟩,⟨(R (R Z1521 u14 14) u32 32),Z5501,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6484,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3246,(R Z7259 u75 75),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3566,Z7437,(R u4 Z154 4)⟩,⟨(R u117 Z1062 117),Z4616,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1914 117),(R Z5741 u103 103),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2748 117),(R (R Z6763 u64 64) u75 75),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3794,Z7550,(R u4 Z353 4)⟩,⟨Z1181,Z5177,Z1181,Z1181⟩,⟨Z2191,Z6046,Z2191,Z2191⟩,⟨Z2907,(R Z6914 u75 75),Z2907,Z2907⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4204 u32 32) u96 96),(R Z7672 u64 64),(R u78 Z686 78)⟩,⟨Z1369,(R (R Z5363 u42 42) u103 103),Z1369,Z1369⟩,⟨Z2407,Z6326,Z2407,Z2407⟩,⟨(R u124 Z3083 124),(R Z7192 u75 75),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z901,(R (R (R Z4432 u32 32) u42 42) u96 96),Z7818,Z901⟩,⟨Z1571,Z5557,Z1571,Z1571⟩,⟨Z2601,Z6541,Z2601,Z2601⟩,⟨Z3317,(R Z7285 u75 75),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z175,Z3613,Z7461,Z175⟩,⟨Z1103,Z4660,Z1103,Z1103⟩,⟨Z1984,(R Z5781 u42 42),Z1984,Z1984⟩,⟨(R u117 Z2784 117),Z6800,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z405 1),Z3835,Z7579,(R u1 Z405 1)⟩,⟨Z1224,(R (R Z5240 u32 32) u96 96),Z1224,Z1224⟩,⟨Z2226,(R Z6098 u64 64),Z2226,Z2226⟩,⟨(R u57 Z2929 57),Z6956,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4272 u103 103),Z7703,(R u79 Z747 79)⟩,⟨(R (R Z1420 u32 32) u60 60),Z5401,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R u79 Z2443 79),Z6378,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨(R u124 Z3099 124),(R Z7213 u75 75),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z941,(R (R Z4456 u32 32) u96 96),(R Z7847 u64 64),Z941⟩,⟨(R u1 Z1677 1),(R (R (R Z5612 u32 32) u42 42) u96 96),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2649,Z6590,Z2649,Z2649⟩,⟨Z3376,Z7347,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3445,Z7402,(R u65 Z24 65)⟩,⟨(R u4 Z982 4),(R Z4548 u103 103),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1770,(R (R Z5636 u32 32) u96 96),Z1770,Z1770⟩,⟨Z2699,(R Z6669 u64 64),Z2699,Z2699⟩⟩,⟨⟨(R u78 Z256 78),Z3722,Z7495,(R u78 Z256 78)⟩,⟨Z1127,(R (R Z5102 u32 32) u96 96),Z1127,Z1127⟩,⟨(R u102 Z2071 102),Z5839,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u117 Z2843 117),Z6839,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u10 (R u4 Z561 4) 10),Z3886,(R Z7632 u64 64),(R u10 (R u4 Z561 4) 10)⟩,⟨(R u121 Z1280 121),Z5287,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u124 Z2280 124),(R Z6224 u75 75),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u57 Z2955 57),(R Z6991 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z797 78),Z4334,Z7754,(R u78 Z797 78)⟩,⟨Z1476,(R Z5460 u103 103),Z1476,Z1476⟩,⟨Z2490,(R Z6448 u64 64),Z2490,Z2490⟩,⟨Z3206,(R Z7240 u75 75),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3527,Z7424,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1018,(R Z4582 u42 42),Z1018,Z1018⟩,⟨(R u4 Z1828 4),(R Z5719 u103 103),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2735 53),Z6722,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u79 Z321 79),Z3760,Z7525,(R u79 Z321 79)⟩,⟨Z1164,(R Z5149 u42 42),Z1164,Z1164⟩,⟨(R u121 Z2126 121),Z5994,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2894,Z6872,Z2894,Z2894⟩⟩,⟨⟨(R u78 Z631 78),Z4167,Z7657,(R u78 Z631 78)⟩,⟨Z1336,(R Z5329 u103 103),Z1336,Z1336⟩,⟨(R Z2344 u110 110),(R Z6292 u64 64),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u57 Z3014 57),Z7028,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z882,Z4390,(R Z7786 u64 64),Z882⟩,⟨(R u78 Z1534 78),(R (R Z5512 u32 32) u96 96),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6493,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3259,(R Z7266 u75 75),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u4 (R Z158 u2 2) 4),Z3582,(R Z7443 u64 64),(R u4 (R Z158 u2 2) 4)⟩,⟨(R u117 Z1069 117),Z4624,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u102 Z1957 102),(R Z5749 u103 103),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u117 Z2752 117),Z6780,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3803,Z7555,(R u68 Z367 68)⟩,⟨Z1192,(R Z5198 u42 42),Z1192,Z1192⟩,⟨Z2198,Z6058,Z2198,Z2198⟩,⟨Z2911,(R Z6931 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u110 110),Z4220,(R Z7677 u64 64),(R (R u78 (R Z701 u74 74) 78) u110 110)⟩,⟨Z1389,(R Z5376 u42 42),Z1389,Z1389⟩,⟨Z2415,Z6340,Z2415,Z2415⟩,⟨(R u124 Z3087 124),(R Z7196 u75 75),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z911,(R (R Z4439 u32 32) u96 96),Z7824,Z911⟩,⟨Z1592,(R (R (R Z5599 u32 32) u96 96) u103 103),Z1592,Z1592⟩,⟨Z2607,Z6546,Z2607,Z2607⟩,⟨Z3335,(R (R Z7292 u64 64) u75 75),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z193 1),Z3635,Z7469,(R u1 Z193 1)⟩,⟨Z1108,Z4676,Z1108,Z1108⟩,⟨Z1998,Z5792,Z1998,Z1998⟩,⟨(R u117 Z2788 117),Z6806,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R (R u10 (R Z461 u2 2) 10) u14 14),Z3854,Z7588,(R (R u10 (R Z461 u2 2) 10) u14 14)⟩,⟨(R Z1232 u96 96),(R (R Z5245 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2238 u75 75),(R Z6174 u75 75),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R u121 Z2933 121),Z6961,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u79 (R Z754 u75 75) 79),Z4282,Z7712,(R u79 (R Z754 u75 75) 79)⟩,⟨(R u124 Z1429 124),Z5406,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u46 Z2455 46),(R Z6400 u64 64),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨(R u124 Z3103 124),(R Z7219 u75 75),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z948,(R (R Z4466 u32 32) u96 96),Z948,Z948⟩,⟨(R u65 Z1698 65),(R (R Z5617 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2661,Z6606,Z2661,Z2661⟩,⟨Z3385,(R Z7361 u64 64),Z3385,Z3385⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40340 ok40340)

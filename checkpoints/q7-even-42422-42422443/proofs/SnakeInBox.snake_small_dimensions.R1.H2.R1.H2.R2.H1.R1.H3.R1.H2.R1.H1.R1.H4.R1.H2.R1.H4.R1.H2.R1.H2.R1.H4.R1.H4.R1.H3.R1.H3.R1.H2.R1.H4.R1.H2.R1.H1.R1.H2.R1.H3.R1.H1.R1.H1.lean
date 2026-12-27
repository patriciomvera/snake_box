import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s36657 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522871) (lf 127553684439066) (lf 90117)) (node (lf 125905692598437) (lf 1080983766396960858) (lf 125905692598437) (lf 125905692598437)) (node (lf 15503777987) (lf 1117019159478976566) (lf 15503777987) (lf 15503777987)) (node (lf 8781695141208057757862) (lf 124808529051708) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 7379454317793767374980) (lf 3391845) (lf 14765293604) (lf 7379454317793767374980)) (node (lf 90673421238059478307651620) (lf 981879282806997036) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854109071898083468) (lf 9150666036628746534988) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1663147) (lf 7674566187574735667212) (lf 1663147) (lf 1663147))) (node (node (lf 12013707411) (lf 1035922481221517356) (lf 15570108472) (lf 12013707411)) (node (lf 16174686377) (lf 7527109347266800336942) (lf 16174686377) (lf 16174686377)) (node (lf 5973254165) (lf 124803965485068) (lf 5973254165) (lf 5973254165)) (node (lf 2007267) (lf 91268994875406) (lf 2007267) (lf 2007267))) (node (node (lf 14832279693) (lf 126452897726518) (lf 14832279693) (lf 14832279693)) (node (lf 11584834534455804051498) (lf 1035926877187522612) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 17114587355) (lf 16845586458) (lf 17114587355) (lf 17114587355)) (node (lf 3416479) (lf 720658407778156566) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1204363) (lf 3350935) (lf 87964957212704) (lf 1204363)) (node (lf 783718705347707014) (lf 139653010219104) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15638012103) (lf 1035930175722405946) (lf 15638012103) (lf 15638012103)) (node (lf 108807456308923179341512744) (lf 15235317828) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1155085) (lf 3539307) (lf 7969849215037097885734) (lf 1155085)) (node (lf 1062946280693858444) (lf 8043699245025388494892) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040845455) (lf 1117018059967332438) (lf 16040845455) (lf 16040845455)) (node (lf 15906676941) (lf 882782497342455820) (lf 15906676941) (lf 15906676941))) (node (node (lf 5838675991) (lf 95666572017710) (lf 114361960628286) (lf 5838675991)) (node (lf 1482805) (lf 1080959575597432878) (lf 1482805) (lf 1482805)) (node (lf 8120901719) (lf 1022435872199081998) (lf 8120901719) (lf 8120901719)) (node (lf 2023543) (lf 114358739402766) (lf 2023543) (lf 2023543))) (node (node (lf 6375858209) (lf 981886982274367546) (lf 6375858209) (lf 6375858209)) (node (lf 1423171021246464044) (lf 9150611980239078457396) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 123710025113761) (lf 1044959918857977888) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162383) (lf 91269531746326) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1105927) (lf 3260753) (lf 8560172043696106668064) (lf 1105927)) (node (lf 11342766245) (lf 1117019160485757030) (lf 11342766245) (lf 11342766245)) (node (lf 1663171) (lf 8855464078357723643962) (lf 1663171) (lf 1663171)) (node (lf 136905372803273) (lf 124809335472216) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9961448974183116652550) (lf 3408249) (lf 11811618864) (lf 9961448974183116652550)) (node (lf 131403519221927) (lf 1144034163662995500) (lf 131403519221927) (lf 131403519221927)) (node (lf 12396644407632368042000) (lf 1144039664308224090) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1958063) (lf 8191020979543525720078) (lf 1958063) (lf 1958063))) (node (node (lf 5972959257) (lf 98965106638900) (lf 127556503011396) (lf 5972959257)) (node (lf 1098977826827436180) (lf 9150620984139798331438) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 136354006106264) (lf 1022405086409916438) (lf 136354006106264) (lf 136354006106264)) (node (lf 1693419988264484952) (lf 7010501419716539875348) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 6509830161) (lf 139650459451399) (lf 6509830161) (lf 6509830161)) (node (lf 12752126112) (lf 139650459451446) (lf 12752126112) (lf 12752126112)) (node (lf 1892579) (lf 1022413883576811558) (lf 1892579) (lf 1892579)) (node (lf 3244321) (lf 990899680227917846) (lf 3244321) (lf 3244321)))) (node (node (node (lf 79791760605869320014184452) (lf 3277145) (lf 8560081973902582349860) (lf 79791760605869320014184452)) (node (lf 11611234443) (lf 8043564137036567134252) (lf 11611234443) (lf 11611234443)) (node (lf 112713566560397) (lf 8265123241897275113548) (lf 112713566560397) (lf 112713566560397)) (node (lf 811051) (lf 5903597691702104670220) (lf 811051) (lf 811051))) (node (node (lf 11879456911) (lf 8925921287) (lf 14765391920) (lf 11879456911)) (node (lf 62125695688745) (lf 6862999539014284247086) (lf 62125695688745) (lf 62125695688745)) (node (lf 132506252353737) (lf 1144040764490956900) (lf 132506252353737) (lf 132506252353737)) (node (lf 132506789224625) (lf 990876589946519566) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12550627475) (lf 139650057429044) (lf 14765719640) (lf 12550627475)) (node (lf 93694038668630720082395158) (lf 837768492509249588) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9224371956933029609626) (lf 10067140630) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3113068) (lf 9932603412) (lf 3113068) (lf 3113068))) (node (node (lf 12013838499) (lf 126452763508822) (lf 12013838499) (lf 12013838499)) (node (lf 6778626117) (lf 1008926169741606966) (lf 6778626117) (lf 6778626117)) (node (lf 9003074085041039229124) (lf 1044959919931719728) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3522861) (lf 87971265249306) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 286731) (lf 3277113) (lf 8560027928508030550048) (lf 286731)) (node (lf 8412490009117514285188) (lf 1026943869403299936) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5436416071) (lf 139654620708918) (lf 5436416071) (lf 5436416071)) (node (lf 62129454243941) (lf 124809468690492) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 2885787659) (lf 3359079) (lf 8560081975002093977638) (lf 2885787659)) (node (lf 97318390292645) (lf 1116987273641377836) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966988999) (lf 1026940568519524438) (lf 14966988999) (lf 14966988999)) (node (lf 925805) (lf 7674584201973245181964) (lf 925805) (lf 925805))) (node (node (lf 14161207443) (lf 139649519812613) (lf 12751192124) (lf 14161207443)) (node (lf 3691421747) (lf 8412553062806469427246) (lf 3691421747) (lf 3691421747)) (node (lf 186922882859028) (lf 1022435872064864268) (lf 186922882859028) (lf 186922882859028)) (node (lf 2023651) (lf 120955808972814) (lf 2023651) (lf 2023651))) (node (node (lf 120957017735308) (lf 131950455947318) (lf 120957017735308) (lf 120957017735308)) (node (lf 11584834533905444192282) (lf 8265123228703135580212) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 53332690018337) (lf 124805307629600) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178761) (lf 990879889018322966) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597587) (lf 3260741) (lf 999887084515164192) (lf 1597587)) (node (lf 1035923583015338118) (lf 1080989262411497479) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14564335817) (lf 8265123232001670463546) (lf 14564335817) (lf 14564335817)) (node (lf 136904835916005) (lf 1022439174492110918) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 9887797121270128132100) (lf 3441009) (lf 990899681301659686) (lf 9887797121270128132100)) (node (lf 26941189316623) (lf 1144026467081486380) (lf 26941189316623) (lf 26941189316623)) (node (lf 1071978771065159822) (lf 139653412601942) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 7584211047) (lf 104463000387596) (lf 7584211047) (lf 7584211047))) (node (node (lf 83573018345606) (lf 1026916381478387758) (lf 1044956072580546622) (lf 83573018345606)) (node (lf 33538930286629) (lf 8855419035764380090414) (lf 33538930286629) (lf 33538930286629)) (node (lf 8120967257) (lf 1022405086275698708) (lf 8120967257) (lf 8120967257)) (node (lf 7986798679) (lf 122055320911886) (lf 7986798679) (lf 7986798679))) (node (node (lf 4228079631) (lf 1026922978548154426) (lf 4228079631) (lf 4228079631)) (node (lf 4228341807) (lf 1144040761269731380) (lf 4228341807) (lf 4228341807)) (node (lf 123709622460577) (lf 1022408385884373028) (lf 123709622460577) (lf 123709622460577)) (node (lf 3277077) (lf 972859988790149142) (lf 3277077) (lf 3277077)))) (node (node (node (lf 581639) (lf 3424597) (lf 108862389141536) (lf 581639)) (node (lf 15637749925) (lf 139653412872294) (lf 15637749925) (lf 15637749925)) (node (lf 14698504331) (lf 9150620990736868098106) (lf 14698504331) (lf 14698504331)) (node (lf 8855486620552901755048) (lf 15235481688) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1140973581) (lf 3506553) (lf 990896383437815856) (lf 1140973581)) (node (lf 105015105904783) (lf 9150593961442522431532) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027432137) (lf 1144046261378089050) (lf 14027432137) (lf 14027432137)) (node (lf 62129722499121) (lf 675618013189423118) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14563877015) (lf 1008905281503756340) (lf 118760544075846) (lf 14563877015)) (node (lf 31339772796967) (lf 1144050656471875630) (lf 31339772796967) (lf 31339772796967)) (node (lf 1558297154224275530) (lf 124804636540950) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 13872496543862660726840) (lf 7010510426915794632724) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1319057) (lf 1035940073541779532) (lf 1319057) (lf 1319057)) (node (lf 97322144410151951708749891) (lf 1026932871938015286) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 59930430971973) (lf 1022431475763118118) (lf 59930430971973) (lf 59930430971973)) (node (lf 3178789) (lf 114359276273686) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1384583) (lf 3391835) (lf 120957285367844) (lf 1384583)) (node (lf 12550758563) (lf 1144009974406823980) (lf 12550758563) (lf 12550758563)) (node (lf 114912724033677) (lf 8412724216084984234060) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941731) (lf 7674485122781442850828) (lf 1941731) (lf 1941731))) (node (node (lf 14026940557) (lf 783720902222528556) (lf 14764441656) (lf 14026940557)) (node (lf 11215841098488869093392) (lf 8855247898978539700270) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 712787) (lf 9150666050922397696102) (lf 712787) (lf 712787)) (node (lf 1085498367919390896) (lf 720654009463209998) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14698373275) (lf 102263641554998) (lf 15571058792) (lf 14698373275)) (node (lf 31339772813353) (lf 8486340042399976734772) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101305051) (lf 1130491477735243802) (lf 15101305051) (lf 15101305051)) (node (lf 25502253116) (lf 118757188632596) (lf 25502253116) (lf 25502253116))) (node (node (lf 8338730055520019054755) (lf 131950455947350) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 918844288368394372) (lf 1117012562409111606) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9003074083391570215076) (lf 124807857881144) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522863) (lf 96767358402586) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1138821) (lf 3440955) (lf 8191102054232423186464) (lf 1138821)) (node (lf 1368103) (lf 1080987064931844192) (lf 1368103) (lf 1368103)) (node (lf 5973286981) (lf 8412634134196832010298) (lf 5973286981) (lf 5973286981)) (node (lf 62129454243913) (lf 2056252) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 11476770955) (lf 3506535) (lf 120957419585574) (lf 11476770955)) (node (lf 130304007577765) (lf 8043618180232095678508) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966988943) (lf 139652607197270) (lf 14966988943) (lf 14966988943)) (node (lf 7315693645) (lf 7010510422517748121612) (lf 7315693645) (lf 7315693645))) (node (node (lf 1220629) (lf 810743599364210734) (lf 13959299132) (lf 1220629)) (node (lf 3691405331) (lf 918829987267182638) (lf 3691405331) (lf 3691405331)) (node (lf 48934106488855) (lf 1022399588314824718) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056371) (lf 999877188910546958) (lf 2056371) (lf 2056371))) (node (node (lf 2214813711) (lf 136348502523958) (lf 2214813711) (lf 2214813711)) (node (lf 1126004372998078618) (lf 1144034164199866420) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1585320401457315872) (lf 1022424878290599968) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3293449) (lf 90170020102166) (lf 3293449) (lf 3293449)))) (node (node (node (lf 106501) (lf 3260743) (lf 999887084515196960) (lf 106501)) (node (lf 3825541159) (lf 1117018060974129252) (lf 3825541159) (lf 3825541159)) (node (lf 1663051) (lf 9150566947541339553850) (lf 1663051) (lf 1663051)) (node (lf 132506789404841) (lf 1022435876628267088) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 112711552835723) (lf 3391859) (lf 118758396592166) (lf 112711552835723)) (node (lf 91277957943850287122169870) (lf 1035922479141011500) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53331750395977) (lf 8412724223781565628506) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114734831) (lf 114358605185036) (lf 17114734831) (lf 17114734831))) (node (node (lf 1677910037) (lf 1116988374025961518) (lf 108864805060676) (lf 1677910037)) (node (lf 11363464596172608782372) (lf 8855446057362144362542) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 66526963769417) (lf 124804502355988) (lf 66526963769417) (lf 66526963769417)) (node (lf 17114800375) (lf 82473304375316) (lf 17114800375) (lf 17114800375))) (node (node (lf 6375530511) (lf 1080966172666970117) (lf 6375530511) (lf 6375530511)) (node (lf 17114325167) (lf 918836583665713206) (lf 17114325167) (lf 17114325167)) (node (lf 1013431976714698912) (lf 1022424878559035428) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3211543) (lf 120956345876502) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1630343) (lf 3408215) (lf 14765260832) (lf 1630343)) (node (lf 3154485291) (lf 139654083944560) (lf 3154485291) (lf 3154485291)) (node (lf 12249124497688531386436) (lf 1144050657277182010) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 909421) (lf 1859804) (lf 909421) (lf 909421))) (node (node (lf 2214731789) (lf 3391869) (lf 7969930285327948841008) (lf 2214731789)) (node (lf 8781442908838841073806) (lf 9150611975841031946284) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16174948553) (lf 9150612004428334268512) (lf 16174948553) (lf 16174948553)) (node (lf 13577312605488510795824) (lf 7674521152677973508110) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 972865490711134356) (lf 1035926879268028468) (lf 127556637229126) (lf 972865490711134356)) (node (lf 65425170178103) (lf 981883680853508148) (lf 65425170178103) (lf 65425170178103)) (node (lf 12765570287405265141786) (lf 1022431474689376278) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 136905708437736) (lf 8191147083631627206676) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 15100813457) (lf 139651667558407) (lf 15100813457) (lf 15100813457)) (node (lf 13624729795) (lf 139651667558454) (lf 13624729795) (lf 13624729795)) (node (lf 13134568224772871192612) (lf 16845684774) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3309861) (lf 14765178902) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1384581) (lf 3539291) (lf 120957285400612) (lf 1384581)) (node (lf 26941055131661) (lf 8043591158634331406380) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793800333) (lf 1144037464345411660) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958115) (lf 81373255860236) (lf 1958115) (lf 1958115))) (node (node (lf 1204243) (lf 94561624227847) (lf 120959432949816) (lf 1204243)) (node (lf 132503030849709) (lf 95663283421230) (lf 132503030849709) (lf 132503030849709)) (node (lf 6107619411) (lf 1022395190134030348) (lf 6107619411) (lf 6107619411)) (node (lf 974931) (lf 7674566188674247294990) (lf 974931) (lf 974931))) (node (node (lf 10805797005) (lf 119855693643830) (lf 10805797005) (lf 10805797005)) (node (lf 11511025036863824265240) (lf 918833285802065972) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1826911) (lf 124804905009178) (lf 1826911) (lf 1826911)) (node (lf 1148555360443678942) (lf 5903651740395191353366) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 55528894341157) (lf 17046741078) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026932878649892996) (lf 1080987063388209206) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 108203214782563847118798918) (lf 127558583386168) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3309873) (lf 8191210137324945391642) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1138823) (lf 3195197) (lf 7969786161343779700768) (lf 1138823)) (node (lf 56628540203047) (lf 1117015861950873696) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047159881) (lf 1144026468021010490) (lf 7047159881) (lf 7047159881)) (node (lf 66527500738633) (lf 1130525565012131902) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 13624270987) (lf 3309929) (lf 882796790993616934) (lf 13624270987)) (node (lf 1062946280693907620) (lf 8855274919476792344620) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14966939791) (lf 1117015860944044118) (lf 14966939791) (lf 14966939791)) (node (lf 7315497005) (lf 96766418878476) (lf 7315497005) (lf 7315497005))) (node (node (lf 12147925139) (lf 837765197128482862) (lf 14898937916) (lf 12147925139)) (node (lf 12148170899) (lf 1144026467215704110) (lf 12148170899) (lf 12148170899)) (node (lf 103367511405016791359471638) (lf 1022413881966198798) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 9224480056518695862450) (lf 104463134605326) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 4228128791) (lf 918836587491065914) (lf 4228128791) (lf 4228128791)) (node (lf 33539064504365) (lf 9150593965840568942644) (lf 33539064504365) (lf 33539064504365)) (node (lf 123710025212113) (lf 120957017284640) (lf 123710025212113) (lf 123710025212113)) (node (lf 3244301) (lf 7305658333195195957270) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1155205) (lf 3457357) (lf 8191210140623480274976) (lf 1155205)) (node (lf 7046766629) (lf 139653278654564) (lf 7046766629) (lf 7046766629)) (node (lf 1679563) (lf 8855446063959214129210) (lf 1679563) (lf 1679563)) (node (lf 132506789388489) (lf 13959454800) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7527046280383705464964) (lf 3539315) (lf 127554489745446) (lf 7527046280383705464964)) (node (lf 105015240155307) (lf 8265123224305089069100) (lf 105015240155307) (lf 105015240155307)) (node (lf 62127843418129) (lf 1144037465284935770) (lf 62127843418129) (lf 62127843418129)) (node (lf 1958119) (lf 122055186694156) (lf 1958119) (lf 1958119))) (node (node (lf 2214797333) (lf 139649654775854) (lf 118760409858116) (lf 2214797333)) (node (lf 134702322458773) (lf 8855464071760653877294) (lf 134702322458773) (lf 134702322458773)) (node (lf 136904298930329) (lf 1044959918052671508) (lf 136904298930329) (lf 136904298930329)) (node (lf 2039929) (lf 720657308266528788) (lf 2039929) (lf 2039929))) (node (node (lf 10551960982613844508694) (lf 1116994971095728186) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 12752126112) (lf 1026922976333217846) (lf 12752126112) (lf 12752126112)) (node (lf 843875) (lf 1022439172210409508) (lf 843875) (lf 843875)) (node (lf 3408159) (lf 7969849206241004863510) (lf 3408159) (lf 3408159)))) (node (node (node (lf 335889) (lf 3539287) (lf 747687702123823140) (lf 335889)) (node (lf 3154468875) (lf 139654620831864) (lf 3154468875) (lf 3154468875)) (node (lf 12249124497688531337228) (lf 1035940071327055948) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 909411) (lf 16846143582) (lf 909411) (lf 909411))) (node (node (lf 5436088337) (lf 3506557) (lf 990910677089189936) (lf 5436088337)) (node (lf 1450033) (lf 9150666019036560490540) (lf 1450033) (lf 1450033)) (node (lf 123709085556937) (lf 1144040764222521440) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507191877809) (lf 5903651735997144842254) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 6107127819) (lf 1116991671687872519) (lf 14765654096) (lf 6107127819)) (node (lf 30239992635415) (lf 1080962874132054068) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610245066907) (lf 124809334931478) (lf 122610245066907) (lf 122610245066907)) (node (lf 136905574121688) (lf 120956211626004) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 2886000675) (lf 123154228576342) (lf 2886000675) (lf 2886000675)) (node (lf 1613893) (lf 126450683002934) (lf 1613893) (lf 1613893)) (node (lf 134705812644037) (lf 972874283179769904) (lf 134705812644037) (lf 134705812644037)) (node (lf 3309863) (lf 7231844337501482516506) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1646737) (lf 3440993) (lf 104464611000356) (lf 1646737)) (node (lf 26941055082509) (lf 1144013272941756460) (lf 26941055082509) (lf 26941055082509)) (node (lf 8117504253868195217548) (lf 1144039663368699980) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1859787) (lf 990874390789013516) (lf 1859787) (lf 1859787))) (node (node (lf 1812127763) (lf 94563771711495) (lf 14496235576) (lf 1812127763)) (node (lf 11879686313) (lf 1035923578652377134) (lf 11879686313) (lf 11879686313)) (node (lf 119860928987282) (lf 1022407284762116108) (lf 119860928987282) (lf 119860928987282)) (node (lf 679987) (lf 6493992582353198022670) (lf 679987) (lf 679987))) (node (node (lf 14832328845) (lf 125353251864630) (lf 14832328845) (lf 14832328845)) (node (lf 1531963) (lf 1144026467618357300) (lf 1531963) (lf 1531963)) (node (lf 6376087639) (lf 124809334964250) (lf 6376087639) (lf 6376087639)) (node (lf 9408965512754617893054) (lf 990876590483390486) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 99517413499043) (lf 1008926172358901850) (lf 99517413499043) (lf 99517413499043)) (node (lf 12027664485213765386246) (lf 1080989262411497526) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 128108608413863) (lf 104460248924220) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359031) (lf 118757591285786) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 548869) (lf 3178809) (lf 6125057710773940551712) (lf 548869)) (node (lf 125906229469349) (lf 1117012563281772634) (lf 125906229469349) (lf 125906229469349)) (node (lf 1035937878814244998) (lf 139653412601910) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9076843046387410583718) (lf 118753900298300) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1138699) (lf 3424613) (lf 127554355527716) (lf 1138699)) (node (lf 90673421184014633310388236) (lf 1008900880973873196) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14027415751) (lf 1144046260438564940) (lf 14027415751) (lf 14027415751)) (node (lf 9224444023323630321834) (lf 8191075021639542636556) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14161191059) (lf 1035922481355735084) (lf 972881979022753852) (lf 14161191059)) (node (lf 16174686353) (lf 837765193974366254) (lf 16174686353) (lf 16174686353)) (node (lf 186922882973764) (lf 1130511268005314572) (lf 186922882973764) (lf 186922882973764)) (node (lf 2007251) (lf 792711603769704462) (lf 2007251) (lf 2007251))) (node (node (lf 87971266199692) (lf 131948911968261) (lf 87971266199692) (lf 87971266199692)) (node (lf 11584834534455804051482) (lf 1080962874132316212) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 139653010940122) (lf 1022407286104293408) (lf 139653010940122) (lf 139653010940122)) (node (lf 3514795) (lf 7010483406417541988374) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335435) (lf 3547567) (lf 882793492458700832) (lf 1335435)) (node (lf 8486285992611741450374) (lf 1035953267547095140) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027399365) (lf 1080966172667199546) (lf 14027399365) (lf 14027399365)) (node (lf 108807751456828358694338600) (lf 16845930564) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9887652990688889487364) (lf 3285391) (lf 990896382766727206) (lf 9887652990688889487364)) (node (lf 1433647) (lf 8265060173910305767468) (lf 1433647) (lf 1433647)) (node (lf 1071978771065159878) (lf 139653278367830) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 15906676909) (lf 999876089398919180) (lf 15906676909) (lf 15906676909))) (node (node (lf 5838659603) (lf 981880385204600878) (lf 990910678028714046) (lf 5838659603)) (node (lf 31339638579221) (lf 1116988373153267758) (lf 31339638579221) (lf 31339638579221)) (node (lf 53332287348809) (lf 124809334865934) (lf 53332287348809) (lf 53332287348809)) (node (lf 8121147495) (lf 118756785979406) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812127759) (lf 1008908577555300357) (lf 1812127759) (lf 1812127759)) (node (lf 1564735) (lf 1144039661758087220) (lf 1564735) (lf 1564735)) (node (lf 123709890961617) (lf 10738229280) (lf 123709890961617) (lf 123709890961617)) (node (lf 3178773) (lf 8191147084731138834454) (lf 3178773) (lf 3178773)))) (node (node (node (lf 122887) (lf 3342673) (lf 107762877497376) (lf 122887)) (node (lf 11879653543) (lf 139653412601861) (lf 11879653543) (lf 11879653543)) (node (lf 1794251) (lf 9150611983537613340730) (lf 1794251) (lf 1794251)) (node (lf 136905372803241) (lf 1022439175700070488) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11745222795) (lf 3424633) (lf 120958090706992) (lf 11745222795)) (node (lf 105015240155279) (lf 8412724198492798189612) (lf 105015240155279) (lf 105015240155279)) (node (lf 12396716465226405969936) (lf 8855473103149164445786) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1974385) (lf 81373390077966) (lf 1974385) (lf 1974385))) (node (node (lf 5973155865) (lf 837768495663366196) (lf 990906280519008326) (lf 5973155865)) (node (lf 1098977826827436180) (lf 1144040760867078190) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1117015867454455960) (lf 1022408384944848918) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1693419988264484920) (lf 990882087907393556) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 1297089471455625232) (lf 112159112216652) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1441952) (lf 112155958018102) (lf 1441952) (lf 1441952)) (node (lf 1859779) (lf 124805710282790) (lf 1859779) (lf 1859779)) (node (lf 3277089) (lf 107762206408726) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1106053) (lf 3293529) (lf 96768029491236) (lf 1106053)) (node (lf 11745452195) (lf 8264925065921484406828) (lf 11745452195) (lf 11745452195)) (node (lf 121509793849485) (lf 8855419052257054507084) (lf 121509793849485) (lf 121509793849485)) (node (lf 614443) (lf 6051171644292049518604) (lf 614443) (lf 614443))) (node (node (lf 14026940559) (lf 17046757381) (lf 122057602613296) (lf 14026940559)) (node (lf 62125695688721) (lf 810743596210094126) (lf 62125695688721) (lf 62125695688721)) (node (lf 132506252353681) (lf 9150666049822886068324) (lf 132506252353681) (lf 132506252353681)) (node (lf 1085498367919587536) (lf 8191048001141289992206) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14698111123) (lf 102258474139653) (lf 122060286967896) (lf 14698111123)) (node (lf 93696104730989123407855654) (lf 8043618184630142189620) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224362949183415074970) (lf 15234940950) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 25502253116) (lf 104463537258516) (lf 25502253116) (lf 25502253116))) (node (node (lf 11476983971) (lf 126450683002887) (lf 11476983971) (lf 11476983971)) (node (lf 97926681079912863791333380) (lf 1026940568519524406) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074085041039229092) (lf 15235153968) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3408175) (lf 738675005310926874) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 286739) (lf 3309881) (lf 90170691190816) (lf 286739)) (node (lf 8412526037914533249156) (lf 1035951068523839584) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973286983) (lf 918836584336949306) (lf 5973286983) (lf 5973286983)) (node (lf 66527500755045) (lf 127558583386172) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5033271307) (lf 3408231) (lf 96768163708966) (lf 5033271307)) (node (lf 97318390292621) (lf 139649519894572) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040730823) (lf 1035947767908483158) (lf 16040730823) (lf 16040730823)) (node (lf 7584194637) (lf 8191093036038052151308) (lf 7584194637) (lf 7584194637))) (node (node (lf 12013756563) (lf 139649520541740) (lf 120959432949820) (lf 12013756563)) (node (lf 3959857203) (lf 8855274920576303972398) (lf 3959857203) (lf 3959857203)) (node (lf 48934106587207) (lf 1022439170599796748) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023635) (lf 999877188910514190) (lf 2023635) (lf 2023635))) (node (node (lf 120956615032972) (lf 136347495350277) (lf 120956615032972) (lf 120956615032972)) (node (lf 105015911276699) (lf 8486484157588052852788) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332689952801) (lf 87967574491168) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211529) (lf 8191075027137100775446) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597603) (lf 3342661) (lf 1044923081459957792) (lf 1597603)) (node (lf 1384489) (lf 1080989263955099748) (lf 1384489) (lf 1384489)) (node (lf 15638077641) (lf 8412697184591615311930) (lf 15638077641) (lf 15638077641)) (node (lf 128108608659657) (lf 1044959921408114758) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 9887797121270329483268) (lf 3457393) (lf 107763280150566) (lf 9887797121270329483268)) (node (lf 34637904994319) (lf 981879282807259180) (lf 34637904994319) (lf 34637904994319)) (node (lf 1071978771065127054) (lf 1117024657037197398) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 7584210991) (lf 7674728317161321299980) (lf 7584210991) (lf 7584210991))) (node (node (lf 10201784454) (lf 1035923580867362862) (lf 14765506622) (lf 10201784454)) (node (lf 33538930286613) (lf 9150566940944269787182) (lf 33538930286613) (lf 33538930286613)) (node (lf 6510288921) (lf 1022407285298987028) (lf 6510288921) (lf 6510288921)) (node (lf 7986798647) (lf 127552879132686) (lf 7986798647) (lf 7986798647))) (node (node (lf 6375563279) (lf 1026922978682372154) (lf 6375563279) (lf 6375563279)) (node (lf 4228309039) (lf 9150666023434607001652) (lf 4228309039) (lf 4228309039)) (node (lf 1013431976714764496) (lf 1022413883442593828) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3293461) (lf 999881586957025302) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1171591) (lf 3473749) (lf 114359947362336) (lf 1171591)) (node (lf 15637815465) (lf 1117024657909678192) (lf 15637815465) (lf 15637815465)) (node (lf 1679437) (lf 1144040761672384570) (lf 1679437) (lf 1679437)) (node (lf 9150634525732254580904) (lf 16846094424) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 2214731791) (lf 3187075) (lf 104465416306736) (lf 2214731791)) (node (lf 105015105872015) (lf 1144037462197927980) (lf 105015105872015) (lf 105015105872015)) (node (lf 15101206733) (lf 1144050659424665690) (lf 15101206733) (lf 15101206733)) (node (lf 62129454063665) (lf 675618013457858574) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10805780629) (lf 1026919680013271092) (lf 999920076843630662) (lf 10805780629)) (node (lf 31339772796951) (lf 837768490630168628) (lf 31339772796951) (lf 31339772796951)) (node (lf 1558297154224275482) (lf 82470016352278) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 136905775456473) (lf 990883187419037716) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 15100813457) (lf 1117004865827602437) (lf 15100813457) (lf 15100813457)) (node (lf 13356277955) (lf 1035940071326974006) (lf 13356277955) (lf 13356277955)) (node (lf 57731139018789) (lf 1022435873809694758) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195173) (lf 990910675344359446) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1646727) (lf 3440987) (lf 1044925280483213348) (lf 1646727)) (node (lf 12550758539) (lf 810742494550982700) (lf 12550758539) (lf 12550758539)) (node (lf 130306960662733) (lf 8486511192379956658252) (lf 130306960662733) (lf 130306960662733)) (node (lf 2056429) (lf 8190993956846249820172) (lf 2056429) (lf 2056429))) (node (node (lf 11879587985) (lf 810742499852582956) (lf 491576) (lf 11879587985)) (node (lf 11216124826914795094032) (lf 9150395804158429397038) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 745555) (lf 1144046262183395430) (lf 745555) (lf 745555)) (node (lf 1085498367650955440) (lf 720654009731645454) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 120409073868939) (lf 112159112134710) (lf 127558247841886) (lf 120409073868939)) (node (lf 66524279136309) (lf 8855274923874838855732) (lf 66524279136309) (lf 66524279136309)) (node (lf 14832853197) (lf 1022408385213284378) (lf 14832853197) (lf 14832853197)) (node (lf 25502253116) (lf 14765162516) (lf 25502253116) (lf 25502253116))) (node (node (lf 1351717) (lf 136348368306262) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 139652607197238) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 124808529051704) (lf 1892455) (lf 1892455)) (node (lf 3211569) (lf 10335223834) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204357) (lf 3473723) (lf 8560036935707285307424) (lf 1204357)) (node (lf 30239321546787) (lf 1117015860944044037) (lf 30239321546787) (lf 30239321546787)) (node (lf 7047028805) (lf 8486421110491804434490) (lf 7047028805) (lf 7047028805)) (node (lf 62129454243881) (lf 1022431477373730878) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 13624254603) (lf 3539303) (lf 1044926379994841126) (lf 13624254603)) (node (lf 130304007577741) (lf 8264979109117012951084) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040730767) (lf 1026943867054456918) (lf 16040730767) (lf 16040730767)) (node (lf 7315693613) (lf 91268860657676) (lf 7315693613) (lf 7315693613))) (node (node (lf 3556941843) (lf 810743599498428462) (lf 14496235580) (lf 3556941843)) (node (lf 3959840787) (lf 8265060175009817395246) (lf 3959840787) (lf 3959840787)) (node (lf 52232641372183) (lf 1022401787338113038) (lf 52232641372183) (lf 52232641372183)) (node (lf 1859795) (lf 9529950222) (lf 1859795) (lf 1859795))) (node (node (lf 4228128795) (lf 17046741046) (lf 4228128795) (lf 4228128795)) (node (lf 1126004372998013082) (lf 8412724202890844700724) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1585320401457250336) (lf 1022425977802244128) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3326217) (lf 6494001593950499291158) (lf 3326217) (lf 3326217)))) (node (node (node (lf 172037) (lf 3293511) (lf 10737909792) (lf 172037)) (node (lf 7046766631) (lf 139653278367749) (lf 7046766631) (lf 7046766631)) (node (lf 6107537483) (lf 1144034164602519610) (lf 6107537483) (lf 6107537483)) (node (lf 136904835915977) (lf 124809335406672) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11611021453) (lf 3424627) (lf 999920074696146982) (lf 11611021453)) (node (lf 91277957943850287122137102) (lf 1080958476085805100) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 62127843418185) (lf 8486511200076538052698) (lf 62127843418185) (lf 62127843418185)) (node (lf 1974511) (lf 118756651761676) (lf 1974511) (lf 1974511))) (node (node (lf 2214797335) (lf 1116988374160179246) (lf 7969930296323065118788) (lf 2214797335)) (node (lf 11363464596172608782356) (lf 9150593962542034059310) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 66526963769369) (lf 1130511268542185492) (lf 66526963769369) (lf 66526963769369)) (node (lf 16712130791) (lf 84672327663636) (lf 16712130791) (lf 16712130791))) (node (node (lf 6375858199) (lf 1080966174076698682) (lf 6375858199) (lf 6375858199)) (node (lf 140200551866543) (lf 102260353220662) (lf 140200551866543) (lf 140200551866543)) (node (lf 1013431976446263456) (lf 1130511269615927332) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3227927) (lf 999881586957058070) (lf 3227927) (lf 3227927)))) (node (node (node (lf 598023) (lf 3424599) (lf 122056528871456) (lf 598023)) (node (lf 3959791659) (lf 139654083772423) (lf 3959791659) (lf 3959791659)) (node (lf 12248998395249496195084) (lf 981896874993303628) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 893027) (lf 2056412) (lf 893027) (lf 893027))) (node (node (lf 3288473613) (lf 3416479) (lf 990906279042613296) (lf 3288473613)) (node (lf 8781505959783715651726) (lf 1144039661221216300) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16175079633) (lf 1144039664710877280) (lf 16175079633) (lf 16175079633)) (node (lf 13577312604388730732592) (lf 990874390923231246) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1269787) (lf 1035926879402246196) (lf 8560262142076933308496) (lf 1269787)) (node (lf 31339772698647) (lf 1008905279020384308) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610379350227) (lf 972859989528608790) (lf 122610379350227) (lf 122610379350227)) (node (lf 136905708437720) (lf 96766955749396) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1335331) (lf 139651668041804) (lf 1335331) (lf 1335331)) (node (lf 14161600707) (lf 119852807929910) (lf 14161600707) (lf 14161600707)) (node (lf 134706081112293) (lf 124806381404208) (lf 134706081112293) (lf 134706081112293)) (node (lf 3162407) (lf 122055857782806) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1646725) (lf 3318163) (lf 999889283538452516) (lf 1646725)) (node (lf 24741897609229) (lf 8264952087519248678956) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886822541) (lf 8486529206778466173004) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056431) (lf 6051207673089068548108) (lf 2056431) (lf 2056431))) (node (node (lf 1543675923) (lf 94567060127788) (lf 13288128568) (lf 1543675923)) (node (lf 11879702697) (lf 981880382318624814) (lf 11879702697) (lf 11879702697)) (node (lf 6107586579) (lf 1022399588180606988) (lf 6107586579) (lf 6107586579)) (node (lf 974899) (lf 990879888481452046) (lf 974899) (lf 974899))) (node (node (lf 14832378011) (lf 123154228576310) (lf 14832378011) (lf 14832378011)) (node (lf 11511308765289750364184) (lf 8043699249423435006004) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 53332690034775) (lf 1130507970409906202) (lf 53332690034775) (lf 53332690034775)) (node (lf 1148555360443678910) (lf 7010456384819777716246) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 88253503491431971867082756) (lf 17046355975) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 1117015860944044086) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798886) (lf 811064) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375413) (lf 104463939911706) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204359) (lf 3244349) (lf 990888685782564896) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 139653009899525) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13490512069) (lf 981886979388653626) (lf 13490512069) (lf 13490512069)) (node (lf 66527500738601) (lf 12751495230) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11476885643) (lf 3359083) (lf 972868784883204134) (lf 11476885643)) (node (lf 8707655931444491223180) (lf 9150422824656682041388) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040845511) (lf 139653009899606) (lf 16040845511) (lf 16040845511)) (node (lf 16175177957) (lf 120955674755084) (lf 16175177957) (lf 16175177957))) (node (node (lf 12147957909) (lf 837765197262700590) (lf 15570108476) (lf 12147957909)) (node (lf 12550824099) (lf 981880382318886958) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038389123694614) (lf 124804099702798) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16712114405) (lf 107761669537806) (lf 16712114405) (lf 16712114405))) (node (node (lf 6375612439) (lf 102260353220613) (lf 6375612439) (lf 6375612439)) (node (lf 4094124085) (lf 1144037462734798900) (lf 4094124085) (lf 4094124085)) (node (lf 123710025212065) (lf 124809335013408) (lf 123710025212065) (lf 123710025212065)) (node (lf 3260685) (lf 7674593214670058078230) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1220741) (lf 3490125) (lf 104464342564896) (lf 1220741)) (node (lf 3825606697) (lf 1080990363332509798) (lf 3825606697) (lf 3825606697)) (node (lf 13758980291) (lf 9150593969139103825978) (lf 13758980291) (lf 13758980291)) (node (lf 132506789388457) (lf 15235416144) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1171471) (lf 3252619) (lf 120958090674224) (lf 1171471)) (node (lf 97318524510351) (lf 8412697176895033917484) (lf 97318524510351) (lf 97318524510351)) (node (lf 62128917192777) (lf 8486529214475047567450) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040911023) (lf 127552744914956) (lf 16040911023) (lf 16040911023))) (node (node (lf 3825410069) (lf 98959670804485) (lf 999920076709412932) (lf 3825410069)) (node (lf 99517749035156) (lf 9150611976940543574062) (lf 99517749035156) (lf 99517749035156)) (node (lf 136354476007624) (lf 15234924564) (lf 136354476007624) (lf 136354476007624)) (node (lf 66528440295513) (lf 7969714097152671875092) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10551960982613844508686) (lf 1116994971229945914) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 1556656) (lf 1035930175722176566) (lf 1556656) (lf 1556656)) (node (lf 811075) (lf 1044959919126413348) (lf 811075) (lf 811075)) (node (lf 3522847) (lf 990896381692985366) (lf 3522847) (lf 3522847)))) (node (node (node (lf 598033) (lf 3178841) (lf 91270471270436) (lf 598033)) (node (lf 11745468587) (lf 6641611587432091074604) (lf 11745468587) (lf 11745468587)) (node (lf 114912724082885) (lf 1080976068271849548) (lf 114912724082885) (lf 114912724082885)) (node (lf 909387) (lf 15570108515) (lf 909387) (lf 909387))) (node (node (lf 5436219409) (lf 3539325) (lf 8191327243009885143088) (lf 5436219409)) (node (lf 26941189365801) (lf 1144046258291081260) (lf 26941189365801) (lf 26941189365801)) (node (lf 132506252353741) (lf 9150666047623862812768) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057856721) (lf 7010456380421731205134) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 6107389979) (lf 139650056749061) (lf 122059750096976) (lf 6107389979)) (node (lf 34638307581975) (lf 1116991671687888948) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245001371) (lf 999881587292880918) (lf 122610245001371) (lf 122610245001371)) (node (lf 2089211) (lf 9932570644) (lf 2089211) (lf 2089211))) (node (node (lf 87650737709102135901454371) (lf 123154362794070) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 6778560579) (lf 131948912230454) (lf 6778560579) (lf 6778560579)) (node (lf 128108474179749) (lf 1022435874480783408) (lf 128108474179749) (lf 128108474179749)) (node (lf 3375405) (lf 7674566195271317061658) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1384601) (lf 3490145) (lf 114360215797796) (lf 1384601)) (node (lf 33538393350157) (lf 837764092583657516) (lf 33538393350157) (lf 33538393350157)) (node (lf 8707800064226900869260) (lf 8855473095452583051340) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1859755) (lf 8191029985643268849676) (lf 1859755) (lf 1859755))) (node (node (lf 3422773267) (lf 1008900883591462956) (lf 122060555403320) (lf 3422773267)) (node (lf 11879686289) (lf 1080959575597170734) (lf 11879686289) (lf 11879686289)) (node (lf 5973368901) (lf 1022408384273760268) (lf 5973368901) (lf 5973368901)) (node (lf 1666396739890462770) (lf 738668408241160206) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10805747853) (lf 125351036895239) (lf 10805747853) (lf 10805747853)) (node (lf 34638710399027) (lf 981883680853770292) (lf 34638710399027) (lf 34638710399027)) (node (lf 15101321435) (lf 1130525562596212762) (lf 15101321435) (lf 15101321435)) (node (lf 3162371) (lf 8191048005539336503318) (lf 3162371) (lf 3162371))) (node (node (lf 125905692565667) (lf 1035947769988956250) (lf 125905692565667) (lf 125905692565667)) (node (lf 12027736542807803314182) (lf 1117018059967332406) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 135805189808295) (lf 124807320944700) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408183) (lf 999920073890840602) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 155655) (lf 3211577) (lf 738678303577374752) (lf 155655)) (node (lf 125906229502117) (lf 139652607549530) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 1117024657037197366) (lf 1646665) (lf 1646665)) (node (lf 9076870067985174806694) (lf 124809065988156) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1006739467) (lf 3457381) (lf 792724797640802342) (lf 1006739467)) (node (lf 90673421238059478307651596) (lf 1026915279751790636) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14966989003) (lf 1144050658485141580) (lf 14966989003) (lf 14966989003)) (node (lf 1941613) (lf 87970325725196) (lf 1941613) (lf 1941613))) (node (node (lf 10403111059) (lf 1080958477495304236) (lf 120959030247484) (lf 10403111059)) (node (lf 8855234388183685070992) (lf 8043618181331607306286) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 186922882973716) (lf 1022425976460066828) (lf 186922882973716) (lf 186922882973716)) (node (lf 2007219) (lf 96766553096206) (lf 2007219) (lf 2007219))) (node (node (lf 990879889287708812) (lf 131950321729590) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 11584834534455803985946) (lf 1116991671688151092) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1843297) (lf 1022408385615937568) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 7231844335302459260950) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597579) (lf 3490115) (lf 891800691847659552) (lf 1597579)) (node (lf 1035920284480454790) (lf 1035953267681312868) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14564270277) (lf 1116994970223034426) (lf 14564270277) (lf 14564270277)) (node (lf 108807751488355205487591464) (lf 1022431477910601798) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 9887797105876965343236) (lf 3375473) (lf 8191210143922015158310) (lf 9887797105876965343236)) (node (lf 26941189349415) (lf 8412634126500250615852) (lf 26941189349415) (lf 26941189349415)) (node (lf 999913480043151502) (lf 1080990361923141718) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 15906480301) (lf 9395732492) (lf 15906480301) (lf 15906480301))) (node (node (lf 5838921751) (lf 981880385338818606) (lf 118760007204926) (lf 5838921751)) (node (lf 33538661834773) (lf 139649654374446) (lf 33538661834773) (lf 33538661834773)) (node (lf 66526963769431) (lf 15234875406) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147479) (lf 999920073085534222) (lf 8121147479) (lf 8121147479))) (node (node (lf 4228079639) (lf 1008908580038639674) (lf 4228079639) (lf 4228079639)) (node (lf 34638576148527) (lf 8855473082258443518004) (lf 34638576148527) (lf 34638576148527)) (node (lf 123709890961569) (lf 15235022880) (lf 123709890961569) (lf 123709890961569)) (node (lf 3195157) (lf 8560081966206000955414) (lf 3195157) (lf 3195157)))) (node (node (node (lf 188423) (lf 3375445) (lf 8191246169420499304480) (lf 188423)) (node (lf 15637749927) (lf 139653412855910) (lf 15637749927) (lf 15637749927)) (node (lf 1663115) (lf 1144039662160740410) (lf 1663115) (lf 1663115)) (node (lf 9150666052579048063176) (lf 1044959922616074328) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 783705509597364358) (lf 3449251) (lf 999895880608219184) (lf 783705509597364358)) (node (lf 131404458762415) (lf 8486511174787770613804) (lf 131404458762415) (lf 131404458762415)) (node (lf 12396716473473078722576) (lf 1144040763819868250) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 62129856913489) (lf 5682272792713718054926) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10268893333) (lf 98964972683316) (lf 114362497499206) (lf 10268893333)) (node (lf 134152566636692) (lf 9150666020136072118318) (lf 134152566636692) (lf 134152566636692)) (node (lf 1117015867454455960) (lf 1022413882503069718) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1693419988264353848) (lf 90169885884436) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 1319065) (lf 112159246434380) (lf 1319065) (lf 1319065)) (node (lf 1597507) (lf 981896874993221686) (lf 1597507) (lf 1597507)) (node (lf 1859747) (lf 124805710315558) (lf 1859747) (lf 1859747)) (node (lf 3359011) (lf 108861718052886) (lf 3359011) (lf 3359011)))) (node (node (node (lf 1187975) (lf 3342681) (lf 90163980468260) (lf 1187975)) (node (lf 12550791339) (lf 8412499018511429255212) (lf 12550791339) (lf 12550791339)) (node (lf 121510062301381) (lf 9150566957436944203852) (lf 121510062301381) (lf 121510062301381)) (node (lf 13355938164704931299370) (lf 6493893502061884063756) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 10805715085) (lf 17046740999) (lf 127555160834096) (lf 10805715085)) (node (lf 62125695672361) (lf 8043591159733843034158) (lf 62125695672361) (lf 62125695672361)) (node (lf 8855446076609772716176) (lf 1144046262049177700) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1085498367919587504) (lf 84671925010446) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12550627467) (lf 102263507337270) (lf 127557845188696) (lf 12550627467)) (node (lf 93696104730989123407855638) (lf 8264979113515059462196) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956382669815962) (lf 16845553686) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3113020) (lf 107762072190996) (lf 3113020) (lf 3113020))) (node (node (lf 12013854883) (lf 126452897726550) (lf 12013854883) (lf 12013854883)) (node (lf 125907840311491) (lf 1035947767908483126) (lf 125907840311491) (lf 125907840311491)) (node (lf 8707908163813707907236) (lf 15234203704) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3440943) (lf 90170288537626) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 548883) (lf 3359035) (lf 747685502832132128) (lf 548883)) (node (lf 8412526040113556504708) (lf 1035951068658057312) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047028807) (lf 8043699252721969889338) (lf 7047028807) (lf 7047028807)) (node (lf 57731273498697) (lf 811068) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 9597722763) (lf 3424615) (lf 91263492096038) (lf 9597722763)) (node (lf 95119232770189) (lf 7527109346167288709164) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027382927) (lf 1080983764853276758) (lf 14027382927) (lf 14027382927)) (node (lf 7584194605) (lf 90169349013516) (lf 7584194605) (lf 7584194605))) (node (node (lf 14161240211) (lf 139649519812615) (lf 13153894460) (lf 14161240211)) (node (lf 3557187619) (lf 9150422825756193669166) (lf 3557187619) (lf 3557187619)) (node (lf 52232775721031) (lf 1044959917515800588) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023603) (lf 9529917454) (lf 2023603) (lf 2023603))) (node (node (lf 120957017686156) (lf 136348368306230) (lf 120957017686156) (lf 120957017686156)) (node (lf 105015911211163) (lf 8855419039062914973748) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287299617) (lf 124805307662368) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227913) (lf 87970996813846) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7158066364012550996100) (lf 3162439) (lf 10737877024) (lf 7158066364012550996100)) (node (lf 2751782949) (lf 1117018060839911524) (lf 2751782949) (lf 2751782949)) (node (lf 15638143177) (lf 8486484160886587736122) (lf 15638143177) (lf 15638143177)) (node (lf 136905372803303) (lf 15235334214) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11610988683) (lf 3482023) (lf 990906278371524646) (lf 11610988683)) (node (lf 34637770711055) (lf 1008900880974135340) (lf 34637770711055) (lf 34637770711055)) (node (lf 1071978770662473870) (lf 139654083772502) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7449927727) (lf 8560172032700990390284) (lf 7449927727) (lf 7449927727))) (node (node (lf 10134634630) (lf 1080959577006932014) (lf 122058542137406) (lf 10134634630)) (node (lf 31339638464533) (lf 1144034163797213230) (lf 31339638464533) (lf 31339638464533)) (node (lf 8120901705) (lf 1022413882368851988) (lf 8120901705) (lf 8120901705)) (node (lf 7986667575) (lf 5903633724897170210836) (lf 7986667575) (lf 7986667575))) (node (node (lf 6375858203) (lf 1035930177802911802) (lf 6375858203) (lf 6375858203)) (node (lf 12819325103) (lf 1144046258827952180) (lf 12819325103) (lf 12819325103)) (node (lf 8302034753247350751392) (lf 124805576065060) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3326229) (lf 10066788374) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1237127) (lf 3490133) (lf 118757993938976) (lf 1237127)) (node (lf 1044931881915957412) (lf 1117024658043895920) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 42336231399437) (lf 9150666026733141884986) (lf 42336231399437) (lf 42336231399437)) (node (lf 9150666052579047833768) (lf 124809469722718) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 3288473615) (lf 3219847) (lf 107763951239216) (lf 3288473615)) (node (lf 7010555477762724118670) (lf 8486529189186280128556) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16174948557) (lf 8486529217773582450784) (lf 16174948557) (lf 16174948557)) (node (lf 13577312605488510992464) (lf 7231799294908138962958) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14563877013) (lf 1026919677798285319) (lf 14765572166) (lf 14563877013)) (node (lf 34638441930791) (lf 918833285130797108) (lf 34638441930791) (lf 34638441930791)) (node (lf 1558297154224209946) (lf 124804636573718) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 136905641238745) (lf 91269397528596) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1843361) (lf 139651667558405) (lf 1843361) (lf 1843361)) (node (lf 13624713411) (lf 1080976068271767606) (lf 13624713411) (lf 13624713411)) (node (lf 13134568226422340206660) (lf 1044959919260631078) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3227941) (lf 118757322850326) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1187973) (lf 3473755) (lf 11006312484) (lf 1187973)) (node (lf 6862972516324592599178) (lf 6862999537914772619308) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121510062301325) (lf 8855446073854818779212) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941707) (lf 78074720927756) (lf 1941707) (lf 1941707))) (node (node (lf 14027071633) (lf 94561624227845) (lf 999903577189630008) (lf 14027071633)) (node (lf 11216124826914660876304) (lf 1144013273075974190) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 680003) (lf 1144050660229972070) (lf 680003) (lf 680003)) (node (lf 1085497268139327664) (lf 7010483402019495477262) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 981886983751221386) (lf 112159246352438) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 66524279136297) (lf 9150422829054728552500) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101305037) (lf 1022413882771505178) (lf 15101305037) (lf 15101305037)) (node (lf 140204310257855) (lf 122055723565076) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 55528894275619) (lf 136348502523990) (lf 55528894275619) (lf 55528894275619)) (node (lf 1026930679425286276) (lf 1026943867054456886) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 65427989127207) (lf 124809065988152) (lf 65427989127207) (lf 65427989127207)) (node (lf 3244337) (lf 10335256602) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 91270202834976) (lf 1335429)) (node (lf 56628003282983) (lf 1117015861816655968) (lf 56628003282983) (lf 56628003282983)) (node (lf 5973352521) (lf 8855355991966666555450) (lf 5973352521) (lf 5973352521)) (node (lf 66527500755017) (lf 972881979761164350) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10403045515) (lf 3228009) (lf 11140530214) (lf 10403045515)) (node (lf 130303739076749) (lf 8412553061706957799468) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966939847) (lf 1035951066443415638) (lf 14966939847) (lf 14966939847)) (node (lf 893005) (lf 7231916387398939181068) (lf 893005) (lf 893005))) (node (node (lf 3556974613) (lf 95666437537838) (lf 122060555403324) (lf 3556974613)) (node (lf 12550840499) (lf 8855355985369596788782) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038939215151174) (lf 1022405085873045518) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1859763) (lf 990896381156114446) (lf 1859763) (lf 1859763))) (node (node (lf 6375612443) (lf 17046093831) (lf 6375612443) (lf 6375612443)) (node (lf 1126002723126591642) (lf 8486511179185817124916) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1585320401054597152) (lf 1022431475360464928) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3178765) (lf 747680005542428694) (lf 3178765) (lf 3178765)))) (node (node (node (lf 303109) (lf 3342663) (lf 7231979448788838760480) (lf 303109)) (node (lf 3288670245) (lf 139653278638180) (lf 3288670245) (lf 3288670245)) (node (lf 6107521091) (lf 8412724206189379584058) (lf 6107521091) (lf 6107521091)) (node (lf 136904835915945) (lf 1022439175163199568) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 13758505101) (lf 3473779) (lf 14765309990) (lf 13758505101)) (node (lf 91277957943849737030778894) (lf 1116987273641639980) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62128917192781) (lf 8855446081551400173658) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194287) (lf 999920072951316492) (lf 16175194287) (lf 16175194287))) (node (node (lf 3825410071) (lf 139649654759470) (lf 8560226106682844512324) (lf 3825410071)) (node (lf 11363464594523139899412) (lf 1144037462332145710) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 103972048137830297584074776) (lf 1022431474555158548) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 17114783975) (lf 6051252713483388846100) (lf 17114783975) (lf 17114783975))) (node (node (lf 6375858191) (lf 1080966172666970119) (lf 6375858191) (lf 6375858191)) (node (lf 139650796044462) (lf 981886979388424246) (lf 139650796044462) (lf 139650796044462)) (node (lf 1013430876934635680) (lf 1022431475628900388) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3293463) (lf 10066821142) (lf 3293463) (lf 3293463)))) (node (node (node (lf 335877) (lf 3473751) (lf 127554087092256) (lf 335877)) (node (lf 3154468899) (lf 139654083960944) (lf 3154468899) (lf 3154468899)) (node (lf 12249124497688531386380) (lf 1008918473160179788) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 893003) (lf 1044959923018727518) (lf 893003) (lf 893003))) (node (node (lf 5435957261) (lf 3441021) (lf 8191291214212866113584) (lf 5435957261)) (node (lf 8781505959783715618958) (lf 9150620983040286703660) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15101206673) (lf 8855473106447699329120) (lf 15101206673) (lf 15101206673)) (node (lf 132507192074449) (lf 8191029986742780477454) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3959644179) (lf 1080962875541815348) (lf 118761215164496) (lf 3959644179)) (node (lf 34638307680295) (lf 1026919677798301748) (lf 34638307680295) (lf 34638307680295)) (node (lf 122610379350219) (lf 1022435872735952918) (lf 122610379350219) (lf 122610379350219)) (node (lf 1121531563521933528) (lf 855765297222058004) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 2617548835) (lf 119855693643862) (lf 2617548835) (lf 2617548835)) (node (lf 14161633475) (lf 123151745466422) (lf 14161633475) (lf 14161633475)) (node (lf 130307766132933) (lf 1022424879364341808) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227943) (lf 127553416003606) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1253521) (lf 3375457) (lf 11006345252) (lf 1253521)) (node (lf 33538124898317) (lf 8412526040109193527340) (lf 33538124898317) (lf 33538124898317)) (node (lf 130306960629901) (lf 8855464088253328293964) (lf 130306960629901) (lf 130306960629901)) (node (lf 1958091) (lf 6124994649384040972300) (lf 1958091) (lf 1958091))) (node (node (lf 1812111379) (lf 837764097616855084) (lf 13959299128) (lf 1812111379)) (node (lf 11879702673) (lf 1008901980485500974) (lf 11879702673) (lf 11879702673)) (node (lf 14698569923) (lf 1022401787203895308) (lf 14698569923) (lf 14698569923)) (node (lf 811091) (lf 8191075022739054264334) (lf 811091) (lf 811091))) (node (node (lf 10403094669) (lf 123154362794038) (lf 10403094669) (lf 10403094669)) (node (lf 11511308765289750265880) (lf 8265060178308352278580) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 6510338139) (lf 1022431474957811738) (lf 6510338139) (lf 6510338139)) (node (lf 1148555360443547838) (lf 7231817313704694988822) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 88255274414891845003001860) (lf 17046757462) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 56630687899719) (lf 139653009899574) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214782563297027211302) (lf 1859640) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3424565) (lf 107762474844186) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335431) (lf 3277117) (lf 8191147090228696973344) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 139653010202720) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027399367) (lf 1008908577555529786) (lf 14027399367) (lf 14027399367)) (node (lf 66528037642313) (lf 15235268670) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13624369291) (lf 3457387) (lf 120957419618342) (lf 13624369291)) (node (lf 1062946280693907596) (lf 1144016571476688940) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14966907023) (lf 1035953265466703958) (lf 14966907023) (lf 14966907023)) (node (lf 16175177933) (lf 9395699724) (lf 16175177933) (lf 16175177933))) (node (node (lf 810731505810817156) (lf 918829990555516974) (lf 107764890763326) (lf 810731505810817156)) (node (lf 12550824083) (lf 1008901980485763118) (lf 12550824083) (lf 12550824083)) (node (lf 1777753) (lf 1022425976594284558) (lf 1777753) (lf 1777753)) (node (lf 16712114357) (lf 108861181181966) (lf 16712114357) (lf 16712114357))) (node (node (lf 4228128783) (lf 102263507566650) (lf 4228128783) (lf 4228128783)) (node (lf 4094124077) (lf 8486529193584326639668) (lf 4094124077) (lf 4094124077)) (node (lf 123710025179345) (lf 1022439171941974048) (lf 123710025179345) (lf 123710025179345)) (node (lf 3293453) (lf 7969741119849947774998) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1351813) (lf 3211601) (lf 7305793446681575456800) (lf 1351813)) (node (lf 7046832169) (lf 1080990363466727526) (lf 7046832169) (lf 7046832169)) (node (lf 14698520779) (lf 1144037463137452090) (lf 14698520779) (lf 14698520779)) (node (lf 136904835899593) (lf 16846028880) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 3154255887) (lf 3309943) (lf 999895880608186416) (lf 3154255887)) (node (lf 105015240155303) (lf 8855419034664868462636) (lf 105015240155303) (lf 105015240155303)) (node (lf 62128917192721) (lf 8855464095949909688410) (lf 62128917192721) (lf 62128917192721)) (node (lf 2089199) (lf 5903624714399380570126) (lf 2089199) (lf 2089199))) (node (node (lf 5972893717) (lf 98964972421172) (lf 14765555780) (lf 5972893717)) (node (lf 134152566751396) (lf 1144039661355434030) (lf 134152566751396) (lf 134152566751396)) (node (lf 123159866572952) (lf 16845537300) (lf 123159866572952) (lf 123159866572952)) (node (lf 66528440295481) (lf 87970862596116) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1318945) (lf 139650459451397) (lf 1318945) (lf 1318945)) (node (lf 1556640) (lf 1080966172666970166) (lf 1556640) (lf 1556640)) (node (lf 811043) (lf 15235055652) (lf 811043) (lf 811043)) (node (lf 3178785) (lf 8191210135125922136086) (lf 3178785) (lf 3178785)))) (node (node (node (lf 598041) (lf 3211609) (lf 792723698129174564) (lf 598041)) (node (lf 11611234467) (lf 783720896786710572) (lf 11611234467) (lf 11611234467)) (node (lf 121510062301387) (lf 1117004865827684428) (lf 121510062301387) (lf 121510062301387)) (node (lf 909355) (lf 15571116136) (lf 909355) (lf 909355))) (node (node (lf 9731956877) (lf 3383707) (lf 118759067680816) (lf 9731956877)) (node (lf 26941189365777) (lf 1144050656337657900) (lf 26941189365777) (lf 26941189365777)) (node (lf 123709085556881) (lf 1144046261780742240) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507057856689) (lf 7231817309306648477710) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 50031738707987) (lf 139650057412660) (lf 127557308317776) (lf 50031738707987)) (node (lf 65425170161703) (lf 139650056765492) (lf 65425170161703) (lf 65425170161703)) (node (lf 9224371956933029675210) (lf 1022439171270885398) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056411) (lf 855765297222090772) (lf 2056411) (lf 2056411))) (node (node (lf 11208532131) (lf 125351037157383) (lf 11208532131) (lf 11208532131)) (node (lf 5167980613) (lf 136347495612470) (lf 5167980613) (lf 5167980613)) (node (lf 130307497435301) (lf 124809335144496) (lf 130307497435301) (lf 130307497435301)) (node (lf 3440941) (lf 990879889286758426) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1646745) (lf 3514795) (lf 990910676283883556) (lf 1646745)) (node (lf 33538124849165) (lf 918828887084285996) (lf 33538124849165) (lf 33538124849165)) (node (lf 8707854109071898132620) (lf 9150621000632472748108) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056395) (lf 82472767504396) (lf 2056395) (lf 2056395))) (node (node (lf 10134659219) (lf 1026915281966759980) (lf 1802296) (lf 10134659219)) (node (lf 16174686381) (lf 1116988373153005614) (lf 16174686381) (lf 16174686381)) (node (lf 5973368853) (lf 1022413881831981068) (lf 5973368853) (lf 5973368853)) (node (lf 2023669) (lf 90169483231246) (lf 2023669) (lf 2023669))) (node (node (lf 14832378005) (lf 125353386082358) (lf 14832378005) (lf 14832378005)) (node (lf 34638710399003) (lf 1008905279020646452) (lf 34638710399003) (lf 34638710399003)) (node (lf 140202833862875) (lf 1044959918455324698) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227907) (lf 84672461881366) (lf 3227907) (lf 3227907))) (node (node (lf 125906229436579) (lf 1035947770123173978) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821732469624815622) (lf 139653278367798) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266394310) (lf 124807723647036) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424567) (lf 14765211674) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 155659) (lf 3227961) (lf 738678303845810208) (lf 155659)) (node (lf 6641602578041397330052) (lf 139652607565914) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4899528773) (lf 139654083772470) (lf 4899528773) (lf 4899528773)) (node (lf 1908841) (lf 14764761148) (lf 1908841) (lf 1908841))) (node (node (lf 1812045835) (lf 3506533) (lf 8191147093527231856678) (lf 1812045835)) (node (lf 90673421238057828838834188) (lf 1080958476085542956) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027415695) (lf 1008926169741606998) (lf 14027415695) (lf 14027415695)) (node (lf 7584194661) (lf 738667308729532428) (lf 7584194661) (lf 7584194661))) (node (node (lf 12013723795) (lf 1116987274514333740) (lf 999903577189630012) (lf 12013723795)) (node (lf 1466419) (lf 8264979110216524578862) (lf 1466419) (lf 1466419)) (node (lf 186922480205844) (lf 1022431474018287628) (lf 186922480205844) (lf 186922480205844)) (node (lf 2056439) (lf 855761998687174670) (lf 2056439) (lf 2056439))) (node (node (lf 120957017735316) (lf 131948911968263) (lf 120957017735316) (lf 120957017735316)) (node (lf 11584825526706189451290) (lf 139650057027636) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 53332690018385) (lf 1022413883174158368) (lf 53332690018385) (lf 53332690018385)) (node (lf 3383707) (lf 7674566193072293806102) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335443) (lf 3227973) (lf 972865486348288032) (lf 1335443)) (node (lf 1035923583082487942) (lf 1080989263820882020) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15638012101) (lf 139650459680826) (lf 15638012101) (lf 15638012101)) (node (lf 132506789404901) (lf 1022435875957178438) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 81000834017446539126980612) (lf 3408241) (lf 104464745218086) (lf 81000834017446539126980612)) (node (lf 34637904994343) (lf 8855355984270085161004) (lf 34637904994343) (lf 34637904994343)) (node (lf 1071971074081079438) (lf 1117019159478976598) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1080994217999302828) (lf 990896381021896716) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 84023517546404981246148614) (lf 1008901983103090734) (lf 999920076306759742) (lf 84023517546404981246148614)) (node (lf 29140480991253) (lf 8265123225404600696878) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510288969) (lf 16845488142) (lf 6510288969) (lf 6510288969)) (node (lf 8121147447) (lf 14765113358) (lf 8121147447) (lf 8121147447))) (node (node (lf 6375563287) (lf 1008908580172857402) (lf 6375563287) (lf 6375563287)) (node (lf 4228341815) (lf 9150620987438333214772) (lf 4228341815) (lf 4228341815)) (node (lf 123709890896033) (lf 16845635616) (lf 123709890896033) (lf 123709890896033)) (node (lf 3227925) (lf 96767089967126) (lf 3227925) (lf 3227925)))) (node (node (node (lf 319495) (lf 3391829) (lf 8560181050895361425440) (lf 319495)) (node (lf 11879653541) (lf 139653412601863) (lf 11879653541) (lf 11879653541)) (node (lf 14698504387) (lf 8855473085556978401338) (lf 14698504387) (lf 14698504387)) (node (lf 9150666052579048063144) (lf 14496325720) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1187857) (lf 3473785) (lf 11811651632) (lf 1187857)) (node (lf 131403519221903) (lf 8855446056262632734764) (lf 131403519221903) (lf 131403519221903)) (node (lf 101553901350691461164236816) (lf 9150666044325327929434) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 62129856716849) (lf 5903633721598635327502) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10805780631) (lf 981883683739484212) (lf 8560262136579375169606) (lf 10805780631)) (node (lf 34638441930803) (lf 1144046258425298990) (lf 34638441930803) (lf 34638441930803)) (node (lf 1794139) (lf 82470016319510) (lf 1794139) (lf 1794139)) (node (lf 13872496543862660726840) (lf 747678906030800916) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 15100813465) (lf 1026932871938015239) (lf 15100813465) (lf 15100813465)) (node (lf 4765294659) (lf 1008918473160097846) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 1022425978204897318) (lf 1876069) (lf 1876069)) (node (lf 3424547) (lf 990906277297782806) (lf 3424547) (lf 3424547)))) (node (node (node (lf 1253511) (lf 3359067) (lf 855774093315080228) (lf 1253511)) (node (lf 11745452171) (lf 9150368781461153497132) (lf 11745452171) (lf 11745452171)) (node (lf 130306155323589) (lf 1144034165810479180) (lf 130306155323589) (lf 130306155323589)) (node (lf 1958125) (lf 639588116927201292) (lf 1958125) (lf 1958125))) (node (node (lf 11879456909) (lf 783720902088310828) (lf 104457765879864) (lf 11879456909)) (node (lf 62125695672337) (lf 8264952088618760306734) (lf 62125695672337) (lf 62125695672337)) (node (lf 1728595) (lf 1144050660095754340) (lf 1728595) (lf 1728595)) (node (lf 8892402629997261095088) (lf 6125039686479826386958) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14698111115) (lf 102258474139655) (lf 14899970142) (lf 14698111115)) (node (lf 93696104730988573316399126) (lf 8412553066105004310580) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123709890977997) (lf 1022405086678351898) (lf 123709890977997) (lf 123709890977997)) (node (lf 25502253116) (lf 114359142055956) (lf 25502253116) (lf 25502253116))) (node (node (lf 12013887651) (lf 131950321729622) (lf 12013887651) (lf 12013887651)) (node (lf 125907840344261) (lf 1080983764853276726) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003056068993060733092) (lf 124807320944696) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3457327) (lf 91269800181786) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391803) (lf 7010510433512864399392) (lf 77978150488493595035746308)) (node (lf 8412526040113757855876) (lf 1080987064797626464) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5436416069) (lf 8265060181606887161914) (lf 5436416069) (lf 5436416069)) (node (lf 66528037642343) (lf 1859644) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10403029131) (lf 3457383) (lf 855775192826708006) (lf 10403029131)) (node (lf 97318390243469) (lf 837764094462738476) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040845521) (lf 1117012562409111638) (lf 16040845521) (lf 16040845521)) (node (lf 893029) (lf 747674507984289804) (lf 893029) (lf 893029))) (node (node (lf 7748434236364146507923) (lf 139649520558124) (lf 13288128572) (lf 7748434236364146507923)) (node (lf 3959873587) (lf 1144016571610906670) (lf 3959873587) (lf 3959873587)) (node (lf 52232775720983) (lf 15234859020) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056419) (lf 120955809005582) (lf 2056419) (lf 2056419))) (node (node (lf 2214813719) (lf 136347495350279) (lf 2214813719) (lf 2214813719)) (node (lf 1126004372998078634) (lf 9150566944242804670516) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1585320401457315920) (lf 1130507970812559392) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3260681) (lf 738672806287671318) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1089541) (lf 3227975) (lf 120957016965152) (lf 1089541)) (node (lf 3288670247) (lf 1117018059967332359) (lf 3288670247) (lf 3288670247)) (node (lf 8560262142083443769540) (lf 8855419042361449857082) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789404873) (lf 16845946950) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13758472331) (lf 3359091) (lf 114360350015526) (lf 13758472331)) (node (lf 91277957943850287122169894) (lf 1026915279752052780) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1712209) (lf 139654620708950) (lf 1712209) (lf 1712209)) (node (lf 16175194343) (lf 108861046964236) (lf 16175194343) (lf 16175194343))) (node (node (lf 1253401) (lf 1080959577141149742) (lf 127556100358206) (lf 1253401)) (node (lf 33538661720085) (lf 8412724199592309817390) (lf 33538661720085) (lf 33538661720085)) (node (lf 8120901657) (lf 124804502323220) (lf 8120901657) (lf 8120901657)) (node (lf 13798705064517816729654) (lf 8191029990041315360788) (lf 13798705064517816729654) (lf 13798705064517816729654))) (node (node (lf 4228046863) (lf 1035930177937129530) (lf 4228046863) (lf 4228046863)) (node (lf 17114325179) (lf 1144050656874528820) (lf 17114325179) (lf 17114325179)) (node (lf 1013431976714764448) (lf 124805576097828) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3162391) (lf 855766396733718550) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1368199) (lf 3359063) (lf 999920074293493792) (lf 1368199)) (node (lf 1400875) (lf 139654083772421) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 1144046259230605370) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150666052578913616040) (lf 1802339) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 5435957263) (lf 3375485) (lf 108863462883376) (lf 5435957263)) (node (lf 8781505959783715651750) (lf 8855464070661142249516) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101206729) (lf 8855464099248444571744) (lf 15101206729) (lf 15101206729)) (node (lf 13577312605488510992432) (lf 7305586271203111387150) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14563942553) (lf 1026919680147488820) (lf 122059079008326) (lf 14563942553)) (node (lf 34638441930775) (lf 98961818304564) (lf 34638441930775) (lf 34638441930775)) (node (lf 1558295504352788506) (lf 1022425977131155478) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 1121531563521933528) (lf 990888684977258516) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 15100813465) (lf 139651668025420) (lf 15100813465) (lf 15100813465)) (node (lf 14161584323) (lf 1117004865827602486) (lf 14161584323) (lf 14161584323)) (node (lf 13134568226422340206628) (lf 15235072038) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3260709) (lf 999920073622405142) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1253509) (lf 3490139) (lf 855774093315112996) (lf 1253509)) (node (lf 1417261) (lf 810742496698466348) (lf 1417261) (lf 1417261)) (node (lf 130306155323533) (lf 9150593979034708475980) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941675) (lf 7231790286609372577804) (lf 1941675) (lf 1941675))) (node (node (lf 14027202705) (lf 94566925910060) (lf 12751192120) (lf 14027202705)) (node (lf 11879702701) (lf 837765192095285294) (lf 11879702701) (lf 11879702701)) (node (lf 679955) (lf 1144050660901060720) (lf 679955) (lf 679955)) (node (lf 974947) (lf 7231844330904412749838) (lf 974947) (lf 974947))) (node (node (lf 10805797013) (lf 8926183478) (lf 10805797013) (lf 10805797013)) (node (lf 66524279136281) (lf 1144016572013559860) (lf 66524279136281) (lf 66524279136281)) (node (lf 123160135155916) (lf 124804904976410) (lf 123160135155916) (lf 123160135155916)) (node (lf 140203773386943) (lf 127553281785876) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 55528894308389) (lf 17046355973) (lf 55528894308389) (lf 55528894308389)) (node (lf 1026932878448541828) (lf 1035951066443415606) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 57731273252903) (lf 124809468690488) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260721) (lf 7231979445490303877146) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 1597573) (lf 3522875) (lf 7674638256163890004000) (lf 1597573)) (node (lf 56628003266595) (lf 1117015860944044039) (lf 56628003266595) (lf 56628003266595)) (node (lf 7047094345) (lf 9150503897146556252218) (lf 7047094345) (lf 7047094345)) (node (lf 66528037642341) (lf 120959030550590) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11476787339) (lf 3260777) (lf 855775192826740774) (lf 11476787339)) (node (lf 792728653582860428) (lf 8486340038001930223660) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13624729743) (lf 1080987063388209238) (lf 13624729743) (lf 13624729743)) (node (lf 892973) (lf 8191147079233580695564) (lf 892973) (lf 892973))) (node (node (lf 10182836929063844724740) (lf 95666571755566) (lf 1802300) (lf 10182836929063844724740)) (node (lf 12148170915) (lf 9150503890549486485550) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038939215151126) (lf 1022408384407977998) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1728691) (lf 8191210130727875624974) (lf 1728691) (lf 1728691))) (node (node (lf 2214780943) (lf 17046757430) (lf 2214780943) (lf 2214780943)) (node (lf 9224227823600260169882) (lf 8855446060660679245876) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123710025212121) (lf 1022435873407041568) (lf 123710025212121) (lf 123710025212121)) (node (lf 3195149) (lf 7231871356900223533078) (lf 3195149) (lf 3195149)))) (node (node (node (lf 565253) (lf 3440973) (lf 990896382364074016) (lf 565253)) (node (lf 3825541157) (lf 139653278367751) (lf 3825541157) (lf 3825541157)) (node (lf 6107521035) (lf 8486511182484352008250) (lf 6107521035) (lf 6107521035)) (node (lf 136905372803301) (lf 1044959922079203408) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13758734477) (lf 3506547) (lf 122056931524646) (lf 13758734477)) (node (lf 97318524510375) (lf 139649520156716) (lf 97318524510375) (lf 97318524510375)) (node (lf 53331750395921) (lf 9150593986731289870426) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114718439) (lf 14765096972) (lf 17114718439) (lf 17114718439))) (node (node (lf 5972893719) (lf 139649654046727) (lf 8560262135479863541828) (lf 5972893719)) (node (lf 99517816152213) (lf 8486529190285791756334) (lf 99517816152213) (lf 99517816152213)) (node (lf 136904298930377) (lf 1022435872601735188) (lf 136904298930377) (lf 136904298930377)) (node (lf 139654621749478) (lf 720657307998093332) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 10551816850932691550222) (lf 1080966174210916410) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 12819243169) (lf 1008908577555300406) (lf 12819243169) (lf 12819243169)) (node (lf 827491) (lf 1022435873675477028) (lf 827491) (lf 827491)) (node (lf 3359007) (lf 7231979443291280621590) (lf 3359007) (lf 3359007)))) (node (node (node (lf 204817) (lf 3490135) (lf 747687701855387684) (lf 204817)) (node (lf 3959808043) (lf 139654620815480) (lf 3959808043) (lf 3959808043)) (node (lf 12249124496039062568972) (lf 1026932871938097228) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 892971) (lf 15235530846) (lf 892971) (lf 892971))) (node (node (lf 3288604689) (lf 3473789) (lf 114361021104176) (lf 3288604689)) (node (lf 8781505959233624260750) (lf 1144040760732860460) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16174948497) (lf 9150621011627589025888) (lf 16174948497) (lf 16174948497)) (node (lf 132507192074417) (lf 82472901722126) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3959644171) (lf 1116991672560844852) (lf 999920077514719312) (lf 3959644171)) (node (lf 34638307680279) (lf 1035926877187260468) (lf 34638307680279) (lf 34638307680279)) (node (lf 122610379350171) (lf 120956346195990) (lf 122610379350171) (lf 122610379350171)) (node (lf 136905708339416) (lf 972858889278521364) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 2885984291) (lf 119855827861590) (lf 2885984291) (lf 2885984291)) (node (lf 8338874188302428700867) (lf 125351037157430) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130307766132901) (lf 1022431476434206768) (lf 130307766132901) (lf 130307766132901)) (node (lf 3260711) (lf 7010483408616565243930) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1384593) (lf 3408225) (lf 990896382632509476) (lf 1384593)) (node (lf 33538393350181) (lf 9150395803058917769260) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707854109071898132676) (lf 9150611993433217990732) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1958059) (lf 675616913677795340) (lf 1958059) (lf 1958059))) (node (node (lf 3422724115) (lf 837764092583575559) (lf 120960775290936) (lf 3422724115)) (node (lf 16174686383) (lf 1026916379263418414) (lf 16174686383) (lf 16174686383)) (node (lf 14698569875) (lf 1022405085738827788) (lf 14698569875) (lf 14698569875)) (node (lf 811059) (lf 87970459942926) (lf 811059) (lf 811059))) (node (node (lf 14832328853) (lf 125351036895237) (lf 14832328853) (lf 14832328853)) (node (lf 11511308765289616048152) (lf 9150503893848021368884) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6510338135) (lf 1022435873004388378) (lf 6510338135) (lf 6510338135)) (node (lf 1148555359906676926) (lf 7674539171474529533974) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 88255274414894044227608580) (lf 1008926172224684122) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 56630687883331) (lf 1035953265466703926) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407277777063) (lf 2056248) (lf 131407277777063) (lf 131407277777063)) (node (lf 3473717) (lf 114359544709146) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1597575) (lf 3309885) (lf 96767761055776) (lf 1597575)) (node (lf 88859811120685952419553286) (lf 139653009899527) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14564270279) (lf 1026922976333447226) (lf 14564270279) (lf 14564270279)) (node (lf 66528037642281) (lf 16845881406) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7453250302387237781643) (lf 3506539) (lf 11140562982) (lf 7453250302387237781643)) (node (lf 1062944631225090188) (lf 918828887755554860) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040648847) (lf 1080989262411497558) (lf 16040648847) (lf 16040648847)) (node (lf 16175177901) (lf 855760899175579660) (lf 16175177901) (lf 16175177901))) (node (node (lf 1237015) (lf 95666437799982) (lf 108864402407486) (lf 1237015)) (node (lf 837768498751226002) (lf 1026916379263680558) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 6510288983) (lf 1022431474152505358) (lf 6510288983) (lf 6510288983)) (node (lf 16443547829) (lf 990906276760911886) (lf 16443547829) (lf 16443547829))) (node (node (lf 6375612431) (lf 102260353220615) (lf 6375612431) (lf 6375612431)) (node (lf 4094074925) (lf 8855464075059188760628) (lf 4094074925) (lf 4094074925)) (node (lf 123710025179297) (lf 1130525562998865952) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326221) (lf 990883187553255446) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1613957) (lf 3244369) (lf 8191237162221244547104) (lf 1613957)) (node (lf 7046897705) (lf 1117019160351539302) (lf 7046897705) (lf 7046897705)) (node (lf 13758980235) (lf 8486529196882861523002) (lf 13758980235) (lf 13758980235)) (node (lf 136904835899561) (lf 120960775381080) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 3154239499) (lf 3375481) (lf 1044931877552980016) (lf 3154239499)) (node (lf 97318524477583) (lf 9150566939844758159404) (lf 97318524477583) (lf 97318524477583)) (node (lf 12396716473473078755400) (lf 9150612001129799385178) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 17114718383) (lf 990873291411587086) (lf 17114718383) (lf 17114718383))) (node (node (lf 3825475609) (lf 98959670804487) (lf 122058944790596) (lf 3825475609)) (node (lf 134152566751380) (lf 8855473078959908634670) (lf 134152566751380) (lf 134152566751380)) (node (lf 136354476007576) (lf 1022401787874983958) (lf 136354476007576) (lf 136354476007576)) (node (lf 66527500640313) (lf 738671706776043540) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6509830169) (lf 139650460065850) (lf 6509830169) (lf 6509830169)) (node (lf 12752126112) (lf 1116994970222805046) (lf 12752126112) (lf 12752126112)) (node (lf 1876195) (lf 16845668388) (lf 1876195) (lf 1876195)) (node (lf 3211553) (lf 104463671476246) (lf 3211553) (lf 3211553)))) (node (node (node (lf 598057) (lf 3227993) (lf 8191147092427720228900) (lf 598057)) (node (lf 12550774955) (lf 6862972516317008347180) (lf 12550774955) (lf 12550774955)) (node (lf 114912724082829) (lf 139651667640396) (lf 114912724082829) (lf 114912724082829)) (node (lf 811083) (lf 16846225512) (lf 811083) (lf 811083))) (node (node (lf 10805715087) (lf 9060139013) (lf 999920075367235632) (lf 10805715087)) (node (lf 62125695688749) (lf 810743594062610478) (lf 62125695688749) (lf 62125695688749)) (node (lf 132505178579089) (lf 1144050659827318880) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507057660081) (lf 7674539167076483022862) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 50031738707979) (lf 139650056749063) (lf 999920078051590232) (lf 50031738707979)) (node (lf 65424633159703) (lf 7527109350565335220276) (lf 65424633159703) (lf 65424633159703)) (node (lf 9224371956933029675162) (lf 1044959918186889238) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056379) (lf 120956211658772) (lf 2056379) (lf 2056379))) (node (node (lf 11476967587) (lf 125353386082390) (lf 11476967587) (lf 11476967587)) (node (lf 6778593349) (lf 17046356022) (lf 6778593349) (lf 6778593349)) (node (lf 134705543946405) (lf 1022439173015715888) (lf 134705543946405) (lf 134705543946405)) (node (lf 3457325) (lf 8191075029336124031002) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1646761) (lf 3375461) (lf 118758262374436) (lf 1646761)) (node (lf 59927477723173) (lf 94563771793452) (lf 59927477723173) (lf 59927477723173)) (node (lf 8707854107422429315212) (lf 1144040762880344140) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056363) (lf 84671790792716) (lf 2056363) (lf 2056363))) (node (node (lf 10403094675) (lf 1026915282100977708) (lf 14898937912) (lf 10403094675)) (node (lf 132503030833297) (lf 139649654112302) (lf 132503030833297) (lf 132503030833297)) (node (lf 5570600981) (lf 124803965452300) (lf 5570600981) (lf 5570600981)) (node (lf 2056437) (lf 7305658328797149446158) (lf 2056437) (lf 2056437))) (node (node (lf 14832377997) (lf 126452763508790) (lf 14832377997) (lf 14832377997)) (node (lf 33539064487963) (lf 1026919677798563892) (lf 33539064487963) (lf 33539064487963)) (node (lf 17114603743) (lf 15234973722) (lf 17114603743) (lf 17114603743)) (node (lf 3260675) (lf 720658407509721110) (lf 3260675) (lf 3260675))) (node (node (lf 99517413531813) (lf 1080983766262743130) (lf 99517413531813) (lf 99517413531813)) (node (lf 12027736550504451858438) (lf 1080990361923141686) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 9076870068535266394278) (lf 124807857881148) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3473719) (lf 122056126218266) (lf 3473719) (lf 3473719)))))))
set_option maxRecDepth 524288 in
private def p36657 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14e404048b191a622c437d4953935e0e6c4a947a5919a1e923cbc79723960bb295ec39b15254aee53c839b15394ae603080a3256f4a9c3c552b58f82070a959c4d30eba13342b78e52a563052409452af880612b2271c4e301014ab646287fc9167231445986fa90bf22ec42f47a191961e82955d27f102547ce394851523e617c294ec67d0ce64a72954c83d254f23343cb52a5829e03ac040529d809601442535299873a0e6c47548ff8e0e1bfc47f8b678c6e1d424d5c7070ce61bfc32086e308521d3a47fcb670e0e1bfc3a886430c8223fa4a7c1bd078523fe708894f073623fa4a7c6730ebe26ac4d49299253a020247fc7110cfe1bfc4a7833f073a00ec95288ff01024a3c0e483c2a54b19fc17e83c302f60a724a7c94f12960e74040928f14ea02cc14e4b678e221c1c3af86ff254618dc70887531bee053c0a6833f1a7a0cac5b383c3073a0bf453a52a38e0e1bfc3a852a1899a15ba94fc8c508f621241ec8502a53b135c374529b908a141294cc9ab13524a3a94bc7cb0f154a563c688bb107d0bfe17f80808f9b22ec3e65293946a28e4040529181c60202947c30306020202946c253073a0e12945c2f125131ad41695287a4ca158c34184f709ea0984942c25d00594a0e18e831b242148863ad86bf2441205e187815b232a152c40b882310e149ee3ad87350d6e1dca930c72d24c1219e4338b6d175e19bc3358667075e493e927877290a72314429527181de0202907c823102d219e907857124f629dc3528b77175e49c446788dd10ce16045c7843302b61532940c2ef059d483e5d7927b14ee1a8c5d085b70d3e2eac33586670eee1dc41d187210e6a2e145d38b5b0d520c3c1d88aeb024a08641b3920f0ffe49fe456888ea4f71a141ce91b1073a203493d527d8a3e458a93dc25316b649e618783a7070149de43b8590a4eb467c4675273861e19b4335866722fa0e040a983a30aca1c2c3bc52718d0a1d82937c4f10ae61522936c15b24d715d42a6526991a621da933c1692305499633c87130ac5498e2218682a4c304941b3525f8d821a0a92ec4eb0a95496e26684a6a4b310e423b5257884e020290ac219056945c625786070dc545be3af916f072a45c418d831d2429476e8ed8060a2df1d7c340826904d645ba92ac7c1100f22ec403480b90e6202a929c4f10a2d494634e86e2a49f1c341c7524d8d6a1ba2925c89d0cc949263588770a48f1a7c2219228a48b04947e952138ebe1c5c18d831d242615923c0c78111a1490e3af8265075a0e4a920c2650d0548fe2199178a47b1d7c13283b30d7e0e3c3868778a4731a9491c523b84be48e605b829ca3ff47fc433523791ba219a917c86911a248ba91ac75f04d605ac1ca52338d621dda918c6b3202521ee0928fbc8f071e0c43d51dd80c247741bb522f8a9a48b632a8760a4570414096453f8a3e145a29dc53b00fa14fa914c6b30d05489e2228441005917d62dc85f4a44b10e490252238d2a1daa910c3b30ee5487e12282410bc548762e085c50445486690c86649137219c44d85490dea19923c3c7871136199290dc5bf0e0a45ec8e082450bc5486644f854910df1e0c437521791a621a290ac4492427111c0165211887e10ec016520f8c1217ca906c5c30b8a00b2905c8d7107322b441c52098d9e481e46888d3114d48163529012a40713c4900c1250a3547fe3c391fd919e1d823f4c5bf0d46404a3c2c7850fd147ee2f991f98fca2236462888ca3ef094416f82aea3eb19dc339838ea3e7223c4568854a3e3199443688ad113947be05b829ea3db0c3c1c051eb84ae0c3c1c451e990ce479e46e88cea3cb22b43f351e384421aec11251e181fa04728efc37500c2477640491db91461e3a2fbc04f0bee0b041114345807a09040ee820a86770cec3828344a3b3013c12182bd0441040e08181010e31015602c8055010e028a8ebc315071d47262fc8421239147560ee8209040e1c7c19f51d383ba0822823c24304820a62820c6a10d3a192281ed03d208e101c820503d881a104c81e50138ebe097c34150098d7210e43415003a006404c1169008a00708cc11c9002a393013c8e451d184760dc2000c009000208dc0f951cf8ab61a0a8e6c43d0d05472e46687eaa39308940158402a38f01442108080a38b4154365904aa38717043ad87350e311f2e46687caa37b013c8de51c18482013c0ee8224a37f0af48dd51bd844a005404051bb809e090c113482d919620b28dcc75b0e6246a28dbc4d9010146d62a691b390ce46c63c391af919e1da28d6c80d102a1e1c3c188cf10de15348d5c6550ed146a635f83b10ee5469e2158080a34b46943b488cf0f0e203445783810cc21bea8d2c6530cae1bec1c091a39166231440851a180ea14f28cfc8dd101945b68b68564a3071d7c8c151898b6e1a4c8c4519d862a0d0a8cdc51f0b1d46662df85e0a32f1d7421e8562a32b056c1c447678ece464e32b8380a3230f94016518f838a07fc040518d8d2e0e7c3b1480f91a6203a8c5c30b070146260f885d0a30f195c3b151858ebe0e3a8c1c25f072546063b0865522f145fe0ad82570a961be41c4517d861e0e1a8bdc31b044945e62758548a2ef0f2c20d871b07d945d60ad8384a2e71a5c3b051718ac61c5c1ca516f8ac645b627a84f70059191e12b825314cd1916322807f0c8d) (ReplayFast.packedGroup 6 0x38ec1548f210133031404b80990d05223e1178047025e01d43448e5b22ba44047ea86c701b64c6428e814f029a41547b780f3111e2be4154818f1e564c1c800488f80661c8c3a088c7118222b4469888f11a217c43b1840906564c6e03081170f4a1e2a98cc07526320b7c1548f2b25f2031453f8097011a0a7298cd1651faa2bc497c8525032e2bd40e791c4a5fb089c04092fd2627150497452fda6224c2497e860f0d962be415493151e414bf6095931315f24bf45ec5313a6264c5e1548f2b262b037c1e153138e464574363812b1faa396c57893130a3a150c3a088c7115a223c2f8851322d615fc57f531395e23f5497c9165032e14948e281d115e94c46986930f0256052497486cb21ea1cfc8aa530fa61e422c86083531f4d4c3e98486cb21ea0d4c7e4530da17244041a98fd5245604ac0a3812d00ea4c169829054a6173f9c80a81911e014c2685c86cb215d4c1e04a80c4a60b008406293039e56064480053018432183c85c4fa5a11242fc1a98fa4a5ff08640928fa0a5fb0aa497c92fb8a8607441e152f99faa4594795850f0a2245ac24e9150a5d714947e64f93824a08647c952e9a1ca437439f90c087a312ac25483d108054b9e20185c307a61c62971d0332222163488952e18cf619e404f920ca59306340c3808f01714b1638087090e9d4afe025804f05a14abe34981f10501450678c82a9214d42ae85591408eb3009422292ae8eaf1d5c37e8758a4d31d340a851cb9fb216d28bdc41f084a0f5a7ecc53723953e160a487529de71acc21c84a8803b01a400e820a9ddf3bbc7c281a31fb11f9e7ee8f8903463bca1c7c6b3099a1ba2031c67300e200f4031803b0fce23fc316838f22f60cec975517b807600f419d87e7237200fc383917b146a23fc30391b90b6e1a5c4ae81f10b9e220c46288d50ed145ee3f392c92372242a1c7c2f70d6a09941d682cf22f60e3a3f3c03b007a0cec3f351e791de239c1d288f4a26316e4356872b25f5204e48088ef11ce23d42dc86ad0e56086412b92be8fcf19cc3f392e512ba19cc3f392e5007e1c1c51a867323ce4bac3f3881325ca24d433992e522620ea44df5131807a252e0f89078902700e401e881325f9238693488d09027479c97383a925f11f9e33991e725d600fc3838063002a01c41d188e104424b5c40989111296250c4a885b704ae0c3c3f383809027018c03880150ce6479c97588e104424b5c1d1803f0e0e4ba489889291352288c128918b0b721f9e10c872b0d5a204c45687e7111e1acc15792e10be544c633991e725d62384974830907464b148988918a58b19cc8f392eb11c24ba40f880150d2e018c038822107460944962918b101a237435992e2a58b07c496b803d258a26b297ed2cd11cd4bee10c85f2a5f300e401e92cd11e94bae01c803d259a4a644a1839f11e923868f392eb127a1a5c1d1803f0e0e00bc39c896512f2238448a82570616462c2db81f1101a237443f87db0fe6173c2e8828106620cd411e841305ba4bbe09d91dea263094c8988380a5d700e401e92e9259a23aa974c3a325cf479c01c803d259a00fc38388e711ea23f48c591318d1e44c28f3d1e700c601c400a822125ae00f401c92e7007e1c1c97592e525de4ba4485839f12b94ba60318071002a0884974890aa5ef47e415752e9807a24d44ae8a3525d2291297ac219212d4bbe01e803925ce25e449e891511de1a3c0f88251073e4bcc140891500c601c400a8221007a4bbc153905aa5e71f8441192f191b64632977c03d20f14bae0318071002a088496b803d00724b9c01f8707075e4baa8d7c68f235d4bb63478762a5d7018c0388015044200f449a895d146a264c4858a45073e4ba60f8821920b14b5e2e092d6a5cf0bf412f829aa5cb1cc471747fd824a23143fe8364a5c716dc43f87db0b9e0a04970c60705b21b9296fc73124413e3e8328f8f06a6416296ec7f725b722b43ef52d9807600f46988daf065a37928f3c03b007a1c748ce489ba3ce226a8c5c25723154b5e31687331a054b5616c82aea5a71acc26986e8a5a318b435786e4a363155c0b65131a3622032855d0ab0bde44c2967c257074a0e02966c2fd05414b2e01d803d067522161988885115a1fda964c039007a0bc412d829aa58b086482d52c38502220c46287dca57f17cc9558380a56f19dc37451fba3ca204a8d1d1a30df50ace356872b043247ec15952b383e236ba951c22d1b994a7695b8060a52b018495b80aa9c5f1ac43b94db38d66134c3714d338d661b92681c6af0bfd23fe35a82f70dc91c1e2df871b0c6e1782339c707007200f495188ff0cfe19cc370829b099a1d6c4e786071a0519f645688848ce71c1c01c803f2546181c47f867d0ce61ba423d82fd0eb6273c681c68f007600e401e803f0b6e1c4437f83e10b9a340c6998db31106231446a876904fa0cbc1a188ea9c4722ec3c6806093571314387d29500c11c1e37f870713564a8c321867325661ba447f929d257e18b42e387110e1e19fc39c8e3d1b4e03649618303010205240a68d3d0066388c7178409067e0bf417b820f258a46ec0f4529780c24a5c0f952c79106231446a4e239a7a00cc06c840300560f2c711840f05ee4b166b280451bee04fc1118dd106a608c48ef52c38dfe1c1c3a952c1857a088a95fd2a50ea51ebe46587aea397)) (q (ReplayFast.packedGroup 6 0x20aa432c82110c9210e4108842906b208441a472f90e61cba44cc8731131207e439881e8fe321cc3f847d990e61f623e8c8730fa1206646688188ef7232c3bd47d391961f4a397c8bd0e5d1bee45c86fa904b22dc37d47c7916a1bea3e2c8af0df5199645086648f27227c33243c9904a0f220edc7c703b51e463e281da80c31e4c030478b8f2201823c4c78b00c11dfe3c48060801f1dfc007477d8efa003a2e7c5b70b9d17462db85d0a2f7170c8bd51a9809a4ac28bbc75b25c938be3ad8e2e9a0717046814ef3899a3bca1c7c69d071d4576352923aa28b096c94550af8eb648ca7d2c75b249117de12185f69f27013c8f14e5f8b7e487a574c03b23c1263e026922a93171d7c8eb48d18482474a44ec2452391226e3ad91a88443013c1104223809e088a112c04f044908a602782288807014420147758eb61dd23b9c75b0ee51dde3ad87768ee31d6c3b847798eb61de2113c04f044d082601e82088ac31d742b0455f8eba157a1cbc75f072d15963ae85648abb1d742ae45638eba158a0f4c5c503d10f5e2e183d68c0b1704302412d809a04b2095c04d0255031602580c4817300e405c411d80760472094c04d0251178e2df85e28bcf16fc2f346038b82180a300c5c10c0117fe2e085fe8bfb17042fe4207807a081a107c03d041d082e01e820a841b00f410643eb807e0faa1f4c03f07d10fbe01f83ee87db00fc1f643f1807e0fc21c8c75f07210e4e3af8392872b1d7c1ca45e58b7e17922f4c5bf0bd1007601e801c8e0f1a6c38348698eba49923dcc04f24391e3e01f917681172ffc57d808b0cce19b43428c070f72181c3c68c050c162fe435086a3179a2a1c1288afb17fe1ab43c785710b022f9c219889b0ec11e3e6028afb02560f442518403004a00ac062822901be21a43c78fa721c6066c80f4869a16e40540cd8fa08f73301c43487b9130a0204602866d0cce2bec5ed86110a862fc44c585770a4a45948b18245101a42c415391248f7301dc3dc864d21c921a6335866715f62f6c39887710ee620361d185710afe16045f88be7101a2a1c12887df075e2ef23efc39d0fbd203634286a5179a10cc3b091e924dd1f7e0ad91ad22e918462bf83d10c22128a3dcc07711a1178613d82771d19022e04586bd180d022e04585e1180e06ee5ed812b0eb61cc43b885810f722f9c7d390e10376065c0d1901f02e63fa20ddc75b0e6206ec3b847b98eb61cc43b8857117fe1ca457d86ad0b7216045f384f10f720aa42f9888b11a621a49178549034610c47d08d630d06078c11447b98eb61cc43b8858117ce06ee2b8877307460ebc5de815b245e234c3dc894f037517860458bff17b61ca457d86ad0b7226140958c050bc201dc40686450b7e263c44e85f31112237445f87410a4a301c3ef8bf0931f262c3ef8c06931730145ed854317e2149486e489d95f60aa46038c0517b61d6c3ef80990a862fc42928f22901b1ca435685b91cbe39748728fd501323cac15490b90be608a4444802b11ba100c45f91510a221d023efc75b0afe1dc41e887090131022e406808a8ef71dec007408b81162f6c4c28c050bc215045ff860b17f216fc4c287df0e7e42c48e08229243e41fc013871f023a2d641968f688fbf148487c408b8c0e1f7c045480d8c0e1f7e603878d8eae1d6c39887710afe14f2045cbff15f6085c2f782330422181c35685b917b626144c38983025630142f093130c16185403b824d05520a941538bf903d6080c1008b59150e0e7c34b82dd13161e348c681350246235c4678061115a23743c487df113a203446582870cca462c3bd808b177a301c00783af078a100c88f498b9dae358c6b280988f1b3c348798611818a009420145e18c9a1844113812b010217843c68ce9180a2d147c98caa8f1b193498945e18256089c2f08ce9180a2d1497f8caa8bc3234411e80c70256089c2f08983130e2ffc5ed8afb0c2a1e3c7d090af212a048439f806121621e342a188bb0b0a20fc262478f97fe18545ed823d018e17bc15482a713161cfc574878f027e04847c6478f930e260c030878d0f1e22ec45187ed1012263a574c0df1e46150c2cf83d0931f0bb41b883c1231a0e7c46788dd101a462c5de83af180d262e7d68f0d21e6037c816849d033643fa2f0c8d10256089c326898b131e2cfc447860b0bde3eb46b18b391f8a0dac2018ae907961c7c2f0498f84320aa46528125262a3b5a4c5d0950e7e4bec85848d1844e19344688afb262e42e2468c2270c9a4c32447c12516411846113888f1f4a01d409788d115fa30044c5898f228a43943088613044e422c86b85ef219e100c0128029018a04b478280cf25d1451698482e305c20aa48a286cb0c22477c87a5145a2ba440479591df018a1024012840322a1234603a88d12456051c09680290042100c0629145203e3fa497cc1911e09451698491c526061b2c8a28f210bde0aa45a04fa5911e089c0958081018e234457e8c011316263c7d290e50c22184c974d0c125d23e9a7d2c12b11a2263c4c58c01018e4c2417082a91f4a1b2c30890f51f924ba609a91de9f4b04ac5ee854125f12346468930f1f492346984930f22020d4c7ea488f844e4bf403a888f25d2053c0a4901f1f4e065c0c78f05260e3fa2447c07526224c24468888f2456051c982812c91a3183c3658af91c7a) (q (ReplayFast.packedGroup 6 0x4bfc932842b0c8a471c2168bcd0b7e479c350843926830264253533f911222fa99ed04d209214447c6531997fe2fc45ed8729011601e498c8c06a6771d8499cc78110a14cde0e685b4a66b1a841f39198a66721bc412514987c24522998c09501894cbe3c088c0a65b14843a2532b8c161d0a98ec25f07294ac628f9277a62e49da8e9c529262e23043a242d385a60b541318224a25b13c429091790a2a261e429886a8fe31fc43c5408b97fe16e498e932b01162f6c394857917ce301c22191d722da301437e870d0e161484274855d256223544248873116614143a2832302220cfc5ac4983a0aa413439f902c81174cac045812f00ea01ec5ff8983130e43fc9968c050c9a45ac8e9823f0c2a053c0a490531fa6063c0cb81991ffe3ca48968095018a0b0c15190e301ae0bae3c587f105d54cb699591e091a71a444695149a29248fa995d24f26394ca634b8768a64f15b42da532584ca461298ecbf103762f6c98e91e1180a4c8e29293218a76458a98ec08b00f64c74326930d25ff2f6c5f88c050a4a14ec97f916517ce13c42928bff0e5206ec98b91e710a2089c28a83f323a94c7698e8c06a63f15ac23b531d97fe2f6c3948bf1011601d498cc6bd0e621dcc8dc8afb0b022f9c28f84f10d7a1d6c0dd880d24ca2f3421c931710a221dc9298515233616441f984af031e129c0628099012a35fa98bd2170f02460298ac3e125f7147c943c4e90a05492e09387af0efd022e045924b262e4a1c60352b18ace4bea943c6bf262a1dc45ed870b25624a1a98bcc070afe492a98ac6bf26271cc43b852fd85ea0bcc040524b97e206ec97e924b25fa4782988c43324dd4c3e1d893078d7e1dda97ecbf101162f6c97e8c050a86149497f9307261b160460353078a862f6c5f88c0523cf2f9c2928e491c961b040dd9265179a10e435091e70d054c160ad8ff8a5ff30145ff8bf90c8a182c8b251e7a3ce444a97ec08b2372301a97dd2c11799479e12d826523ce2a1a974c56b22c14b962e68503259b213444352c18d2a1d82045c08b180e06ec5f8857122da1c2c5ed92b18af22f9c94ac443243906ee2bb8bda811706ec045924f250d4a2e6028bff17f21914305916aa50f2f6c60285410a42458a932c69523fe48ca927c57f180d48ee90b923e811706ec045923b24972fc460285450a52458a91dc4af092248ea924c5290b1d48ee6038bf1180a16040958bdb0a862f9c29284f11e463f342c781a310ee485c2a541bb837647823c6c7830b1d06ee6038bdb0116123c57d8989130a1cc43c687730c0e20340dd80ef04960202919c4f108661522917c5670ab948ae398921f8d7a15fc3b8521d8ad2157290dcef703323b5a90cc247041d47de1258648a3e70bec17c8080a293140c424886a91bb0e6c3b492752315233608281288c2314a43a043d188661532176c78b0fe20bb2045c08b119a2f6c4c485710aee15e46038bf117ce1af41e8844301c21842466c08b119a478c6028bdb02562ffc57d86ad0b72301c8f9860b17f2452433386850d461a845438bcd04a223743bb83af2232479e1ce8bbca2932ffc602860b17f2478c8dd91f72432478c6028bdb0d7a15fc5f885430a4a45242018495239200ac8f35219980a0fcc2f790950e7e15fc2a191d4a3ef46ec5ff916d216e1bf42f791992392453a8f9cc0517b645ac7ea91f30a2245942bf8542a3e72ffc5ed87290be249fc2bf88c717e247be2928740a3d7095c1c451e78b7e46642f286ff0e3e091c3418289040d478e125864c919b23342b891e1980e475e398916c919b022c5ff8bdb0e522bec35685b91312260c4c38985180e1cc48b686bd0f1a16042bf8607049619245f38bf101021c6c27880c701c21d4c28e88b907e60fd41fb84a7086210e49378bcd10da21ac437869524fe214c3c985f324a6096412a82151199232e05e88ca894b19d4252408b9312022a8ead0b10bde45228e9d0ff0e7e458a8e4c3cb080545fe459886b0a9545b635e877091bb16045f384f108664862469c3e10b992336090812311971dec3bf48c58a421d02409d1e71025230e0189294917b1d7494348bb875245fa3efc2530fbd026602580988eb300643ac48b98b7247ca40bc3a7102d22de3ae916c916b00f48ea42b38b720aca457c75b249d22b634f92cc9157013c96048a3809e486a450c6ab23ed225e35291ee912b0e948f545cd8b6e173208bc033022d17c62dc85f083eb00d40fa41f3806a07ca1f1c03707c5029e01880a6815300c405440a38062028a052c031014902ae01880aa824f011409340c18086030210ec0470439086e023821a83ef00d40fb421f808e087a1fdc04907f50ff602483fc87f301241fc43ff80920ffa2f9c5b90be5211e46988469103234c44047c591ba1f123c8c8dd0f21222646e8888909f237442747f991ba1fe23dbc8dd0f6d003e451800e9053228c41447d791461f5a3e7c8a30f9d1e6e451879a90fb228c44b47ef91461fba420c8a3108120c645188308efb22ec3be482f91762252413c8bb104d1f5645d87d48f6722ec3d947a791761e9a411c8bb105d200641188008fc3208c3f047bb90461eea1e4c87d0791215e43e8856909b21f4426483b90fa20ea44fc8ad2495220e45688aa83b723140ed4873918a230a3fac8c50fe9212646288489057231444148219042) (ReplayFast.packedGroup 6 0xd929ffc25722e94d3628e934ca7fb0c2445953fb8736462a9fcc72311654fde1d4825723294fd60c79252a7e7096c14e53f184b61a0a9f7c15b070d4fb60f88330a71b1a549c653eb8d1e1a5c56753e187c217429eac21921294e4635e8776949f0864930487ba44e1a0a37dc8010df5216652788591992022c1d7923d16520eac646939310f547fe1cd937a949f022c9c88a4f189e056c27588170a96195c8ff4a4f949e4e449ea53d18e3e4662527d39127a2022c66e8a4f0add4f469c893e1175a022c18484eb27d615b4641923f10d6214c9e88cad024a1cb428d88b307e616dc672929f8e364a7a9f5d39127c22eb4045830919ba4fa665684eb024a1cb428f925310a2485c45893e78cbe15229f0c3150e3a0cfc088939127ae2d1c04593e109d64f9c91f856d19054f9e436886b24fe2124282851d27b21d5c67593e58c0e44c29f0ccdd062a1c7419f811109d632b4092872d0a3e494c28293dd908e21429c8c85901164f948eb924f261e4f849c893dca7cb21641d791f58eea1ddc38691f4a7c71cc43ba53c5811a00b29b1c6bf26c54e4627593911846313429093c5247e15b460a53e18e561c9c67453dfa41e236c3b053dd8a7613ac9c88c3924fa308a9e2c86b10e2214c907938b27894f6e399860490b34f3466493cd27aa21629a2c71b26894f6639993baa7af0eb49d353d5995a15b49328c82a7a70bbc1df53d1975a33ac9e7c30927654f362bf8858a7971cc49dd53c9824a4f1e2908516a72b0c3c9ca53c598462c849e1c15b11294f062908502a77f148492953bd8d2a46ca9ddc71d0ea54ee633b898a994b1cac3968ca4a76f0c541ca53b5840a178a9c6c697154d293e2258a4e90b321642c14a4f99de293c529938ca76716e439588b2a7631a5c9d7c1f10b9d4eb618a8390a75709ac1c953a98c0e17fa9d3c26513154e96129839d24f14e460ad830f27214e8e05b86a504b60bbc14e53a190361e9c08b5393825a263c0838390911f1f14467485990b2223c9c9539f861e49829c9d27b198632d40459399198e14a49c98b290a7644941d39373185d4e4e15183ab04324494853822722ff01fc03d8544a1430864853488f90b249ec045888f2706056c18790a111361c849c950a1967e13ac2dc872b22fd223e2b7885924f6022c850888f1872311c585872b237231346118529271f049498b885124a5223e045937316621af43b9870d0e620e4429d888f1642263c28f8fcca143022c1d582a324f64e649c78c3919aa336c10c86bd0a76325c457852104d208a4850538fa71e1af43b9870d07224e760b983bca7371c9c8e953998e6246ae35e877290b3022c8d588590add4e1e945851690b30ebc617830f07622ca465a876f0eda0e8c9cc8153191a049439684e90a3e469428b839d10a2216455e8847116220049c385b906ce122466182110c094e6644a881110a632349cbc1250e5a14fe274853ea72b0c245b5538b824a494a8d5c3af0762022c2b7938b23564e3c187815b27062d14393939389d64e4640b854b0cc24cca9c7c44b136a26c4626938d8a521c9c98b91d310ee23041b6836f249216443a081c1082e1c3a9c5cc3916624e0e12b937f89d6205a8d5c3af0746022c9bf938302b6308c092872d0a3e494c42892170f0246ac8bc5383a35a0e0c9c1537f87620ebc045937f02b613ac61181250e5a147c9298851242e211c8bc85050cbe04444588307064a2dac9c4c71d067d4e1e35280b70a0a140c08883d9030611ec1db93858d020a729bfc08b270613ac2a5881710d6095c429888f26fe2c829c1c4eb0a9621ac4298c23270304949bfc72d0a3e494a9bec1250e5a494a1c1c30f07054dee8d68382a6f30524095537784ae205a9bac6fd0e0a47d43b953738d7e09944575371a3d215329b7c205112d23263c188c8a6db01d4272536b862a0cfa9b4c4430ab94d9e1d78390a6cb051c094536387621de29b0c7a50f114d7e102935d8d4617a29add2c123d248fa9acc43d17994d5e0b49352a6ab097c8c25353887a15ac2b15351862a1c62191c84910e622cc28283230e894d3e2c8858f0e8a1d040df81c1082e08fc387c70f09854d2e0a99242a6871e043b0530d8d1e1d82406c25f1315022e045880d249e301a917c43d245d4a7e3999342a49f1cd435b877097cf0eb4992480da49e20325e6c6a5016e11f2406d30d17e2022c5f38c0709d61ae42b8873524f62f6c28f9317101a21444608c050e4a2bee9a58740901b15c42758bdb0a3e0e8c98b91b924ca21dc57d8bcd2336203421c83af095e2ef40ad87df0a962a1c43580b7253d4d36303874ea697145430383f30bf94d0e3148e5f8bfa180c33386bb1cbe4d0c110534982d245ba9a3c84d11b14d1639986290ea14d0e0ee85e2a64708441f98604a6330e6c3b192750705212e41c884aa517215c412521d89e214848a451e78d6e1cd420f91e1885a17f2896c18f1f7d2ffe11a82ea83770914110408ba3ce06ec0458443180e45b4385921c897f14047b6408b97ce4c6404581bb099e2f9c2c291e717fe456c5ed91e1180a4a2c2e38729080a49945e684bf07ce20fc89f882707c60fdc21a912ca63315e45ed52ff839a16ca0ddd1e717e206ec97f8c0526462f6a97fd1e123cf493c6038bdb263230145f88571011601fc03e8079130a1d6c35e858117ce)))) (q (q (ReplayFast.packedGroup 6 0xf8463d55378b7e17045d0cb9d1742183c5cf52a3aa6e4a8c6dd5549865e5082aa3c141027234da823d0470449551606e9543811a0312aa0c03d00720a7aa9fd1db0e7e20241bb553d810e028aa9dc5bf0b8a50daa9cc14d0a89549ea938ba69a5754e469883291a5554e6195832d1b5d54de11c82331b514a5e0ea9296aa6b034406c8d06aa67388c3c4879928871e94a21553188e20fbaa97c7a9022d54b671b858d1c89345e02380431a2d542e20f950aaa5754ac6cb8d9d0b0e3652a95d52b1c62162471a552b8b1a162c72155299a6e163469a55278c122eaaa92cb9f0c162e92a91d521199a185c66a55218c16183c667551fa33e1fca6c8c5cb1b210bb606b82ecaa3b3974724873f1be9546e719858d1c815466331854eaa2f16fc2e295158492082a972c69107c24b92a89ce210a023922a88c5732a1f13c42a5550d8b7e170c1f6550b8b82170c20155099c9238ec2c68da4aa0f1194a82c42307d5540e1a98d40a9fb00eca7e5501884603a423484e4a8cf03a4a3347f18fe20ba2a7fc345059d38a632086e29abb38a472185111ab953f607f808f241953ee2df85c100fa01ec32454f982ce058c01648938e3e224a2efc0450bbe3b5aa42c34529e225663519198929b1084325489d883e15022fdc3cb07d9177e2ef807d0255177e4a68f2300923c740238f01113a3cac09685fb005203f476194850bbe1c7c1f68a2e8bbf17ec786873f12b214041968f1b1dfa177c1f6548580923c743c78a2f8a023c6a4a6c0491e3a011c780889d1e5617ec0a4841f0252150407e871d0f1e1c6c7618f1b1e1a0d1477e832d0b9625322fdc0471e02012478e8d271a4a28bc0a4841f025200a4a4285fb080553de22184a8945f011c78080491e3a28bc2fd8d251a4e53d6a42812c945f3c8c0238f0100923c748e48f1b29ea470444e8efd0bce3cac2e589dd0a4228baa7ac89d0ead53ce2fc85fb0e9d2ba60a28ae8a9e30774103451589e21452a77c20b068a09242ff54ed863609a48c254eb8c0a06ec2fe54e98bd209248cc54e78d420f942f454c98d4a0a7a839c73129913a8e751907304f24312a72c0e701de11eaa71c1690ad645baa70c0df2661537e36f86d90d05484e38b9212916f1a04134826b116d53761d790aea9b716cc0e781d129b619043ab54db8102190c3ab54d987c252c2a6bc2fd0dc9535621e855ca9a71abc31686e2a9a314a493b54cfa77a48ca376d28f0dd71bb433386eaa99b1a7426d86e2a99747a42a754c9875e1dcaa63c7250a4a53163b0932f0e81530e184872d0f8922a645486cca9830fcc25784a2a97f222446754bd91ae220c36653e3875e4f8a909c5650892484aa5dc55922dd4ad671192b4a27f1a8c14e50098b82402225fd13f097e458a3f5c0d305d2028c95387eaa92b52543a044fd8632040c1a143338fea21cc459833309fa1d12a5cc743115321cc45454b78e7e140aa5ac57f249d52ce33e886ca963173422894af9076221aa56c57d0ee152ae124820ea953109c1f854a786121f12a52c15b024a3df2a51c253070152860ee8220a4b3132c92c549f8e1a0cf2a4ec2050d460a62a4dc881114d526630b85cf292a1d0aa4bc6170b99525644088c0a9270c6408c833ea923046c8f9536f84be4dbaa47c39b0ec54ed62f7916891271a8c9da4801a2620864449880106cd523632180630101522e27280e3095952263a6874b0e31521e19681f2a90b04240838718a90710e436093f0a903199c33a847a890319249ed864e88f312043368478a8ff11d42318682a8fb00341f1547b863609a41ca5479822e0dc440587aaa8ef20fc26054758fa6086c15180c4a8e7175423383eaa8e319bc340847c8dab1b6c36a868289571a6c32544a5894a12aaa37c6b70ef151b62c69162a8d703bc272546980ea150a8ead1d522c9519e23684e4a8cb5164272400b8016086a9acc56b26b1518e333867508f95186294851f15694fc635293f0a4131a24904545f881a388aa2ec12528363f32a2dc66d0d020a62a2cc45f08de1a0aa2bc14528ab03f40945453846e00d4022813523b5514621c847ca89f0fc41f4853d0a82007c31f8fd8a89b49fc3e3543181ba50c2a25c5db07d951260858718a88f078410554458b4614f23e8c5db0c9d017e02e805b00be07cc3e887ab0f3a510e08b8007014551063e8879ca87f1f34a1ec799014550ee23283e8a8730f2c8e4862907d9030604280c0a86f091c1055209a4121d82a0cd2272831495e01f9256a86b10542c680d9135550ce2ed83f0a863023405c542f887215b45e645158e4a14942b98514a85b468c8c5542b8f8a22faa14d2c70b99436620a8e369b97389c6e585ef1c89434e2b58582a037406c86c858d21a5509e9978764a84b15b423b542384ae0ac28e4c41b239150860ea81f2a82f0a3c10453cd8d1e1a5c557533b89d222c242cc859279a15ac6418695011615a499d9416a83f0fcc28d541d89d21412a0dc14702551ec608b87a50f61506635c8682a79b16049e654058f06164229fc51f280a14faa0bccdd272e32b2a0ac3af2821504e27493c8a8230e441c9870d0cee1dcaa07c51f0b21503634893e0a8171e6c3d4439784ca0e5aa04c43308ad501e0a98394a6e70ecc9b952a98a3e14a465540a781aa131c95480a6a80b16444278874a8070c241b25401824a) (ReplayFast.packedGroup 6 0xd64999565f884a0fb2b2ec6292cb71ccc2ff5659831a039c96451919e1e40bc0cb8fb08f0b1a848cc91910bc519960d586650f0a0ac2b2bc71b0c524a7cb2ac5e30bce106c1e586a107d14cb6392932ca3c3053408e48a58a8222748f04889911222929a0c6770cf61a049a050f78c1e3382878d0f71eb21404878565389d6153a1eac3d509f1594632685e2a9d353a43269198ac9f591c03f8427040e178ab26c7230d52183c2f9933f0e85592e01284f8ac9313ac458519183fa4642b23c5e929d2081ab22d27f0be9590e210864eac830bf4b1fc69f0dd158f612b830f04321ffe1b182af23ca1ffab1dd07904fa3aa2a4fc6fd293d58e604b8394ac6f064478956358256051419f56338d6a0bc434f86e50532181cb18c1eb2c5f1a3c2e7562dac5a53e42af856109ee1124016562d89ea111c2ae562b887a02dc352847ea6e310cc9b8930cac5300b402895f2ac4f00ac1e995f2ac4b07e40f451b7862a4c7226ec4dd236d49e619d945b052e05d42b147638ec649d493c56238d3e097c14c52f784324bdcb075621a8f64c74104561f8c1644c2b0ec25b0d3e1a0aa17c4cb285d586e2b49348ac33185caf552318d3e110c91854378d4a5324a1b829ca36b10cc8da54b9a9721b3a440c6870c122204b075617873e094416f918d2c2b4abc3f0c7e111b5138e27084e2ac270ca43b1560f8c1244c2a51c30b0732528aaf5c36b0e4e1d0aac2c5b92b0951960749464a91b1904a46544f884a513aa0cc5c12831510611694408fb308cc3ec40038092000aa3cc13b28f150d60a09434a7931cb49e452e780a24b9aa5dc4192bd5200639588008aa7154ca5d54138e5a504a958c573256122d612088b4abe71adcb0755ed849657caabac13b2ae955ee209957aaa9308b4aa45487846e521aa1cc427287121662b88858a6571c8c99541db8b7a076a3c8c5bd0f210f262dd83c8ab1b0924af65473885651ca2eec4230bb955f60a7958c816310fc05855798b3a55f23e8c2490fa150861169420a92f1a1ca4b55558cd25552060c0c90181505e1239416a71b1a249c653eb8d124faa455c2431155037606e9578a9430904a5045df8086177a2fdc41b0bf55846212950ca8df1cd4a37535f8e3e4d7a339c66b0ce5234601e88d0ac1f1cd4a754f0b832e066c78555dd86325772941d211250605841ca53f1a7e2118414d5285816e16fc21e88bd08fe1a0c0b1816707ca4a129f9c2f127e5583690788db0ec9582e3988fa4a66b18e499a54e78e3e081444b94e704c20974016831902320d0ab04c43d0ad61582b03c42d0a8958161f580250171580e1238206ac03092c32755ff91621fec1b155fd882a036c3bf55fb88521502afcc07f00f20a3ca0b8023017157de02281371c454f4610393d1041157d638d85e2abe71b741488304abe319b425455ef8d82129aa19c427286557b62ed820aabd708fcaf4c1431c45579e34f86e6abcb038499855e3a54e56daaf0c6670cee0a62adcc0e92b71469e12591a6813b027404d86828907120c34155df81de092c37083049f6703b42724ecb9f66067c76555dd862e00b22eec4670bba0faaaedc6b308721a7434155d98d2a10cc22853518ebe4d42aebd31d202657560b281612419574e34e84391de6574616395cf81c20262ae6c5290e8a1bc42815207a40e1b42ae5c7030e161d4aa34c75b0d7e1dc4384868285ab01e4a3442cd85aa19dc16647878b721aa43c355c9862a4e22ae3c62d0ead571646b867d0ba104260a38109119a158a944c2f72511570e344948e816302c4130809eab83476c4308534ab7f036495a55bda54e5652addc69b0bc556e623480b8a8935604201410d821a5122adbc08501920292146c28d0d0556d601b840f23b556ce20f8080aa43548467555b180924ad2ad7c83500c156b60828182ab57021cacb55a98f32029422583e8ab4f021c06a929d2b2d569621586a30db6193aad1c7ab10160dda150c5a5029e1512072c42d01c90a5e14b866f0541568641683f881cb053c072559f884e0fb2acec4210805256610389590415566e1e5841b07d15666212853cab2f035422780a4ab2b021c052559388120fe2ac8c6370d361b92ac7c249238d563621485a90a85517e024945eab17004c00d8080ab13004400c8080a8874a9ca215587879a0faaac2c8b1111617d2ac1d1c92b031ae42ff557f899614ea048c09101261a0aabec429029214f2a25c427289553c612094f0aaf70f1c2f783fa81cb00e407280808927121c2498682aaf31b04aa14db38d3636caabbc497093e1a0a163c2bb058e1a0a22fc0e908be024c05c544181525104a10557581ea0cb408b557380f601f42fc864c8fa3109c3e855718f16202c1b847d9808e10342f7878b0fb20872ab7c02b041504260848128aadb04148d451a180f24682ab5c4430ac555a6111956780460312418c22d03aa07d2001c83123b6000c1fc51a781de469aab2c0370822476aa1dc4232875558e2888d5e9103173c440888a86e704fc1b955619c8a162472a555f812a4832aaecd770b1a35d2aaac67b2aa9556e2c68decaab334ac6d68de5065e34baaabc0cb1a3d555614f953b0539554e3658d949a5334a409e8d96aaa3113c06a80aaaa9f0cac09d8116aa9b1e6c40e554b8852151263dc5c118f60f846408c7d8c1231f263dc6170c16)) (q (ReplayFast.packedGroup 6 0x1a6c8cc57738a424492bb8c3e507ad5dbe11f9478aedb1a7c14e576b8cee48e2badd35519362b2c34b83910ec2054cbad88ceaed315c457d52538c2e3332659c8d5119e48dc65986b728de15c457d8c872e9e4972659c8d510a6235c93f8cb32e9a494a57dc7250a4213a4429887315f55d9e5be97471639380e27485210e4a380c4595765972e2cc4bb1c3a923155d862c0946eaebf15acb15575d873a4ca2badc579246e49728c5c39b23155d66996832b1c055d5e64b926518d95d568f4925caea7046c19d575181ea51e2ba7c15b18395d362b88774a77f467c9f75253a77e5acc9298c94a77f335464b8723277d59460c3818d011e05b2b27c2072c9e5942ba5cc29164e5d1c5c45749ac9e5bfc0405747875223729f5d3eb0ec15d1638085bf11a20cf2659ccb52d6632ca9ffc3a927fd5bce0b4931ca96f235442488d70cfa2f54b798bed09d252dab19c25b2c654b3662a8c6918da148496640e381c64cc2ba1c6912e755d061298762a51b49d4946573f9442287401656f397aa5bcc9604343807a00ec1a157218e7214ecb908c1cae7b16043ba573b87c220ac42493e111a607ac39f833b02221422b9cc70d0ef15cde46c92c0ae6b5aec46a540789d6235446788b3246e0c1ca039668ae6752a41f884230dc55cc67b591610a0244f22fac2190be95cbe35984cd0dcd58368268fcd031e3fe28c5d60d2315490635a9240ae5b444c88685011ec1587635a961cae5702dc0c455d3aba60e3ab94c69d007e00e4b8b5727813a05b2b92c75b0d7e4902b91c16927595c862909112ae3f4134b8ecf23032e3f32b8dc58122d90cce19988d4ae33189c37352538a421c9492954518ad651442c0967b1de5099e21e856b26a621a427a84f704ce1a0aa28c69d099a5142b8bc4cd2e2b10e423d571384b648e2b88c4cd08722f32b87c31504be575c44b81f925055c360508296ae171d84986869518d15c260ad9668adeb303c61a970907c25bd2b84d30d186948b627592170f0248b42a7435986b222cab83c3d926bd5c16b3f847ea64b07ac14b43b387664c92a53c727294d5c0e35b85fca8571c94a1588c4a59b185c343833d259a0cfab80c57128dd5bfe01f803d0bd14b3608881eb0a0a4b342e756fd822206f40c156fb852e060419d514989d64522b7cc4f726a55a262749688adef13a49e356f591aa212428156f391aa21cc9965693ad26235aa5bc8d307c252da9fcc5b927f15bc629096ef918a5bb6b678502add721242db88d307c222cc39d8502add3045c00787a8adcf189c44956e5ab364662b71d1e92619136623e84d908fd5b8633c8718ad8f0c3cb6356a38ad25a8ab6fc6b90bf95b76274968cadb7110c2b056c789d25b1ab6cc1eb27c15b5e01c803b03095b5638d9646ada7105c71156d18bae1a9aa00c72d28015b3e30383d923315b3639985fc8d8b0f8436256cb8e0a5b263868754ad8f1cb48d256c58a42448a27dc74109f6525ab61c04f00a21812b38c6a92ce15b0630788c4836f04940db56bfa9ce3202b5ed6bb11aa1d92b5dc72706120ccab5cc169236d5ade10c88a0856306540c885490cc60ac2b5ac1dd04455ace354860f0e4617cab58c6b70e6a0f32b57c4b901a21b4432d8454ad5b03d408b56ab806600dc28356a9907e209c1f156a78c1e1c8c3a156a58d421792b46c5b92d195a8e221857b0ac1099e133826300595a8696685d0ad3f1a2cb3188d28d8b141ca0481110142060a224c3e10b6e10cc345867d1072227c46986c508a1111e22484472bba00b40fc833ca66b1c7c99a569d82320ceaa38c0b728e248e2a57d4af28115a6e281884d104922d645a833aad3300ac1f29646a78313a49e052638d82498ab4bc3e1292d231639288c4ad2b01f403d864ead274b6c14254998d1a07c430b94990b9e1bcc442549ba92e526c36656919022153c32f88b2ad1f13ac0ad96852cd1590e2ff96430c095a3639488b2ad070abc8fc85f2879b4d7c1e694e704ba566ca755649a3ca220c15786cf275308449d454638ada02dcb419462ac4b16e439196488def0c5cb1246ef89d61aac12b868b2cd23bac37786f72d095a2e35b87350bfd5a262908504ad0f03fc08e568590d621c4459920f0cc20e221e6d4e707995a0e0e3811b2ce53bae2198eeaa8c71a9433b9463299255040ff84dcad0315fc3ba562584ba5892b3fc66d0d020a7ab37c4392cdd4fc612d83cd0d4a096c2df935f040a4fc21e6c5bf0d464d7c1e69676ac97592c0b6567d807a00e414b567b816a02bc0625679842217fa9e3c725278d136626c83ecacef4d7c4499675884e0fa29fec4cb28a147c6014816ca39b04340b65031852e05d419d4fab8d3a47327c0c72727f93dfe07380b89e230cec19f82470e3e0822775d1f12cd13ba67758f81036240c2765cecb0336065c7884ec99d923ba2785c1ff06753ba68148f7f03623ba2764cf0b1f56067c76456738ada02dc0c6564d84325932b38c60f0d9d59be26584a8acdb22dc90983948f0b1c7c3c244738e161592230c46108e61a0a1cbc3b3072d59ae2dc872b043257fa999c3e1266659a62759668a9331a1ca4c56698866153ab33c7f9117d59963438617292e598ea4d86ceacc31f1443f5333a96617421afc4eb0b6e0f841af43cd879a1a0a854c6671f8319d423b435f88663f04854854f06be) (q (ReplayFast.packedGroup 6 0xbf48ae4e07873e4634703978aa9330eec1de81c5251d0cce19984eb0a8e0b4cac98b9b293215bc63892c111aa393c7c054998e4e0ccc27582d32932564c5cd8309111e334c1b594ed166a56bc0a9816502c248b4b9f88c107560f94895911d0e8a05dc2808f62ab5f1a84a76918307260e441358705063a5a64b9f488f8b6e223c9865593862a5d6aa4cc33305a64f5c5cd836b2486054ca4c8c7129eb4b048f49668a9330b4c5f3870d0e0a490c0b0816529da4f5c5cd8739274653d435d8acb19ba334c1cf9498a7cf564c9f346bba7461a84b4c93e72dfe1aecac9d6c3005953d61698be70e2a53b413282f70d6a4afc132875f0d3a5ca49419240a7cf1a84b7f964f2d3201a40164333a7ce32e416994ed2e4605a48c183930722490c33786770e0a1c3438b964726ae566ca75830705a6460c3938b9b159633641b5918d073e16e419943578d36189c1ab53e591f62b149f28784a93b1e049e353e799720b4cb9181692306334c5cd8acb193616dc274978ca78f4b045ba51a585fa588a70dc5212ddd3856177949c9bb34664acd8e5e8e8f56bcac9437b89d65e521abd6e50c010d1e3078727111a21ccb59834d0e850b4e16983470e8e0d5c6ec8be106f62fc4344876111aa233c43992372f262fbe70d8bee86f742bc93d8bef17aa15c45f084eb0752056c57a854b05ee21ac1c796dd178e0deca674dd985a60e9c1a34ccd91aa233c459923727cd32ce3938521265a0d3c28b47478e8e0e9cbb091a48e8f1d1c5fa420384064f423a3c7390a761c9c1878c9b09d214843a38cdd1c8e1a24459942b11aa181c30b975d291e334c565889317351d1e1d28b3505ee1d1c50dd75d25822b2c9d18c708e8f1b0c29084e9143e286c1d2830f0e4e235c46a92db10a621cc459932d118a16dc33086531bb20d3c1b7836d06d6181c66985191736224c34d840d0e3e2b2c17585e3073a034c0f5828686af0e9c5fa434785a62edc3938c3d29ea30a42758cb30d6242bc70a857106ae0d1c60e93c70a4221444279217117e48fc3a38c0f0c0e13349284cb385a630f4a7a8c29176e1c9c6598ccca9eb1d6c5db87270e7214ec60e84e90a425d8461c97890b8251bc39a8571024a4f24428884f117e4cb4462836b068e185c5b288b1186a354c38f94f4a557591442a4767901e1e043b34825912a4aac89842d3904a5e72166c2cd048a0b4abc4c689183a30dc3079779918a4d0c460576987b24a1a505c56b2e2120965058824ae031a6cbbc4a0b94161ce429d91250a42326a505d7011415525e2c0930e9417525c50597618b0242ba894c15326a5282ebb092752ed21c9c50591290ad65e246358c95258213a44475789aee61a2430786a90ec250ac90488d711aa315416c867d24fe21ccb4b91312bd65b0458e8b7d293b096ca4e577398da325c96084e92d1a2352894c7390a764414891839b0a42325c64a8b7d0d12183c3548761241244a446b82d90c8a49fca4e913104b62c72bb4cac70d121d8446a9773158a51bc2b89768aee75b7455657698e7214ecbc48aacae030c3ca4bc7390a765dcc5ea51a597e21a243b088d510e6386c5f7946f0d6e1cd4bb48bd49c37183c4628bd4904b5e6cbcf8825185230f470ac72724f630dcb128851199a13ac8578c1d0ae24f22505c7390a7616e470a85211929209670d979f0e4e5e6c93a8825141613ac8d2839b143a2e6cbcc8aca941732e4412d79b24ea386cbcf8727292e13ac41288b310de23548c08571215e282cb805497af3e2ae4a4b97a185fa0eeabcfd79b176e2f84275897512e644ac93a856f150644241cd8b5329ce2fb498688d527f22fbc93d8bf4af375e6c187979d8e7214ecbb98c1caf372edc895910906fe4e747f95519aa320e22bccc8b31442235498692c119a6539c6385797861e30f2b80c4eb234a0e6c5cb86890ec2235446793f9246e5e4c5ca4ccd89d630e4344876111aa233c45993f9246e197c61b97010a91282e27592752f2e1a243b088d5119e22cc9fc92370b6e385cbc9856f199a2b145058a0d29cd5e5e2758ac72f2e235446793f9246e5e4c66a5797941e284498692c1199e539c636549799661c9c6148cb50d12525c5c4836b0736523cb9acdf92e69525e65a86890ec22354a4b88b32f2b13a464344fb8c2e13eaa4bce172f2a15ba93ac253073a5d7493a8380a92b185ca4a9496af2b27dc4fc85b71bf232c41ce94e7157132ce1878c390d121d8446a887319664cb460e4cb3861e30e4344876111ae49fc1a4834b2d6630dc39a8cb2af2713aca37857102b6152a8fcc9870a950ad68fc82b4af230864b59578f874e0c3c275815b2d0a1544331865f23464652bc6d18d2f17529c4675789861e14842748727074e4f2470a928aad0b0e9c187815b2d095e1e30785f0af0b0bdc1c7578385fa0e3aa15c4e928555e062e086451cb95bc627496f0ad9f21cc42485092d9e1d02b77c7c5108a22fcb77551f8616094c0f883872a3e0cd2926c2f724994a6e27485210f8a4a6ab6cc6912db15b0664996c119995dfe459886b0a915df634893e111a607ac30395e10dc959961f082df2cc948768cf887e965f2cbc589921d16395de631386e4a51b0e749469328a2eb056c8ba8815241e21bc46d9778aef70bf41df57798ed21954b29400f801e1f0abbbc677053953562b594d4aeeb) (ReplayFast.packedGroup 6 0x2c1c61c8df9181e4b0446b88d50cfa49fc95688732d2e5e4461a8c370d6e1cd41e68b6506d60c24af593a906c537e639c853b183a2b1629081251bf12a4ebb5928494371aec133875d05a60ed412d93a3187a33746388a1b11ae19f4b4b8cd30b7e1a8c93146bb85a60e8c13387270e7214ec56283b115260c3c93a8a63155a2b1c2748521024a1a24ba38a731546381c35d92c111aa391c4594e07a6a61c0c38b96351f992a8e1878153131e22546a991a295270b4c1d18267158a0ec439c853b152630745838c390a42049416f86ab1bf21aec960920911ae181c30791e515462284701c6b70e6a59e26fccfcd15cf04b44c796f894170b4c1d18ac484cf282c169873904ce1a7c17e853b15ce0ec435886e50c0e32cc63584e90a42231472388c1117e529ca4e4cb385fa15ac05b92392c5622b464ac25d2b192b9e16983a319362e6c61e839b2d8d23ee3fa833084cf282c16983a30e7214ec13386bb0d2a4b0446a88cf233e2b141d888fb061e5d9c9d28e03073629ca47dca9316ca0e7cb90426785a60e8c47d8ae70ad65ca413383b497df1c7c70d4b978ad65caa505c75d05a61ce45cb82fd0a76282c5f783b10d6231ac290945d078531ae34f86e50c0e2c7462a92c111ae19f493f977d2262324cb808c9497df0bf434f8c3d076a31c450d86b504b64fc446b829919a619f4b6c4b978e4e0b4c1d18739158a0ec429d94510d764b04467919f172e0c3c9d28aad09d2148472387c4972f1ce429d8c1d09d2148409296f51f9a1c7ca49812c972b1ce429d911722c21484556839d18392b9e1d89450958b30f41998aca954730dc1998ac484cf1a7435a875d1546099a47dc9a7066623ea551c16702c61a7421e86b50eba48347d582c904c653e42668477079657ba35dcc0f15460cce187927485a70ccc35d8b5315ce2f8427582d30e7214ec5ea85210e4a2e5446a884910e60c8cbac9688972b45cc960876115062f1c344959301151aee1998ae717c21aec169880d062a2a0c1c8917302a623544678873246e49742b894dd28de2fbc5f84ae7866625d44b982d30e7205a4a71972323060e445e38b5315060c1c960839f11aa14ec7018bd48d770ccc5fa4359972a2e5cbc88ae686670ccc169835926aa1c343ba82d306660d649aa870d0e2a38bc63586bb0ae20c1c39386bd06f648942b792cd2eae33345c9c6890ec12cbe033811c8d770d649d182d306b2097c19986bf05de4afcb3e8c6b0ade4d5418e94ed244e1aec3f4970a911715c43bc46bb86f62354439885306661c9c16983b3247a0c1c2b888b3199a385c6598c8686b30b4c1ac888b072619dc19983910e1a1de42b883070d762cbc393938d0ec22e4c2758ccc97274f941acc2d3066631ac35d856f165e0d6491e92430ae2054c9c6876111aa233c91b925d17122ae41b58e07073e1bd4b5d46bb965e0d6416987390d762e4c44586a129da0e4c1c8867704d61c14386831d27cd222e0a98b2f06b20ccc9f284eb245a222ca4c8df90d121d8446a88cf246e4974b2985710cbe51bc7c09791172937e65cb8ac72f1a0e7c1d58df8a93313ac5738a63231a5e34467865f246e594a9f2cc6b06b22e2455c8b2706d646341cf83ab2e692e4e35d8c6b165e0d6416983330e4e2e4c1c983910cee0c1c38696e50ef215c42758ccd27d52e4e0a98333293215c4a3793eb11ae2354467927f10e648dc9f284eb2ca6197c7c08ae7172a587c5c953e597124f9465a46bb98d62cbc1ac82d329da0ccc39c83b3247a490c382870d063a15c40a981650d765266b2293eb11aa233c439923724ba2e249f2d619196131ae169833302d20e44386973c965f0d6416994ed06661c9c39c94dd0d62505493d937326ea15c4457853b02a605a4114866f0d0252641bd898f165e591c8e48c6b0ade5b12635c38f099a5794253435985a65c8c9d681532c4631ac1ac93e5271a1d84467923724ba59a42bc8c54a7cb0b4cb91856f27ae4b3639c8b270a76593a1acd2cd05a65c8c9d681532c4631ac18a834302c2262c13586810cde4f5ca7696ef09d65ccc916888b131e0d643c2c17726d50d66169831527ae0ccc39387390f0a470c11493e522e60d6446a478589f2007c1f296270f0a11dc21594e8ae670b4c9eb8927245a1e144608607118a2c72b77c34313f22ae465a8b270f0a0b7c35596658c0e4822966c2d32e464eb40a9962318d64dac0bb81752dde0b4c0a99623062a4f5cb3284eb29ea4b32b32ccb52cca2c9ab77c2d302a6588c9b5811113161a04337847f07b20dec9f593470a0d5b9665a96e5164d31ae169831506864eb40a9898b2e460ccc9eb94ed0e4e1d7c39c94dd24f615c429d837b131e08a45978c6b0ade5264b62d64f0a9621ac1acc3ab1c2e3eec1ac90a2a9330b4c19994dd0ae22c9c58e931710a2504a635c66f071e133499a8303293201449a04b2f85a60ccca6e837b0ae249ec33b866f0ebe1ce44a6856f2e662cbcb27854b10da21ac93f885318d64f246494c6b86be587c635564f990e0eacb624b2f965e2c9a4a6c6770cde0e3c266830106061b8c4a69340ac470b4c4c5867727ae0ccc37e871f1c5e1de42b896232c9d59963558ab9196259946305623ac8a588cb72c6ab157232c416f86172411593eb118b26ac8b32d4b11d75527d556be03a8304a7cf5bfcb4c93e6ab27))))) (q (q (q (ReplayFast.packedGroup 6 0x5bc29d2d7330e4e0c3c44793a52d62235443988b30ca65bb46488cc10a422314a1386071722224c4d38ac0ae6b1c7c5c856a38ec21d948b9868907365a8ab99c4eb09d23242b7cd6f9261927de91c867713ed5cae0e2913e952759f43ae856b15255ca634b89a696630bf41028b30ae43189c2f25719a84e2de2b7cc60b2df15c2e0fd945aae0f233c8cf889491531aa430788a8ae0321dc2c756fb8d521b32b0fc3a515d945c629488d511b221cc3c1861122e2163a15ac219056a587ab7cd32f0c215bd698694bf2c3d4cfe393860f2f224cfc30856ef816e0a5a454c8a90c21509e393836b0736509c3a256ed8e4e5b12b72c451095e16ca9d2d6d919921a243b088cf233e1c9c18784fb1982281c50293a5134a2b04a738b90adb31c9c410c4eb2d891eb641087ad022d5b161d38ab8ad475a8c67252cf861e4b3ab60d19f070d5aee72788b2ad631d84960868919055a8e52a8a51175a539c56d569b8f8a230442296ed0c215a5e08c810ead23095c1c05667acce0d8ab47c1752cfd5a1612e8220acf30f2c1f54551901e485c2a8564f8d66129ab22c4b50d161b42b18c6af2e31574e43995d290f71acc43d562b88861592931c75d24c5588e26985b2a9230734a5b4a0b912608149af84270676524450556098cea11faae9c5292e761d12ac6c4b50b1d15462a88663232922760e38569088615ec35984d3094622742d555198a823f0634e84db085a10947e094cc86af1abc1ab54b789a65142a4ec25b0531526e292858ea93310647114db38c4e36ca9f3c4db27cd525634082d0a8a315a42bd85b0a89b126434154038cda19d437253f1839a0ef29f3c69d24994f962d795fb0b614f7e14482910d054f1e0b78f0b01014e3e1da83bea71b0ed41dd5325839a0f0a966c3c323b20ef295fc0ff23c148ee17e923aa4f31abc300523b8d3e4b4a916c6af2999468e2dc944d2261463e2b684db0b6144fe1e183bd1c2f0bdc1da4e078b6e0f84b4d443f815e10fc23e46038c060fcc28c4df9a826328a667c25f227d2f560b496a292e7053419f42d384ce0b4c1d18ccf07620ebc57a8bb704ae2f545f0815b22ea0e6c1ce8b53150625cc5e386950dde10ccb348bf110da1ac417e96410d3e19f441c84af2efa1144b838bec92e725d44b98ac5016e539c5f88bed0d564c3430b88d7241219f416c93252c5d2f5613382d3199e0ebc5db83b115ea0e8c39c8df9178e4b048c588d5119e2d4c424853b17aa52dc27485210e4a5a2438f8e4702221f14183833e9bf3099c1698ccf075e2edc4ba89730e7215ac29d8bd50a421c94889839b073a2d4c5418ac529ce58ac5f88bed07b25252667c26717e932ce1b5940299272cbc2bc923b10a131ae16c963105312e56088833a916f1accae94267916e099c16983af18d633743448b950ec131ae45b82d304ce0ebc6358c71172a4b02635c26705a60ebcac98acb22e62e5646a885319362cbe39385210af24e2a45bc2d304ce0ebc45b82d304ce0ebc65c826705a60ebc0b4935728f61c5c27b84f5246a5cfa45bccb904ce0b4c1d78c71258223544298873165e0b4c13383af116d2cbe5cd836b265a326a45bca1d144205a49db88b70ae2504c64d4ac780362cba562c6b109bd2ae6187815b2d0a5a44a8c4aa385fa48e433b84de94c715e49198987271511ce2c0844308e65c6a4fcc107025927de34e82fd09be32cc37249a7873a5d0245ec6af2e01099e39c853b13ee13ac5ca8aa3061e0b4c45e83b10eb6099c39383a313f2223c6498a630ade269c344876111aa233c4599237233e38fca8c85212e9d298e1d18ab914c61a2416c876111aa22cc32c8e471be61cfc9044ab9941e2844a73976494c702dc91c8297049e0814bb2868927be46524fcc30f24ea2b1c531868927be4fda4fbcb9515460c3c16988bd0762099c39383a3196a49d43448ab92e9627dc3b08ac511aa321c9af88490a425da24fbc2d3074649d455c89f913ee539c27d8cb0972b099c16988bd15461c9c1d88ccf06f61ce429d86b1061e1d6c4478c930b7e37e42b79161172a148417e8c6a9bf35e3c2b895d29927324c66ac5792f1d333e39c853b061e0b4c1d18c8724ea148455c945d18d30bf41e144df8d3e0bf43729641085602dc26f88ad231e0f0a551c26718521c9c60e85210af24e3a50dd31710a1282e10296fa917b0b4c1d182672f2e282c3938c3d076a4e8c65c968f18e11aee1f09494879b08441b143598dfa5c6a133c2670eba1c9c16987390d76286c1d883cd061e22f44d38689158a31a4bb3852109d20c3c39382d30746269409293c711ae235493f92ad10a621cc1ac92610a322a8c4624c6991260814b3b935f084e00ac27a83cb2be6478c598d6fb24f12b1639384fb05a60e8c6348c93258213a4290812511aa4ab4429887324c2146446296c1154708441f986070e6a180a4d3ca0f1422325c27497732eca223c66a96b1199d26961b5839b291e1d8c46a86612d7513ee3448761111e235c46a867d10e613ea45ec2d3076222f434487390a760b4c1d889a5158a5d9a4d2c739087a15ac29d962b07b200fc5e684af05a60ec456289db163a539c3558c930c2e526a45ec739087a15ac29d962b007e1a9439382d31662284464b84e90a42049455196090ede22f21e6c2d314360ec435d82670eba1c9c1d189a7134a) (ReplayFast.packedGroup 6 0x467c30884fb17061604187924f261e42bc8b18b8115c60e8c10c8895034e0d9a27dc5810c1e493c5c044ed86de13a427381db0e4e1ce427d84ed0d621964133853b0a524584889856b073a1bd446a88730e8a16049278fa50dfa1c34b1a8fcd06a6527c8e090b08deb4b049868a9f1662315a32cc57d0ad20734a5693e50b5e1bf4386897289db13ec1b784e703b61ce431082670a7614a4276916089f70dbc27484eb03b61ce44ea89d709f6099c29d85290cb2458488986b10ade0e7426f8aaa89f70dbc27584e913ae275437a856d18a64b0434a88d711aa19f427d8c8d134e2aac50582fd0d3e5df464444fb86de13a427581db061e13ec555927507460d1c93d8c8a8deb0dbc27484eb03b60c3c88b839d155613ec64686b109a6590227dc9d713aa1c9c34484fb0ec2322446b935f1c2a539cb3b927f2b362c6c01597912be6322a2f1c36f0dea0dac1cd96bc89db160427645958f065632276c6590a520dbc27481db0e4e165438f8829258223544678873233e18443a28607112613b4559860f15621adc39a85ff1cbe4d8ca50965489db0c3c129839d24ea49cc1a684ed0bc6470484d48298b2a1c7c32c856b06de13a40ed872718b627144e186890ec223544678873233e184450586070c1e2a7c62c8253073a49cc27645958cb215ac294836f09d2076c393830f10524b0434a88d5119e236495688732ba6467c3c18611193e181c30784b5193a165435b87350bfe51bc9b1821107462c7c1b3818f112920a662d84fb18ad1aee2c093688cb30dbc27484eb0e4e0c3c646868909f61d8464488d510e618443038893134e2aaa328c40129d518862be92948a331ac4b2044ed8e6a1adc2ff85e329420f361d8973c878f091c1e1436f8e4e1ce41e683c70ca61d8446a884910a621ccb5585030e8a1d04209836f06da13b4ba78e471c9e14ec2d285a30b0a1962276c7270ca61d8446a88730e8a0db41b78741082616e40ed87391c8e393c29d85970b4a168c2c2924f1b4638e44f195be878f0f34a138727061e223c0ed88b311621f1440888d510a2230442292c10ec21d143a085050a06195c328868906de0db430383c704ce4cdc45988d50ec21a2434291732582223c35d86b10dca0bf49e684ed14dd0f1e2098111061e07341de83a307620e240a980f5030e045c2b687a910fa20a431083e3078e56141a982190a322c4232ccda32b7e38e21e6c727061e223c0ed851d0a52148416988330b72194c1e68e4f0ad219644258df306d61cfc5c086271cb5212e4d28b7e8cb316e4393830f111e38341ce83a71572322c64496e715550f36187872703b61474290852905a620cc329876111aa2124b5585b90a5e14b444781cd1c9e15b42b48659079a0dacb628b7a879b1d8446a8873255a076c393830f0e86181c42586b70e6a49ec2ff83a30799212e4d28b808cb3368c3298761119e467c46b888323ca20e432c86611c1a0e7442583c3077a0b641d183b124120e2459081912845212e30389dd11262acc47c884b153d277664f89dd18ae212e30f92b501ae5aba419c88f11662354960876522e61d841cd86850d12073435d86b110660f0c17e86e1264e2a7a419d4cd0dca0bf454f46bb993e27a44f38c5b1566539c5c144ed8d365ac2101c60f0c162e7a0edc20309d227bc4f9973309da13bc27386bb0e4e0c3c4199427170e212c62f92c10d2a235c46a88cf25b621cc8cf87450e820dbcb9d860719461a6c598871f156e178cb678253073a49d40f58117070e0d3414387a3010e076c3bd484b861e15ac1d392752e222ada419d7330a52524416943fb9096115a101cae70d761b0c393830f111e3664a13820317de16e432985bb0ec22354424885310e6141428187450e82104c1b6862111320dbc41987ab022e03cc1fd851897df1c9c35d8ae7061e223c6cc9427040622cc46a92c10ec231e4b8c868517dd080e62f8ca3170e4b0434d871f11aa5b3c42488730222140c3a0833b07b2181c0fe820504053666393830f15ce14a429082d318be4b0446a88b31b325b146484ae78d761a743938739061e2b9c974929b0b0a14ec9e48e1b0ad638fa70dd4271c36194c32f876111aa233c4248873246e5bc493797349c371c9c1878e1b0e3e5bb45c853c98d762b9c974929b285615ac9e4542b8e4e0c3c44796d919814f2639c85850a761c9c1878e3f9c7e22c442893378aee4f2294dc7270e720c3c16984db0ada07348b091591c9e41447e0854101b250ac94d81390292070c20b803321fa3f443e0836d008a388a974c6bb15ce0c3c39389f113ea223ca138ca3170e539cb948ab695cf147429482d309b615b499b46bbad4613a44fa89f1195a5ccc57382670a521ce429d872725d2317c35d8ca3284e45845c3911314160e7455b56bba42e49bab58c71f2d3714a4458969aad471ce4573853b04ce1c9c18796bb1166235444796a32d615aee2948e46a74b1c342ff4ae7a74a1c9c1878379039a2b9cb5888d52d7613a4656868909f6269c4d28ca3156e2e1c70a9757876a0ef2b5dc5690e4e0c3cb5d574f8092011428c4d998ad2393a6abc3a707112b9e0e693a50ad21c9c1878ae71aae13a465689f113ea1a2427d89a7134a328c55b94e7170d355e393830f111e5a8c46a88cf1166467c3308d991aae5d2e18783a7031e0e22b9fc84910e6)) (q (ReplayFast.packedGroup 6 0x21dc46a84350b1e21242818505081e03d409c87ad07c50e2638f8b6707120b4c5fe86f511aa214c6258cc1154649ca625c5751bf11bd6960876122e631e43448ad32b2633921c4c71f17fa0c4438186f511aa214c1c48ca31bf22cbc2b8922f19810e2638f8b670712054c63c94f502d2330261bd4a103fe590a37ad2c118f245cc3b08ad30d0a1a2467286af05fa1bd21c4c71f16ce46dc569917316ce2ff451c8a3511aa214c1c48cc12cda2a8e2b88df8871323544298bfd165e328a189c52911aa233c4248873233e0e2437c86f306261414308976f0e8928de36e86829467518cb8748b58ae2535237bc16f0771130e01980370a110c4661b84c30e3e3384625932f17fa086435687230b7228e45198a37146a0c8438288b515a65bcc8db825f1982054c0b281610dee00b41e28c2d19ca2a8c63c869509d60de4a038eeb2cd21da412a825910d60e84459881b06221df237bc6f703f246fc81848b598964cbc2618c3705461c7c382826f0d2e4cfc6609375237e08a445a947b274f05bc1e1533f89861c7c670872318962ff451c8a35186e49cc0b4961b0ae24edc169866f0cee1d8499f93a6a6eb30dc34b84c30e3e33846258bfd04321ab42dc9375276e19bc33b93c905a6073410c82a30e021bfc98595cf07854f263918761267e15d49d3d17119c94dd6128869702a63bac63c90b50ada0b4c9b3c7610aea5d52997cc4b098630dc151871f29da4cbc1148bfd26c708641d590a6a65f130c38f8ce098971c7c2618b6698571c0c624487da8c621f2261c6fd0986487c1694bbb97c6076c615497d8b22163c09f84df81b255c2261c71f0986076c6258379186e30fc4bc897d0d624cbc96091731776137c542532f8dfa1ac43b8857103b61c7c4679237233e22ecb8d8be29897130c0ed85290e3e311c5fb44c3898614a438f86fd18961c7c37e83af131638bc406867727d61de446c85712809312e294916d0ae22ee42c8887910a6312a261c71f09864924609858118554a561d79722a4931bf48b644c38aea14a4190870526b64c5c43b924901b206fc41388cf098648dc623925d036e054c9b34827a6b613ac3b2917323020e84435881b10921e9c41385050a06045c207947c898713ac46a88cf109248dc2819179081e130c21a96a8a4e71c143818169072a1a042b25245a65e4b0284dc6b1295930de38f8c3705a6426c59e918f8dfa487a84dd09b0e3e463c9d38b66a31f1bf435f8772a1371c7c9eb83b116cd312e0ed9413183d31262bd9294986f1c7c61b8b3d186e1c7c9eb8b66986f1c7c61b8b3717ee076c9eb81b6986f14a4623871f0dfa30da623c7230d12183ca624c37913630da61fcc4103b62fe261bcaf71672076c71783af161130b634496b3297e1d82610c0df0189304e1d79374913b2274a5b4bbb9822076c5e44b698e0615ec9174b6797fa076c6224a978f9e20724d7c71b135d09ce1398456935f1cc45b348338b02458a329c7312e3513ee91f94b3281906de27d8c37036e15dc61041b789f630dc0db8c1310663084274851f266e21e443b88490f02140c3b09173261a426c1ec8653152e30fc624935f0e4a0c8c5b44833935e13ec61b88330b1a21446108bbb09d249cc3968516935f13ec61b883310ee466c6104833836e304c4d689af0f024c5c3b09173185a1a2454b8833188d1ede35e84a289f7312c61081b718261edc2b88579185a25cc27d47b7984206dc60987b7185a13ec2be84f7025a49145dd47b798424c5c428857f23ae31245978bba836f4b044679237036e30b491f8579184106de610918f088615ec0db8c4b08e65c6c8eb870b189215745dd898f0a4204947e685a31f9106de257918f18424b0446787b726c6312c2bd84730d7a1ddc0a994f7074602ec0db8bbaa75f128c9b4c41f08054d8e0de9450a31f4b0446c878311aa212461b8c2109d215dc8cd851f0a0612d41f08c47187e1acc8c7869b18921c948b853378aee503a974c78125814b2617e976ca5370bac11d823d0e854a5e4708592a39b02748e65273824a2eea92fc10524a302540b652419e52065c7e9518f87b20f843838c3ea1371d8498691730d1230fc54b8c4705fa48e433b959091630c2445842b78d721bf437f85ff2012078e12181e3056e08827d5c22d252d396e821904d0a023cf2727c8d307c252ba71fc4eb0a0538e628e85012dc9386e266847691f746341cf81f111f62352706c57924c937ce26686b324a13666132925e993f58bc963930c9913104420a95d897df10cc44f4b9f8b7e5e025c0c7152e892dfe3af924096631a84b4c4b1f8eba3eaa573c69b2c612ac634e971695570bbc1e14a0b85de52724fbc6070c1617f467549e380ee193a4eec43308a9221634993af03e222124e1c60b19c90b36166930e934f52b4385855c934b0f0c17e92c88c4315f431042cd8d62226c1d882f711fe493439a84910599188631089738e1645b247cc4eb199a1da432986552efd21f60e6856d016e1a94b39818901fe5c9a425c7352e0520ce17e89f690530e9cb6346f589b61ba232cc1cd09b65caca8c85b48b57136c2b6918f0b56071ca8c45e384920cea27dc57d29a913b618283c286df132c2d84267824a3efa0edc36f09d2178c27584ed16f6139c0ed87270e721884133853b0a5245842b58b712582235446792ad10e6) (q (ReplayFast.packedGroup 6 0x185c35582df24114f1e0a9932f06225b8c92e93c38af2317a9c0c16918cd4cbe1889381075e51bc2b8930d119e48dc997925ca7030ebc35b828506221bf4a378571261a235457d972318a54cbe0a993aca64f1ae438f87030dfa10041eb94a90bf94a1e290927387c24b049a39286a05f4b1c960494d850e034c14047ef8c3608dcb1747ad87b2509232cc52905a50e1609f81c324aa0dc21acc7ef05d10ce638e8658850b253446b867d06720d6438e828515ba0c4434786b3070a133417e95e70c0e17341ec87ac870b0ce4359894d11ae20e433e83590e3a0a1456e83110d1e32141f0940d11a607ac30382fd2bce22b425780a108b10a16188868f0ec20ce41ac871d264e3214188868f0e021bfc46b92db265e0f64aed8ab1049e02841c2828505b20e3a1c2c3590e3a4c9c642932f07b20ce41c2871f073a31449eb92731de50e161c293809e1f147ca0e4385a65e0f64467919f246e0ce41ac871d264e321434e87032786332c21e815314b2295ca71856b29aa314423b847f073a094c1c2849102e23c3c0ce902ea787054c34e965308621334558938782f211da9c0c3590e3a4c9c64293758e064d4a997c71d06b2235c33e83110d1e17343038339264e37cc64253278e3a0d6418883e1264e4b0446a884925f632ba993c71d06220ce41ac8cdf264e22746428ccb0d66134cb208add265e4cfe5dd8caea65f0f84347886d10de19f441c88d9281a502413e8768a64f1c741ac8cdf06724a569f384db0d3a1c7c38086ff2bb60e3c18193410ada17ec92c50c3a1863c3c154909c84e7198c1395031814222b24a6d30d06210d6694a894d231e0ce418885b70e3a1bf41ac8cb71f4a2fa42b89030a52b0ce437e92f7129a1c7437e971b1861452698688d51092235c41c84eb07c24d6caec85870a05253619c86fd252a25348a4529589d61c748c78f11252a0c428a4c71d231e3c4419c83110dfa4cbc9938c3b184a147cbc19149182d4cbe97b8a9aa52b056cb71854a929b4a54137871d231e3c443ef871d231e2534788c5750af232624a6d18f06721ac4188871f0e3a1c1438086ff0dfa4c9c61d8c25137226ec28f9149182e1a7426695db1c5e0ec44a6838f0dc618bc947811b1e22077c19d53278dfa4bdc19c5323931e04aca2b807b2c420cea97bc3af1c5d4ac626d9326a5571cb466a5295874638ba939c4cd08721a7423b856d0b053bce26684390d663bcc251967b0bf62ac2924c3d925f548be27583e10a0d1ec607981310f61460638086ff2bb537e61f094af281921f6955851a8973182490442e385c612e436843e3a646146a19ccdf906720c4438e87050dfa21f41f184eb261a233c91b919f23021dd42b8854b02a6056c1c88c3aa3030ebc1d88c3b16664f0c5f9487d9bf221f2332d21f0cc945e647093369bf30ce4188871d261a23544678853246e37e427585750a96056c8c083af177e45e461251818aea0c4498688cf246e13ac2a5815b02a62354429871d0e0a0e44612851f26fa2efa8bcc575270137e6188930d11aa214c19c871d0dfa37e4b9e87750ae2323c9cb8be89bf30ce418885b70e3a0ebc6fc85710b0230c45f49031991e3bae274851f189137e69248338997f226c5a24c4b91c2466a624c30f024a1cb49c34bbb8af248ca43ec3390e3a1bf41f18665ae3632da1f1d18f06730c442db871d19de1a1c19c8c5110fa332c1f18c85086653d40a991b715ba4eb49db83a3049e09942248b4910da1aac16f8665247d0f8e38e8c090e3a0ce462893d716920eac67786ab062221f46658bbb19be296452b83e315ba094416f92f719da1ae46578579024a1cb427586fd24124c5c3038851283e17f25ddc4eb19de1a1c2ba876126ce4c5c46781530fc648dc8db917915ba4eb49db865b074609945a482df05624ac4657487d8e3a0ce4628870326ae1c741888c8507c233bc38f87030dfa4b0446b88d50cfa212446986070c1233b422186b90bfa17ec65792870a3e337c2bd85651812263c0928fc286730c4438e8703067232141f0887d19964b0446a8849195e4a1c28f8c4919bd21f60ad94f486731c745dd839d15ba0de41888cef0d0e296452b87010dfe0ce4665815b26ce21f466f4c3faeaa1d8219cc70306724d4a5ddc71d18120e9c60496c7195d2d9e30496fa911715b488b46c591ae4c321e6c4eb0d890c46188871d0e3e2fec38e871f06220f343968ca0879b1c74188871f1116310c1e68821197d0f3638e83110e3e339c38f83110e3a1bf45b383cd16752d9e38e83110e3e222c62187030b02110ca6a856518ee054cb8392c091171c7c188871d111632fc94a8ce691170c4438f871d0e0a1bf45b3880d13160e44568867702a645cc467923724ba222c6734b67875e339a551c5812c5528ce91b919f11750ce62b580b726b25d7c2118a33031a0ce408d91f3052d28ce0e281c9278d209e37e889a87c71a94519438982a653d2188c31107120f8c92746f58842092432743e387c60b4c2bf838887c70e2438f86f507c6209c2c08bba904f0e24927831087c70e24188924f0a520c842b894d1104e233c91b83e2904f1c7c18883890dea15c4294931710ee163c25794d109d61adc190876122e64604344886b1092141409c882703b630fcb208a848f5b02dc55846f598260e221f1c4eb262e460492e923f0a92) (ReplayFast.packedGroup 6 0x5840b294ed005a484428b80a10d7e05dc37a84e70d422cc41f286fd0e0611ec1eb84890ee91bd607b936a8d7f0284a768259001e2b24882839f04fa09ec5cc90772192262c12382090cde0f9423f4517875e09640078ac90a2e1afc1cf8b99062a1e147538175067d1afe88281791d3d145e0078ac90d2e0ebc37e870501ee38bc1d991851732336c599824f073e463416f969289e7112c2b744e799a253b412c800f15922e64106894a84b309645cc93d716660eac5f9425999be2fcc1d18c99001e2b241cf830907561cb40928b33247a4e4c6a58581231a32dc46a84f11165095635883af115d003e66f84e717322fcc184851719a21a8c12f8a19142a285c50983af26aa460ca76870d063a05940b48e2f005a32dc66d83c50c22335c45185b90e561aa430d8b330756086484b90a302f205cc0bb829d1d22403c7a482d901a20cac09c87ff2bfe070c12c825509e6003a30dc6bf250118461d794ed0d46097c3af94188a2f337c28b8c6f04be0ebc9aa83930e1a054c0b48cb72e9a4dc228bc6a504be225c0f5875f2b264e8c5f98cdb166622048048cd689cf1844637936f19a25ae465b85170c2231bc3528cdb236e054c12f875f261a235c46784e70cfa48dc2a7865b2012335c3048c6b2411184618a86112de632da273c8d724fe145c66d831501ee139c66f83b323862fcc599960f19ad18461c491b68bff023c01645178d66286434f8a15236e0c5407b825f0ebe05940b095d7241a21ec0fc968f23390e06129839d070113be1d38bf28987196466f851f195d0d0e07b834283fb07f446883138c0a1bd42ff43118d365cfa142c6ab0d121d8446b91e505be22849d4920881ef0a1407b83110642290c169857709d21c94290868f261a223c46b88d511b219f4424885310e61e0c60984c32e9e145c462932d0c360d2c4be40f781ee1bf427792f709de0c4441380f7050a1c7c38e83210dfa487c1698611261a2ecc7d2831302b616045e9461183b61c9c35882d30cb214ec98686f111aa06dc43986111f4a181c2b8884b22e217ec34e913907c2302a277c285116a13bc8178bda95e33c347d681972059209e07b82850dfa4604717882715e2076c1d78b02904f209c07b518189de03dc14286fd16422f6c910902f83b6308a7d5c1db160913be07b918f050a0c4430b84ee9857011c7d543138752095c1894c1387be18642e646f982b64fbc37c854a972b07acb774b698d4a5c12523c67d2c5d290e8c780f693ef05a4a0a48b5982603da41fc48907ad1fbe39291ee8f5b076c3a1c39d15151bfe35794ea8a5f1a7c9f94509837e0704ab840f786224c3414285090e4e03dc37f450986221a3c07b88d70cfa17341ef962f006a0a1446a8873118a220c14187410e86184429787ef0a121eb490486cd01b6130441f89f31c451eb628488d510e61eb2284c28511aa21cc07b88c50a1232b23d6c28501ee2314355938127ae2c9237fc8d510e623145ef46f18e465be2284c50901ee0a14188930d11ae235433e887311a6231462f460383be09b228ac68f28524c32284c4cd23021a0434e80f7050a0c4434784ef261a235c33e87ad0b9913be32c82d30d1e1d8446b88d50cfa2124439962f0c2207ac3788b950a090ade21e869d263d0a0e81788d281f7235496040f7862203dc1428283056e4c8c190861b0c3213ac960928711aa2124b5589f301f50ade30d860b0c320c8463f8a47148603ee1f084eb0d1e4b04a7a88d711aa19f441c88492dd65764a04922f0a0603ec06a813d26350a0e07b83110d1e0a1430582b718fe0f842778cd90ec223544248873050513be18882850c160adc6158cc4856f0adc61580f726460a14188928719210ce634f94d6856f03dc991828506221a3c169876111aa21cc1f0884905075d0cae640f786720c44142860b0c2e1bf427780f719d6332466e930d11aa214c35c89f707e6145465640f7850a142427783390622182c1418cc503b630cc9eb80f716590a0e14283110d1e182c303865909d61d8446b88d525b6212428183d90b961a7438086ff0d661334aed8ab10dce093c050828b05b20adc1418ad68a130c44142860b180613bc19c850917d503de07b8c908a131bf430386af0bfa0fcc188868f050a0b4c3b088d510a614545ef44ef8c0e13bc91684ef050a0c4430b8509168e03dc6564509a7ae4f1a277c311050a182c30b929519d50ce614283110c16185c381860319d613bc2b39357067113be38194d506221a3c142860b0c0633643b088d90f06235443988490cb222d430b8ceb0d3a290c523843d0c36186419085710b1e12bc06c93750aae11dc1ec95cd0a06142409f84ef263522d614283110c16180c347870316d2336432c876111b21e0c45a85908c071bf430396df050a0c4430b87030c064d5c9e3cc4f03b6301a301c71f0bf6180a9c0cc2703b62f7a301c4430d3a133498f40f786221a3c14280f70c0e5de207bc2a309d20a14392852106220c8437e930d111e2354424885310e65a24462932d022203dc30d833b28f20d2ca508602a6470a1499193811832076c5e85381850a4e048c782d2a7034f1c2bb9380a78f0a14188930d11aa1adc37e8afb27030a14991932f98164c9e0ed8bc2a6474cbc9c089cf13a61c141ca826b0d0251ec38f8703264e00b49919696a7034cbc9e39380a793)))) (q (q (ReplayFast.packedGroup 6 0x587c5b751ef96ba0e6c5e04de3854e378a3d6cadd0f5a2a728e1cbd1190a076c60c51b5a7624874a51519d885a463e125861aa30f16fc2e28e149b6336d467c844f1b6146066c382771b1945f695d9171873e0e745b74dfd9a0237f42278e0099bf16fc2e1950d07de15b466f5139aa2634ea894c93512725752689cd3f1a26065c6b3510584861ee287bc5c10b8a0c0417b8222a1931c243808752a1471b841e142ff8b7e171401e824705fe082284bc73f23bd41deaea83949b2336446c147858e2a0d0c33d85bf0cd21714380833d29261e1490680ad053937562df85c11ba940be38a8701067d403e01a823725693ebe1248827085a1202434c5c50b8621a27a4c32d1b6d3c5e35586a9168537565d18609175134b669685011ba93c466de8de304f2343a753c2450f713a7e2e08e9e90d353e44344e9f9d3e185c3048cec9d3f16fc2e090f719cd3a463658de29c2b091c1044cef9b42554c6c34ce983e22b6a671c1f11b79337e33c85bf0cd2170c211847d07dd336e14e8cd7a92602b49064cd18c162e7a663c5c10b7e19143848701078632fe3a9842d23ed32de082955e995710b43244c9986560cb48384c818856186a637c66f0cee1b92271c42909c61512635c429252131368058e8504f2407a61dc2d3001d304e82891610b1a4562602c6672be12fce32c874497b71a5430794bd2581190e320864301012eae0268b999e4e3f440cb90508acb110c2b24b458d7a10e42564b33a5d25c02598d31710ed2b6603580670a792b263598051009610e492d4a4d8d6e1cd4b614a4b80ce01ac2a04a43a606415250cc6b30cda12143714a17883e10a42514a13876215fc983497d8c5a5b32413c03d2b1d1886310897d0ae22954528882692fb188462748bbacba1a8c31494a12be9188645d86211872252e2bb8c2291770ebc2b89390916b0b1c04c48918a1a14447e944838916120a440c0512b6519962ba8cca82171994626810b198e2934525888110b24d22440c665189a042c6638a4d1496209e0b4966c85db08ec176466599de042c6638665168a1604983866507622d12332c66510224ab40858cc719565c6c39a8c0519d2086438f4665980a042c66388950c23054c239410b904e15d44408bab0cca2b6467788910736313412f83af230a0e4c38a8153116a153443788d914960ebc12f8393230a042c0b28a4d29da00b438b87050ec24c34960868519c6320430883e5016e4a0c1eb847b083a53a2448c8bb189a097c1d7918507261c540a988b51122153245dc30b02b64dec8d683a927de2d1432b93a3236a3202332c881175633bc332918d12962352332d18d119e467c91b8cef117631341d78cab09e2152c0a98c05272619924a5ccbf0e6a30146558ce9061213c4b46488191022b6434b894b189a0c5467783af0722054c61f494b91022b643ef83a7180922064408153236e056c62648b5886210cc64086bd240922064408c3e904f003c4138cc719de22d4626815b180a0e9c187857f296a4c3c6558ce9168a13c42bc82190aa21fec38f48b599de003c457c3af114715fc9c841fd83f207f2440ca4d14961a3c34a888091431ab41574891a3d21d92413c569104d2206b5f8ce2904f33bc221857d0aba1c2c90f471f874e4e7a35fc0c526624eaa332ccab024a0eac7b9815b189a460c9d68ad917560e7c7d7464b83223c5a2b2c6bd095913be20e840287031d74b708564801f326466f8381196e192c277800f187611cc33281770dfa1c345f996c707360cfc5cc464b99be0e043258cb68d331c2c2ac87708c971aec385866489df003c2778c3a88b313ac4594381801e30ec325845917320e6c185838110de056c34c88cf233e4fbc3318f110a991a660078c3b0c9611645cc839b0ec9192e0078c3b15925ca45f9445988b231bc1c0886f001e5c2461d4459942a2864a7393a319be2ccc3258cb72ebe4d6421183ed08b20f3c894464b801e30ec151815b19be0e0443784592ebe32dc2758f110a95116650a8a1929ce0e0443785fb08b2108c9ac8cb709d6152cb29857108621eda22cc5fb001e30ec59983ed00562fccaf9830f112a335c40896dd1931114e22c865508a5186e2e085bf0c9502ce05982968a2f49540e144e7a5824b1ca064381801e30ec1c0839d15920e6c5cc88d914322854b9b8c6f29ce4c3466843818a2e2ccc2738ac90702336c46c800f18764bb4ae18cd11c2a2e6228bc815001e30ec9678bf289cf2364994438191b2003c61d838109ce32dc28b8cd10c362b2470a8b9906160e6c8c38815001e4fbc61d461b902a139c65b800f1876094c1ce815b001e30ec8be8bf28a2f23640078c3b0a2e31bc30d8ac9073a1a443b4461b8702221cb194517af0a0e02273c00f1876139c564838105ee23641c78c6f0d320e743b444e78702221c34f825b24c616fcb198cd08703224440a800f18762ccc5f9830f112a0e941c08ac90d3e0bf466f86b10dca181c8988cd70e6a056c33242af874a4b3c10c91fb055d096612d861a801f286450a800f1592096428b924328f62ccc5f98cdf075e0e4418a84e717321c7c1cf86be8fff03dca50833c8f0b0924104471fa8f60e441c987050e1a0c74337867704d6591ca7583cb0059145e28b8169196d1c767da81971e251afe66b822925e9145e1c48c6f001e337c1d78a19142a) (ReplayFast.packedGroup 6 0x1c54380833f2a750d7e118835304350b3e06580d71a310516338866921ee051475386e4828b051433488ff249a091464041458e121c040a28750855f182c304810a81870d7c0c781911a21007600e896115ae030c1d1867b0cd20e9c1d58b0f059e0abc1778298855f00741d180c315ae25841d583a7161e0b3c5b785bf16862a740f882af13852d0e1d38c4495af00741d1867b0e2a46123c2c04b009e0b5a167c6710cf617048e0953b059d030e65f85c10b8a08a400e89610f0a0d341a78d43009a2b5c0618dc495af25841d5801c8f0b33440f5867b003a0e8c4c585c10b8a32fc11489611b864a443c28b43230d1e1665f85c10cf600741d1898b12c217141148dc3252219c4334878515ae1b9493147858b8232fc2e282291b8648743c24cd18e2a1c0419e4cbf803a0e8c338867b0e2a17043808cbf059e470419e4cbf803a0e8c1778cbe998f0d6c6a44cbf8ce219ec38a870117020cf48c382ce95af37c41a68dcc938736b46dd834d028a36a24cbc7090e021d443a9814d0c8525864e1801d074617042e289610452378c57f4961803a0e8c38486710cf619a438082cf028a1d443728960803b007456b8cc70e121c043a88753085a265c2df8bfd0cf61c5433485c10786053c6688cbf0c91334633886690dd203b4a464cc795ae16fc00e8bfd0ce219ec38a86690e02258437286e9190232fe1248299067a2a2c6718b5c95af00744e1c993132e1c2438a85bf0b8a1c044e187510ea61fb4125864105fa0c0c0408209029a0cf4aac8b5c93871c042df87150b8a383c4b082fd06022a2c104839f067a2d724b0c5c1180616fc5fe8cd118111fb638485bf0b821c0465f87508def17042e282430449183666d8d8886bf35040d18d14812b00ec2e285c3012a03fc0164343810e1faa174c15b0aea4dea157c7090cd21c0430388ff0ea2270a0a2c5c10b8a0914112401d855e2b5c00e8dfb1bca0d0c0a282e925b241da174c2e91bca0d0c4ae907685d31c546f285c10e020cf419f91c119c1051638a870106be3534b1a814506be3534576860d1ba60ba406b941b1b190ba66f2814515da0d7c6a6860d1ba608ec2df8ba30d1e2dbc37b87ed2e820ba237bcde515da18346e9823b28ae34c409d880703b60dda306c5bf17460edc17b8cc724aa2eb21afc1451bca1c542df85c10b8a1c040228353026a37141128229059646fc8e0822b048a346c6e9833d1c1603344ad8ba31baa183417541459bca0d0c2e085c506d205146e2822504520b2c8df91c100f6346c6e98daf2ab251546a681a31ae253f46808279010a1faa0a2cde5064216fc2e283531a9a0d7c094807b028a082c695435f864237942df85c10b8a170c07e8d2b2a2e082c705807f0bde100c6ff4343809a013c676401d8b7e0d0c1af801b00ce00744b0811d2ab10d7e1a18ad70e560abc338867b0e2a16fc33485c10b8a170c66b95412aaa1bdc5f382ef053207ac8e0820b05a201fc03d808d005a0d7c5b78d3f29f237e269fc6790e263c5c0c094570ac634fc0ad8b909e2f1c4c38a8f169bf320845c8435f8cd219ecaa087130e2a16fc2e180b707d60d7c1cd8c4518321a3c6fc8f178256043a6fcc5bf188a028433c87130302158c6fc8c3286bf16fc2e285c302a605e446694f90736311460c835f18651bde33d871515da0e6c37b8b0e99af19ec38a917d17ce1bde894839486870abc38a8701067a46d4061c7010e2a0cf466b91870dee17043808715067a47041a186710cf641dca498b0f241a030c1684d6f9a86357c2f78d4e8def1c0438a833d19ae461c2e091c1067e0d0c338867b06f235bc07f920d012a0b441da86f69adf1c54380833f28ae17043808715067a470469f8cd703d6056c38a83430b7e0e745698ac110d215ac2738aa899af1c0438a833d03d619ec3348b4319ae0a7269fcd6b1a7e0d4c6b74cd78e2a0d0c3808cd6968716fc2e082d905de0bf459e8b4724c61a3c78b8b42a36b17048e086710cf616fc2e28069009624e410482ef05a1336ea818d849687598cb174ad78b820abc5a187150e02336c6f291b515ae0cfc5c08ce1a8ae33b256bc5c115ae16fc67085c5041a4acc5d451b58b82379438a867b0b7e19a42e2870105de0a648e08dc506a63534a2b833f041601ec0954cdb8b821c545f381b7148a292433d86690e020e741cd8ad717520bbc66d42af8b82171415182291b9e0abc10c85c1148a0a8c90e9076855f0abc2e085c5054608a49438dce99db35341a98dc4855f0de4151938d0e021c2467687510ea610b494a825706f2170438a85bf05b247dc17e9187067a46d4356917d055d46d62df85c119c22b5c8da8ba899db0a8c2e08ced0b82171415182291b9d4a562e085c5054608a46e787090e02181c3a882a30b8233b60ed8ceca5230e94943c1b704322c3a940c72b0d5a0e94b1e4de39b9e378c70e52638b7e17045a18b470c122cf2676cced181208645a452558c12382a71bce371c493a7e92a8d9293873a7c2df85c10216270c67550d9a1b2106420b8e30a1b34364722525b8b7e170ca834e379c6e17bc6e452559b0a17bc6d05221a442397291ec68f2b8a4c32916c5112b8148866e785ef1c5948764cb8a49043224e26dbc5cb1b6d376e72e8e210b9636f2696cd911b4133a66968dda99cb33946748baca0ef19ec38a9076a3f7)) (q (ReplayFast.packedGroup 6 0x76c9828970993b26e44c6806f00da01c403983b1261e49ec8de89eb04b213a448382530ae211cc40b8a0294af4dcc52b4c6b92e2251c1b58a0294af264c52b93d712ba0dac037803b007200fc0398c6b21e206340e6854498d7490c1d6939c9803264c52b81db137d231692288c49687196462349e186161a5498c47c987c246223bcc90b05de59f216bc04f00961a0433a82d68837106cb3c42eb8d96105c1754755819e56d2306c72b23450b3e1b5939a81fb1a44a6c4095803a025407e8d4102fe356207ec09501fa00740bd8da481fb025400e80fd02e205e46cd40fd812a00743898715021e03f416787130e2a043c04a817f0c1a068c6bc460d82fe03f469142cf8186359a07ec0390b8a170c68c4095803a337c1ec8d0f01a6025407e8d871bba05f467440fd81fa17fc04a84ef1a1e032400e87090b821c043aa86f7059e18346aa8d5f1a9235bc39f8c008c1b1bdc38485ff0e021d5427785c12a3a30045ee8dcb0a2234c42488d1c859f1bdc30682cf1ac60d4c6e742cf8dee0edc66340fd81fa343a04acd0f01aa38ec1678095029e10a429e42cf9a1e034c064801d1a2a361c248848d003a17fc66d8e9f1b42364c0258d4119be0f642df85c11b3a144c64e89e11b22091c47f814d18d50256687801d012a03f42d485a31b3503f606a8e3a812b343c00e809501fa1de43e482cf1a82169c6ac47c99b2e169c720477999be0f6433c866908fe169c6d242cf81a6032400e8cdf0b7e17041678d151b0e364c2ff8cdb0a223a7c62c83e119390b3e2d38e5081fb025468780d5003a19c433c8d951c66166c25140959a1e032406a8cdf09de354468f8e31093a38d40d38d75012a140469a401d81a2032c00e953519e203f467984910336342a07ec0d1003a0b3ca9a85ff1a1a032c6788cdb19f6123468285ef01fa012c65b877881fb337c2df85c1007a03f45114779803a03440658cf12a6a33d424881951a1503f62e58cf8803b0b3c06c80c7003a3c5c025808d19b638046e480fd0ef235d469081931c251de62e285bf282e36d466f83d90cf219a4a7e8d352a9209bc9c380b881fb036400e85c5059e16fca0b8db51e2e336c6e481d5009600e4046920d01e2015c02c80c70f921f3c3d480fd1aa251d41a98dea81fb380401c80fd168634d200ec0cb1a4a0b3c0468491018e1c243388d210ef20072690c2c3018917fe2158da8859f035c8fb82cf01b2375c2ff819b0922377a2ffcd450bfe12446b681951bbd341ea05959499ff10248ed4cdf9c4258447108d5d19bd32060708c8099db56f43c44cdf9c4233b42df85c31a42337c67f95311a1933fe7108ced1a42337c38487010eaa34fc92d85bf0b860fbc2388d091a0e33fc39f858d0ada003a690c67b0b7e19a42e085c50456348411f8239046636b46e190470411348611585c10b8a37c411882251b99337e6bb8d3f22523884676925b21b2337c69f80d1006238842df85fb2b6238aa66fce2119da496c66f8d771a7e0344018912921b23534ad88de899bf35dc69f80d100621c2438087552252388467685bf0b86337c6e28d3707de17ec2258e2728be1e646904dc58e7e003c71085bf0b8615b41f74cdf9aee34fc05087090e021d548948e2119da496c86c8d4d1b8a1cfc66f800e9b8b37e47134d779a7e44a47108ced24b643642df952d1aee54a46e28ded1bf217ec7134df9847e34fc06880311c420124a2f879900621e243d285bf0b8a170ca8683ef00fe112c05288c3000e09bc08b82091e91371669f8e2119da496ca9687090e021d542e0858d1bd61cfc6e2851f2a1a01fc6fc8e37194d37166a68e209aef34fc068803122523884676925b0b7e170c1f785fb089605dcaae8087014a1e646bb945f1c4e16347124d779b8a08fcaad4d21814a56dc0438d21012a35da6e2c23f1bd528962df85c10c2e183c51240fd809a03f2676ce210b7e170cacf8e211b8a33b28fbc0d701a233f28dac141026635526e3c049008e371a676cd3f2a3606f433886690b6a4b1400786e319da3972894c14121ef04fc6f647b984561ee49514f1781b2555a722cd7d031e357a6fcc5c10b8a08926f3ce452ac638aa663cdc3198e379a5d2c5c12a6e44a41578617174934fe6fc8da51c4258447108d5d1c423c5c69290f71a7d44a62e095272a6d43de2df85c3093a39440b9817f21ee112c1f750f79c5a38ec7248e5d1a1e35fc024803101aa56543cc94bb1be934fe0e686690ce21b8c9628e5d1a7e346a78bcdc51c413a9e33885bf0cd21704322918f0dd13a463848671076e1dca70dc22f04f60aa43f54dff81e637ee1a994789bf338846e28e21017619c433c8d4d094d37963cd80a29bc719c433c84a69b5316fc2e08da89bab102caf44dc5884654326d4c6e123ed35762df85c32b3d353e72e8e911c7535362df85fa9a7f38ec72b85871c9134c66ae8d310a1a143c6a74d319c4e144c6aa4d2b828e23322ffc04d020a17fa68dcced001d346602593c49a2310a4a9c4ced8b7e1704a9140fd81fa48323ebc6790cd2386a1afc13506a60d7c1ba87d710110256025809499c707ac91e44ef8b82170c2774ce18cb214d22ffc5c50b8600e42ff4cdb84860afc3dc4cd7810e034c0514cd18d2252c265fc08501453206161933096870cbc08b4ad78b3a14f24e1c4210945258600480a291ff) (q (ReplayFast.packedGroup 6 0x49419882791ced00461338011005e01b4062803d002e0b6416f83af2cfa088c017801500e20884477836b07561a123b8c6892e8d00f613386890446005c16c802f0ee200f448c839b0ec659f46a4403d8d121dc416c8039007a0b7c174829711e91dc601789152e8e2592369c68905d30e9446e426785d2018c133810b005e24b400b822300da004400a8071018a08844c2830906d61c9c34283af13664fec40887fd13cd1a1678382a9211d0ba6031802f125a0eac4c242678d7a099c1d184fe84cf1af427f80632456283c3988223075e26144d993952e360e6c17489fe802f088c031802f002e0e8c133892d075e26144d993950736228451d8735243e283c174971b13fd099e111801704ce1794344865b8746237439886bd075e1dc4b8d8965133a15c44d083090e5a13c466687608bcb1cc41d1802f075e5c6c48a8919123e248c39684f11571099e3448017044600bc13385e5075e24540ed89188bcb1a241d188dd0d5600bc00a8071075e08844b2836b0e4e5934a5c81b70c0e5a2a133c3a3005e24c446e83af1371005e35e80170afe1dda00bc03d007e099c37e873100e6018c03887350c9a179c00b84030d0a088c35e85e50b02110c2518761095e235c46a888310e6196c0858985144e3514af5465b805e1b4436986ab14c624c22f2c063005e179449189ff18d6280c4b8964d13f5179650a80630ec2235446792370bca042c4f38a271a8a531a2f2c22300c617949048a63131a27ac51f83092db91796017865b0d5649bc48f42678d7a0044017806d018a1dd42b8973d2d02088c27f826713d625bc4ec82cf13a9099e0378013025201c4017801504421794278881300c600bc49682671309204e00b80730d122e4c46b88cf110648dc2a484310cb648243688607095e512425345e5805e248c133897089ff1cc43b942678756099a111c94509fe2524111802f122225742bb86bd2e361dcc4a383af09e224f49bb894289ff088c90f895c8447018c4aa802f1222257400a807100e61cd4398822312a2255c326930112791136244924e80c700e401e88ad09fe018c333844d12ba23ac839893d2e52250a226c0630cce00e401e88ad089a34341cf88f520e6242a226c0630d3a00fc3838039007a22b4017801500e2088496b85e5122a23bc4bc896b12fe0944356844c8bcb0c24038802f002a088496b80630cce00fc3838039007a22b436185e51216239c48088fd20e6086440990590b9642622f2c071005e005411080630cce00fc383806f00da00e401e80731a4a4a4c511892920e608644d48e8f20b209e445044ff807200f4456802f00de004c00a80711326255c483839f0442263418484ff145a07c40948f8e89ff00bc498803b007a00fc34d8d050bca28fc303872b0432468c84c84ff1e8d264e01c803d115a264c49e88eb005e24444ae8039007a291494c8943075e0eacb1d4a4580e200bc00a822100de004c875909f06a604a47da4993932634dc69a8a449a6f00ec01c8013002233c40e683bd03060ebc0b64a4580de01cc2a286592225264e01c803d115a242c1cf802f126a01bc0368015007a01c4039822113260dac832908d03e208649498d05148934d669b8d34942b0b4c50a48a184ae2282531cd4514c53526017825704a6239a6a2c6170c1628ea69fd0631d3209f48634d37807600f4194832b1e8934d601d803d20da0cbc7ad4d2583e200f483a4d23807a00fcb524d1f807200f412f94c89a331e045c94d15896a4562226c39f0d2a16dc0f88d152312463446b92db089a227a68ac82b11aa4632226c44d050d25f6357897c9a0b1a6c6824d0d807600f419d92989a0b00f401f9720944700fc38392d7144533d61848a5699e71a548d9923e99e300ec01c81cd0ad20632674c3e1196d331e07b8750996f46349639188920b0eb41df4901920a4b5c4804c9d808a492a626c1f1193d300625a94bc94c7183c5114a578b6e22ca4f8c4f125164df24d6c27b20bd1a16342868f0d125bfc51348e5a4da198c37c47798356068c7c543559dea069c76342e7a00a0cbc810402f86aa46e401742e582d2060a017d2cb12ba0d543bc802f146a0b9450282e70ad223940e696d691cb0e7c0a98169137e0c2c12996c1235d0b9e0f88697073e01bc01d803d00e61da446b867d23124f844e7856b1e86140429e907c85cb13ac4c989f106121cb4447402f92ba1de434b839f04de005401e803f0e0e1c6cb6a85e714a21a843038629139e2914354876911ae235444188490d2e239401c802f007a482436682d905ca0b9c25784b5096628740e69451189a281495a84eb02720504282435594ae0d5460044bf827e3d5a1aaca5706aa01bc009801100e612fc4dc898d025205b42a089eb1332298c61d4999824a15dc28f8d531dd512fe4d6807300de004c008816d0a82298c16985810aee00ec01f84be86ab295c1aa89991372263400789eb0e5a20845018a638afa4c3a4ccc35500de01cc16985411332076c64e499980de004c0948965133a1c9c29081251f9615b42b4899914c6268264ec03b007e25944b785211ff25cc42b4815b12e10d5603780730b0a151464e8355135b25bc0ed899c86ab11cc64e8529196e26842b989650e4a01bc009812900da01c403983b124f646f44d6938b024a21447dc8f9d06aa589265bc4730a52) (ReplayFast.packedGroup 6 0x3dec0cb8ee2918f01fc03d853c916f2ee410c8b088e932ec41848b5e8e3f2f041848b6e85930b2424386828947128c45b46eda0de439c1968f5c84130c5c1044551931e3efa0e8c55115a5073e0e881cf0e3e190c29b85a90dd91c7e0e881cf0c861d5a2a8c8c7155e15442c08aba8aa3231c2a8857f15851546542872d0aa2299444d83b123721cd45688acd0a4a23d442a8851109e49fc90b88bf26222a9438f9785159e1914b59912f069a1d2238fc6070c1e37cc5674551950a0eac15188c70ae229d456682191a9a2aec55784f11a922a54187871f02b615426a4cd49150935362c088c694eb1cd493d83af152a29d41f98d4d2e362aea6a6ca85061e095c1d588c70ae246544088853155e1cb49014a75950a2a5418782570d6e1cd41d5860504225c6c55d8d4d2329231e54288c723ae2b42463c8c729ba076c54a48c78e724c3c532924f159a086456786450c1e5e4485c927f0452234446381e52bd6018c53a45518aa21fea3b5c59311c21daa6a6c811255a1c7c5574d49955e049453283ab075e4e4c7df45f18c124ec2285c725111a21cc9fc85f10a161d022fac6ad0be93516a068cc09a6f274c52a84b5144134d61b587270e893496219926a9a4701f49b64d219f92113c73e4d1f8e8e1ba2538ca71073a2d8a52bc30b14ad0f3e1e783ec9a1b096cb424d0580c60c5c1104cff81e6553a670c137081614446704cf1872a51ec38a831d10f5048e1cd812299db16fc38d871898f71a8cafa42eb847a0baa635c14d2b3130ae1dd8ac5848e018a55cc5b7065e0c94b3085d09527050cab84a638866532c9604a5184825ad2527c0910171291621584e4947f02dcb3f8bcc94770ebc9dc9072946b07240e28642945b1cc43a94a279cfa3acc2888eae94471cc484d4a05940a4d1c99443fb806200dc219868b07f6281250ec31d129128560738304941f5254af740fb909203ea502c4eb2d55280e19a92dd050d27fe069822f253a335a4fdc22f06a6265e1959478802300444cb49eb802241da434c01110d1138e00884e28c870044321488180222202376c0110dd9269600889a490f7004443d49e780222b124ecc0112cd9111e008844693ab0044b2c49cf802258b24dfc0112c5126e6008928293670044a7349a9802257724d0c01125092676008934893270044a71498d802253e24c2c01129b525fe00891a692f3004490945538022154a4b8c011289d25be00892fc92d700449704965802247ca4aec0112395255e0088fd892ab00449474951802245ba4a4c011244d251e0089210928b004490649438022471a016c011005902060088080927b09ec13b8e62926b09ec13b8e8892633a9413c9074925b57aca5388be9253089c1228756924747e447a491f8b6e22c248cc011085249c248ad21b035e06747c649118aee3baa15ac6ad0569085e024821692170eac5274907809237521afc23106bd195e01a8c2a84e7195c13947d78cfe1f5a480c75f1b311d56021875491fb1a4472748f58af24df2477c3992a3d23ae3489332822f04c408b40f581ea553a473c31500c5238e0708d208acb16042b2425987620962465c0f726a122a607b9492867f03dc19f4875829a1d5a158c1930561204e39188a88ffb1a8454947d78cde4d023bbc0f72c6913f663d8cde87ef03dc27e4223802210b412592a4822f03cc08b421781b233fa10ac44f0445048e3c0880f0616464ca4741219fa2068c79340bf83223b4a020c04113a61ddc3598a550d8224e433a806500d22f34487830505be4382020c7770d7229243598a550d8224e44718a21096a27d4028804f0082012c0268fc7215a450c78f81210246085c10a83f507ee02fc4654777809601442528571094e10e422189d326b6281a3a3c6670cda129a342d23f2966234a251cdf3071e133434e84390d66170c2e0870919be56741ec84a3094e2ac4a7287d72a860b0c717856d21a5196e250944c868303dc1a0460b8942573a2f2c69d25ae170433992d129a6078c21c94de8a5709ec66b42c781c24cc421c82c6843b00c467641d583aa20c4305821c89ff103c01b80d9027e1e2226ec03101921dfa1c4c0d101b23ac219ec0490a56147c3a3426780f201dc326422381a25652039c873255a1c9c1b595eb06c6181c7014071896a4c442b9923710ea526a037c68d04a20b7c140406d86120dac9f6406381ee0cf201fc6591876147c612403d802213745e6403b802202041258750807346ccb29402f81ee0cec19f824703c2082200bc39d299d00469658010802b3cac89782ad2171004e340847a8023088c031801114a2004c4df95c3005e004449a8013137e088c467919f07524fea009c063002229443448223005e24d435580150026287400b890b1a3e273c96084b5240d005e344802f126a1aac8c6961711ae28d444186d10d9e12d43038d23139d0056017893505b20b7cb3e890a802700440178935044601bc0368039007e01c40398013139e132c21c8d1f08f6242c350839f04a24634b0a92928027004401d8039039a33c40c18389140900460178011002624c435e85e509fd004e0088267002e0b6411182df0d12004c35e865b09fd004e34486bd00265d1c4dc4013a0e659f448340118446005c16c802f00de004c008967d11ce04a448f839f231a23543fa8223005e00e448a830906d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f22090c1211ff900ee073803a8fcf403455d818f1e8e1f9c3658fd49d773a6475d86cb1d6140ae8158ff303323df2815c19322593bbe7778f52916b126445a50258afe14ea807d00d204a403c36593029ecf348c2a14eef9ede1b2c7b34edda2b2438436591689d9b3bbc76e8191031e3b32812d00d15760644790500fa5f22aea778cef1201d3f6e21484e49f0f1b0c2e085bf1956353a778cef11dca065c7be4ef18322063c76b4ead9f0e3bc40d18fda8fcf417c7f4411f9dd6456205fcead023e02fc3f350238c6a0202806d1c5203d3fee7fd818f1f9d3f1e2b591cc906b40f4030878b106a202c1bb900d20564094abd902293f703cc4fd4f358d7a1d6c2018099018a19b40128a1726d23cd2009c66f00253dd62ab856e88ef11dc0c08ec69af347046bc834088ef19a433c847684130cfc104833a9d3f1c543898f74935326a419f4d9d96be12d45b24d93a2ae066c7e34bd98b8236746c48d931a82361474f851306a62f62566c045159901ee03f807aa17f01e403a85409bc300dc0188de0a0bb10b4326807b80f61502756c11f1ef13a5674a8ead20ba08e485f50d98d4653a279ac6bd1e69378ea858de2a1a704fc8ee509b8cd219ec14f506185160a4c3414f398cd219ec14e4f378cda4e12639c6672eed2e7630b860f18e50a56ac5958902d90a3614a828c84071b0c101861717393cd6a4587b685cf0b9c79a8f3706523ce277fc049008e010c77f4fef8046426a737c033006e00c47374acd80922b32755c18f1fdd3a5675690609bc33aac74a4cef8d8617043228cee9ba700948f84dab83323f3a201c4a5083e100a67eccdf052e33f46e98de1159e36aa867c41f0a85433621c84a69d5f3dfc757935ca15b09b484dc02702d94266a2d84a89eeb043c4a24edd9dba065c7ba4ec5833e3b12201c6bd0952129422084029f3301147cc506b831e06640cd8ff09d5b08f411a823b211241aa4acc95900560774a244eab9d5a1b2c7555093808602140188e2309ba1e6416f80a2a0c34224830508f813a00b2846c0250805422611594851d45418611b823f20c142160b2802c89bb3af426e4f998092011c7cc507da8ea200a803c04f04860202173c2e706560cb48035077893a433a837d3890e1a4eea833cf051fd2068c7d3505fa03e063c7d34ad18b16163486d4915922a3c6481d81971f7d2a5654a8ad0a0b308fc77c44bf9baa12fa7bbcf77001d411e18b83408eeb226c3ba87730cce182a814c2d72bdd408614896d09f7303647dc4d07a18e435c86090cd1ea63a647f480f501aa113c6834d6d809635b2063c0c71cc2012c04047a38f463af63d080c09d03068c75e4e69874e2bfa730ce691d0203540678e609d033a040648ef09cd3034406c80cb1cd1403e7f08ef703463e32802d2e7094d3f6679081971f913ee60658f209eef183c92941cb838e072c0404f5d86a655c27abc1351e6135de09a8d769e933eb47f581a31e193d1e7fb904b031e3f2270fc3c3029e387a4dfc75b0d6e02744df4f2f8c9a293404046a78d4e293a796c1971eed3b3e13b8c9e959b010c767427984f22b3278fc02101713c5e07981269e0f3f540cb8f2a9e07067c0cb8f2e9cf7065c73d4efb8596528277cc4192a7d3bae07484e489ff1e9427f4ee1915204a271ec71b23311c463888e3c9cb314444f24e53829e566270fc1c901011c4670f83b70eb61c4433f866b0ebe394c708817d02fe0cfc77c4e1f9cb2387c77083a71dd53be614e917c9dd71d743ad857517d53b863ae875b0ebe15d46194e3d9c7a369c2c58e589dab103cad34ec78cd219e423d433781ee0cdc38c4eaf851e3dfa751cea31d5e08f411790929d5f3a8c8428233217d3a8e118823f0476422274bd095045e4302747c1dd23b13a2e814823120213a26195832f20cd39de19583a09ccf516405c4e658d06156c8e64e63827e403a727c1491101390611f96d29c6f16642358d229c6b0a3cb014e33857e38be12182209c4b149447a4a1d8142114a480c3ad17ce2404a768a1c8ef30d543bc818f032a3b521aace250ef20d52712ced91ee206c47ef493d927a3c0c732827d1df138868ac8eb7089e44f269fc2370476418a498cd3f0bc317844984e138e1a1c143a84e03884613926fcc04b286202344a383d7005937b64a392049bd713c42bc854a9bd3096c6efc5bf0d461a0a6eed25d23d24ca24d3c6810cee15f44d34dd783be081a6eac13d0282050c79b4dcf804203126e5c0332a65371620796a9098136b60ee85f7009e109c2ed88d127be251cac34da9829e14f26cdc08b06d6042a3bcc1910ef1366603d95ae9b23009c010826c9af307941124aad95060494556411f823e1f9c0c781971dc135de09d813f1e5935d6185830f16b935be5608573156d35b607080809abf4e642c14d5d955e326c2bc8cb89ab340b487c858d21e9354e2ed94aa863f10e435c84a683cf079c1368021063d3536027824501011836184860c9a9305b4011831e89ab1354267808095a72e6c5c88573170d26b675189ad04ee09f474b49ad935a3a2a568d46d22b5145e28b8376959f09f4566c5cb03a12b0e03c807f06092aee7f48ff70d96400249ec93d1df609e47334aa5954a2fd2557c5770aea3242552c3a718792a562c5858922a91e1633786670f092a161d583a9178129d6303875694cb) (ReplayFast.packedGroup 6 0x3d0e7dd819d1da53cd676b82a91f413c5e21684290dd500ee212803a9c57337c20984071c553bb6ae884a69dd3012c02884a49d9745349da90b49d8b1acc86648f9861223e222ec45d0dd13a5634e972e9c8b1a3c0e84b47989e0ea45a34e199c8a36826cfc34f1eb5363e15c82c50d0529960d58eec8557450415382ab1e011de63bc8a65034a06a476b4a659dca06bc7be47799e323efc0d18ff286ab1de41aa8a6503363b126b4cd81031e359250bca171b3e35a40d68d8e9bc30b7c54e4d7ba00637849204d75834a3ff26b9d12b1fa206bc7934d6f9d963ba225fc139097d1de60a9877898fb1b74810471f9aea1c7a63dc1311e2d10ee21d9770840318fc10043cd8d220f3263bc6ab2c9130de1028c3693431a8c4d041d58466075210ec0d1043923962ba88e485d7036c1754bdb8d522f6a223c0f7088d26e634089b8973b3c9c82881911ff9285e50b8195034235ca50bce19032635ea4acd0151f42065c78047e7a1123a523accacb05be2cd238ecd6f159513b68ab8eb5089e44ea164cb9d0591118ea508229062e018a222c247005d100e12394f12b0625621c5cf5f1eb20ca47a14201840231ea1b7c03325dd00be104820e804b1b0c017924f004a0534a2b91d727221af429d90bf20ba57ec2a08403142e111406282c31dba05dc2d287e685cf0b9c7fd819503363de2173cfdd1f12069c82742d585aa3f847c681a720a50b5638e818f032a3f4a164cc7d18ed00969bc8025059215b41738025059211d43618f35005e118c81280e7016e231c18242c9804a0b9c017924f0d86475c1c54025804a00bc276836f09da0b9c79a80e7004a00bc927875b0d8645b49c886bd05aa1c242d884290eb20a4c1648f67a01e400a3acd4310eb202e216ad16d0e12493c7b3930f05a9409698382b928d1403e8b38de1833e066c76b438b9bc2100c987954486df55fc2d8853a85cf13b4807838b005e403c276853b06de053cabe82e70a810096017930f09da493c012500f805e4c3c276924f2722009479a900f1902060a807c02f249e13b498780250d86100c6f0818c9e6b13b4017924f261e00941e142d585aa3cd2012c6bd2afa100c06f80c5004a11149d75007839a14ea801cf8d20a606c477b42c9859202627b3c4291ecd3f6606980d521ad3c1e88086cb21e9378621485a31ecd341e11b823120b52b362198038906b04e409f8f5a8e3b3df40cd8ffe89db00bc8eb403b885211e2017d025005e00ec07f814d023a03dc398857f0a7a10b43a843d58e3a40ca1c5c56d0a750b9e212847880b33c1c82a402f8afe14ec2bf803b005e01640b886c308521af4074875b23720f0c4638d0680b300ec017849108521cc439c956d0eb61b0c46391a11b5214f47ed8489025e112c21c86bd0b021dcc1ea907309da38dc23291cd013a1a0c1e1874d02da078c82f93df01e209bc578838b00b235241738f3d13fe51e21c5caf11cde2b3441a838b1e0e104c11f88c323be39f41a98e92906b400c17388349a93032c0688e6c89db00bc214904087ab1c04a7d875087173c6c0cb8fc2805f1b0c6f0842d118e46846d4802f237213b2017cde100761d6c361842d0a7a53ec6d4802f077a1dbc1c583c30ab641821c5c76f0e621d343ad810d011e10b40b692df0716401caa2948925ce0f54253402f9bc21d34216873100761d6c3618da90a7a53ec08683bd0ede0ebc807948921b6155c2b78fd9239a35241e186a5005d436e6f0842d208336a40c6500f8ab2592a803c7310e9a1d6c08692df07165224b1384f89fb31d342df8629021a49446e991cd26d21d1a6f0c03b1fb205e46f093992342231c56c8fd908721dbc8dc95450d86129c5e6841f20be387a6f0cfd900763dd48dc95451bc255b45cc4fd98b0246e401d91a12662231c6f087310d8646ac7ec86bd075e1c6c6e9965f200e10e4253847b11021a946cc83c2a00f3dd40c64fd98e621d427c3d331094d3cb67ec904a9bc300ec0b88de102e6394c23c4de1a7320edc803403b8afe00ea4ffd02d1f1a0d4c80a403b8eb61b0c29d88c7234200ec2148da90d7a27fc8dc83c31a0f1fb4182828b28c927fe01d84290a7a05346d48182807714ec8dc89ff007655149bc8ef108724684463814f1ca605fc44090a9094d27fe29d91b90e624684463803b0d8646ac21c89ff076e0c14352818318d611ea4ffc03b0d7a14ec39888c726f246e48d0875b13fe3e1c77887e7093a031404c842d004653ac82049ff8a7600ec21c88c726f246e48d0814f1b52394c440840523ce10b4009847908f648e4113817d0d4208241078f991bc23aec55d8eef1a0e24c498489ff1a2704c409d8fac8187030c6894edf8d4a0a72768c133027e3eb2757cfd51f4e1b2c7e44d5f8cce58224b8c35b06a643ba353cfbf1f420d347d6403ba04a1d6c36187312372357c2cf859d0b2e14dc29c8187031255144b8900f1da2039c03482f9077a00ec3f6876f0e361a9a4b8c7310e9a0f0c1de803b01ce1dbc00c89711d5d3b468dc95450d86403c073830512ae0a3c5638e1300c53ab67568ed103223cb2768cedf031e3b426afcd5f26f216048dc856f0312551405f4d5fa1b60edc2c08d5ea1b746843618fdb200f16046d4842d0ade3b72757c0e7200e00ec757875100d20144240505f87620c1281ec76f0d0540367908ff70346)) (q (ReplayFast.packedGroup 6 0xfa2832cab1087247247764c95852e325414e505f9ee230ca827d04f22a93d5e6898f569ecb00cc01b8f64a0bb43bc82bc35b21292e7e5cf9559174935266a48dd71d09413e36591649bab04d46ea4f05957e0b7c5954de19bc22c3a155c2ab2196422c1568f04952b2a5475950278cde4ada811c23f0472419280cc235047608bc82b4dd5869e32725b1cb63171d195e19486569ba7161c80c45f99baa408c8a984132265099e6e985f904cd375620a904e897f12fc6ea9026a0a7578484c4a7794da29dc0ed8a6aa04f409c79dc13b027e3cea827c40f082e44da7a0cf412cb5408e208841922693d563148e3c9e8318cc8114e899d123d041948f54a06f09241034b378c1e185c59b5005aa4a042a7f8c41d1f653ef60f88693050d2d5e0db81db16ad2d8e5b181db16a123063f794c711821954b5d4fbb84be5dec8c1817125913e0e278857319993dee5968cc504322faa7bbc72d19e9330eaef8756997b32f49a28cc297a72f4c0ed8c8e9ee3332c0ed8bea9e4b16dc7924f6992ca0f0a792c30b2859222638d874e8a172224b384073861201ca1a4d6a70692142a781c6b92cb53b8e34981f11be60e3c30382d925864ec2763c7050e1a1d4a459d1131f6a143c88c46b58c0e37ca18dc72d061e22ca178c6b505e258fa134c269063607a2760d0ed1d823ef226ec04309b93b061a990a48cdb19b433a86e29d6b03dc19f870d0ea13a0e381870b0ea1286650c964e8c97003c7bb952087d7192c1f590389cf7125c7eb81b31ee1386e0428e1a9c9b00cc9b080f49c0708c411d908a9baf35240648ef69ba71084ab98d4c9b57337c1ec8ec6813f09ac04f4d938a3e364a04dc09b2159364e2948c5c93531bd46e989a8893f127c6c94a959d0a1634758465b9bd2096ca7f41638d82375c2eb865b02c51fae11d87ea893f2a5424f4d93952a4132556caad1ff13386124802e8c77034c11d87968c7318ec31c808083bf077c70a4a4f949e3ffa36cc4870dbe1b64ae84a4f949e438a556d0dd222643e475988691ed1293e75c8f6d223221a487f479784f61e5c295486981ea502c295483f8d6618b48024163a9e2058a325c3eb107d13de16183b489eb104c2039146833b06740c9864a833b3fc40ce8ee287d70fac8358f7b03423dca276c0ef0dc2291224fd0530b0e412a24bc1a7035a3e0a237c6d909ed0fae0c9818f1f790dce0739061149d0b9e7818ec0816b0b9c05a8d5d0b063932173c869016b0b9c05a899d1ab902d61738e03016a490c0c3818928ae55141aa40b585ce380c05a9115209e457c0a0837307d6112c6d5817528ae3ad47e780d103861efc95395b701563c9413d90df033232048934373a2be413c0a08321062a4f5c237817528ae3ad47e78c3b01a21ce40e1806321f61f04a50880721660d4c1b9446f862a4e2461d43eba2be413c0a08dab02ea515c75a8fcf01a2070c3df87c1254e217c670914b08de0fac1d68199224d0fae8278eb501a2515c7e7911507d62ab427a827b2bca437a1f5ceb50ebe09bc12f80a30156021479295e5091a127cabb8497052e13b435183ea88df515c7e78eb5209e445427a8199224e0eb4af2848d21be11bc6c9827b2aa244ea735c25f259136ae8278e6b075a449c9c98daa9cd70634aa2898f1ecd2b4e17b890494e73a0c73d8e6a8e3b0eb49e943b9adb63572173c3b9030e380ca2b82e687730ee44548a731c063eea1dcc3b914e6054c05a83f1206e30f4569871d0616094c1c3920f25e140de05a83b907e2380c88a50038a1a102c29a4fbbaca203fc92884f49f5330f478acacb2e522fd2775c307067d380e2c18a739c06267405a815314e626741dcc0b5131e2aac55283b5206e3c54af283b89c0755ac05a95cb18752e5e2158eea94e72a9461e928d1595106e0928eae87d7106c5cb84a707d629cc9984b97aa0a380c539c02b00ee082a1f8c3f1073e4af21f8cb65073a29ca1f7c3f107de01fcab74ae7847e517a099c13f02663ea24f1d1611fa214448a6483f9fbe06947c544f78dbe0bf47dd44f5a8ae3d9a237c41b15ce472205ac0b50b06400a168c42308fd098e3608de8816b02d4609407980f2278a0b3cc4f074e022a0b1cdd705a102d682e905f02c6465c27b8189015e13d4016846f016a061c21e8b970eba0f0c1de8d8f15863664896811c82c742248018167031a515c1e180ef02c6417c4ce905d091e132441f802b225a098c1f6975f2251098e21e875d0d422684341811d04c63662896c3170236018c1238080907f417c1e1843d133a1d7441f8467077a363c1da416782ce417c4ce905d2a0205d441f802b135202dc8be9116a25345f48c8505f8886417c2b08491173943c6a2b8ef0907f110c4e7898d0ab220fa734ce69161d439e8fd8b5ca1b715dc6138bdf03b632ba82cc14320b1423e294851f1645417e82f90898922400a82fd05d1a46058c0948b98a0bb267489f504184ca0eb49444e458d2e3912048c6830122180a7c3d0a30ead0fae1f5841b00f23e1a812d6cb00c540860ef824727a1403e12e802ca00741448b0858922cd3fee3ae92469f7703a45274f7d8d3e48a27bcc66d0cea1ba268dcd1b173d3bb635984cd1dda0e3a753c6710cd23a9c3714e6781d2399a7afcfc51faa17bc7d04f599fde374c082908e9e8710b421486e69e2b3d0c0cc81971e29) (q (ReplayFast.packedGroup 6 0x3922056c7150e021c4c00e870902f20e0404a80ad08da15ba056c095003a010c10a80ad0ce219a43714215815a16fc2e29417068102b6008919d0bfe54ac61d4043803a02543388669008602b43728341028a3ce4074846d1fb644e2056c0110b7e17048518644808719c433486e90022346c72b8e3b0b16369200ec215043a00740be817f11fe426c2ff8d3a803b085410e801d030205dc2ff8d552a7622a4150401d842a23fc817821d0bfe0bfc2ff88ff2ab240bc2448e2b00860044338817908da00742488ba506723dfc01080ac843b085400886710e2a19a410e817d13d623fc19f95591d220edc21786e3174a3972217c8ff2ab21c5419f80110b7e170432282f721ce387210ec215012a13bc263818102ee0874a9d9187023622a44b2896b0022337c1ec849d0a7610ba10eccdf07b2025410a89eb098e11dc0bb818109de004429d909b227e1c5403184ff1c16408c10e44ff9aa20fc2263c4ef11fe40bc263401d9c1636846f88dbb1a7235f400e8d2f046e39321a0ce5d0022337c1ec87150b7e17046ed83412ab22e82277c011233a542461d44c7802219c433484fe85ff555469d4215842a05f41e142a1892225aa14cc67b0cd20a6466f83d90b7e34b210ad139002219c433483c3042a3d0c150429b8276393210ac67b0cd205fc14e80110b7e1704322829b028b1c542df85c5067e0832061c095002244e4216917f0c3502b609680c2814f00442e085bf0c8a19c433490a30dd1025604a80a70bfe168c2d385850b82171468e83bd11561fb46d284ef1c4e010c68540a7812a169c1e14095815a36ac33880950022337c2df86690b82029c8ce86e31cba38ec68784fd089e31d2056c181012a19a433880110e2a16fc2e280a7282e46741a084fe814f02542d283c2812b07342b68e310b0a004466f85bf0b8202b489c817705fe02540a28d9519ee44fc6b38da1089e461c04382c904de029a0a2c095003a14aa04ac011231e108402185c10b7e19c43229641230e05143618e310b0a515c04a8d411c0a361400e8cdf07b2381426381c31b621efc11692a719f635ac10a8dc88a573474718858528ae1bdc3f68d431c09087689f8cdf07b216fc6fe8d970b96271c10e42ffa27227ac0bb80ad0ada161400885bf0f720bfc67b8d8d1ace33bc6c3863b1b110bfe68e867b0cd20a7487b8e3103861efc95382ff0fce2e047518e05008e33ec6e0852b1ad51f9e68e86690ce21b9c33d829d21ee38c40088cdf07b216fc2e2870115d208343f38e19128a38145d28935073623da4a2ce31002216fc6a08e191c0a13f451447b9802219c42df86690b821ba432244ff8dc62e7a056c56d030205e42c285bf0b8217146809417015a50c41de88ab1a2e13fa056c5bf0b8a505c0738e31002219c42e080ad2c820bbc4a286450f7244146948dcf1a2e3694685ccdf006e007495a4c75859231d2263cd0b1b0a070c3e18841098e36d2685ccdf006e018495a8843098e3652680c0110ce216fc33485c10dd219146a7951d02150e9618783a524e9336e69889de959f2b3c70440119ca2432400887090e021d4421685a51b512b3e66f85bf1caa342c5678db88b97337c6d785cb1c151fb63f6823f0466370a3f6cdf10462373210eccdf1c1634046b8841304390bfe66f8e011a0208546b8401187861c2438087510bfe0044864804b1bc500461e187090e021d44864842d0fda0bfc0088e5085ff1c5419f8063029a0bfa008c3c30e121c043a885ff0fda19a48648cdf07b219e466d94e508f60044a468149015e05e474f4cdb878654ec6bf87090e021d442ff90c90b8217142e18d83029a15bc9b4898d19b5360e1e187090e021d44864842d12aa1fb26bfc3c30e121c043a890c9085a1fb429c89549aab426c69dccdf0b7e383c72e8d0f159e36f249ac7150b7e018c67e8ae904f224d43658e1899f309dc13d8cf89a5f04e409f8d2e99b7010c27fccdf1b4a38ec6de8d3b1afe37d411b84ff2ae90a6e33d86690536337c1ec85bf1e21010e0218cdb1b8d3546aae818f15d235442c68d549a5b360c696918103a144fe84d8cdf0b7e44fa13cccdf0b7e34046d782791c1544ee00e8d8701a633da87bc01d1b2a036c6c349df99be16fc4e283e113bd389e7138cde9c0b337c01b8789256a4a9c6ca8d672b5633da6c2cd83045a36126cbcd8d028238126a0d1b51a81347689d90f71b2d010e02480431a3938c666f840f082238c2694d5471a5144e666f83d9227132ae1248caaa2830924031513f9b06363467b8acf1b4144ee0a181411b1135066cb81371a81350e02380451a8536d66e4822d1b69283e3608a0e851b01ac03284e481230a3404851379e2e150a89ac53b016944ce20c95f69e23376c78881d0a25b01ac034861aa08f52848238220a25304a477851278d3a126624c86b3092257443744a37a242163489246d78dae28da88acf47082a583287cc6a7069e415a876c135027e3e3203cc64500f2193c4a1842b063d437e29d815112a9117634e845d0d05437634d8e14a15b0c0c33b866f12aa18e437184232ee9180e301904704d93a5e3ae91ce9c07380c74b503d8ebe0e3481e50a59e62065c761509981d60c1282ecc73052e3cdc3f4820a9bab375482e8c9ca1131cfc8b44971a14e25c47df44ab8dd612ac3744e27880e104471343e98056) (ReplayFast.packedGroup 6 0x487ca5a93910b661c841d184af023213ac34486d31202056c377882115bd1b4e0db8bdb161a1b4c5df8b6d0612131a08cc70d293e4c9408c833e928b0ebca0a9373077e4e4caf289148e3f48ac06344ef92022d349558b7082a3058484240c78ad2031c0a88c3313863dc20a8c0c70ad215b463392c111aa21cc42984ef19962fac64894130a42054469a8b9089df031c2b4856d128a13bc5f585b30e3e25aa4a2c5690ada26844a249c38ad22fac1d389c3198a4f645c8839b2d8e32424e1d72915820c3c6489733098e2aac59644ef97d616cc38f8b91061213bc66249bf94ea1832277cbeb09de3244b9984c7165926865f593d912d72e441848c6709de3244b9986b90e5a25ac3e293450b6e33024b5c695108a233c911918d158222ec66083e11572141a4a2c599070315a46628beb0ada13bc6489733165a24a42638309172241bc9dd818128ae527c3ab9433070124d63938cb29203056c185839b0ed200e44678663277d0f8e21983e10d0a33442b884af25fd031e063856d07c62f4460c92ab18bd0f8e34a843309d64d6c2b88a6307c64b0238fd06f07861d5c08d897e89ab48fc4358cf309d6135438f91ef276624d40ad8900926b24044f092ab170d24066229345036d135683793bb07861d5c08d872112de18f4622882117f90f8e0a9819511ae0b54826883928ae38e479e40c7818e15b427583e309aa2de45e88c83190a0c243938b932786333226ac0c707c64d6c275857917be32bc5c392c129ea23540ca8da31f010f8e2b680c707c62f446418c85172623544298b2f18bd0f8e9ad8151862a15c497f93250dea018c08cc11b048e1352063c0c70ada13bc08c84eb02a22de462f8bd116320c242638c7f0d7213ac5e88b190612131c63f87330af20eac12f83e310d649740a984cf9d8e0e52263c72d098d054627781190f264bfc2678ec707864c744b28177131e05421f1c30910a64ab4396812507c649823c9c57126b513be7638be6823315b4063811925fe0f5e66183c2823315c49ad8b7918be2f44554839f09dd031e3af856d0b0a4f5c18a906f27764f641e182ff02ee046c0c095cb02321c84a4f8757236e0e54a3d8c7d048e50cc4bf8ac3049e19dc340826b028a00b433492ff018e171c1e283d707e615c442c86890f263ab46e28ecc8f2713ac219923f10d621bc429890115fe1e4c601490192021e4c9008ca89203480459248ff969a076c5bb47938b721ab43c948f989d23dda47bcc6f07291b4e5ee8c2516461b4c5c248cba66235ea071c0e31af500460088e96916b004481e46d580221b5236bc0110dad1176008845c91570044832487d8022449a1b9c01106e5058e00881628db3004436c433780220cda237c01108dd21ee0088eec8fdb004483047e780223fea3dcc0111ef9024600880908f2f00447ac47778022363a3bac0111ccd1ca600888b48e3300447e3471580221dd2389c011137d1c2600889008e03004473246fb802237b237bc0111b590b1e00882c68c170044305446180221182374c01127bd120e00884828dcb00448e64683802221ea33dc011244919e60088b7e813b004404e467180225c92334c0112b9d18ee00894828c37004458f45ff802258722e5c0112461171600895da8b870044465410d80220432249c0110925170600894de87ef00441fb45bf802251fa295c01128b1026600880988207004408144ff8022404a27ec0110d0513d6008871889df1cb447c44c78b721bec48544c397a6306a24cc21912b1125e1d596b6889f0044359866f0d02113a23bc66f0cee1b8a227c499094d10be09282191f29025634f825f01290d265c988d510e61aa4307834918590e066488beb18ce3dec0928f9b1f2e113c73a42a18d525e1a0dac3eb054239ec8358f728353068473d419d870206740d681a1036a3b620cec381033a3f7c0d48ef487030e042178a651fad10be0ca819f1db50e060ce903886832864252433d8b0a130a17fc9f90eed00de3ae80368543065424b42998142375a13cc30f1aad08762bb9396842b050c79d41df882213d2099c1410265051614481de8187102419e40ad8e5a27c2053c0331da902563af8cf080871ca443e403d8ada00f201bc56b1341007606987968023394400e80370022019c0358545003a00448968051009e01342e08e491ac6488472c8e2c806f0074028804d002215b401b8a4b19b500de2b68011003a44b4028804d00d616fc2cb85991d4e00dc4ef8de7144a13f45184037802244b4028804d0b7e17044f48a2b147a0abc6f3401d803a010c0be8037012a00440568d110bfe004405340ad8086060410e40a7aa3a08540074037808605f40568043003a02540088cdf006e0f6438487130cf61c542df86690b8a170c380913b02ee0a741c0821d1a22029c06193d1041a234468e822b064204642b7802d12d6112c041848d1c56371c3c49457028a388c95387c1014a2f640e185891a11030e33d8669053a00442df829919fa2b3c13c8cf903a2030c61d421d8e2a1c04389801d0e12010c0bb8381012a36ac2b7414599be00dc72a8def1df2390a061ccdf2ac216246db40ad8302010e056804301860a82056c67b0cd2010c14e80c3028a19c433486e50681010e0bf80ad003a010c10e82a191fe355210ec0110ce219e42ff89c3231d085672b8da50b12)))) (q (q (ReplayFast.packedGroup 6 0x118c10281fd0bae285439a86b7249e1d6c04e80f70e6a1d6c19b810328ae589c301c7131de1027607b8183013a180c3804539848614e2285c50b2f211f8624f8c3a8f27183c3048c428e3f36745b545f3824a4baa24ccef105fa493c3ad8fef013657cc966968b092a1b5a231c0e1018a127401194ea8803063c7f3436787620ebc1db804d0096013c5268367036e246c24c896886cf0ec41d783b7074610041b3846307360e744a088f3279631a4012898888c729341b389911302012c026806b073a23cc634898923c6183c02c4367949a0b6423185f306ce076c49945f383b629021b3c257061e1cac10c86ad068e1f943f192ad101e0d9c8f5804f00965d2c0d18ee688c70e6c1ce8463122623a49e58c69004a24ba231c39d07361cc439c830f0096095c231872b2502086435683470fca1f8c956888d101e0d9c2f991eb026a181c11f83770ea2201407b87a5158e5ab40c78e8088c729344a98903279631a40128a3c880301341db804b07a90ece51a875086c729c41cf839b15210a0634b93290fc20a021a3c3bd07860e8c96a42f1839a003a15bc6bd20e50ace266869d087a534c43d91c9056d09962f1824902f60a5a12cc025279509561d1939884230844605871f18be48ac039421198be22bc039c2b316e227145e182f118be46e41d88c5d00e60e9c605826524860ecca76825502c20594382870d18b600b45c988d510e60d1caf5961918b2181c62b84011cbd01ce5e182f118be46e462e872705662dc41b5830900e6302c1cd81230ff60d8c1088259153e1a5cba04073a37231741598b7106d6099412a8c5b1726235443980732d4e3162178cc5f17862c441d582b316e20bc462d868905d2302c1d794ed16222f0c93d8c5904524282178c2b316e20bc45e18b11075644241d7918b18150bc61cd839f18162a7c1d78fba8567271407b8c5f05e21cc48dc93cb14762c443a880251816181c62d83a90c5a28d45e18c5907860c3c412880105b2068c15942f198be1d6c3c98c5b1786118c9eb83b105e2302c54f83a7073a4422231cbc318ba2c441d5882916222f0c93d8c5908c642823c9cc5d18be31546c9879310530ebc997479398aa1a243b088d90f06233c91b8c4718b20094a3785710b221604629856f24ba064c891471fa64e3172377c189030e5514a2b80be8dc721bc3c188572a224fd42c846d39ff2064479141f9862e07e229cd4a11a09119e23382af167e185c5a0446796762cdc59c426184c2403a22dc46708b613f229bcc4f12022eb227fc6a12de113be1c0859726f20b546bd8403877a32041e143e3802e0f8c1c090bf0b2e4de408c43e38702005c03d82f71e2e387a08cc8cb05a9005e27f80c70ad21b4c00b85390a6e168c2cb84030ada4de41f186e326f21a24012851d0232324462f8b87164a10cc27783c312ca4d6c55b81a7073e00e2277c6ab0d1200941e18965156e0e7c8c682511a9613ba08cd7330e5a049408c857911ea356c4289217116248fc5bc4119824a1cb4b998c6717222cb418484c71c0e331408c8cc08dc70c541e195c900c605dc1238d6d06a9100e2b486d309fe031c0128bdf17d615e42b6935b17a10466399871b023218a4b2b929f08063aba369c56909fe031c2cb801727c61474045856d195a33243778c8287c725bc4824017a45615a42b684ff018e14e429b851d0da60f8c00b871f074e1b8a38fcc19184e1bbe2bc9233130e23d2371c30f255649d455b401797822f445ef8a8b0af2005a369caab12ca4e3a1f5cfef030506d65428e6883530fac0d481b489ff0e0429c853712aa0f0a26ac69f09fd0f0634d86390dc50e06063804309a615fc97f4043818e0f042b686ef00862f441c086d309aa2d72369c39f0e3d0e061c08bd08087031c2b6804307821bbc369879310522de462f8b2f10a2211cb44894582221bd2414c56d15a62c641d584eb06d60c24b358c7f18d22aa447d8db318f11e4e1e0856d018e010c37786d30f26135626a84e189c21bd4992811b12a91e4e91d879319262e1c34a843309d60e7c8c68cf3007223540ca8d8b1f010e06269838119e51e4e6498ab68e3f48ec54546ef8dde0bdc1e146ef876a4fc2369cc8509a613563c992fe878315a4063804320be332c5f584d30d664bfcb2085711582324409296f710a2211c3c09689231a044437a8b90870315c497f4043818e15a4021838109a90bc61e082f089ab0f8cbbd83b509a60bc21f1cbeb15825ca46194381818e0e04b1143c18bfe121c8a24381818e0e04021856d0b3215c417b86eb0c0e0bc41f183a307810f8e1f18c191552113e0ad928c87c70f8c26a4381aeae010e06384d32b8e2614569838109d616642b880c70ada4d6c58c85710ce62f4463f8c5f024a08644df86ad00862de41f9906f089e05dc9db44ef97de235a0fcc1f900c5046638d86290d463762063c4ef018e046404585692456042c0ed86ef185d046627780c70ad215b408c45b395e63eac5954119a4561a242bf921f296a284c9c885b307460ebc25781190e3e130c2748b6311ba1b4c606471f95e62c6c5728b05073620a2277c0c70e3e13bc045810b0ada1bbc0ed8c151926308a377c3af10b247d2277c71f018e15b44a286ef14261a24275857f243e52d42d9811909de302c5d88749036e131c58046ef8dde1e4c98746ef8afe) (ReplayFast.packedGroup 6 0xe6c12c8b5283cf095c8ba41e585fa0c0c18089af04da07947228b5311ba2bd204dc42f00220d9c1d883af076e0e8c2c2829f01160bf41818301135e09b47228285073a026c3208df30ade445a04dc2fd135e3914142839d0b0a1cc47d2875b12aa026c971814d068e37cc2e2843910fa1d340f3883e868f15bc4ea409b85fa12447c384852af213342e0856f013602fa14fc5850e621d6c16c86c3004a4f2c3a987570d7a475c38d860704960d1c242848907ae13b421586e90fda1a9424081e3053d10be2c091d707c716041b383b707c65c6c221870b0aba13bc61d43e38b020d9c1db85850d7a5c6c23984430e16100c4c784a9095a157420e94d502ee437ca354347a5c60e6c90486ab15bd0a1653588dd14b9099e2bf834680230d9c1d883af076e0e8c00883e3176e259c577896305b20a1436182fd06060c0453d82510d2e10bc5df876111aa2364439878304ce2ecc5da87250a4a15dc932934e885f29ec4d7826d17722d2c8c6839f2c2909b64d7873104d90a165db8aef05b22ef4355842f177e0a1490490fd0e7e00948b042858d122bbc355875b05b248243b086070c1e235c0db88830d6e1cd4142968b2c8a29eca5081e3176216fca64442f977a2bbc35582d908030094b32875687c70cdc1f1922b177d0f8e5de8aef0b0a259c4b182d909de1aac904905121fa1bbc30f861d027e4ad420180bd1e4d0d1e01281fc866f0f8c04ec4d30afe16c2008c337013a00441d883af074648ac39882d9068e00943a987570e36181c2008b0308431aac90444018e5a049427483eb16ca30d434483090b6e33d448f87c711aa1fec33e83652c26173a1f5c21d1a3221421a3cb0b1872308c5b5939507d61cb43a8871b068d0fae092872d0c0e20040db9345068f310410e84e9123e214219bc09d00221cc41b383af076e03dc9e58751085a181c125833705f63da44ab814d004a0cec61c8c2303d6081410e8c41148e215219bc0112456004439880f70ea202741d8824b060a46849e5409d80221cc41b383b1076e0bf41818301135e079404e826d81ee4f2c1048751029a190a0f2c95707020f5c4ae409d85fa00444d79219075e0edc1d881e5036e46fc04e826d28ae0cdc5708b6516c20864092851f1f3909b6181801106ce1d5c32187310ea60edc93483af076e0ec417e86b10eb6263c0968183030e009c0108f7f04da16fa04ed379066e2b845b28b61013a29b219bc337073e0c2439585b914be2a3c48584e911621fea19bcf8f066e07c452f842f151d0cde45b8c1f024a3e520f2d60b06020c0c17e86b10c5a596c4be95c7259a22040a680230bca02e42c083ea80230ec41d783b70eb6004435882fd03ca06dc927873508c60cdcb458605092a160436b809b1de236440964337a59a009c92787350d62118c096858109310796008830306ce0ec41db81e50afe04649bc81fc83cb004417e83b1075e0edc0f285eb237e004418182fd07620ebc1db833704321ab480a909506d6108412883470fca2234898873f21624de44ac8fa119021002210ca8f14da049417f8fa0866f2c1c52f8b030d2e15dc1338b05298e49943038df31601099e2c0847304c3263c08c41e5961a003c54d8c25013b08643568251068e1f94429821c80230ec41d783b705b200448df81b7013a07920fec3810b5d07960998219161a2c2c30786a9241104ce80a90b7032a067c7f384031e0104ae25786d12686229a04ec3af076e0ec400891bf013a2b0c2bf8d990256150c4ff813303ca3204aa28491093a35b47a3960d222a0e247cc822b0b1a268c95a41e583ca06da04ec3b7075e0ec400891bf0eda0bec0db875b013a3204062860b093a0084351812d0c8a27fc7af8125031e2c0c10c8fe6813b06dc0f293790256263c096807d0052478ca24809d23a907964ac8219161a2c2c1a48b02813b4c2c52185ef043243cc39f8b0c80230edc1d783b1249e1adc39a846300225a2c9668027025a3bc4b8d8fee80230edc1d783b1013a1cd435b924f08c607f45618d992bbe079413092cd03c6009c0948ef100223fba130c7350d6e493c302812b0afe433c1ea8af112b227fc79683f106a616347e641e5ac02493c35085d318fa0794095847c83cb1cd4927875b259a079401384f502523bc42ac8fee83fb092c1d887350d6e493c23182fb03fa1a8cad2969512861d1a0fec3b7075e0ec404e87350d6e493c231875b03fa0cdc13384212c020984226855b092a1fb22adc55b28ae56b4096455ba49e11f62bf83d515e2256479683531f220ca438f444d8eb60fde24a86e884c31adc3ad80b704c210e4374426187ee1cd435b8367075e0edc3ad967f053e11ec2ec83cb0e320984081818287ef11e423e85db2cfd0cde1d881fd0e6a1adc92784632be618141d894a104ba0a7c3ad84fd004e0ebc1db833707ee15542bf856e87ef0fdca2b8175017d0fdeb28855b030d0cde12e85bf147d07f635b924f0eb61134af9825d090a13f204ec7350d6e493c231875b01ee14e4b4586050842580404e833b07ee018ca2b8317066e1a8c0fe4337813a018c18b833b28ae1d6c39a83f70a725a2c35b86050842580412580f70642493c2318a152bbe07f42ea83d515e225641a98ed71f223f0c73e8d2104fa0214a2041fd8bd20f2c301409d8a725a2c39a86b70c0a1084b00824b249e)) (q (ReplayFast.packedGroup 6 0x2db412b8b5b090e4dfc5b6448ba77a2eea243c48715d64dcc5d7448785462ebc1d7927b29da2d6c5d3822926c512069268679090e410223ec0c70b59118e8168feb032a43fa227c23b047e1b3a21dca3720750fb60a182770cad0ace33982b30b050c6634a8acc85330c6419f422d82ee3c9a07ccf0d009e013476b80bf0876118c07c83ed1d8503e60268ed701f205ec0ba8ef7031e3b9207cce6d006210ec0288f1d003e03e414c844f081a101c7958f1b2896567c77e85c70459113e231804f009a02fc78082311dae04d42ef957081f3118c21d804f009a02fc76b813502de3b9407c81270f6a202c8e8844e88c7118c761832b1e25118e1908ac6889f069409783b71e3110ee0268ed700a23c74033806b0a22144c7918f2915ae013476b80511e3a1444791804f017e3c04118813500ce01ac21d88090a821ce41ba443b80a23c747908409009e013405f88df1dae144c79485111e463c0411881350bbe085c8ed8ef70b3e25d425e84b713123b144b6422d809e3c04116804d1dae04d405f843b1d862b1c19088310f9620141b8443b865a0fb63d88c7a87cb08c41a98c9c838f10540a1878a825f253c80f812f02fa4382097c94f203e506c0e390671f4e3fa40d290cb218203e47a9812f1d32551486382cb0656422c7018dfa825f3d4c4a7901f2836071c7d38fe9218203e4863832b19fe1ea409781c507ca51e2097c94f203e506c0e390671f4e3fa40d290cb2182069c871835321160b2c24894a121ae3f64831812f28a50f967a9894f203e506c0e390671f4e3fa40d290cb2182431c67f87a90f36037c025822b1c0634fc11f805501020b2c872826f2ad218ac67041c7929e071c80f42e78656568c67f42c782825262119c29718e63cdc32d41c782e64382097c40920ed02c629490d2815706f4796858d2e3900f633d825f112e00f40fd802b016e1a9433a80ab0ada1362055c6750d4a00f4a3d915d0ebe0b1ca76825f112e07740fd802b016e112c0a8826f01562f34a40817702e6512c2fd83ed2cbe398477f807d080a04a43ab84bf1876256402c823311862a52055d15d076e123c4c78d7a807b45744c980b70d4a054412f875f286e26e437d803d0162564c1778165058e38bc01683e508f611fc21d817702e64d541d780ab0e06071a055c3e51cde1a9423d844b04be09bc3af8379233210ac4bf9009091e122c09790d91aba263c7cc87391d9235bc53980ab1d163bd48089045207e032420391df06a63e2a055c0d105ce02acaa68e7688771c5c0e3c48b087502c68ae815105de564c05b825f286e1bec352875f23064c741db87050312060c574811d23c201f476380b108ca4024a7440b18d4a52041f2802d0162182c16a4151863a058498e403d93721fa412f889722ba091c05b803d0ada071c6af818907ca0542226c25105be31da217c57724f910062cb838087c71b842da437ba47e21ac42484fb065e48ba136c72b04d90d9e8e081dd1f265b32140c42d0bc60202136c6ad04325a0a05fcf0106a63b5a04dc2810e625c6c140801101360c3c13680bf27ee2054437815b24ba0d8e2b891d6817f004413683a3076e0ebc1d8836701360a0405f836325562c721b1d22b050109b61d183b7075e0ec41b3801101360a0405f826d24562c9a136c3a3076e0ebc1d883670022026c14080bf04da1474012922b23ae321c65a857106f631244d785b7196109b61d183b706ce004404d8281075e0ec405f873127961d4c38d922b190e2e24658837b0e5a0e6c79240bf817e09b41b182d907c61aac20043e3861e32342748911098e16dc65e436396522e4c46a8853043a2c6a136c26d0aea056c410925d0e5a21bc46c8b93164109b62ba9382817f0bf418183012c1609b42b880bf2706056c187836323fe296a1b1c25326fd02fe17e80bf2e52298205fc2fd06060c041368363135e582c35885850e620b6445092cf10220f8c9bc842f25ae118c9668fef0bca15bc05f442f9716322c47c8cba87c73e1c97143d7824a24d2140c3e305010cde35e84730d321aea14fc1531de10a0604d801105020cdc1ce83d7053e0edc1d783b106ce004404d8281066e0e6c35e85b305b21a241338025085e2e3c5bd8b890a160494292857725d62e2c8b1904d131e1cd423186d2885f0bfc2178bd30be630ea217cc8f001e04946b0891087af026c00882fd03b62afa19bc3b1076e40cc19b8c811fda063c7da80e1018a0d1e010812c866f40ccb1b83d685030a041a38c3b06ce0edc19b43d79fda263c1ea43478502004404d8367076e30ec133829f83b6042a140c01102b6026c2ba828103b6042c142c689187d079618781e485030bf400883a30aea1f7c04d830f07620a040f28a66850300440ed809a83cb15d40ad8a3323d6233c40a876110de1954936409b80220d9c1d882d9074610bc04d81e5050a0bf4140857502b61f7c52e8a33119e5d8c960876114d629f432a8e450a9a4cd44388955241e046c77593f685032bcc5408257073a1a5cba3932905022d4446781eb233e018c1839690850b0b6404581e715e62fa4355877116a214e490486070c1e5a2c5f241e78d1215d40ad8c3e83cb10bc0088367076e0e8c0f282fd066e2f842278a8283cb026c61d808b06ce0edc133409b885e00441b383b1076e0e8c04d81e50116099c5f08af503ce) (q (ReplayFast.packedGroup 6 0x113e00a84e2889b00543214447802a1a0a217c0150ff90f9600a89e686ab00544ec431f802a5d2216bc015088d0a9600a89ce854300544d94037802a00da072c01501c90a5600a899c851b00544c94255802a263210dc01512fd077e00a897883b300542a9416d802a495a07cc01512dd020600a896480f300544ab4073802a2552035c01512a101a600a894880cf00544a3402d802a00b2032c0150101014656890d0809f2b4486a404d8b0a54442a6843300e5012e344876111aa21cc46b888324fe16e4354860f185a311c39196712d4e012c22786cd028610c4afe889f0fa60a940ec821a80971aa430782a129821b32020c68d0899007e80e8551202d00660ba976c802b007c00c8014803715a426c4019839a014400d8019009601342bf88a30aca0ebc0b68354802b005400f80650b32013c0204065809e012c0268d7a809f007c00a85a113ea0144026804f11223f14287914e809f012c07c801f002a01342d085a91f9a06c48b1404180962eaa00fc041002a007c2668051009615942b78078803f0144025856500f2293400a806700ca006c00f806900d61394a33828d089611942b88ad909f2095414a8c3b1e5e013c0ef8a3c852b1d6c3988ec719d9013e12a8ad9002a019403584e508960144027855f23aa30ec0ef92a884ab2b6400a806500d613942258051009e01a43248255142216b48ea8a3c84ab2b640ef8a0d13b60b5c50441df8d12012c07c8051009e01340ef89e513ae3d7c0d18c3e83bf012c07c8015095e01440268a2700620324adb879903be27f4598919a83bf0144027804d21563d7c8ea825503be184cafb407980f20a5400a42d78c12095214ac0510096159435e89db149a2834033804f003600640268fd1229a0c7c76585132a9600943a5916714221dcc24286db024222d40b64079852a0b5c56c91610b66475c564807913d10b5e14a8051009608442b2869513ae15d416b431f80a201344f140419442010414a89f480f31a2418f4041944201045038015095e0194035807907ca292421784e514aa11945c986890d52235c409888314b21b34303855e885f0104950801487cb014402783e50c4e49e21f2ca21002a12bc032806b09ca2954232846b17263d544fa88d9067a15cc3c6407980820054257806700a2013c025806914721a3c98688d7110613cc4e98ac914aa2d9c52485cf0d7201e4300429f826a0f92020c015053e13344e9804113ea15c451084af18964b0218fc57105af012c07c8015095e013c02690b51fa235cc5cc8121032e0edc0b8876b025e386c75b429f802a019403584e50ad627d451082958a3e2b648b04041944227d456c842e802b005414f8a55002a0a7c14a804100a2013c025804d05ae0c7c0b98779076e283a18fc04b009a35ec48a8ef1075a174a16bc04b00a201342528f2d05ae0c7c69b44a580a2019402589390fae010402681730ef240341db8d37025e48e416f890e85af013c025804d243a256214ac01500ce0194028804f00960134034806b039a35ec48a89591de215c42bd8a07052a27d41d6921d063e49944e94015853e014402584a505ae179400a806700ca013c025804d00d201ac35e85810baa0a543bc900d01360ec409785e3096a08444b685d91239178e027804b009a276c4ba89270bb3049479a42d7802a019c032804d00d201ac4db8ee90b0228044f48295294a262212ac051009e01348a891d50a223d7a00ac5e5075e0b5c2ec85e30bb20ebc00a8a4d141a3ba435e85810ee627f42ea89e50e6227240388a40802b0ebc00a8255009e42822ecc3af05ae005412a8a4d009e28f4850892e802b0ebc4c48a4d00d201ac16b89170d7a1dcc398864d002909562ec82550756262212ac5d907462934034806b04aa19341d58015949a013c0258991002a26022ecc3a30bb20b5c49785e39dd21af42c0857f0ee617544928921124e1cc448e807112650b5e16b87850ce117665268051009e012c026806900d617642f487390c9a178c49580f9035e3d7a2f1c069149a01ac2f487390c9a17642f145e98bb20e8c2f49399126517a61d483a3273226ea2f1c5e3075226da2f1c3a30752178a2f2c57f1dd1178e526804f0096246c0db80158c1e00522ecc3a300a2012c814429f853e012c02689150ef2175e0b98d72853f0144025829f0ae2129214fc05100961accb278d1f0862110c04d8ac9009601344e98a07076e4b044679237053e1532005c7af0fa6002c09345d580a2012c86645d3803600648d845cf80a2013c52486b927b516ce32c851f13d916b628f89e88b3f110c2ae81732c5512a61d683b729c231cc79b84a88b2f1cd457d45618e5617d22afc6a11c79156e0c492bf031902e607480b88ab31e4c0db45518b16374a2a1c6e311b113d621c84f48a17236cae144fb8d4a097427e428d809601447748b45051913d635284fc89db1cb47c144d98afa15842af86750e1652b225fc6b10c3512662bb919a892b15d45194487873a29aa166c2cd15d612545c79497175d0b36166810b092a2e3c2438b6d175e2e4c467919f08e6054c44a8b5a859b12545c78baf16b62e141668aeb0c221262166c867059912662438b6d074e0c3c8f58811255a5c6c4858735174d12565d7848716da125457583b116b62e140ad83a7024a15447f94495892a15e45c24495890e) (ReplayFast.packedGroup 6 0x13ac28381130a06097c3af89cd13a209bc30385b70a8e07b419783270ed2235422c87210e7632140f78431086e057c3ca87b90152320c3048c7f0d7217f4acd910b1d4215bc0bf801683df1a3c3b488cf246e1474b2981532d964c720afc435086e1dea0aec39b235d01b6044868f120100e603080890b6e00e4275806d13a227345548c190d2607c4185839904a6084c97992af129a0a1c11e815f03de029408a8799066a23bc3ea87f70fe6057433e919f0f8a1744a5183db0efa1e441ae82a704e5057e1298399061607c434984eb1c461e640af8271050e1f743ed87f514ae467c19894a30e7a0d441b742738bda087a138c1ef0149057e1298399061607c434988ef1406057c052421389d6106420985b283df0e640438437070d01b60448ce900720f84348843300c20224484890d22fa07ba01cc089007201b46749149159501b601c8089039a01b4109837b0af22ada109c6910ed20c6446b88d502a620e442483cc80db00e40e6808903e21f24475888702a620ec42683cc807302242e38aa903e20e7c10981cd231a23543fa839f0072054c92186ef17a2005c0368c84807346340e688d725b60e7c34980390cc64abc11cc2d90785084e2a3856f20e20834a3d81530b4237720f7c7690632235c46a867d10722124a0684572bb210bc0f78087082e035495c406184721a1c8fe8061011213ac2db81d797a206b6a618c5e81fb1a1c48040618d0a15e4044843301fa12bc11c86c309d64b9428e86850ae201840eb865880c313ac47e868525ca10cc07e80d5096a1054469887f246e59a4443884d245e10bc1f08113010e12bc2b883fb0b6e14d4431885b10ba219441692a7014606b40d3806104261f14184830d04e20ffc1e489950ef509c6469887f0d0e09c2109c8d30a6a218c43f86870d861bcc44282130e5e09c6354878704e25a7a109c51d06d257040eb8a1e80c320b43fc868704ea2ae4192832b0f0e1cbc1ff83610792011c3bd821300c108e6139823919060224626923b155109ce11c8c8304e61964642808909d61a3c62689011552306434f82fd09024b4458c8bd10c1a31fa139c23904e631c44e689d109d602249868c9f0a2a49dc98b88d503de0f7c43b88490b1e141406c81150e1d09ce2ba8c7084730224469882b11aa463446988fd10fe48dcb3484eb0d0a4b9421980fd0b0e105406a953d0f3e210c262408996f210cc27583e50b0a10042b8808911fa234c97280fd01aa21fc443851d082a12bc91b884d2cd248bc21796ad0f52210426286c303af073400a408996f20f94362869107c210cc33e8839281a1144a04823901aa105c21d808904e650fc0eb443b87c21a4441c94090866114406a867d281a16144ad895f089213144d5883d254e10bc4228849246e2354b29876904fa54f2217c4eb07c248bc09e850288035b8c91f41d783ae09cc0f943e596f245245cd438789d6094c1858387102a21bc2a7434b987615d42bb84c286932e6c25a8b788327166c200403fa372525c1a48a131862064c5df8bbb10d6214c01f88f486930d2470681928693064c5098c290a4a4b042bb88d90f0616440de83b10779064e0c992c1119e48dc98785710afa48fc60d4193984a0ec444d930f183a1c842b892c111aa233c46c8873246e1e0c1a485710896064c026858118350d264cf899b054616442c985330a6212d425b929b18460bdc097419382a606f40c8902b03263c649bc849108750c46188834b16010c461a48b07085e0d9407b8b030baa149418892c11616165446c434b8baa0d2439c853b161e10bc1b280f716062c1c2928725087e2c2c1f28aef22c2297c2b59173160a23547c191d310a60d2cb7b442f86922c1c2bb8b0286cb2b8458185d506922c1c2928365161213fc98643658baa0d245838365160a2b845818525085e13fe46a88731a6a2bba217d2c1231a2e4c5808a5f085e2c2a1b2cae1160617541a48b070ae60b3c57740118afe4e4400892d286930d2407b8b030baa14841b28b0b09fe2c049609273118a311c46a8b090c0e06dc42488732de24f04b44866707b204442f3833f29424e9227fc36516160d2407b843f8d12175458185210e4a2e4ca6288d50c2e212443984ff16110d961a481cd01ee175439c8311160215b495884db0d3a0d9485f807b1f8210fc03280c5023613cc5ce43118baa2c0c290831086cb175439c85ab0afa2c3a188d2c124e623541888b0886930d242bf8b0e86932c3c92781b70b722b8457783090baa0dac58181250e4a0d2458590af07460d9499d87fa885f0bf421745d5961a2c3c581922b160e194c5828573262e214410e8aee8ba745e45c945cf8d7219422d9d6a10a05080e10182cc8b5b511c12488c72d9516862ba8cd311d631c22ccc29728b605c42b1457b8b0a00fa2b4c1db0115040e081811c8abf13bc2da4553839a099a2a8d32501364fc223ec3030899005600a847c850300541404401802a10020fec01503f90ece00a83b2807b005401e4267802a099a021c01500850f0600a83c0818f00540634381802a0e02270c01509c113be00a84ee802f005400b4095802a02522a6c0152159144e00a91348a1f00547a044f9802a18e2279c015135102d600a80b489c700543cb44d9802a1c220e5c0150395073e00a81ce894b005451a446b802a2462111c0150445))))) (q (q (q (ReplayFast.packedGroup 6 0x63c0cc8fed22123204097815d256a045c81980031f6a07b4888819b22320f5420481ac82bb08bc11a909f1df641d208bc1cd01b30574888815f2342000c7da9033033244241ea818f1fda3204097819b223203640a08f61026200cc998849d0596443c84f8409045e085c3d481170642075c151812f00063ed40a08f61026200cc0228e1105d61fc488d826f126209240b1820e82bf445c0ae911100063ed40a08f61026201140b9817f1fda3a940d29109076e04bc875823b02bd0576149815d1fd90a4e12981eda066000c7da83d5033607b20aec0031f6a069c0d1815d223109ce010811c828309cc0a0428b882a08e20f7c1711fd9050688b903300063ed40bb818f1fd902960cd91188007506c81980a52232000c2c585892222445c889814900c1000e00181ef2225035e06c80d72221000ea0d80a50a3a07f4a0d903302821474052911905a630eca2b972d222e0a1c887840b0a1a400c42d8861105a21041ff83f9078a50ec0019110850f47243c7943929e63c0a001c0d9000613142608613089659d488d42758bde427a0f7d41b2066029488c956d032a3fb206bc0d701a2032c8638ea51e26132c0f7427382fa445a138c48d221d094e0b991168367167c6ae40a5a6f202920afc0a71ca64432052c0a50366057c752423989224442052c0a51d4a06ce129814382fe445a052d113014a443c11c9457006243ac88981432e5a06cc24e80292b363c4c3c4844b2bc502961388fed010e00c487591130286094c024840b04e6241c8ed878b0f321ea444c953d014a09bc22594571ec25cb4aba96ad222e41d4190859b28660fbca7886592236171c84f85ef0c4509cea2b80292e5909c66958253931e40cc129937925c63fb40c8815c84a709c4887849d04e2443c1399113047240cc0d085df28ae094a139c271221e55b47f69033032212747894271a6f2515c889840b206601240d082539ec200cc819911302825cb495a8029a1d608dc01490748473105424491108427069c88c41f1818e16ba0f7d4311c220a2c149849283db124488c41d782f2445a014d0eb1c2208c411d823f213e431c014911a836701242ef81ad893a443a0afc0d50192057a0d0c0d90196057e888815d89223c4a08ac1731fd9044e1e38062821f00cc2de85bb2dd103f63618d22815310a42d48da88053512c01486f6811b023447140a1849605b2030c4292889017e0988033008a102c916400381b2000a004c045046e0cb46e5811700be1ea40048de4807339f473681971d09005e2e3801700721a7403084db0ada10e49fe92590bf6593c926954480db043c0164061802e00e434e86b3099a018405b82fd2e2a32543734061802e00e42a385c701fa01b4266917d00c2235c467867d25b648dc05085710e22128a050c4eb0a961524331811307b22ac4050815b01522dba089c4eb0a92195435a85cc81fb10e434e86790b063bca054cfbd153901b65cd8c3d2f0645f456582531dc501868be92ec807303ec07e8061073e00e40368113035a05748c688d725b619f446a8cb707be313411e8607140a02a40f8873909d6005c22581a120e208e40b9817d02fe3f8c79f8e8702be045404380d3014a1e644178e230c4a01bc49b41a1873e13ac2e3820d28f6057c0d0815319b215d46ee41ad9bc2313a0d0c3451e05057608982d92649044e03080fd00da13ac1cf918d11ae235496d92af04a22bfc7bb8b2481fb044c03040fb8072005c01e930d11aa018427580fa815301b40308039002e02a407e8b0f18a21aac30b93c92412327c54e82d9172903f601e80fd15ba585c5a440a980c200e427580170b6e313c085803d01522b6a036c0610072005c03684eb27462a748c688d501f72f047bb8c2680db01b42758061002e05748c688d501f62fd47bb8c9a81f7018400b80fb02b9057e2f893cf180d03ee07d918c82bb1d7c31d811389d62b6c5458b9311aa3ddc55b40fd89d616dc30b892d189a2a2a054d18d11aa3e04603406181522e6c01c8b6f00c22eb45c980fb919e48dc2ba934b24b902a6030803916de01b61d693f080c32bb401c8b6f175a005c01e8a7905be01845cd85750d561a1c2758b9311ae233c61f91e5246e0ac42e98b8680c313ac2b681cd09962d7437785b10abe054c2b88b870a3a248a01cc017007201840368bac8113076c5ae406d94f2094c34383790a8e45f43b488cf246e467c9ff8aed0d82056c8ba88e50df22e6c2b881a1036615b40e6966f1fba497c7c44061807213ac2e385b7061603f456d8ce514a61a4c1cc82530ed2313465b88fb24ea057446b88d507be08fc3e292db0fea1cf41a8894d06de0cd201cc379002e00e4347853680731a1c0ad942f26ce2e6c07e8cdc802f022400b84eb07c2018407d85030a0e1a4401c873b157202a433e940d064e223a01cc089002e13ac089933f007201b400b808909d6044cb348153263a1c3438283e100c203ec9a685028153235c911406d802e03ec00b808909d601b4089966902a648fc1f085070a06057c41b88391056235c054940c82bf0f84348843308a20f342c381cd1879044e1f0886d10d621bc33e884911b2503428380a9865e488a00bc0610112005c2e484eb0b6e2f440d691fc802f01b460c84eb0072018404485b7002e075c422401789d616dc34780170ba2075c43f40178d1e) (ReplayFast.packedGroup 6 0x33484940bf81c21ca2053c0bf1e1901e600483030602010c03c81070ab6029c0c382f7134a0acc130411582c20ed2053c30305fa05348f080a71e3d041e0048303060201e402182fd01ee03ec0a68c6b00e611f40648881014e1c1c3a8866d293e57e40c484032c9d03ee10486371d6903ae7418562814f1a741808073019210948548e2880f300241818301016a010e03c804307c61d5a02fc165005901561de800981d6002406f88a9038a029c02a83b7066e017a075c00901be01543ad83b702fa05cc19f87790e1a1c5202fd12b1ae63f449288d74801303ec02a805f00120edc07a94ed2822580c0b7817102e603aa07ac0f5073e0e6c53d40fb838a015402f8009076e0bbc17e808b01f6041c02a83b726aa1c348d54107a4f646ec08a839b15be0ea48778107214e04a4a2b823101e251e47b14115a4f60b641b281b70d5604545df81a50e3612e45dc4115a4f606dc307920881f7002417e808b076e015493d82ef2376071402f81cd064203dc05380df020e069407d83a9036e2d0c5df40fb95fa2d0c57c40eb81863adc840827d14d5015607d83b700aa03ac08a82ef23061afc2eb411581f6050402f8009022a045a0a0c0a702961bd208bc00916b904561cf8a8a81f7015402f8009076e03ec08a82ef0e862f0208ac32100be14e40da8107a1de3efc853813504620dc440287a519fe3d8c0be912a81f7017c00491ee81eb121c5a540a781ee0edca7693d7101a262c18a8c2b00c642642a68e1480ab037c02a805f014e45f202ac0f51a56051c02f80a700120edc16c82ef05fa020406f826f00aa439c5a3839b06ca1aac3448b9311ae220cb2286d1183212bc35280b726b25c5461983e701f6311207ac1cd00be029c004810680ab43bc8958ff302fa05fc7b18ea901ea0cacba887a90f360152083cbb701be0e6c5a940d78d4a019c1688bcc81873dac19590fc814f0edc06140098012515c0b780eb076e029c3bc82bf2ace38ca064c21b08d61d5a053d0f912e100260a183b7020e029c37a94ed0186017c8778d131f7e25c40f18e2f057e05741c98f1920f205c4754963b01920022061cd2b022d029e0538163038a03e41798107028603ac1db805f21de04ec195811501860b3406f8fbf01ae33fc6bc87ab0c56202c897823f06ed030e877863d0e36030c9bc84251102035c1b385e6822b041c1db805f02c60bcc17780a7041206b408a40a782c6071407c82f3020e050c07583b703360504212888108d643bc890911d223e04ec1b68049225605cc0bf8ff3014e3aa20cdc107039a0edc1118659224904562228209022a0b320b1c107076e43bc0018143020e0edc0cd81af02c652847179079004e074c9b28fbf19fe1ea43e79171290d06be93d91bb02c5066e08383b70a72037c06b4163a14e0d4ca0d86a6820f03ac1db8163033606bc00181d71a564d940108107018a0e4484a8feb1e1a0df4156831083af0edc0b1819b035e075a0f0caed073e29a20d2c731034a28b20ebd0571f5906be71791bb29da49ec0da419b82c6066a0d6c2ef237245f45f38ec70e0a1c340d2c2230ea1066ea0d8fad06b6425415f81af1e19058e0a183b7069e058c17780030656506c0cd86f529da490c9b9960302e229e40d0cf9104fa39f20cdc1630286000c195941b05ee0d3c0e6819b2372226c386833f059a0e9c5b28b6b16c20094975419b82c6050c001832b28360bbc179834f039a2a940cd833f067608240f083a70e1a0bcc1db86a7058208949a281c5114a15ec7e6419b874e2dba0b1c14302c60cac0014163869a0d3c1db815f0dea53b471783ab15da50446958fa082bf0e9c1d583108287506c0a1415da9420bbca784143876e3d8c6cf8f3081af035c7df4141a1de449439f912e822f0e4418e9364822b3a2437640dfa8ae0a649b240d786a6429a06ad0fd21124582061c63d0ead029605b8297147e2da42118080805310b46a6400380063ed4014805f20660684052405f8052000c7da805f1e2603240d181ef1d49017e12980031f6a3fb40d39119028600a475280d5047100a60148f1300063ed41ea81a304a63fb2014c05f01ae444c06191190b0e4444014840b04e100a606b911300be030c88c85872222445c00188b31f6a05047b0813100660114b968465287600a4acd83c50efe568488740c381ae444c145805f01ae1274887849122224b8c88b817301be035c88980031f6a14440a08f61026200cc0228fed02fe3a9408a80c300fe109c08b911b018a008c014877f105a088413a83fe8187045402f80d7222605047b080031f6a00a4019808702ba0f14061415d806657dcad441178546000c7da81411ec203cc0988033008a109c88d82eb218e0b0c15f80291baa442208ac0d702825cb202fc0d72226045c88781411ec2445c0018fb5022a40cc0c78fed07aa06648848c81025e057402f83810cb1045688b8115022e443c06b911302823d8488b972d00063ed40af859b0cb200a402f415f8006084c7da411781ae444c0a08117222e5cb4acd844b08ca444420a947701ae444c0018fb502823d8409880330f66217cafb8c7b0a6a0db4875411781ae444c0018fb50a22443c0a0972d0a42045c143800e822f035c88980031f6a144488781412e5a222cacd40d781b2045c81980d70b0a000c7da81411ec204c4019804507aa)) (q (ReplayFast.packedGroup 6 0x2b42159c75b0b02128a158c577004a2e4c28f88d90b021e0c8af919b0ad612d453e42ad8e4a1494371405182fa05bc2b1404f808a04d47ae401f803e013c2c48050854f005c5d140498092011428d429d8d7a13d214cc5770aea323a149c4e90635077e14a96f302d215540ef428b8d62590408b828798d209960e2826504a900ae399802a84eb03ec5444271892a233c5c9426d8cb238fa130cabd15323354559425b8d6658fa12ac42b01da019201fc03f0621048e09187fb1269094e35582e284831c9ca624239829a020211ac80506ed08ce147824708be285423785c10dbe11a48104105a8ae04a40828186800f001ca1e404f809e4072117d3650785085e0e880171581051622186d4827341b483f873f210501c65eb8bfd042e05142c2807117f225dc4bd851f09d203ec5fd853b0e4a391c11781d11c8a45cca6288d511b2212443983230f064bec2828745233616442078139047e137a117c7250a3e146408b84af0c0e466c4648740842f15dc0a2cbed0aa22ff2038c14517da2ff4038930f15ee2f5c0128577042e458c1d78525177208bc5fd407197fa00945fe821707620ebc57b8bb900e208be9e5822e80e32ff410b83b115ee026c09782df03a20ebc5dc876d0ede05145f6875b17f616045eb8be30a4a01c40ad8bc91ff21a9437280f7045f1a24ba38b54842f05145f68bfd0d8649ec5fb821717f6191430791650a4a2f5a10bd39917f905162a98bfc80f308cc03c80190abe08bc00c8233028a409c18a839500f2157c3af8c3b093e085c7ba407780fe01dc8a080648467051478b8079062a0cfc0a68540828b1bd408d86f5062a018c181807927ae006407b8145072a4cc403981770b6a08be6098c3a828b15340a240b984a209b200cc315067e006426b84d10172044e08d806481730c54089817d052900660308019062a138426b84cd09a202e400486f500c605bc0a5839500ca092463740b98ade02d2030c3af00a9006618a833f062a05340308019089e0c540a680610172450463740b9862a0e540b7811280c32b142354019862a018498e825f0031018611a806104664eda030c14d085209ac1c6822f0152018426d80b9031108d69d6823382de01e2117c14d0a79089622686ea844739c41968e8c842f1acc22e421384b60a74335823284173264834832f21d1017e7a78f4b05523afa00ac01504be017c1058171099d082e00a825f039a05c40bf839306aa0ebc61d8aaf22cd017e803801504be017c0b8839483973f3c859835321f5017e0e68705002a0c543868171248655141d98751007a03945cb824920a5005612f8edf002a01d402f83c30b4a15ba02fc20b002a156c12f8297199e00540a7820b068a5db4639805f03923eba02fc055002a017c0e581c904be5db476f8fdb1c2612a41ca41cb841600540e6855a80eb05a41aa40158396017c12f976d1dbe085c109801504161c7403a4217852e097ca3d91b7072a417412496ca8427017c12f8edf199e0a5c763839502de05cc37a83ef2e61072e02f8757052e0924215825f2eda3b7c1e181cb1f65083e0bb80b484170f0c02f95c902de46da101c23b0462421a0f7cb9117d60dac665405f84be017c386918517ce0e54bb68edf1e6e31cc1e194e1039a12a47f884ac821b3db47e990ff13f642da02fc25f2eda333c14b8c73021a0d14189864500be084ca2b81ef22d63f540d3900083df4e9c109410d842607bc107405f84be5db46398ccf052e1d7c3038203062617f41a281dd01ee46dc2e1810d07a6017a101c21303de097cbb68ccf0416080c107d1b7023605dc0b793e50a25082e0f7825f2eda0a5c6678edf04260c841a283c300aa05bc1d6947b08ce082c03f817d039a192c7d9820f1a2a0b22109c25f2eda333c14b8c730dea0d14189864507860544109936500063f540979101217227ec7b74213852e333c639825f2eda1bd41a28313078607bc10181cd0006030c0b983551aba293a107c08b1b364f5467541ef98e60ebc0f742038406401203ac209031a515cb43807526623d9a104c1690add07beb9c935483333f448288b99033232048954073829a01cc216830108d60c0c440834083db026c85740c7818e16d20f4d3a10741075e81a8eab1f6d073e06d80d31d6106be0e684ef0b6106b639b85c2834b0e742ba815b235a239443788d92eb9066e39a857715f5058e2b389a682c3168c2d380c682bb1cc444441479a46304a0a1c39b00050476359809881f701e42528079039e010c3ab8f171b5101e61e180438086026c8bb4043860200241818673008601e415984a2819303cc4cb407980f200241818301008619cc06480fb08de15bc02a82e51c2d03ee07d807900120c0c180804305fa0bdc08e807308fa3a0c336875708ee45ec44084250ade25f43838227041e384c0f4825500aa0e5470b411d819201e400483030602010c17e82f700fa15bc02a8e1702d251ec0c18355044250c47bf855525ae4234b27410187460152064c30105fa0bdc08095df10ea0322080c0fb00f200241818301008605dc2b780551c2e0d54a2b867302021b7405f8ef0820321d423b811d02020e5207dc079060203ec08d817700aa032423e8e1708ee4eda07dc30105fa03ea06bc0b701ad02fe25080be805700ac2e7414184820d9a08bc6b10671015602a83ba820f) (q (ReplayFast.packedGroup 6 0x13cc082c39f059901060208054809f08c4027404184ea006c1da8003025e09bc3618d99020a2b0c1cf82cd062a2b146b68b98803701041ce8041003604ac451800f074a031c1d4857704e22fa42c091068083018400d8bbf0286235c35e91e502be125c0db87350081050e346876080372bf40a183110036031a0a1cafd074e0ccc57e412b81360ebc09782df04b60c42063c12b184a096c0958c25018e050c166425b873a000a095c061195d031e55a825b0256031a143c1eb09cd04ae08586890b0a1d8446b883902560a1c25782ab19420abc10893a32dde457459181eb184a48f41ec975f04e2323a155d35f040a540414b42878d121d8446b883905560a1c65082a126be081410883d9143a0a5a143c28704220abe1f084e708a607acb864287816e48e4b77801303d60a1a155c4b504221a9405b96ef05425c540f58ca1050f0f6491e412b82161a243b088d711060b641778b230d56482436896450c0e12bc10888930d4a02dc6509715055e17ec657884b194d031e0858689050e0b641778b230d5604ac178800f018e042a143d325001d031e0638025195d096e12d82871569096e55a82fd04b50a1e14382ab19410a1e17e828711250aae257930d11ae20e415584cd04210aae1f084e708a607ac8184275801204ba128c12506d63eb2071c0e305a900460088c18844b010cac8401185562ec413a8c0f044a305c008857f296a228c50984d30d361a7c60281b707460c446088a8d0176094415a42ab982a09d42a98c0e84eb089460b821104ea303415582b118290aae1128c17042209d460688c10c0e045c5d88a8d1c4a4ce48b942758b02089460b82110a4a15dc2c29320844b089407d8c14844b08946078653181a09645c9821117621d242764225a4563062099c6591a69026604c8003044a04cc560839d073e0aac6198b9119921d7c9db92430cde19dc59682df025e366433488a9225104ce112809904ea46dc921803d28f64c749668c670e1a0f0c34a876111ae220c59682d905fa332435592092c8a181c65c81932b023dec0994275800630cc1cd8b9118d233241e182d905de2cb435592090c0e224c66086090c2e33146658733198d0896001809902f209d41128cc905562b0473592c9115a0bf46198c6f03d60e6c3038b91193e081466042ab873a0e7c6198079172109d604c84ee844b000c5c988cf233e05dc0a9856f04ea0aac560839d04490aae5f593a3165a2254112c6f5186502660bf817302fa07340e48009000604bc1128cc90ade0264560839d05be30cc9218b2c8133000c13a9239274645743528f0b18e619fc6868b2d01320ed4155427597220e6c1cf8c33007a2b02112c009038a07240e6817f037a0894257827519821a6c27c8d3284eb32e498688d90f0635742c94225825e000c81386eb2eda181c27c8ac11d9e3302105c57519b903ae0e481cd01d5068e7ff8fd303463ca2075c05502fa05bc075806b282a07966ae858322cd06be00484a51c2623da075c0090746052c07583b1035e079407d913683cb00940be817b18d6022c0f280a908f107960128fdb1c42318c6368b1503ca30520d7c0eb02fa0cda075c16f02fa06bc29d8da9088610b407541af876a0a8c0b7817b001235742c1812f000643fc7ff8eb904f6021c3f541ab844a44da0cec2971c4224c4553419b98d6083a0c2c14d08d5058e1548f2681bb00242cc408981a64ae2038ca17033a06a4a2b8183030e551406e93d3077e50c415d85be80973ff48b381ab1e4d006e361804b004a0fac61d80710a42006c59585791c1a2c5c2bf856d22cd01c60928fcd28ba515c4c789f9025a13bc06381852e624c7401095b88097012c5a48bd5165a2cbc2bc8a1a80971cb42748c3b0a76147c5c98e4716922354191884915da25147874037859a058c0ed893b127e2d3c392819b05a600dc47f92c1118a235446c884910e61e0c97d8bf307ba082a01bc163059a076c5a7819b006e0b4c044804b0eb61a740d7807104ea5d7453b82fd016e22f4455427582c60b340ed8b4f03360b4c392893f1276235446c884910e61e0c97d87ef17e6104c105c23f0a124cda0d7c5210e4a1a3c37894c516ae181c2e28e9503c6560201bc2cd02c6076c0cd82d30112012c3588b4f09d21c9437e873516ae16e437880710d365a6cb9f886b11aa5d743b292c114ee0dfc5a680372a222d8a0cdc04b059a02242bf84d3035d012e0b182cd0112076c5ac8b4f03362d4c49f893b0afe1af4a5a804b16ad066e2908b93188e23545ab86bd0335058e1668b4b16c2058c5b5820b07d60b4a105c16316d60b34044802516c214845a5945d04cd058e5b0820b16ca058c2bc889d16c5058e166820b16ca2d2c5b081252dee21443c082cd01124c5c9608b6302c62d7a105cb4b16c20b3429080890b0a08742bb853b10a24c5c4198b62811302245b741ed84160e2a0b1c163097d027654581ed1506073413a8a8709de027213ac1ed0aa62a0a00dc169003507b65458a7f03da2a1c13a8a8105622a2435e8b93119e48dc6f5815b20e629ea158c5770e4a14942a18b9284eb29fc0f682b1150d07b61598a8103da09d2159ca7f0ae6499453e8a7f04ea1ad446041ed94fe149439287390d86161447688f1056629f496088d511b2160443987830e8a15dc2c78591096206fc176853b03da) (ReplayFast.packedGroup 6 0x1e41618efd032e3e444c7814680f3047c82d80c11a0e015c04d83b5029e0c0c0ce8efd03e6002403c80430182015c00194571e8a0cac16681472ada41fc15a8658828f051c77e419d8d86011c6df8c81011a1b640628fe51d1a41ec010818f00623e44a1a91a920fd053e6cc814f1dfa038464080c51fca00840c781291f21053e0cb8f91119a051e0c88fe4823f0af4717811f28f6320477e8027032e04b47c8411f857a053a02bc0c10006026c004826f05f20bbc17e819d06f2097c02b85df039e076409f80cb03ca051c71782ab004e07dc7a2832b03d239dc079881d1032225c7c8879b0f7e46a4094819f038641fc03e81790b0a163408f41478006051c1958f4503ef515c0f9c1971f21051e82d8d07019604fc12f837904de000c1d088971036207440c88070f361efc1b8819f0322070c1a98fe50b0a3e44466956d02f2051a0f2c003006a0ca411b83a11036201c3e68e2306ee06ac0fb9421080a1ce430c81d30b8e193c96690b883b3000c77e83290742206c3e681ab2842074c9668f00839f000c80583290742206c3e681ab2842074c966901480af067412f837905f60bbc13780c10006026c0048c81018a02341ca82ab0106341c0e7805703b20ca41d081831036515c40387cd06e250844ff80d11d25076680580d11d19073e0d6900b1fca063c4fc8f90835b0ca41d0881b103a1f343cd942101463a4a0d5c329046e07ca0cfcefd197e3a320cec2ef029f026c1da40c181823a74004902d011a3c340c88feb01823a740bc90fc818337dc004902d018206740a793791ab243f42488f0d03223fac242848f033e0e3446685c11c6e13f20cfc0091ab2053c81690fd1bee124478681911fd6155c247819d09c61b7c71b88cc829f40b487f8463033e053a060c009018206767d6902d15e2063c6408fea8183000c004902d01a206ac0e187bf254e067413e906d04de1ef43d0809b28ae030437a9603004e04b2060c3b509ee0a8c0608f0c835720d4a2b8ed0833b54f40518feb010a053e6408f0c8277429479e410d8d0219dc337846906e503ae1338ef681cb58e406240d98e4a1cb45e7409f88c23dfa036d02d209a416482a405f84163322020c055039203ac0e6800900da00a48038041000a1d6c01283b101f61cc404580d90ede039403f842d0852107c15891e7013e3a0c6768ca500be4d4c21c87d7094e13d4aa2802f1262098202fc08b194a0ec4086818b2a8a11cc098805f171a20845b5413186222c849558b2880bf430c02f832b1e12424415490ba821b16042b740e5839a36a206cd00723ae0012054d00706c600168038029039a00140bf88c701ca3a0cab581e4800b073406c8009025e401c39c802901d602a46d48405085a10947b2800521ea44047f58e9d047a1b2c00e4005825e073c11d80d3065604ec1bb880510121e948ed80052a9d034e0978f331dde0074738409f8762479c1134029839a14ec39c80291a5607340a78171039203ac0048e03025e0364086814101a609ec04f8c730a1e04c47988fad1a260caca218234826331cc79b812f01b205040188e03008a06746fb8f5b212a04c470d8f0d26620a8c2978de92e2632ac7ed910105d643d20cec27b01a63d5c1738f4d1c360d4c761837526622024151835882833a4c7388e7d13f63a7204fc0eb039201040e680d900da34ac0b9809e821b073406c800901d607240208d2b02e605c403682971262027e04b80f5024a3f4204bca8f073629ba014cd2b02e607340a7817100da072407580090052401c02088c7015236a444081ab084a00ec0a0829701b238840ce80f508360842036c1c9039a0eb41d780f7012e027c011947b018a05cc0369166813f231c1104097839a0eb40e4809f2662031404b83950a760ac46d4409f839a0ebc07b941b01d6002403681ad021a0362036d41b075e03ac0e6858303b205a414a84430a7636a40bf947b22f6027c158806c835b42f47a88fa3218a421c101832b1bfd03de2b880751ab901060a782811d69006600c80790012409c9db816f0de9006e0b4801b236e0104166401b82d22b745ea800f018e0a34642924300820d540ec801b18120b34085821d01ee0c540d688510ffe211c1ab931519cd01065ea8c3b18120aec56e85cb0082042a15dd18d11aa214c10e80c6856b4ac41c089d4841f05bc10742b38eae0f0c31a8633038a0724032415d8c520572158cec7085a384a155c2bd23b251ec1da41a79fa2459c0d38ffc852753d46424275830611b40c342679e46163479041b98b6e0a4a0a1c6b9117504ae60092c0820713ac2ba8816809b040c16c915d1726233c91b81430256319464288af075e003c8c1857502a60132095c06102060b640a193250255064e0e686ef032608bc16a412b801e1994095414397aa499c00783af18120fac657412ba6b6332a082c1250aee06e2081c01b14ce0414782812b15362b744578102825709c400781cd04ce2b72082c01b14ce041454d86470d1202743b187ad15360c3c06384e907d6131c0078ad50afa493a082cbd502070274007804187d6031a00dc01b00820b7c5a44041803609bc361812f1b32002402a83b50ebe0104aa28c8101c2031413583950e0a1c3418a810303050106361826f025e000c0048d9900823bc477081048083006c020805500060ed40b2816902ee)))) (q (q (ReplayFast.packedGroup 6 0x384182803500ae1a6c08e405781c2002490c88d11c2a0c8480a802303a641f41b84035846200d44689014809f002400080c1009e08c4a509014809f002474280311a92013c8258ef7010a011400080c10006032479e805720aa018c204840f2092410c1e5944a80c700c43c49571254e0c84acb8d532085015e004904b1d0a3bdc0428d49006200040608607082e39048ef95710f32260c19095b72b2e01ccb01844b20862b0c1f4404f808a000412380c10006002407795df060a415411f80c91e7a01cc82689830832477a005c05300120304876800100060a8c17a82f7075a0b1415c82bd0586015c031800b002e3a1480a8ef701ea08c419083711d7a200a005cd4921da065c73680a71e0200c407a8231064235ec1b8804f10061f4c0058489043e0fd478e40639a92177c8768f8d1dae39f46b28fa1006208c46bd84dd00ba16142ce81c31f9a1f043e189072aca3f147e184830796177202ec4051aca12242728fc508b6101c7e140578012014c16182bd05ea0a8c06090ed0002091c02b8ed71cfa3e847e4823109ba016e2028415082e103c0328fcd00b23f0c0a685db19c1015e0048053058635242ef82bd075a0bdc17a82a3018243b400082470006015c00b8e85202a3bdc07a80310f4608c41908cff2ae23cf4202811280af177c0cb8e6d014e3c047908031011603d411883212ae212ec1c24053811a014c0bc80090331014e0048ef08087577c1194035847e08c482a90150c4e294200bce8f13fd000606080030136002402b80171b4e402c19482370086016c02e80011d0a018c79e803500f23e34079947913fe090c15e8e2f03c6089c0cf8a1500461abc825809f081e410a01ac009002e026c06080570086016c02e80011d0a014c001900b065200d46d3904d00da1054208840b2096410c824810d079651cc24140798182002400b80630136015c021805b00ba000474280e7080a369c0a4956d01f201940a3824b2096105c82a40638012005c04d80c100ae010c02d805d00023a140318175011a2ba477840638012005c04d80c100ae010c02d805d00023a14073840500c60c5c966945713fe01e408d824b00c90006805823700060ca413e8001100a0ddc39c81cf06f21eb2021c009002e010c031833b062e4b3403e945713fd01f600480170086018c18b92cd202a011c38b833b2d3a0304805823700060ca401a8057013a046c13e8e8501ce01e4125821b12860284032904b1bf210b477b904d019e2a4a03cc0170012000c031833b20160c5c9669015293e030411b832901364154663807906e2515c8764079900620143e987cb03aa3022021c0c10006002400b900b0652015c04d8a790086000c0048017201609f474280c10652369c02b809b011a3bdc067904b22fa0eb40a7819f13fe02f456f40438012005c805800304fa3a140608237011a177c828817903023f8414d8f3c802f015c0608003013601e401a8329046e0654041807d02a63204021816914f2177c13f80171cc6434c39c936703dd005e02b8083002e010e04d8092802f01e4001827f04fa01f405780c10652020c0ca8237027e015c04d83ad02d2010c39c8b5d01721c9c71781ef03a6047c0e187bf0f96005c0fa411f8a6215d43b094c511b2105c3c640438136045464080c1027e000c00482cd06ee010c4028d990f4a04a409d803919fe05e47e840b98182000c03c8329010601f40b4809b075a320402b83a300120b6439c81e103de02e45d4811f033a061c153419d8006026c0f082d908422eb20c3c627131e016208fc6070c3a18645d68ba31a061bf4add40b98c2a02e203ec09b055601f2057c0790012515c057807d02ee0662057d4570182000c194809b00120af471782ab076a074c640817506f200e413e83a1152e06aa041c063062a026cba983b50676065403c80c100060024161808301f2515c0ba84050bbe08dc01a813f0f12000401c4093a2fa000a03ec00300ae026c03e83ad22fa020e161800921e20cea03ec09b076a239c0ce800900fa43c40c1407d80fa030400180790652067404d83b50ebe08dc09f805700123dfc14680931dca3bc4a2b814f030e3ccc7fb856d08e2020c7fa80f10eaa54ba049c19d00123bc404d83b50182000c03c832900fa015c7bf819d0ebe0024a2b814f030e15b49bc81a11735020e04d8009025246a46cc80430b061f8203ec0c100f2026c1da8379032a0024041811f0126039c03e40938012030403c819501360ed41bc8083023e09ac1ca870d0e0a00840ce8ef10ebe030400180790652015c004814f025246a47c28ff90abe1964166407d818201e4004819501360ed41bc8083023e02bc049826b072a1c14010819d0bbe1d7c02b8ef1029e04a48d4807d1b321b5cadd96050bf2398c0d0c19101d5047e0018183035a515c13e811e833b026c1da8379032a030400180790012038404680c5010606b413e8e7f0306063ca2b81a0832b03440ce8c81011a0e2473f8491032a3ae20cfc45f0486078c2e08a14833b00246a480571f72032c693809b011e053c77881790331053e1d6845f28ae051c1c688cd0b8236620a3c00904ea061c23781611586519a047c45f1a4e0ed470b82c505721ddc3ba8021011e3bc47729457025206540c38e371e51047e73e818f1cfd00063e592a7065209f400080a280f3) (q (ReplayFast.packedGroup 6 0x1c627404f8c42017a003c0270216001c0198cc929a206f401c4047804e00cc2c28047009e017c6648053175a0c249f44053804e00ccae48111195a014610e93dd1e1d013e0038047989e009e013810b0ca6009c085939901160ebc1d191b9006604c402382570206462c6468b8d1222049417f8d60808f00cc611894b185e147c10e8851242e211c9378f0f0cbe0444056830727124e52013c0270066011c2b4894a808f009c04580330b0a196439381db136a26c4611821d024a2144429884f0a7e1e0443c88bf037e07043b291730b1e4cb43f78d351c82206c1d04027811600cc2c286590e720ebc29d91f510b2448c2b889f70756009c5908c8d27ae0b3c5c140278066161432c8739075e14ec8fa885922460eac2b889f7043a04944288fcb262e009c594404580ee09543eb404382de00e2019c02f006500e600b83c2806700cc66e80358ca630ea019ccb5006630e464b92ab17e100ce61d82b719b900c6ae5805120dd00be992800127e1009e4fc898f072d008e0018021987651841ce857a802f000402a400d87a2543c108400b8dea0ed2003c29502d221641aa4001800e00041a388e28003002400380010016026ca2b83b50dea0034a3d8e35030500364c780068017002c2ef8001000e3a3c060800300120bbca2b8017042a00346d38dd11a7a392c06582310045005e0a491a91dc2005a006c00728ae002c004800d1e7a06444c78f32801b002400394570182002c17b82ef058a0ae40068001048e00bc7478021209a06444c78ff88043000c1959457042a177c01080230462263c98540238656008c29685270a2d008e01980b125690086019806d0bb6396a006d4570196033c6a4904b0eea14ac01089d502520584691400b8002001c12380c10006026c0048ef70016008c1d69457005e3b0c19593791e4600346a4808f1f71008e0608001000e002477b800b1a4e091c001809b0046515c1da802f1d861bd41959603001a009c8d48f22804735240218fb8802f009cb01400d8066177c82c8f2b0bb628ba005c0c100123bdc09f85df000e0004123800304de0bbc17d828f1a9239b4a508f010462002c78e8e4f1e46515c761832b1b96510c29682348017030400082ef29423c04118828f1cda00246a482fd04de3bdc09f800300163b0c1959443100a177c6e58377081a101c39c8f2b0fa23c6a005d457000f000412380c100060024005826f05de0bec1478291004604640068197002e02fc0038d4900720164a50823f006201148768959014e032409d80351e3a011c7918419212d011e0a68880806b00c457387d90f32258200bcd27190235a2003c023001a065c004800b05f60bbc08c800105220a3c13780c121da000c05f8d49007252844ac80a70462032409d8047009e3c8c78e8231006201142058511053e388c003400d8012002c17d82ef0232008c0008291051e09bc06090ed048e000c6d380171d0a02fc0188d491dee0214051879910461e9c3d98cff1e7a00d482a8047209a014c093800d009e4124205890707fa08c42f58a512029014e6d3933d009f126c1fb4047885a08e201ac045047e3904899904b030a4132011c0091f1a0004005828f1cfa03440188d6505120a4417e82fb05de09bc06090ed0006026c08c80bf0bbe3b5c04280a30f321e74953881f0f7e070c2c2802303ba3e841188e23080a02041da83791cee3cc40a680ab091e0172011c00301820024000800b0522359417d82ef023202fc778828f1cfa09bc7c680d11dae021405187990f4e011c01a8023005a1104374404781e203fcaa78f308047002406090ed1f1a0004005828f1cfa034413782911aca0bec1778119017e3b5c04280a3254e1efc0e1879d103e1e642ef80310006026c0118e23080a02041da83791cee3cc40a6848f015500d600480c121da3e34000800b051e39f4068826f0522359417d82ef023202fc76b808501464a9c3df81c30b0a3bc404d83b502d6160a011c23f04623f542fb8fa080170004123800b006a359401180c1006a013c7d08231008e00247c680531cfa034401890ed1dae015c3c492b5254e56dc22585851de235ec7ba8fd080af002c04d83b500123bc46bd80351f1a014c73e80d1001603048768001048e0e3403992a70f7e070c02b8f2d00b612ec181806280af03bc02b407380123bc41c680351dae014c73e800b000256dc02b80091af603bc1818f2d0966018e42c8fd080af35ec6b28247060a016c7e484850b81008e0708305018a047401190dc809f000400594a0806b002c00094a1018200d4118800912b2030401a8231001608fc85c8001048e002407083052bda015a01ac03500120304000806311a2013c1a9818f12b232047f3404f80120304876800100c648641908371101638540118445006a01140058053048e065c03c8305018a01cc0278d4900723c8c36f8031038e3cb203cc00901c208b47784063806a002c00480c10002091c00180631b322b0c6b680790192065c778822d027501e61a994a112b1018e005800901820004181869b009e0d4ca5080579ba204744ac404f806a011400580530012030487680030192013c6a48057070a065c01c813b006201ccab88f2301d61064aef805880af000c1cf809c809f0c0c640818f1b02047201ac00b00a6002406090ed0002091c6d38017009e) (ReplayFast.packedGroup 6 0x1d402a83ad00c2002c00e80150032000400f817328f640dc0bf8a4f000e0464014c5750131007e02a8001025e0eb4030800b2942007400a80190006012c6958171028209ec0618a78803b018400e81cd02d2160a00ec05500020eb400e94a11c0607140e481cd28f6005400c8061003e00a402180070056081c03f80bf011d001e003810d00be0832021c003039a00040be817f0016081c106807f0086017c0864043825e02fc55d8ebb01a621a4783402980aa0eb400a8019003a07240e281cd003e0004097947b0106010c015820700fe151461d802901a900ae02a81c9062a037c37a804d02fa048200fd47b206e209c18a8045276d007600a805511ce07140e683ad28f6007c0dd800100c2581c61d802b00ba05f40bf812f2032000c556801d0a520b3200ec093003a3fac1948fe480bb239c00c812f000643f48408277065229e2015c01500aa073461d81c5003e581c0008061025e010c014806b0b0500a60be817f0a522ab200fd41b008201544738015003200041d68061003e00a40978003008604e413b809d14f20dac1978f491eb630840a582728053015c07681c500ba019200fc05528f600041d6824d0452007c0508057072a1c34244809e803f506c020805511ce005400c800100c204bc0018043027209dc04e8a7904a22ada00ac055002a0184002c0050ead005600a801f0056072402a81cd00c201040148ec70099012e0c5802daa8a012a014c3b92836068a00ac01f005607240e28055000200541aa81cd28f60eb4030817d02fe002c09790370ade00a438d863f0d420c7a015c01f0226015400f947b005a0104763839504be0eb4015923518420184a0d81bb000204bc03482df1e6a02740928ab680d3000c03081e0805b00ac00f806b02fa5722015c1cd00c2160a014c5e1042d007e0e68055003e00a43ab401f812a01541d68061022a0594016802b045201a40b7800b02e205a41c680010ebe047c2c1809500aa0eb4030816f001640dc0b881731a56000405380a9003d029e4d681cb013902560b7809504d201541d6800100520acc494409580aa0eb40e994e11a561ce400081dd02e605c40978095014e3a6c78490911c3643a204ace79012a3ec2053c23b026a029c7a582e72139029e0b1835e812b3b4c70d8f9e8127088c74e408f9dba015a045c025020501f65f480c709162f3a03dc5d3176501e63928cd480e7154c007829900e6031c030807b00f101ce2a98073001d01ee0ad828480f30fac5df4073818e0fac5f4406d80fa01e4032405980da0734036857d002e493c058807303fa031403d805901dd01b62c0847301d601b40458c3b131e023c1d8817301c6127a047c75b22da005c385855d0d02034408580aa80db03ec29d4063802e043a026c3ad01c9010e1d6804c803f15c4ae581b28037007c2ab901a803300648db96b902ca010c279401980c2006c00c806d2582235c467867d246e023c12f80a703d6005c03181510ebe30ec06480950126054cb858d251a89023e12f80190195006e00d806d803203fa00dc03d00322de4642801b18ce31c45e8806d10a23894108406d807a097c053806302a21d7c3c0930d18f207ec049401b8ebe2f54b79926703be0c1c1d1808f01e62f4458c806d0e4e0dac63f8bf30432599a00cc03d00c204a400d801917aa05a41aa85711726235446c88730f0604c40998bd0826330ec03084b5067a163a00cc03d0252018400d813118ce4b040308beb11aa4ab443996191982006459683ab07ae3242098c13102a600f4a7a8b93119e48dc6f582108263460c000924300c205440c9822f0b06005416a401b80c2006c665829302a6460c9218001009a04ba094c061007a04c45ea812916f104c6030803d06f209bc00183a1103a1e6c080813f027604c209fc2cd00c205a41aa8571172630ec46c83490f0619642c7413b8d122e4c46b88cf107248dc5c88b7906922e6c219800108aa349466b812e826300f48c18209225504a60308b911c1a2e1a093c27704f626b449e81b11ce5047e63982971bbe545208ecb9b159632dc66941198eb204ba08bcb93268e3c3a00cc6a309b1001e00c8006822706bc003410f8516001a086cd33000d042e0a2800682071b0c0f840ffa476001a07dc0fb000d03e608b800681e7135400340f18782001a04ac095000d03be255800681d742bc00340e7844a001a070c339000d03467bc8006819f428c00340cb8fce001a064c7b9000d031678b8006818358fc00340bf8d863eca05ec6c31fb502e625280068163288c00340af8d862912056d7a1000d02aea018006814f469400340a198de001a04fc6ff000d026e3618c368127111c003408f8bfe001a046d641000d022eb058006810b1b0ca8040478d86011a041c38f000d01f6318800680f318bc00340778d66001a039c6b1000d01b6357800680c71a7c003405f8d36001a02ec4d1000d016e361864480b3134c00340578dd6001a029c16f033501463458252809f1d6c14e404782c2519a019c13f05d9009e27d82a4800f011c0138007009e0bfc656815702aa0c845298033180e244409280511332351c088810f008235da027c007004e00cc6038cad043a24444288661101e09e2023c027000e2eb41bc8167004e001c185839b0ece21446568033043a022a003c08b00661614013804f008e))) (q (ReplayFast.packedGroup 6 0xed2022c013184d010e0098b248083004c5c3403f802627ca01dc01313dd00de0098c50806b004c2c1403380262f7a018c013178100a600989c0804f004c4de402580263242011c013156d00860098c44803f004c651401580262cf2002c013000a00ac61e40058026005465c8013004613ac002830f111e1cb464d40158026008400f802d002a1a940078c3b000a00943038287204900961418004802b00a400980270ad600541bc8aa5003e0bfc0168005004a30ec2e3803103d6282c19d9025076a083ca5481d6806348f40024029803e00b461d88a905ae00c2013c013005a007c61d88a905ae00c405a401f800a007c012c3d907c25d7c007401f802600142e380250ad65d7c9ac80b70992007c1e780b519c60372012c00f000a005400192c1073623545be81b916a5008678a801598760084146800f000a0f8400a802519c6239a012c013000a0f842e3811c802b01540008015051a003c00283e1003a171cb79870d0e0a0544b5c8169005a04b42d6874f052e52a4aa28ecc8043004c61e4005987600140108013004a2fd45cd830919361cb40148cb909e2009c66a8c3c804f004c5fa801d004d00a6009875d19362fd45cd8309004a110c2748263004f2cd40a184c719b10096009802900462e6c565839f004a040400e8b35231a235c96d91e500de5adc0f5965719b100960098b9b159600a461e80252946483c285402580262a92011c01317e9001600280218026334a002c01b002e004c002812f00261d6400e8fa8803708144498201067618f408d8065010202ca00cd2972581004e009802f003203ec61d40198032006c009802f00b2005c041856f01f614ec0309161225615ec01083a70cb201f200dc0130159006600980170106003c34a805901f60184017856f0a760e8c1d88019006e45842bd88dd211d0066009802f00b2005c041856f01f614ec03080190046458200cc0630027000c03080130032009412c801b007245b4385859f069601cc32c9162803700640e6808a803301542a9876f0eda0ec40008581002601843ad802504b201cc61d812f0cb2006482791550c0e1b2425a800f08724584013803304ee09ec83f801b1d6500ce120809c804f0a84b77809b00b50066012801305fe09642c080730cb20004248971f22c215bc236817d02e62ab2009c0130076010400c86bd0b021594a7b841d008d00660208033002600ec01f8027001e1a2c030802f00321af42c0856529ee00d41f980fd083a00dc5c980810736235c14b831124fe220ca5086ab0d9a181cb4581b70c1e15845df40418066004c01d803f2a8a02ec013800f0d16018401780190eb6110c35e858126262e4c61d803711ae0e6c8f2888306221aac09586d10c0e0b6414b94a12d1606dc2ac860f1bbe2efc127815f242900fe1d882ef042605fc0bc858100e100ee19b8012804f1d6c21e856b0d7a160401340138066004c03991b9007600fc1cd804104e22b8c9558ade80832d441f58b7a807f018401f8c1b07d62ed201fd399000204bc03091b906220b8435e93130ae21cc4012826f0eb600fc4cf899b16c22ecc5c988d7119e236441c92370f06003405b84f5052e097427589bf036e0574a77400d8d12003c00684b5166627740ac8593191206fc044403fa62615c403092651726003c46780b7246e543c0a983eb00f65bf408b403b802601cc9cc80012372154c0128061007630746148b6506222edc27889bf056606da01dc39b16fa2e249558b528027154c01982d300260e6c39c8061006d004e35e868900c200ec020876111ae235446788d91072220c42492370f060ab4030803b0aa61a24137899f1336004c007800d096a00fc59989dd010e164c3558051014604ac3cc861f058d004e01d87390af6163c13684af07b2004a020c0610076306c2928b93188e23542cb81b6807715dc2ba8c1a806b4e64989800118e500ce030803301ea0fac030855307e100ce04b839f073a2d82016c0410071007e01d8da90ab5004e05b8013009d004696088cf233e235c4418839096a1a241d3972923da0e0c32e86632c8a04ac22a823d0685003e017802b001e31c40088bd107d60842008c01123862f4400f97291551003e0158011005a056c108857909e200d407d80d9001e0694a87886b10a601240198bcf013a230430380f8806715e4015801102b6543c43887bb10d6214c95681a5002e0c3c1d38079020a23d4a00812f1396148c019400f801e01e45e3403583ce30ec8dc825916261dc45ba402d805a3184108803507d62f1201ac02d0022005c07d8c65178a0e9c092972902462a840878b72805b00d400c8059172623643c18499042100ae0038038805301dc073401f802e01dc06080e10172033a002c0170786015405c8004803b0eb402a401b88ea024200cc01b0b020064a6a401b8b02493c02c8581095e00642cf801b0e6230ec012849e803701642c084af0d7a53dc00c8aa30886167c3db83f32e7a32040128035095e12d400d82110d961b1c2bb851f09d222e41f58bca803316044b9400780aa000400380150032007c0b8801d075a5384001812f1a56049c473816f00c229e40b981ec803f005400c801d00c201540038355039a007c014817f075a00b2014c001025e062c2f08a4f00522b2a003c1cd000e05bc00fc17d28ae00740d34007803a) (q (ReplayFast.packedGroup 5 0x20c007800500ee00241888001025e0b6c16e80370052009c960801911aa236425784b110e61e0c02b80f10b22181c03680210a6606dc626932b2dea55c2005c001002e04bc01c8007039207140de8083001e1a54002807700120a8c12d800b001a006425780db0962015c078860700da06dc014872b006e009c01094c5193e14cc5ff400d8aee0112005c25b0072001c018400981f60006015801d00020024025800280130074017800500120444000811700460114b94803280130024016906e800300040178015001a0044009856b0016515c0bb817d236e011c02d81a880170024009856b2b92002c785904700a2001401982ff006a013476040138026014a008c0090002006c00a800f005a007c273828303d6181c812400d800200bc00293a3001e12d417780090036005400f8b9324160aba000c02f000a005413786890012010401d803f005a2e4c46b88cf11b220e444192370f060044022801d007a016402a8043001e000435584b502561b44303823d001a0abc012801f2de61c6cb644011802a00cc01780050d120e6c17480430022013a00ac689005e00143b088d90f0600549d18060802b00b43448049005e00143b088d5109207e44548015095e12d400780b70d4a019c924847a802b1a240048049005e00143b088d71106006c00a8111022d0056004868906764e240f596cb0c0e327c36686ab0029012602e805f0d121d8446a88d910a61e0c0168049007a018600784b50931012602880470a3e0874024910280bf01749d1800f096a4b0446c878309310176017800480b700d40e6802d006a132c2af404fa746003a004c02f001100ae015804700a9002602d803902fa05cc0bf8009000a00b40278aac80b7000c01c805d000a07140e48009025e016c8ac808f097612f4b03916100be05b423c817b2e61017e1248245210242d41f690fc80b7002409781c9038a017402d84c909121244aa58065229a177c793916104560334205805f1ffa0484a2b8f6b053643f202fc009025e05c40b78eb71ed604f4083405d80ba001400784b500b64564074808501fa124405e913d22c2017c5cc88cd1739017e0bd85011ed5017601c8009025e0724002800f096a016c0168035088604248ac8eb722c23f4424880bf015e04dc793840522d208f4083405b80b60014016804f22c5016e002805900b5014e35280b71e1606340e281c900120194a388f3705a1004e0fc88a901ae1a9405b806708fe046c05281ff00ca072402981888017004c005405b8026436a02cc01301ed014e009805280a3004c0da404f80260cf2026c013155d012e009917c8093004c8f740478026) (ReplayFast.packedGroup 2 0x5e000400b800500ee020c0078695007206f40e281c90012000c0038019095e015c078860705060742003c001037a0234257859311c21d82001c001000e005c03b8577001a000c1cd802301c202341328040801300e400380050012096c006400984b600040058039000e07240e281bd002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36657 : (runProg 6 (evenMask 217) (s36657,get4 s36657 0) p36657).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4155 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h42 h46 h62 h63 h64 h78 h91 h92 h94 h96 h103 h106 h107 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u57 (R u42 Z2952 42) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s36657 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3579,(R (R Z7397 u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z903,Z4636,Z903,Z903⟩,⟨(R u103 Z1803 103),(R Z5500 u91 91),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2662,(R Z6546 u94 94),Z2662,Z2662⟩⟩,⟨⟨(R u68 Z174 68),Z3776,(R (R (R Z7563 u46 46) u64 64) u128 128),(R u68 Z174 68)⟩,⟨Z1098,(R Z5094 u91 91),Z1098,Z1098⟩,⟨Z1976,Z5702,Z1976,Z1976⟩,⟨(R u117 Z2751 117),Z6787,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4170,(R (R (R Z7732 u64 64) u92 92) u128 128),(R u65 Z421 65)⟩,⟨(R u96 Z1226 96),Z5223,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u42 Z2151 42),(R Z5990 u94 94),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u121 Z2932 121),(R (R Z6970 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4352 u91 91),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R Z1469 u61 61),(R Z5385 u107 107),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u103 Z2441 103),(R (R Z6292 u64 64) u128 128),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3331,(R Z7192 u94 94),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3613,(R (R Z7434 u92 92) u94 94),(R u65 Z28 65)⟩,⟨(R Z964 u91 91),(R Z4672 u63 63),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1854 68),(R Z5554 u107 107),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2689,(R (R Z6626 u64 64) u128 128),Z2689,Z2689⟩⟩,⟨⟨Z228,Z3809,Z7600,Z228⟩,⟨(R Z1128 u94 94),Z5130,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u103 Z2023 103),(R Z5804 u107 107),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 Z2785 117),(R Z6840 u94 94),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u15 Z500 15),(R Z4220 u107 107),(R (R Z7786 u64 64) u128 128),(R u15 Z500 15)⟩,⟨Z1288,(R Z5281 u107 107),Z1288,Z1288⟩,⟨(R u42 Z2245 42),Z6082,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z2999,(R (R Z7026 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u15 Z715 15),Z4390,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5405,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2489,Z6342,Z2489,Z2489⟩,⟨Z3382,(R (R Z7226 u64 64) u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z88,Z3692,Z7466,Z88⟩,⟨(R u68 Z999 68),Z4700,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5573,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2709,(R Z6674 u46 46),Z2709,Z2709⟩⟩,⟨⟨(R Z304 u39 39),Z3859,(R (R (R Z7642 u64 64) u92 92) u128 128),(R Z304 u39 39)⟩,⟨Z1162,(R Z5171 u63 63),Z1162,Z1162⟩,⟨(R Z2052 u39 39),(R Z5827 u63 63),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z6898,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4256 u91 91),(R (R Z7817 u64 64) u128 128),(R u4 Z564 4)⟩,⟨(R Z1338 u92 92),Z5304,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R (R Z2292 u106 106) u107 107),Z6174,(R (R Z2292 u106 106) u107 107),(R (R Z2292 u106 106) u107 107)⟩,⟨(R (R Z3073 u58 58) u64 64),Z7086,(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4419 u63 63),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R Z5430 u63 63) u91 91),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6402,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3471,(R Z7268 u46 46),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3729,Z7510,(R u4 Z158 4)⟩,⟨(R u117 Z1059 117),Z5065,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1957,Z5680,Z1957,Z1957⟩,⟨(R u53 Z2732 53),Z6716,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z3915 u91 91),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u68 Z366 68)⟩,⟨Z1189,Z5194,Z1189,Z1189⟩,⟨Z2073,(R Z5856 u63 63),Z2073,Z2073⟩,⟨Z2904,(R Z6928 u46 46),Z2904,Z2904⟩⟩,⟨⟨(R u78 Z631 78),(R Z4312 u63 63),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u78 Z631 78)⟩,⟨Z1362,(R Z5331 u107 107),Z1362,Z1362⟩,⟨Z2345,(R (R Z6229 u64 64) u128 128),Z2345,Z2345⟩,⟨(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R (R (R Z7136 u64 64) u94 94) u128 128),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4602 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u42 Z1729 42),(R Z5481 u91 91),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2607,Z6486,Z2607,Z2607⟩,⟨Z3534,(R (R Z7306 u64 64) u128 128),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3585,Z7409,(R u1 Z13 1)⟩,⟨Z913,Z4652,Z913,Z913⟩,⟨(R u4 Z1825 4),(R (R Z5507 u63 63) u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2667,(R Z6558 u94 94),Z2667,Z2667⟩⟩,⟨⟨(R u1 Z181 1),Z3784,Z7576,(R u1 Z181 1)⟩,⟨Z1103,(R Z5099 u91 91),Z1103,Z1103⟩,⟨(R u103 Z2008 103),(R Z5790 u107 107),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u62 (R u53 Z2755 53) 62),Z6800,(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4185 u63 63),(R (R (R Z7740 u64 64) u94 94) u128 128),(R u65 Z428 65)⟩,⟨(R u57 Z1239 57),Z5229,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R u42 Z2162 42) u46 46) u58 58),Z6010,(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R (R u42 Z2162 42) u46 46) u58 58)⟩,⟨(R u121 Z2936 121),(R (R Z6988 u46 46) u92 92),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z4356 u91 91),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R Z1473 u61 61),Z5390,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2461,(R Z6306 u92 92),Z2461,Z2461⟩,⟨Z3351,(R Z7198 u46 46),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3637,(R Z7441 u92 92),(R u65 Z32 65)⟩,⟨(R Z969 u91 91),Z4679,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1862 68),Z5559,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2694,Z6642,Z2694,Z2694⟩⟩,⟨⟨(R Z253 u14 14),Z3828,(R Z7608 u46 46),(R Z253 u14 14)⟩,⟨Z1135,(R Z5137 u63 63),Z1135,Z1135⟩,⟨(R u103 Z2027 103),(R (R Z5810 u63 63) u107 107),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u53 Z2807 53),(R (R Z6855 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4230,(R Z7792 u46 46),(R (R Z540 u79 79) u91 91)⟩,⟨Z1299,Z5288,Z1299,Z1299⟩,⟨(R u42 Z2254 42),Z6110,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u57 Z3013 57),(R (R Z7035 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z719 15),Z4398,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u15 Z1567 15),(R Z5411 u63 63),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2498,Z6350,Z2498,Z2498⟩,⟨Z3417,(R Z7243 u92 92),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3710,(R (R Z7473 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1012 68),(R Z4708 u63 63),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1917 117),Z5578,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2715,(R (R Z6686 u64 64) u128 128),Z2715,Z2715⟩⟩,⟨⟨(R u4 Z335 4),Z3863,(R Z7656 u46 46),(R u4 Z335 4)⟩,⟨Z1169,Z5175,Z1169,Z1169⟩,⟨(R u103 Z2057 103),(R Z5834 u63 63),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2875,(R Z6906 u92 92),Z2875,Z2875⟩⟩,⟨⟨(R u68 Z581 68),Z4286,(R (R Z7826 u64 64) u128 128),(R u68 Z581 68)⟩,⟨Z1343,(R Z5311 u63 63),Z1343,Z1343⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6190 u92 92),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R Z3077 u64 64),Z7098,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4496,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1680,(R Z5448 u91 91),Z1680,Z1680⟩,⟨Z2572,Z6426,Z2572,Z2572⟩,⟨Z3488,(R (R Z7282 u64 64) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3735,(R (R Z7518 u46 46) u92 92),(R u68 Z162 68)⟩,⟨(R u117 Z1067 117),(R Z5072 u63 63),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1963,Z5687,Z1963,Z1963⟩,⟨(R u117 Z2738 117),Z6725,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4124,(R (R (R Z7693 u46 46) u92 92) u94 94),(R u68 Z373 68)⟩,⟨(R Z1203 u32 32),Z5204,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z5863,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R Z2909 u128 128),(R Z6935 u92 92),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4316 u91 91),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u78 Z635 78)⟩,⟨Z1396,Z5335,Z1396,Z1396⟩,⟨(R u78 Z2378 78),Z6236,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R (R Z7166 u64 64) u128 128),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62)⟩⟩,⟨⟨Z859,(R Z4608 u107 107),Z859,Z859⟩,⟨(R Z1760 u106 106),(R Z5485 u91 91),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2611,(R Z6506 u92 92),Z2611,Z2611⟩,⟨Z3543,(R (R Z7342 u64 64) u128 128),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3593,Z7420,(R u65 Z20 65)⟩,⟨Z917,Z4660,Z917,Z917⟩,⟨(R u4 Z1833 4),Z5526,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2672,(R (R (R Z6568 u64 64) u94 94) u128 128),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z207 65),Z3791,(R (R Z7584 u46 46) u92 92),(R u65 Z207 65)⟩,⟨Z1115,Z5107,Z1115,Z1115⟩,⟨(R u103 Z2012 103),(R (R Z5795 u63 63) u107 107),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u53 Z2759 53),Z6809,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z440,Z4190,(R (R (R Z7758 u64 64) u94 94) u128 128),Z440⟩,⟨(R u57 Z1251 57),(R Z5249 u107 107),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2198,Z6034,Z2198,Z2198⟩,⟨(R u121 Z2941 121),(R Z6998 u94 94),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4360 u91 91),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R Z1496 u94 94),(R Z5396 u63 63),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6318,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3357,(R (R Z7214 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3647,(R Z7450 u94 94),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z978 4),Z4684,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1871,Z5563,Z1871,Z1871⟩,⟨Z2699,Z6654,Z2699,Z2699⟩⟩,⟨⟨Z264,Z3835,(R (R Z7626 u64 64) u128 128),Z264⟩,⟨Z1153,(R Z5160 u107 107),Z1153,Z1153⟩,⟨Z2041,Z5817,Z2041,Z2041⟩,⟨(R u117 Z2834 117),(R (R Z6873 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4242,(R (R Z7802 u64 64) u128 128),(R u4 Z548 4)⟩,⟨(R Z1310 u58 58),Z5294,(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2259,(R Z6130 u94 94),Z2259,Z2259⟩,⟨(R u121 Z3026 121),(R (R Z7052 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u15 Z723 15),Z4405,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u96 Z1588 96),(R Z5419 u91 91),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R Z2504 u128 128),Z6370,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3424,(R (R Z7253 u46 46) u94 94),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3718,(R (R (R Z7485 u46 46) u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1027 53),(R Z4718 u63 63),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1945 u46 46),(R Z5585 u63 63),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2721 53),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3874,Z7673,(R u4 Z345 4)⟩,⟨Z1178,Z5180,Z1178,Z1178⟩,⟨(R u103 Z2062 103),Z5840,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R Z2883 u64 64),Z6911,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z595 u92 92),Z4294,(R (R Z7832 u64 64) u128 128),(R Z595 u92 92)⟩,⟨Z1348,(R Z5319 u91 91),Z1348,Z1348⟩,⟨(R Z2321 u61 61),Z6210,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R (R Z3100 u92 92) u128 128),Z7115,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u96 Z804 96),(R Z4511 u63 63),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u65 Z1698 65),(R (R Z5453 u63 63) u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2585 u58 58),(R (R Z6448 u64 64) u128 128),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3495,(R (R (R Z7289 u46 46) u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3741,(R (R Z7527 u46 46) u94 94),(R u68 Z166 68)⟩,⟨Z1079,Z5080,Z1079,Z1079⟩,⟨Z1968,(R Z5692 u63 63),Z1968,Z1968⟩,⟨(R u117 Z2742 117),(R (R Z6747 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z387,(R Z4131 u91 91),(R (R Z7708 u46 46) u92 92),Z387⟩,⟨Z1212,(R (R Z5213 u91 91) u107 107),Z1212,Z1212⟩,⟨(R u57 Z2095 57),Z5954,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2921 57),Z6940,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4338 u91 91),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1415 u32 32),(R Z5354 u107 107),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2401,(R Z6254 u94 94),Z2401,Z2401⟩,⟨(R Z3258 u128 128),Z7173,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z882,(R (R Z4618 u63 63) u107 107),Z882,Z882⟩,⟨(R Z1764 u106 106),(R Z5490 u91 91),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2634,(R Z6526 u92 92),Z2634,Z2634⟩,⟨Z3550,Z7367,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3599,Z7429,(R u65 Z24 65)⟩,⟨Z935,Z4664,Z935,Z935⟩,⟨(R u4 Z1838 4),(R Z5531 u63 63),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2680,Z6592,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z214 65),Z3799,(R Z7589 u94 94),(R u65 Z214 65)⟩,⟨(R Z1124 u94 94),Z5111,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u103 Z2018 103),(R Z5799 u107 107),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u53 Z2763 53),(R (R Z6828 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z472 78),Z4198,(R (R (R Z7767 u64 64) u94 94) u128 128),(R u78 Z472 78)⟩,⟨(R u121 Z1271 121),(R Z5257 u63 63),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2213,Z6054,Z2213,Z2213⟩,⟨(R u121 Z2945 121),(R (R Z7008 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u15 Z711 15),Z4374,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1505,Z5400,Z1505,Z1505⟩,⟨Z2482,(R Z6333 u46 46),Z2482,Z2482⟩,⟨Z3375,Z7220,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3675,Z7458,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z986 4),(R Z4692 u63 63),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5568,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2704,(R (R Z6669 u64 64) u128 128),Z2704,Z2704⟩⟩,⟨⟨Z277,Z3841,(R (R Z7632 u64 64) u128 128),Z277⟩,⟨Z1157,Z5165,Z1157,Z1157⟩,⟨Z2046,(R Z5822 u63 63),Z2046,Z2046⟩,⟨(R u117 (R u103 Z2844 103) 117),(R (R Z6882 u64 64) u128 128),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4252 u63 63),(R (R Z7811 u64 64) u128 128),(R u4 Z557 4)⟩,⟨Z1334,Z5299,Z1334,Z1334⟩,⟨Z2287,Z6162,Z2287,Z2287⟩,⟨Z3052,(R Z7072 u94 94),Z3052,Z3052⟩⟩,⟨⟨(R u15 Z728 15),Z4410,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),(R Z5425 u91 91),(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6390,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3462,Z7260,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3724,(R Z7491 u94 94),(R u4 Z153 4)⟩,⟨(R u53 Z1039 53),(R Z4728 u63 63),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R Z1950 u46 46),(R Z5675 u107 107),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2726 53),(R (R Z6708 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3878,(R Z7678 u46 46),(R u4 Z352 4)⟩,⟨Z1182,Z5187,Z1182,Z1182⟩,⟨Z2067,(R Z5846 u63 63),Z2067,Z2067⟩,⟨Z2895,Z6917,Z2895,Z2895⟩⟩,⟨⟨(R u15 Z614 15),Z4303,(R (R (R Z7839 u46 46) u64 64) u128 128),(R u15 Z614 15)⟩,⟨Z1355,(R Z5323 u91 91),Z1355,Z1355⟩,⟨Z2334,(R Z6218 u46 46),Z2334,Z2334⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R Z7124 u46 46) u92 92),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4594 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1712,(R (R Z5476 u91 91) u107 107),Z1712,Z1712⟩,⟨Z2600,Z6473,Z2600,Z2600⟩,⟨Z3505,Z7299,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3760,(R (R Z7538 u64 64) u128 128),(R u68 Z170 68)⟩,⟨Z1088,(R Z5087 u63 63),Z1088,Z1088⟩,⟨Z1972,(R Z5697 u63 63),Z1972,Z1972⟩,⟨(R u117 Z2747 117),(R Z6760 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4155 u107 107),(R (R (R Z7726 u64 64) u92 92) u128 128),(R u1 Z398 1)⟩,⟨(R u96 Z1219 96),(R Z5217 u91 91),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R (R Z2131 u106 106) u107 107),Z5974,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u57 Z2928 57),Z6947,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4346 u91 91),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1447,(R Z5362 u63 63),Z1447,Z1447⟩,⟨(R u15 Z2414 15),(R Z6278 u46 46),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3263,(R Z7184 u46 46),Z3263,Z3263⟩⟩,⟨⟨Z895,Z4624,Z895,Z895⟩,⟨(R Z1787 u39 39),(R Z5495 u91 91),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2649,(R Z6533 u94 94),Z2649,Z2649⟩,⟨Z3572,(R (R Z7391 u64 64) u128 128),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3581,Z7398,(R u1 Z7 1)⟩,⟨Z905,Z4638,Z905,Z905⟩,⟨(R Z1815 u107 107),(R (R Z5502 u63 63) u91 91),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2663,(R Z6549 u94 94),Z2663,Z2663⟩⟩,⟨⟨Z175,Z3778,(R (R Z7566 u64 64) u128 128),Z175⟩,⟨Z1099,(R Z5095 u91 91),Z1099,Z1099⟩,⟨(R u103 Z2004 103),(R Z5704 u63 63),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u117 Z2752 117),Z6790,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4172,(R Z7736 u94 94),(R u65 Z422 65)⟩,⟨(R u96 Z1228 96),(R Z5226 u107 107),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R (R (R u42 Z2157 42) u46 46) u58 58),Z6000,(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R u42 Z2157 42) u46 46) u58 58)⟩,⟨(R u121 Z2933 121),(R Z6972 u94 94),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z4353 u91 91),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R Z1470 u61 61),(R Z5386 u107 107),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R Z2450 u79 79) u107 107),Z6294,(R (R Z2450 u79 79) u107 107),(R (R Z2450 u79 79) u107 107)⟩,⟨Z3337,Z7193,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3620,(R Z7436 u92 92),(R u65 Z29 65)⟩,⟨Z966,Z4674,Z966,Z966⟩,⟨(R u68 Z1857 68),(R Z5555 u107 107),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2690,(R (R Z6628 u64 64) u128 128),Z2690,Z2690⟩⟩,⟨⟨(R Z249 u14 14),Z3823,(R Z7601 u46 46),(R Z249 u14 14)⟩,⟨Z1129,Z5131,Z1129,Z1129⟩,⟨(R u103 Z2024 103),(R (R Z5806 u63 63) u107 107),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2786 117),(R Z6845 u94 94),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u15 Z506 15),Z4222,(R Z7787 u46 46),(R u15 Z506 15)⟩,⟨Z1291,(R Z5282 u107 107),Z1291,Z1291⟩,⟨Z2247,(R Z6086 u46 46),Z2247,Z2247⟩,⟨(R u57 Z3001 57),(R (R Z7030 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u15 Z716 15),Z4393,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1553,(R Z5407 u63 63),Z1553,Z1553⟩,⟨Z2491,(R (R Z6345 u64 64) u128 128),Z2491,Z2491⟩,⟨Z3412,Z7235,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3696,(R (R Z7467 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1002 68),(R Z4705 u63 63),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5574,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2710,Z6678,Z2710,Z2710⟩⟩,⟨⟨(R u103 Z323 103),Z3860,(R (R Z7648 u46 46) u94 94),(R u103 Z323 103)⟩,⟨Z1163,Z5172,Z1163,Z1163⟩,⟨(R Z2053 u39 39),Z5828,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2859,(R (R Z6900 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z566 4),Z4258,(R Z7819 u46 46),(R u4 Z566 4)⟩,⟨(R Z1339 u94 94),(R Z5306 u63 63),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2293 u107 107),Z6182,(R Z2293 u107 107),(R Z2293 u107 107)⟩,⟨(R (R Z3074 u58 58) u64 64),(R Z7091 u46 46),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z4478 u107 107),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),(R (R Z5445 u91 91) u107 107),(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6406 u92 92),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3472,(R (R Z7271 u64 64) u128 128),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3730,(R (R Z7511 u64 64) u128 128),(R u68 Z159 68)⟩,⟨(R u117 Z1062 117),Z5066,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1959,Z5683,Z1959,Z1959⟩,⟨(R u53 Z2735 53),Z6717,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z3970 u63 63),(R (R Z7686 u64 64) u128 128),(R u68 Z367 68)⟩,⟨Z1192,(R Z5199 u107 107),Z1192,Z1192⟩,⟨Z2076,Z5857,Z2076,Z2076⟩,⟨(R Z2906 u128 128),Z6929,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4313 u91 91),(R (R Z7847 u64 64) u128 128),(R u78 Z632 78)⟩,⟨Z1363,Z5332,Z1363,Z1363⟩,⟨Z2346,(R (R Z6230 u64 64) u128 128),Z2346,Z2346⟩,⟨(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R Z7144 u64 64) u128 128),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4603 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1735,(R Z5482 u91 91),Z1735,Z1735⟩,⟨Z2608,(R (R Z6490 u64 64) u128 128),Z2608,Z2608⟩,⟨Z3538,(R Z7310 u94 94),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3586,(R (R Z7410 u64 64) u128 128),(R u1 Z15 1)⟩,⟨Z914,Z4654,Z914,Z914⟩,⟨(R u4 Z1827 4),(R Z5523 u107 107),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2668,(R Z6562 u94 94),Z2668,Z2668⟩⟩,⟨⟨(R u1 Z182 1),Z3786,(R (R Z7577 u64 64) u128 128),(R u1 Z182 1)⟩,⟨Z1105,(R (R Z5101 u63 63) u91 91),Z1105,Z1105⟩,⟨(R u103 Z2009 103),(R Z5791 u107 107),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u53 Z2756 53),Z6803,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4186 u63 63),(R (R Z7744 u46 46) u94 94),(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),Z5231,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2191,Z6018,Z2191,Z2191⟩,⟨(R u121 Z2937 121),(R Z6989 u92 92),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z4357 u91 91),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1485,Z5392,Z1485,Z1485⟩,⟨Z2463,(R Z6309 u94 94),Z2463,Z2463⟩,⟨Z3352,Z7199,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3641,(R Z7442 u92 92),(R u65 Z33 65)⟩,⟨Z970,Z4680,Z970,Z970⟩,⟨(R u68 Z1863 68),Z5560,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2695,Z6646,Z2695,Z2695⟩⟩,⟨⟨(R Z254 u14 14),Z3829,(R (R Z7611 u64 64) u128 128),(R Z254 u14 14)⟩,⟨Z1137,(R Z5157 u107 107),Z1137,Z1137⟩,⟨(R u103 Z2028 103),(R Z5811 u107 107),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u53 Z2810 53),Z6857,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R (R Z544 u79 79) u91 91) u107 107),Z4236,(R (R (R Z7793 u46 46) u64 64) u128 128),(R (R (R Z544 u79 79) u91 91) u107 107)⟩,⟨Z1300,Z5289,Z1300,Z1300⟩,⟨(R u42 Z2255 42),Z6114,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u57 Z3014 57),(R (R Z7036 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z720 15),Z4400,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u15 Z1570 15),Z5412,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R Z2501 u128 128),Z6354,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3418,(R Z7245 u92 92),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3712,(R (R Z7478 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1015 68),Z4710,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1924,(R Z5580 u63 63),Z1924,Z1924⟩,⟨Z2716,(R (R Z6688 u64 64) u128 128),Z2716,Z2716⟩⟩,⟨⟨(R u4 Z339 4),Z3866,(R (R Z7659 u64 64) u128 128),(R u4 Z339 4)⟩,⟨Z1172,(R Z5177 u63 63),Z1172,Z1172⟩,⟨(R u103 Z2058 103),(R Z5836 u63 63),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2878,(R Z6907 u94 94),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z583 68),Z4290,(R Z7827 u46 46),(R u68 Z583 68)⟩,⟨Z1344,(R Z5313 u91 91),Z1344,Z1344⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6193 u94 94),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3086,(R Z7103 u46 46),Z3086,Z3086⟩⟩,⟨⟨(R u78 Z799 78),Z4501,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u65 Z1689 65),(R Z5449 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2576,Z6430,Z2576,Z2576⟩,⟨Z3489,(R Z7283 u46 46),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3737,(R Z7520 u92 92),(R u68 Z163 68)⟩,⟨(R u117 Z1069 117),(R Z5073 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1964,Z5688,Z1964,Z1964⟩,⟨(R u117 Z2739 117),Z6728,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4126,(R (R (R (R Z7696 u64 64) u92 92) u94 94) u128 128),(R u68 Z377 68)⟩,⟨(R Z1207 u32 32),Z5205,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z5865 u63 63),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R Z2910 u128 128),(R Z6936 u94 94),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z645,(R Z4322 u91 91),(R (R Z7852 u64 64) u128 128),Z645⟩,⟨Z1398,Z5336,Z1398,Z1398⟩,⟨(R u78 Z2383 78),Z6242,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64),(R (R (R Z7169 u46 46) u64 64) u128 128),(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64),(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨Z864,(R Z4610 u107 107),Z864,Z864⟩,⟨Z1761,(R (R Z5487 u63 63) u91 91),Z1761,Z1761⟩,⟨Z2613,(R Z6510 u92 92),Z2613,Z2613⟩,⟨Z3546,(R (R (R Z7352 u64 64) u92 92) u128 128),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3594,Z7421,(R u65 Z21 65)⟩,⟨Z919,Z4661,Z919,Z919⟩,⟨(R u4 Z1834 4),Z5527,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2673,Z6578,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z208 65),Z3792,(R Z7586 u92 92),(R u65 Z208 65)⟩,⟨Z1118,Z5108,Z1118,Z1118⟩,⟨(R u103 Z2013 103),(R Z5796 u107 107),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u53 Z2760 53),(R (R Z6817 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u42 Z450 42),Z4192,(R (R (R Z7762 u64 64) u94 94) u128 128),(R u42 Z450 42)⟩,⟨(R u57 Z1254 57),Z5251,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2207,Z6038,Z2207,Z2207⟩,⟨(R u121 Z2942 121),(R (R (R Z7000 u64 64) u94 94) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z4366 u63 63) u91 91),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R Z1497 u94 94),Z5397,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6322,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3359,Z7215,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3649,(R (R (R Z7452 u64 64) u94 94) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z980 4),(R Z4689 u63 63),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1879 53),(R Z5565 u63 63),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2700,(R Z6658 u46 46),Z2700,Z2700⟩⟩,⟨⟨(R u78 Z268 78),Z3837,(R Z7627 u46 46),(R u78 Z268 78)⟩,⟨Z1154,(R Z5161 u107 107),Z1154,Z1154⟩,⟨Z2042,Z5818,Z2042,Z2042⟩,⟨(R u117 (R u103 Z2835 103) 117),(R (R Z6877 u64 64) u128 128),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u4 Z551 4),Z4244,Z7803,(R u4 Z551 4)⟩,⟨(R Z1311 u58 58),Z5295,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2261,Z6140,Z2261,Z2261⟩,⟨(R u121 Z3027 121),(R (R Z7067 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u15 Z724 15),Z4406,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1594,(R (R Z5422 u91 91) u107 107),Z1594,Z1594⟩,⟨(R Z2505 u128 128),Z6372,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3425,(R Z7254 u94 94),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3719,(R (R Z7487 u64 64) u128 128),(R u4 Z147 4)⟩,⟨(R u53 Z1032 53),(R Z4719 u63 63),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1946 u46 46),(R Z5672 u107 107),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2722 53),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3875,(R Z7674 u46 46),(R u4 Z346 4)⟩,⟨Z1179,(R Z5182 u63 63),Z1179,Z1179⟩,⟨(R u103 Z2064 103),(R Z5842 u63 63),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R Z2885 u64 64),(R Z6913 u46 46),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z599,Z4296,Z7835,Z599⟩,⟨Z1349,(R Z5320 u91 91),Z1349,Z1349⟩,⟨Z2322,Z6213,Z2322,Z2322⟩,⟨(R (R Z3101 u92 92) u128 128),(R (R Z7117 u64 64) u128 128),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z811,(R Z4512 u63 63),Z811,Z811⟩,⟨(R u65 Z1700 65),(R (R Z5473 u91 91) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2597,(R Z6454 u94 94),Z2597,Z2597⟩,⟨Z3498,(R (R Z7291 u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3756,(R Z7528 u94 94),(R u68 Z167 68)⟩,⟨Z1082,Z5081,Z1082,Z1082⟩,⟨Z1969,Z5693,Z1969,Z1969⟩,⟨(R u117 Z2743 117),Z6750,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4132 u91 91),(R (R (R Z7717 u64 64) u92 92) u128 128),(R u1 Z389 1)⟩,⟨(R u96 Z1213 96),(R Z5214 u91 91),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u57 Z2102 57),Z5962,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2922 57),(R Z6942 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4342 u91 91),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R Z1417 u32 32),Z5355,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2402,Z6260,Z2402,Z2402⟩,⟨(R Z3259 u128 128),Z7179,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z885,(R (R Z4619 u63 63) u107 107),Z885,Z885⟩,⟨Z1765,(R Z5491 u91 91),Z1765,Z1765⟩,⟨Z2635,(R (R (R Z6529 u64 64) u92 92) u128 128),Z2635,Z2635⟩,⟨Z3563,(R (R Z7369 u64 64) u128 128),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3601,(R Z7430 u46 46),(R u65 Z25 65)⟩,⟨Z938,(R Z4669 u63 63),Z938,Z938⟩,⟨(R u68 Z1848 68),(R Z5551 u107 107),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2681,(R (R Z6597 u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z218 65),Z3801,(R Z7592 u94 94),(R u65 Z218 65)⟩,⟨Z1125,Z5112,Z1125,Z1125⟩,⟨(R u103 Z2020 103),(R (R Z5801 u63 63) u107 107),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u117 Z2780 117),(R (R Z6835 u46 46) u92 92),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u78 Z478 78),Z4200,(R (R (R Z7768 u64 64) u94 94) u128 128),(R u78 Z478 78)⟩,⟨(R u121 Z1279 121),(R Z5277 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2215,(R Z6062 u94 94),Z2215,Z2215⟩,⟨(R u121 Z2974 121),(R (R Z7015 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u15 Z712 15),(R Z4385 u107 107),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u62 Z1507 62),(R Z5402 u63 63),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2484,(R Z6334 u46 46),Z2484,Z2484⟩,⟨Z3376,Z7221,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3677,(R (R Z7460 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z987 4),Z4694,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1903 117),Z5569,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2705,(R (R Z6670 u64 64) u128 128),Z2705,Z2705⟩⟩,⟨⟨Z281,Z3854,(R (R Z7639 u46 46) u92 92),Z281⟩,⟨Z1158,Z5166,Z1158,Z1158⟩,⟨Z2047,Z5823,Z2047,Z2047⟩,⟨(R u117 Z2845 117),(R (R Z6883 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4253 u91 91),(R Z7812 u46 46),(R u4 Z560 4)⟩,⟨(R (R Z1335 u92 92) u94 94),Z5300,(R (R Z1335 u92 92) u94 94),(R (R Z1335 u92 92) u94 94)⟩,⟨(R (R Z2289 u106 106) u107 107),(R (R Z6166 u64 64) u128 128),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3060,Z7077,Z3060,Z3060⟩⟩,⟨⟨(R u15 Z729 15),Z4412,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),(R Z5426 u91 91),(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6394,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3467,(R Z7261 u46 46),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3725,(R (R Z7500 u64 64) u128 128),(R u4 Z154 4)⟩,⟨(R u117 Z1053 117),Z5057,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1951,(R Z5676 u107 107),Z1951,Z1951⟩,⟨(R u53 Z2728 53),(R (R Z6709 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3879,Z7679,(R u4 Z353 4)⟩,⟨Z1183,(R Z5189 u63 63),Z1183,Z1183⟩,⟨Z2070,Z5847,Z2070,Z2070⟩,⟨Z2897,Z6923,Z2897,Z2897⟩⟩,⟨⟨(R u15 Z615 15),(R Z4309 u63 63),(R (R Z7841 u64 64) u128 128),(R u15 Z615 15)⟩,⟨Z1358,(R Z5324 u91 91),Z1358,Z1358⟩,⟨Z2336,Z6221,Z2336,Z2336⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R (R Z7127 u64 64) u92 92) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z833,(R Z4596 u107 107),Z833,Z833⟩,⟨(R u42 Z1720 42),(R (R Z5477 u91 91) u107 107),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2602,Z6474,Z2602,Z2602⟩,⟨Z3527,Z7301,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3762,(R (R Z7556 u64 64) u128 128),(R u68 Z171 68)⟩,⟨Z1090,(R Z5088 u91 91),Z1090,Z1090⟩,⟨Z1973,Z5698,Z1973,Z1973⟩,⟨(R u117 Z2748 117),Z6761,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z404 1),Z4164,(R (R Z7727 u46 46) u92 92),(R u1 Z404 1)⟩,⟨(R u96 Z1222 96),(R Z5218 u91 91),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u42 Z2138 42),Z5978,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R (R (R u57 Z2929 57) u58 58) u61 61),(R Z6949 u94 94),(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4347 u91 91),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1448,(R Z5382 u107 107),Z1448,Z1448⟩,⟨(R u103 Z2429 103),Z6284,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3317,Z7185,Z3317,Z3317⟩⟩,⟨⟨Z897,Z4630,Z897,Z897⟩,⟨(R Z1788 u39 39),(R Z5496 u91 91),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2659,(R Z6534 u94 94),Z2659,Z2659⟩,⟨Z3574,(R Z7392 u46 46),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3582,(R Z7400 u92 92),(R u1 Z9 1)⟩,⟨Z908,(R Z4646 u63 63),Z908,Z908⟩,⟨Z1818,(R Z5503 u91 91),Z1818,Z1818⟩,⟨Z2665,(R Z6550 u94 94),Z2665,Z2665⟩⟩,⟨⟨(R u1 Z176 1),Z3780,(R Z7567 u92 92),(R u1 Z176 1)⟩,⟨Z1100,(R Z5096 u91 91),Z1100,Z1100⟩,⟨(R u103 Z2005 103),(R Z5706 u63 63),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨Z2753,(R (R Z6792 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z424 65),Z4174,(R (R Z7737 u46 46) u94 94),(R u65 Z424 65)⟩,⟨Z1231,Z5227,Z1231,Z1231⟩,⟨(R (R (R u42 Z2159 42) u46 46) u58 58),Z6002,(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R (R u42 Z2159 42) u46 46) u58 58)⟩,⟨(R u121 Z2934 121),(R (R Z6981 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z700 78),(R Z4354 u91 91),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R Z1471 u61 61),(R Z5387 u107 107),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2454,Z6298,Z2454,Z2454⟩,⟨Z3339,Z7194,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3629,(R Z7437 u92 92),(R u65 Z30 65)⟩,⟨(R Z967 u91 91),Z4676,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1859 68),(R Z5556 u107 107),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2691,Z6630,Z2691,Z2691⟩⟩,⟨⟨(R Z250 u14 14),Z3826,Z7602,(R Z250 u14 14)⟩,⟨Z1130,Z5132,Z1130,Z1130⟩,⟨(R u103 Z2025 103),(R Z5807 u107 107),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 Z2789 117),(R (R (R Z6847 u64 64) u94 94) u128 128),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u15 Z512 15),Z4224,(R (R Z7790 u64 64) u128 128),(R u15 Z512 15)⟩,⟨Z1294,(R (R Z5284 u63 63) u107 107),Z1294,Z1294⟩,⟨Z2248,(R (R Z6098 u64 64) u128 128),Z2248,Z2248⟩,⟨(R u57 Z3002 57),(R Z7031 u46 46),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u15 Z717 15),Z4394,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1564,Z5408,Z1564,Z1564⟩,⟨Z2493,(R (R Z6346 u64 64) u128 128),Z2493,Z2493⟩,⟨Z3413,Z7236,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3707,Z7471,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1006 68),(R Z4706 u63 63),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5576 u63 63),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2713,Z6682,Z2713,Z2713⟩⟩,⟨⟨(R Z328 u79 79),Z3861,(R Z7649 u94 94),(R Z328 u79 79)⟩,⟨Z1164,Z5173,Z1164,Z1164⟩,⟨(R Z2055 u39 39),(R Z5831 u63 63),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2865,Z6901,Z2865,Z2865⟩⟩,⟨⟨(R u68 Z574 68),(R Z4278 u107 107),(R (R Z7822 u64 64) u128 128),(R u68 Z574 68)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5307,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R Z2294 u106 106),Z6186,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R (R Z3075 u58 58) u64 64),(R (R Z7094 u64 64) u128 128),(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z4480 u107 107),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1659,(R Z5446 u91 91),Z1659,Z1659⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6410 u94 94),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3477,(R (R Z7277 u64 64) u128 128),Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3732,(R (R Z7512 u92 92) u94 94),(R u68 Z160 68)⟩,⟨(R u117 Z1064 117),Z5067,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1961,Z5684,Z1961,Z1961⟩,⟨(R (R u53 Z2736 53) u61 61),Z6719,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u68 Z371 68),(R Z3971 u63 63),(R (R Z7687 u64 64) u128 128),(R u68 Z371 68)⟩,⟨Z1195,Z5200,Z1195,Z1195⟩,⟨Z2082,(R Z5859 u63 63),Z2082,Z2082⟩,⟨(R Z2907 u128 128),(R (R Z6931 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4314 u91 91),(R (R Z7848 u64 64) u128 128),(R u78 Z633 78)⟩,⟨Z1364,Z5333,Z1364,Z1364⟩,⟨Z2347,(R (R Z6232 u64 64) u128 128),Z2347,Z2347⟩,⟨(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R Z7151 u64 64) u128 128),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4604 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1744,(R Z5483 u91 91),Z1744,Z1744⟩,⟨Z2609,(R (R Z6494 u92 92) u94 94),Z2609,Z2609⟩,⟨Z3539,(R (R Z7319 u64 64) u128 128),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3589,(R Z7412 u92 92),(R u1 Z16 1)⟩,⟨Z915,Z4656,Z915,Z915⟩,⟨(R u4 Z1828 4),Z5524,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2669,(R (R (R Z6565 u64 64) u94 94) u128 128),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z202 65),Z3787,(R (R Z7578 u92 92) u94 94),(R u65 Z202 65)⟩,⟨Z1108,Z5103,Z1108,Z1108⟩,⟨(R u103 Z2010 103),(R Z5792 u107 107),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u53 Z2757 53),(R (R Z6805 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4187 u63 63),(R (R (R Z7747 u64 64) u94 94) u128 128),(R u65 Z431 65)⟩,⟨(R u57 Z1244 57),Z5232,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2194,Z6022,Z2194,Z2194⟩,⟨(R u121 Z2938 121),(R (R (R Z6991 u64 64) u92 92) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z4358 u91 91),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1487,Z5393,Z1487,Z1487⟩,⟨Z2472,(R Z6310 u94 94),Z2472,Z2472⟩,⟨Z3353,(R (R Z7201 u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3642,(R (R (R Z7443 u64 64) u92 92) u128 128),(R u65 Z34 65)⟩,⟨(R u4 Z973 4),Z4682,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1864 68),Z5561,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2697,(R (R Z6650 u64 64) u128 128),Z2697,Z2697⟩⟩,⟨⟨(R u78 Z262 78),Z3830,(R Z7619 u46 46),(R u78 Z262 78)⟩,⟨Z1146,(R Z5158 u107 107),Z1146,Z1146⟩,⟨(R u103 Z2029 103),(R (R Z5813 u63 63) u107 107),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u53 Z2819 53),Z6861,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R (R Z545 u79 79) u91 91) u107 107),Z4238,(R (R Z7795 u64 64) u128 128),(R (R (R Z545 u79 79) u91 91) u107 107)⟩,⟨Z1302,(R Z5291 u63 63),Z1302,Z1302⟩,⟨(R u42 Z2256 42),Z6122,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u57 Z3015 57),Z7038,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z721 15),Z4402,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u96 Z1581 96),(R Z5414 u63 63),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2502,(R Z6358 u92 92),Z2502,Z2502⟩,⟨Z3420,(R (R (R Z7247 u64 64) u92 92) u128 128),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3713,(R (R Z7482 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1018 u92 92),Z4712,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1931,Z5581,Z1931,Z1931⟩,⟨Z2717,(R Z6690 u46 46),Z2717,Z2717⟩⟩,⟨⟨(R u4 Z340 4),Z3868,(R (R Z7666 u64 64) u128 128),(R u4 Z340 4)⟩,⟨Z1176,Z5178,Z1176,Z1176⟩,⟨(R u103 Z2059 103),Z5838,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R Z2880 u64 64),Z6909,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),Z4291,(R (R (R Z7829 u46 46) u64 64) u128 128),(R u68 Z587 68)⟩,⟨Z1346,(R Z5315 u91 91),Z1346,Z1346⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6194 u94 94),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3092,(R (R Z7106 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R Z4509 u63 63),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u65 Z1692 65),(R Z5450 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2581 u58 58),Z6442,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3491,(R (R Z7286 u64 64) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3738,(R (R (R Z7521 u64 64) u92 92) u128 128),(R u68 Z164 68)⟩,⟨Z1070,Z5074,Z1070,Z1070⟩,⟨Z1965,Z5689,Z1965,Z1965⟩,⟨(R u117 Z2740 117),(R (R Z6730 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4129 u91 91),(R Z7702 u92 92),(R u68 Z378 68)⟩,⟨(R Z1208 u32 32),(R Z5207 u63 63),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u57 (R u42 Z2091 42) 57),(R Z5867 u63 63),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R Z2911 u128 128),Z6937,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4324 u91 91),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1403,Z5337,Z1403,Z1403⟩,⟨(R u78 Z2389 78),Z6246,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3256,(R (R Z7171 u64 64) u128 128),Z3256,Z3256⟩⟩,⟨⟨Z873,(R Z4612 u107 107),Z873,Z873⟩,⟨(R Z1762 u106 106),(R Z5488 u91 91),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2622,(R Z6514 u92 92),Z2622,Z2622⟩,⟨Z3547,(R (R (R Z7361 u64 64) u94 94) u128 128),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,(R (R Z7422 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z924,Z4662,Z924,Z924⟩,⟨(R u4 Z1836 4),Z5528,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2674,Z6581,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z212 65),Z3795,(R (R (R Z7587 u64 64) u92 92) u128 128),(R u65 Z212 65)⟩,⟨Z1121,Z5109,Z1121,Z1121⟩,⟨(R u103 Z2014 103),(R Z5797 u107 107),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u62 (R u53 Z2761 53) 62),Z6821,(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R u42 Z456 42),(R Z4194 u91 91),(R (R Z7763 u46 46) u94 94),(R u42 Z456 42)⟩,⟨(R u121 Z1268 121),Z5254,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2210,Z6042,Z2210,Z2210⟩,⟨(R u121 Z2943 121),(R Z7005 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u15 Z709 15),(R (R Z4367 u63 63) u91 91),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R Z1498 u94 94),Z5398,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6326,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3372,(R Z7217 u94 94),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3651,Z7453,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z982 4),(R Z4690 u63 63),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1888 53),Z5566,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2701,Z6662,Z2701,Z2701⟩⟩,⟨⟨(R u78 Z269 78),Z3839,(R (R (R Z7629 u46 46) u64 64) u128 128),(R u78 Z269 78)⟩,⟨Z1155,(R Z5162 u107 107),Z1155,Z1155⟩,⟨Z2044,Z5819,Z2044,Z2044⟩,⟨(R u117 Z2836 117),(R Z6878 u46 46),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4250 u63 63),Z7806,(R u4 Z554 4)⟩,⟨(R Z1313 u58 58),(R Z5297 u63 63),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2267,Z6146,Z2267,Z2267⟩,⟨(R u121 Z3036 121),Z7068,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z725 15),Z4407,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5423 u91 91),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R Z2506 u128 128),Z6378,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3428,(R (R (R Z7256 u64 64) u94 94) u128 128),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3721,(R (R Z7488 u64 64) u128 128),(R u4 Z150 4)⟩,⟨(R u53 Z1036 53),(R Z4720 u63 63),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R Z1948 u46 46),(R Z5673 u107 107),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2724 53),Z6702,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3876,Z7675,(R u4 Z347 4)⟩,⟨Z1180,Z5184,Z1180,Z1180⟩,⟨(R u103 Z2065 103),Z5843,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2891,Z6914,Z2891,Z2891⟩⟩,⟨⟨(R u15 Z611 15),Z4298,(R (R Z7836 u64 64) u128 128),(R u15 Z611 15)⟩,⟨Z1352,(R Z5321 u91 91),Z1352,Z1352⟩,⟨Z2323,Z6214,Z2323,Z2323⟩,⟨(R Z3102 u92 92),(R Z7119 u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4590 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1703 65),(R (R Z5474 u91 91) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2598,Z6462,Z2598,Z2598⟩,⟨Z3501,(R (R Z7292 u64 64) u128 128),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3758,(R (R (R Z7530 u64 64) u94 94) u128 128),(R u68 Z168 68)⟩,⟨Z1084,Z5082,Z1084,Z1084⟩,⟨Z1970,Z5694,Z1970,Z1970⟩,⟨(R u117 Z2744 117),Z6751,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4134,(R (R (R Z7722 u64 64) u92 92) u128 128),(R u1 Z392 1)⟩,⟨(R u96 Z1216 96),(R Z5215 u91 91),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u121 Z2126 121),Z5966,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2926 57),Z6943,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4344 u91 91),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1419 u32 32),Z5356,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u15 Z2405 15),Z6270,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R Z3260 u128 128),Z7180,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z888,(R (R Z4620 u63 63) u107 107),Z888,Z888⟩,⟨Z1773,(R (R Z5493 u63 63) u91 91),Z1773,Z1773⟩,⟨Z2639,(R (R (R Z6530 u64 64) u92 92) u128 128),Z2639,Z2639⟩,⟨Z3566,(R (R Z7376 u64 64) u128 128),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3602,Z7431,(R u65 Z26 65)⟩,⟨Z941,(R Z4670 u63 63),Z941,Z941⟩,⟨(R u68 Z1851 68),(R Z5552 u107 107),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2683,(R (R Z6598 u64 64) u128 128),Z2683,Z2683⟩⟩,⟨⟨(R u65 Z219 65),Z3806,(R (R Z7593 u46 46) u94 94),(R u65 Z219 65)⟩,⟨(R Z1126 u94 94),(R Z5114 u63 63),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u103 Z2021 103),(R Z5802 u107 107),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2782 117),(R (R (R Z6838 u64 64) u92 92) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z490 u106 106),Z4208,(R (R Z7775 u64 64) u128 128),(R Z490 u106 106)⟩,⟨(R u121 Z1280 121),(R Z5278 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2242,Z6074,Z2242,Z2242⟩,⟨(R u121 Z2976 121),(R (R Z7021 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4386 u107 107),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u62 Z1509 62),Z5403,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2485,Z6338,Z2485,Z2485⟩,⟨Z3378,Z7222,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3690,Z7461,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z989 4),Z4696,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1905 117),(R Z5571 u63 63),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2706,(R (R Z6672 u64 64) u128 128),Z2706,Z2706⟩⟩,⟨⟨(R u15 Z289 15),Z3856,(R Z7640 u92 92),(R u15 Z289 15)⟩,⟨Z1160,Z5168,Z1160,Z1160⟩,⟨Z2050,Z5824,Z2050,Z2050⟩,⟨(R u117 (R u103 Z2846 103) 117),Z6886,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4254 u91 91),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u4 Z561 4)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5302 u63 63),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R (R Z2290 u106 106) u107 107),(R (R Z6168 u64 64) u128 128),(R (R Z2290 u106 106) u107 107),(R (R Z2290 u106 106) u107 107)⟩,⟨Z3061,(R (R Z7081 u64 64) u128 128),Z3061,Z3061⟩⟩,⟨⟨Z758,(R Z4417 u63 63),Z758,Z758⟩,⟨(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),(R Z5427 u91 91),(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z6398 u64 64) u128 128),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3469,Z7262,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3726,(R Z7501 u92 92),(R u4 Z156 4)⟩,⟨(R u117 Z1056 117),(R Z5058 u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1952,(R Z5677 u107 107),Z1952,Z1952⟩,⟨(R u53 Z2729 53),(R (R Z6710 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3881,(R (R Z7681 u64 64) u128 128),(R u68 Z361 68)⟩,⟨Z1185,(R Z5191 u63 63),Z1185,Z1185⟩,⟨Z2071,(R Z5849 u63 63),Z2071,Z2071⟩,⟨Z2898,Z6924,Z2898,Z2898⟩⟩,⟨⟨Z618,(R Z4310 u63 63),(R (R Z7842 u64 64) u128 128),Z618⟩,⟨Z1359,(R (R Z5326 u63 63) u91 91),Z1359,Z1359⟩,⟨Z2342,Z6222,Z2342,Z2342⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7128 u94 94),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4599 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u42 Z1723 42),(R (R Z5478 u91 91) u107 107),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2605,(R Z6478 u46 46),Z2605,Z2605⟩,⟨Z3530,(R Z7303 u46 46),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3763,(R Z7557 u46 46),(R u68 Z172 68)⟩,⟨Z1093,(R Z5090 u91 91),Z1093,Z1093⟩,⟨Z1974,Z5699,Z1974,Z1974⟩,⟨(R u117 Z2749 117),(R (R Z6763 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4166,(R (R (R (R Z7729 u46 46) u64 64) u92 92) u128 128),(R u65 Z415 65)⟩,⟨(R u96 Z1223 96),(R Z5219 u91 91),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u42 Z2140 42),Z5982,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u121 Z2930 121),(R (R Z6958 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4348 u91 91),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1450,(R Z5383 u107 107),Z1450,Z1450⟩,⟨Z2430,Z6286,Z2430,Z2430⟩,⟨Z3321,(R (R Z7187 u64 64) u128 128),Z3321,Z3321⟩⟩,⟨⟨Z899,Z4632,Z899,Z899⟩,⟨Z1789,(R (R Z5498 u63 63) u91 91),Z1789,Z1789⟩,⟨Z2660,(R Z6538 u94 94),Z2660,Z2660⟩,⟨Z3575,(R (R (R Z7394 u46 46) u64 64) u128 128),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3583,(R Z7401 u94 94),(R u1 Z12 1)⟩,⟨Z911,(R Z4648 u63 63),Z911,Z911⟩,⟨(R u4 Z1822 4),(R (R Z5505 u63 63) u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2666,(R (R Z6553 u46 46) u94 94),Z2666,Z2666⟩⟩,⟨⟨(R u1 Z180 1),Z3782,Z7575,(R u1 Z180 1)⟩,⟨Z1101,(R Z5098 u91 91),Z1101,Z1101⟩,⟨(R u103 Z2007 103),(R Z5789 u107 107),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u53 Z2754 53),(R Z6796 u94 94),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z427 65),Z4178,(R Z7738 u94 94),(R u65 Z427 65)⟩,⟨Z1235,Z5228,Z1235,Z1235⟩,⟨(R (R (R u42 Z2161 42) u46 46) u58 58),Z6006,(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R u42 Z2161 42) u46 46) u58 58)⟩,⟨(R u121 Z2935 121),(R Z6983 u92 92),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z4355 u91 91),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R Z1472 u61 61),(R (R Z5389 u63 63) u107 107),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2459,Z6302,Z2459,Z2459⟩,⟨Z3341,Z7196,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3635,(R Z7439 u92 92),(R u65 Z31 65)⟩,⟨(R Z968 u91 91),Z4678,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1860 68),(R (R Z5558 u63 63) u107 107),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2693,Z6634,Z2693,Z2693⟩⟩,⟨⟨Z251,Z3827,(R (R Z7604 u64 64) u128 128),Z251⟩,⟨Z1134,Z5134,Z1134,Z1134⟩,⟨(R u103 Z2026 103),(R Z5808 u107 107),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R Z2805 u126 126),(R Z6852 u46 46),(R Z2805 u126 126),(R Z2805 u126 126)⟩⟩,⟨⟨Z517,Z4228,(R Z7791 u46 46),Z517⟩,⟨Z1296,Z5285,Z1296,Z1296⟩,⟨(R u42 Z2253 42),(R (R Z6100 u64 64) u128 128),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u57 Z3003 57),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u15 Z718 15),Z4396,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u15 Z1565 15),Z5409,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2495,(R (R Z6348 u64 64) u128 128),Z2495,Z2495⟩,⟨Z3415,(R (R Z7237 u64 64) u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3708,Z7472,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1008 68),(R Z4707 u63 63),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1914 117),Z5577,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2714,(R (R Z6685 u64 64) u128 128),Z2714,Z2714⟩⟩,⟨⟨Z334,Z3862,(R (R (R Z7651 u64 64) u94 94) u128 128),Z334⟩,⟨Z1165,Z5174,Z1165,Z1165⟩,⟨Z2056,Z5832,Z2056,Z2056⟩,⟨Z2869,Z6902,Z2869,Z2869⟩⟩,⟨⟨(R u68 Z577 68),Z4282,Z7825,(R u68 Z577 68)⟩,⟨Z1342,(R Z5309 u63 63),Z1342,Z1342⟩,⟨Z2295,(R Z6189 u92 92),Z2295,Z2295⟩,⟨(R Z3076 u58 58),(R Z7097 u94 94),(R Z3076 u58 58),(R Z3076 u58 58)⟩⟩,⟨⟨(R u78 Z797 78),Z4491,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u1 Z1663 1),(R Z5447 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,Z6422,Z2560,Z2560⟩,⟨Z3481,(R Z7279 u46 46),Z3481,Z3481⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3733,(R Z7513 u92 92),(R u68 Z161 68)⟩,⟨(R u117 Z1065 117),Z5070,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1962,(R Z5686 u63 63),Z1962,Z1962⟩,⟨(R u117 Z2737 117),(R Z6721 u94 94),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4122,(R (R Z7688 u92 92) u94 94),(R u68 Z372 68)⟩,⟨Z1198,Z5201,Z1198,Z1198⟩,⟨Z2083,(R Z5861 u63 63),Z2083,Z2083⟩,⟨Z2908,Z6933,Z2908,Z2908⟩⟩,⟨⟨(R u78 Z634 78),(R Z4315 u91 91),(R (R (R Z7850 u46 46) u64 64) u128 128),(R u78 Z634 78)⟩,⟨Z1367,Z5334,Z1367,Z1367⟩,⟨Z2376,Z6234,Z2376,Z2376⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R Z7162 u64 64) u128 128),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4606 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1750,(R Z5484 u91 91),Z1750,Z1750⟩,⟨Z2610,(R Z6498 u92 92),Z2610,Z2610⟩,⟨Z3540,(R (R Z7331 u64 64) u128 128),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3591,Z7414,(R u1 Z18 1)⟩,⟨Z916,Z4658,Z916,Z916⟩,⟨(R u4 Z1831 4),Z5525,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2671,(R (R (R Z6566 u64 64) u94 94) u128 128),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z206 65),Z3789,(R Z7579 u92 92),(R u65 Z206 65)⟩,⟨Z1114,(R Z5106 u107 107),Z1114,Z1114⟩,⟨(R u103 Z2011 103),(R Z5793 u107 107),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u62 (R u53 Z2758 53) 62),(R Z6808 u94 94),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨Z436,(R Z4188 u63 63),(R (R (R Z7753 u64 64) u94 94) u128 128),Z436⟩,⟨(R u57 Z1248 57),(R Z5234 u63 63),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2196,(R (R Z6026 u64 64) u128 128),Z2196,Z2196⟩,⟨(R u121 Z2939 121),(R (R Z6997 u46 46) u94 94),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4359 u91 91),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R Z1495 u94 94),Z5394,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6316,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3355,(R Z7205 u94 94),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z35,Z3645,(R (R Z7449 u46 46) u94 94),Z35⟩,⟨(R u4 Z976 4),Z4683,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1865,Z5562,Z1865,Z1865⟩,⟨Z2698,(R (R Z6652 u64 64) u128 128),Z2698,Z2698⟩⟩,⟨⟨(R u78 Z263 78),Z3833,(R (R Z7622 u64 64) u128 128),(R u78 Z263 78)⟩,⟨Z1151,(R Z5159 u107 107),Z1151,Z1151⟩,⟨Z2030,(R (R Z5815 u63 63) u107 107),Z2030,Z2030⟩,⟨(R u117 Z2833 117),(R (R Z6868 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z546,Z4240,(R (R Z7796 u64 64) u128 128),Z546⟩,⟨Z1305,Z5292,Z1305,Z1305⟩,⟨(R u42 Z2258 42),(R Z6126 u92 92),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R Z3024 u63 63),Z7050,(R Z3024 u63 63),(R Z3024 u63 63)⟩⟩,⟨⟨(R u15 Z722 15),Z4404,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u96 Z1583 96),(R Z5416 u63 63),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R Z2503 u128 128),(R Z6362 u94 94),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3422,(R Z7248 u94 94),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3716,(R Z7483 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1023,(R Z4717 u63 63),Z1023,Z1023⟩,⟨Z1937,(R Z5583 u63 63),Z1937,Z1937⟩,⟨Z2718,(R (R (R Z6697 u46 46) u64 64) u128 128),Z2718,Z2718⟩⟩,⟨⟨(R u4 Z341 4),Z3873,(R (R Z7672 u64 64) u128 128),(R u4 Z341 4)⟩,⟨Z1177,Z5179,Z1177,Z1177⟩,⟨(R u103 Z2061 103),Z5839,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R Z2881 u64 64),Z6910,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),Z4292,(R (R Z7831 u64 64) u128 128),(R u68 Z590 68)⟩,⟨Z1347,(R (R Z5318 u91 91) u107 107),Z1347,Z1347⟩,⟨(R (R Z2320 u46 46) u61 61),Z6206,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R Z3099 u128 128),(R Z7114 u46 46),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u96 Z803 96),(R Z4510 u63 63),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u65 Z1694 65),(R Z5451 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2582 u58 58),(R (R Z6446 u64 64) u128 128),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3493,(R Z7287 u46 46),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3739,(R Z7522 u94 94),(R u68 Z165 68)⟩,⟨Z1076,(R Z5079 u107 107),Z1076,Z1076⟩,⟨Z1966,Z5690,Z1966,Z1966⟩,⟨(R u117 Z2741 117),Z6740,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4130 u91 91),(R (R (R Z7704 u64 64) u92 92) u128 128),(R u68 Z379 68)⟩,⟨(R u96 Z1210 96),(R Z5208 u91 91),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u57 (R u42 Z2093 42) 57),(R Z5870 u63 63),(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u57 Z2920 57),Z6938,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4334 u91 91) u107 107),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1404,(R Z5339 u63 63),Z1404,Z1404⟩,⟨(R (R Z2395 u106 106) u126 126),(R Z6250 u92 92),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨Z3257,(R (R Z7172 u64 64) u128 128),Z3257,Z3257⟩⟩,⟨⟨Z879,(R (R Z4617 u63 63) u107 107),Z879,Z879⟩,⟨(R Z1763 u106 106),(R Z5489 u91 91),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2623,(R Z6522 u92 92),Z2623,Z2623⟩,⟨Z3548,Z7362,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3596,Z7428,(R u65 Z23 65)⟩,⟨Z930,Z4663,Z930,Z930⟩,⟨(R u4 Z1837 4),Z5529,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2677,(R Z6585 u46 46),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z213 65),Z3797,(R Z7588 u94 94),(R u65 Z213 65)⟩,⟨(R Z1123 u94 94),Z5110,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u103 Z2016 103),(R Z5798 u107 107),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u62 (R u53 Z2762 53) 62),Z6826,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4196 u91 91),(R (R (R (R Z7765 u46 46) u64 64) u94 94) u128 128),(R Z461 u14 14)⟩,⟨(R u121 Z1270 121),Z5255,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2212,Z6050,Z2212,Z2212⟩,⟨(R u121 Z2944 121),Z7006,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z4368 u63 63) u91 91),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1499,Z5399,Z1499,Z1499⟩,⟨Z2481,Z6330,Z2481,Z2481⟩,⟨Z3373,Z7219,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3674,(R Z7457 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z984 4),(R Z4691 u63 63),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1891 53),Z5567,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2703,Z6666,Z2703,Z2703⟩⟩,⟨⟨(R u78 Z274 78),Z3840,(R (R Z7631 u64 64) u128 128),(R u78 Z274 78)⟩,⟨Z1156,(R (R Z5164 u63 63) u107 107),Z1156,Z1156⟩,⟨Z2045,Z5820,Z2045,Z2045⟩,⟨(R u117 Z2843 117),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4251 u63 63),Z7810,(R u4 Z555 4)⟩,⟨Z1322,Z5298,Z1322,Z1322⟩,⟨Z2285,Z6150,Z2285,Z2285⟩,⟨(R (R Z3050 u91 91) u107 107),(R Z7071 u92 92),(R (R Z3050 u91 91) u107 107),(R (R Z3050 u91 91) u107 107)⟩⟩,⟨⟨(R u15 Z726 15),Z4408,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u96 Z1640 96),(R Z5424 u91 91),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6382,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3460,Z7257,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3722,(R Z7490 u92 92),(R u4 Z152 4)⟩,⟨(R u53 Z1038 53),(R Z4726 u63 63),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1949 u46 46),(R Z5674 u107 107),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2725 53),(R (R Z6706 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3877,(R (R Z7677 u64 64) u128 128),(R u4 Z351 4)⟩,⟨Z1181,(R Z5186 u63 63),Z1181,Z1181⟩,⟨(R u103 Z2066 103),Z5844,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2892,(R (R Z6916 u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨(R u15 Z613 15),Z4302,(R Z7837 u46 46),(R u15 Z613 15)⟩,⟨Z1353,(R Z5322 u91 91),Z1353,Z1353⟩,⟨Z2325,(R Z6217 u46 46),Z2325,Z2325⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z7123 u92 92),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4592 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1706,(R (R Z5475 u91 91) u107 107),Z1706,Z1706⟩,⟨Z2599,Z6470,Z2599,Z2599⟩,⟨Z3503,Z7298,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3759,(R Z7535 u46 46),(R u68 Z169 68)⟩,⟨Z1087,Z5085,Z1087,Z1087⟩,⟨Z1971,Z5695,Z1971,Z1971⟩,⟨(R u117 Z2745 117),(R Z6753 u92 92),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z395 1),Z4135,(R (R Z7723 u46 46) u92 92),(R u1 Z395 1)⟩,⟨(R u96 Z1217 96),(R Z5216 u91 91),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u121 Z2128 121),Z5970,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2927 57),(R (R Z6945 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4345 u91 91),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1420 u32 32),Z5360,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u15 Z2408 15),Z6274,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R Z3261 u128 128),Z7182,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z890,Z4622,Z890,Z890⟩,⟨Z1779,(R Z5494 u91 91),Z1779,Z1779⟩,⟨Z2646,(R (R (R Z6532 u64 64) u92 92) u128 128),Z2646,Z2646⟩,⟨Z3568,(R (R Z7387 u64 64) u128 128),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3603,(R (R Z7433 u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z942,(R Z4671 u63 63),Z942,Z942⟩,⟨(R u68 Z1853 68),(R Z5553 u107 107),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2684,(R (R Z6600 u64 64) u128 128),Z2684,Z2684⟩⟩,⟨⟨Z225,Z3808,(R (R (R Z7596 u64 64) u94 94) u128 128),Z225⟩,⟨(R Z1127 u94 94),(R Z5129 u107 107),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u103 Z2022 103),(R Z5803 u107 107),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2783 117),(R Z6839 u94 94),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z493,(R Z4218 u107 107),(R (R Z7781 u64 64) u128 128),Z493⟩,⟨(R Z1282 u91 91),(R Z5279 u107 107),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u42 Z2243 42),Z6078,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u121 Z2981 121),(R Z7023 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u15 Z714 15),(R Z4387 u107 107),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u62 Z1518 62),Z5404,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2487,Z6340,Z2487,Z2487⟩,⟨Z3380,(R Z7223 u46 46),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3691,Z7465,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z990 4),Z4698,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1907 117),Z5572,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2707,(R Z6673 u46 46),Z2707,Z2707⟩⟩,⟨⟨(R u15 Z295 15),Z3858,(R Z7641 u92 92),(R u15 Z295 15)⟩,⟨Z1161,Z5169,Z1161,Z1161⟩,⟨(R Z2051 u39 39),Z5825,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u117 Z2847 117),(R Z6897 u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4255 u91 91),(R (R Z7816 u64 64) u128 128),(R u4 Z563 4)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5303,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R (R Z2291 u106 106) u107 107),Z6170,(R (R Z2291 u106 106) u107 107),(R (R Z2291 u106 106) u107 107)⟩,⟨Z3072,(R Z7085 u94 94),Z3072,Z3072⟩⟩,⟨⟨(R u15 Z765 15),(R Z4418 u63 63),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z5428 u91 91),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6400 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3470,(R (R Z7264 u64 64) u128 128),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3727,Z7509,(R u4 Z157 4)⟩,⟨(R u117 Z1058 117),Z5059,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1954,(R (R Z5679 u63 63) u107 107),Z1954,Z1954⟩,⟨(R u53 Z2731 53),(R (R Z6712 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z3914 u91 91),(R Z7682 u46 46),(R u68 Z365 68)⟩,⟨Z1186,(R Z5193 u91 91),Z1186,Z1186⟩,⟨Z2072,(R Z5851 u63 63),Z2072,Z2072⟩,⟨Z2901,Z6926,Z2901,Z2901⟩⟩,⟨⟨Z619,(R Z4311 u63 63),(R Z7843 u46 46),Z619⟩,⟨Z1361,Z5328,Z1361,Z1361⟩,⟨Z2344,Z6226,Z2344,Z2344⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7133 u46 46) u94 94),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4600 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u42 Z1726 42),(R (R (R Z5480 u63 63) u91 91) u107 107),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2606,Z6482,Z2606,Z2606⟩,⟨Z3531,Z7304,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3775,(R (R Z7560 u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z1094,(R (R Z5093 u91 91) u107 107),Z1094,Z1094⟩,⟨Z1975,(R Z5701 u63 63),Z1975,Z1975⟩,⟨(R u117 Z2750 117),(R (R Z6778 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4168,(R (R (R Z7731 u64 64) u92 92) u128 128),(R u65 Z418 65)⟩,⟨Z1224,(R (R Z5221 u63 63) u91 91),Z1224,Z1224⟩,⟨(R u42 Z2145 42),(R Z5986 u92 92),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u121 Z2931 121),Z6964,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4350 u91 91),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1453,(R Z5384 u107 107),Z1453,Z1453⟩,⟨(R u103 Z2435 103),(R (R Z6290 u64 64) u128 128),(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3323,(R Z7191 u92 92),Z3323,Z3323⟩⟩,⟨⟨Z901,Z4634,Z901,Z901⟩,⟨(R Z1790 u39 39),(R Z5499 u91 91),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2661,(R Z6542 u94 94),Z2661,Z2661⟩,⟨Z3577,(R (R Z7396 u64 64) u128 128),Z3577,Z3577⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36657 ok36657)

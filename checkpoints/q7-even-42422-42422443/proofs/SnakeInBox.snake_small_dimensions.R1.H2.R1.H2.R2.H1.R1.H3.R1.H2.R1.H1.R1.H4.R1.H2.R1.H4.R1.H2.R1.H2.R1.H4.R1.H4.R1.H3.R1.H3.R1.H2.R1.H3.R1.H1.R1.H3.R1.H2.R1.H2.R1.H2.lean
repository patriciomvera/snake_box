import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s23998 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1135002772669693998) (lf 90117) (lf 90117)) (node (lf 11879669925) (lf 9298276004821570879540) (lf 11879669925) (lf 11879669925)) (node (lf 6107603027) (lf 1022425978204897318) (lf 6107603027) (lf 6107603027)) (lf 2023603)) (node (node (lf 1384601) (lf 136347495596039) (lf 1384601) (lf 1384601)) (node (lf 101716973625493) (lf 1135024762163740750) (lf 101716973625493) (lf 101716973625493)) (node (lf 1117015867454570696) (lf 120955809267726) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3162371)) (node (node (lf 12282159251) (lf 1144039658604183652) (lf 12282159251) (lf 12282159251)) (node (lf 4228358171) (lf 9298140915524447191126) (lf 4228358171) (lf 4228358171)) (node (lf 1876195) (lf 127554355527716) (lf 1876195) (lf 1876195)) (lf 3473719)) (node (node (lf 12013838499) (lf 8412697177994545545262) (lf 12013838499) (lf 12013838499)) (node (lf 1035945575462789254) (lf 9298276032309361573990) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 893027) (lf 3228009))) (node (node (node (lf 1204359) (lf 1144013270325116980) (lf 1204359) (lf 1204359)) (node (lf 97318524510375) (lf 1080963973643927606) (lf 97318524510375) (lf 97318524510375)) (node (lf 51133264076869) (lf 972881979761164350) (lf 51133264076869) (lf 51133264076869)) (lf 17114783959)) (node (node (lf 9961448974183116652550) (lf 1080981567239487574) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 30239992635415) (lf 1117019159478976590) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610379350227) (lf 127553281785876) (lf 122610379350227) (lf 122610379350227)) (lf 3195149)) (node (node (lf 14563877015) (lf 1135039056553410672) (lf 14563877015) (lf 14563877015)) (node (lf 8523341871) (lf 9298276023513268551766) (lf 8523341871) (lf 8523341871)) (node (lf 9003056068993060733092) (lf 114361021104176) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3547567)) (node (node (lf 8412526037914533249156) (lf 9298194936729743179822) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638012103) (lf 124807320944652) (lf 15638012103) (lf 15638012103)) (lf 2056363) (lf 3424627))) (node (node (node (lf 1613957) (lf 1144014369366392837) (lf 1613957) (lf 1613957)) (node (lf 16174686383) (lf 1026943872557416502) (lf 16174686383) (lf 16174686383)) (node (lf 12617969311018801217558) (lf 9932275724) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 136905641107641)) (node (node (lf 11879456911) (lf 1135026961925505114) (lf 11879456911) (lf 11879456911)) (node (lf 7010591510958326464662) (lf 123159932780628) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980386013) (lf 90170288537626) (lf 16980386013) (lf 16980386013)) (lf 3227927)) (node (node (lf 1261716) (lf 9150395804158429397038) (lf 1261716) (lf 1261716)) (node (lf 1556656) (lf 9298239996915272777818) (lf 1556656) (lf 1556656)) (node (lf 9076843046387410583718) (lf 14898937916) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3359063)) (node (node (lf 8486322024707362447494) (lf 9297978767246163886132) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 14832771269) (lf 1022407285298987028) (lf 14832771269) (lf 14832771269)) (lf 7449731119) (lf 3441021))) (node (node (node (lf 335889) (lf 138547525812302) (lf 335889) (lf 335889)) (node (lf 12282388643) (lf 9298276005921082507318) (lf 12282388643) (lf 12282388643)) (node (lf 9076798001593970114710) (lf 81373390077966) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 139105000128732)) (node (node (lf 7748434236364146507923) (lf 136354475335800) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11511308765289616048152) (lf 1135032458745249876) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 17114587355) (lf 13288128544) (lf 17114587355) (lf 17114587355)) (lf 3309861)) (node (node (lf 104463940632718) (lf 1144009971320078382) (lf 104463940632718) (lf 104463940632718)) (node (lf 125907571876035) (lf 1144046261780856944) (lf 125907571876035) (lf 125907571876035)) (node (lf 128108608659657) (lf 120959433146436) (lf 128108608659657) (lf 128108608659657)) (lf 3277149)) (node (node (lf 15637749927) (lf 9298122882434240004148) (lf 15637749927) (lf 15637749927)) (node (lf 100949364581849158054887438) (lf 15234973722) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 132507124957392) (lf 139647037456389)))) (node (node (node (node (lf 155655) (lf 98965106835508) (lf 155655) (lf 155655)) (node (lf 1392804) (lf 963870381587415094) (lf 1392804) (lf 1392804)) (node (lf 6107586579) (lf 11811971120) (lf 6107586579) (lf 6107586579)) (lf 9224480056518695862450)) (node (node (lf 1006739467) (lf 138546787287047) (lf 1006739467) (lf 1006739467)) (node (lf 828761849185206420) (lf 1080983764853276750) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1117015867454455960) (lf 9932374036) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3293443)) (node (node (lf 1253401) (lf 1080990363466727526) (lf 1253401) (lf 1253401)) (node (lf 4228210715) (lf 1117015867252473942) (lf 4228210715) (lf 4228210715)) (node (lf 1876069) (lf 104464745218086) (lf 1876069) (lf 1876069)) (lf 3227961)) (node (node (lf 8338730055520019054755) (lf 9371927869829187059758) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436416071) (lf 9372063014101892137072) (lf 5436416071) (lf 5436416071)) (lf 909387) (lf 3457387))) (node (node (node (lf 1335435) (lf 981884783385329718) (lf 1335435) (lf 1335435)) (node (lf 7010555477762724118670) (lf 8043744286519220420662) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12544200349672429731908) (lf 1022435875957178438) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 16577650871)) (node (node (lf 783705509597364358) (lf 1144031962022789206) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11437260579116744491030) (lf 1135039055815114830) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9224362949183415074970) (lf 91269531746326) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3162383)) (node (node (lf 1269787) (lf 1135043454465704056) (lf 1269787) (lf 1269787)) (node (lf 17114325175) (lf 1035951074228093018) (lf 17114325175) (lf 17114325175)) (node (lf 13208364209916567371846) (lf 127555160834096) (lf 13208364209916567371846) (lf 13208364209916567371846)) (lf 3162439)) (node (node (lf 88858040197222780681601030) (lf 9298276001523035996206) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564335817) (lf 120952923586572) (lf 14564335817) (lf 14564335817)) (lf 8389533805) (lf 3252619))) (node (node (node (lf 319495) (lf 9060384846) (lf 319495) (lf 319495)) (node (lf 16174686377) (lf 1135030263614505014) (lf 16174686377) (lf 16174686377)) (node (lf 119311441649815) (lf 11006148620) (lf 119311441649815) (lf 119311441649815)) (lf 1121531563521802424)) (node (node (lf 1812111379) (lf 1144034161180262490) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651826838) (lf 1117012562409111636) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825364451415) (lf 10335256602) (lf 69825364451415) (lf 69825364451415)) (lf 3162395)) (node (node (lf 14765211796) (lf 1008906383766503470) (lf 14765211796) (lf 14765211796)) (node (lf 4765294659) (lf 9372081016405773746266) (lf 4765294659) (lf 4765294659)) (node (lf 66527500755045) (lf 114361960628286) (lf 66527500755045) (lf 66527500755045)) (lf 3490135)) (node (node (lf 3288670247) (lf 1035926877187457076) (lf 3288670247) (lf 3288670247)) (node (lf 14765605060) (lf 1022439171136667668) (lf 14765605060) (lf 14765605060)) (lf 17114718439) (lf 3359103))) (node (node (node (lf 79791760605869320014184452) (lf 15033475156) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 31339638579221) (lf 119852807913550) (lf 31339638579221) (lf 31339638579221)) (node (lf 66526426865737) (lf 8560027918612425900046) (lf 66526426865737) (lf 66526426865737)) (lf 139105000128732)) (node (node (lf 83418980840614172431630340) (lf 138553498591356) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 136901614297269) (lf 1135033558256894036) (lf 136901614297269) (lf 136901614297269)) (node (lf 123710025212113) (lf 14898937888) (lf 123710025212113) (lf 123710025212113)) (lf 3260711)) (node (node (lf 122058542596238) (lf 1026916379263664174) (lf 122058542596238) (lf 122058542596238)) (node (lf 1630279) (lf 9150621013826612281444) (lf 1630279) (lf 1630279)) (node (lf 136905372803301) (lf 120959567364166) (lf 136905372803301) (lf 136905372803301)) (lf 3514795)) (node (node (lf 12416589993) (lf 9150566944242804670516) (lf 12416589993) (lf 12416589993)) (node (lf 1513254010252492816) (lf 124809065988128) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 132506722107568) (lf 95666437783598)))) (node (node (node (node (lf 548875) (lf 1026919677798285319) (lf 548875) (lf 548875)) (node (lf 34637904994343) (lf 1035927976699084854) (lf 34637904994343) (lf 34637904994343)) (node (lf 14698569923) (lf 1022435875017654328) (lf 14698569923) (lf 14698569923)) (lf 16980549861)) (node (node (lf 10403045515) (lf 981902375437156438) (lf 10403045515) (lf 10403045515)) (node (lf 1098977826827436180) (lf 125359358771278) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 52233044189211) (lf 101165002326036) (lf 52233044189211) (lf 52233044189211)) (lf 3547567)) (node (node (lf 5972893719) (lf 1135033558995271782) (lf 5972893719) (lf 5972893719)) (node (lf 1414164371881672730) (lf 9150611998930776129622) (lf 1414164371881672730) (lf 1414164371881672730)) (node (lf 13134568224772871192612) (lf 120957419880486) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3391803)) (node (node (lf 88255274414891845003001860) (lf 1117015864568119342) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973286981) (lf 124804502028300) (lf 5973286981) (lf 5973286981)) (lf 614443) (lf 3408241))) (node (node (node (lf 1597603) (lf 1026920779659116598) (lf 1597603) (lf 1597603)) (node (lf 1450033) (lf 9150548930943806783542) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 1044959922079203408) (lf 1761367) (lf 1761367)) (lf 206716307046456)) (node (node (lf 3288473615) (lf 1026940570734198874) (lf 3288473615) (lf 3288473615)) (node (lf 101717107859607) (lf 1144052852273938510) (lf 101717107859607) (lf 101717107859607)) (node (lf 191321265094740) (lf 104463671476246) (lf 191321265094740) (lf 191321265094740)) (lf 3178773)) (node (node (lf 1269907) (lf 1144052852273938437) (lf 1269907) (lf 1269907)) (node (lf 12819292335) (lf 1144037465285181530) (lf 12819292335) (lf 12819292335)) (node (lf 131407277777063) (lf 114361557975096) (lf 131407277777063) (lf 131407277777063)) (lf 3457359)) (node (node (lf 127004935774371) (lf 819754093865517108) (lf 127004935774371) (lf 127004935774371)) (node (lf 5302214723) (lf 2056204) (lf 5302214723) (lf 5302214723)) (lf 8523751535) (lf 3449251))) (node (node (node (lf 1368199) (lf 125353386082382) (lf 1368199) (lf 1368199)) (node (lf 434227) (lf 9150611981338590085174) (lf 434227) (lf 434227)) (node (lf 122609976533143) (lf 491532) (lf 122609976533143) (lf 122609976533143)) (lf 2072827)) (node (node (lf 10403094675) (lf 126458870415365) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136309) (lf 126458870415444) (lf 66524279136309) (lf 66524279136309)) (node (lf 1576329145188302934) (lf 11006148640) (lf 1576329145188302934) (lf 1576329145188302934)) (lf 3244321)) (node (node (lf 14966546583) (lf 9371765740242601426990) (lf 14966546583) (lf 14966546583)) (node (lf 14161600707) (lf 1135032465456332900) (lf 14161600707) (lf 14161600707)) (node (lf 66527500755017) (lf 120959030493246) (lf 66527500755017) (lf 66527500755017)) (lf 3277145)) (node (node (lf 3825541157) (lf 1080962874132299828) (lf 3825541157) (lf 3825541157)) (node (lf 44535523139599) (lf 855766399216762902) (lf 44535523139599) (lf 44535523139599)) (lf 1974385) (lf 3473791))) (node (node (node (lf 1646727) (lf 125351037140999) (lf 1646727) (lf 1646727)) (node (lf 31339638464533) (lf 131948912214094) (lf 31339638464533) (lf 31339638464533)) (node (lf 12691900403601361141784) (lf 101164599672846) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 210015244501054)) (node (node (lf 810731505810817156) (lf 1035953267681312868) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 136901614297257) (lf 1144046255204073556) (lf 136901614297257) (lf 136901614297257)) (node (lf 123709958095064) (lf 101166076067876) (lf 123709958095064) (lf 123709958095064)) (lf 3440943)) (node (node (lf 19327623184) (lf 1144009971320127534) (lf 19327623184) (lf 19327623184)) (node (lf 56630687948871) (lf 9298240002412830916708) (lf 56630687948871) (lf 56630687948871)) (node (lf 136905372803241) (lf 122059750096976) (lf 136905372803241) (lf 136905372803241)) (lf 3457381)) (node (node (lf 385067) (lf 1035951071677956148) (lf 385067) (lf 385067)) (node (lf 16175079633) (lf 1859616) (lf 16175079633) (lf 16175079633)) (lf 203416228479026) (lf 1026916381478387758)))) (node (node (node (node (lf 1204357) (lf 1116991672560844852) (lf 1204357) (lf 1204357)) (node (lf 34637770711055) (lf 1144014369366589494) (lf 34637770711055) (lf 34637770711055)) (node (lf 48933972369477) (lf 118753900298300) (lf 48933972369477) (lf 48933972369477)) (lf 16712130791)) (node (node (lf 147335631970308) (lf 1026938369496236039) (lf 147335631970308) (lf 147335631970308)) (node (lf 34638441930791) (lf 138553498501198) (lf 34638441930791) (lf 34638441930791)) (node (lf 12765570287955625001034) (lf 8560181044298291658772) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3227913)) (node (node (lf 5972959257) (lf 1117024657909678192) (lf 5972959257) (lf 5972959257)) (node (lf 173731159187508) (lf 9371981935014948159574) (lf 173731159187508) (lf 173731159187508)) (node (lf 134705543946405) (lf 11811651632) (lf 134705543946405) (lf 134705543946405)) (lf 3522875)) (node (node (lf 125906229436579) (lf 8855464071760653877294) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047159881) (lf 124805575901196) (lf 7047159881) (lf 7047159881)) (lf 1958059) (lf 3506545))) (node (node (node (lf 303109) (lf 1080963975187660854) (lf 303109) (lf 303109)) (node (lf 1450159) (lf 8855419040162426601526) (lf 1450159) (lf 1450159)) (node (lf 48934106488855) (lf 15235481688) (lf 48934106488855) (lf 48934106488855)) (lf 136905775456473)) (node (node (lf 5435957261) (lf 1080983766396960858) (lf 5435957261) (lf 5435957261)) (node (lf 105015642742935) (lf 1035945568885194836) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810651) (lf 120956346138646) (lf 1810651) (lf 1810651)) (lf 3293461)) (node (node (lf 14698111115) (lf 810743596075876398) (lf 14698111115) (lf 14698111115)) (node (lf 12819308721) (lf 9150621008329054142554) (lf 12819308721) (lf 12819308721)) (node (lf 135805189808295) (lf 13288128572) (lf 135805189808295) (lf 135805189808295)) (lf 3342673)) (node (node (lf 127005875364007) (lf 8412535051706494795828) (lf 127005875364007) (lf 127005875364007)) (node (lf 1794251) (lf 1022431474152505358) (lf 1794251) (lf 1794251)) (lf 7449927759) (lf 3219847))) (node (node (node (lf 204807) (lf 131950455947342) (lf 204807) (lf 204807)) (node (lf 417811) (lf 9298194941127789690934) (lf 417811) (lf 417811)) (node (lf 8191327264458147414166) (lf 14496235532) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 208915598770268)) (node (node (lf 12013723795) (lf 131956428824688) (lf 12013723795) (lf 12013723795)) (node (lf 66524279119897) (lf 139653010145364) (lf 66524279119897) (lf 66524279119897)) (node (lf 140202833862871) (lf 12348489760) (lf 140202833862871) (lf 140202833862871)) (lf 3178789)) (node (node (lf 12819030159) (lf 123156979892270) (lf 12819030159) (lf 12819030159)) (node (lf 11953868501719538221060) (lf 1135033564967960678) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 66528037642281) (lf 8560181070686570725444) (lf 66528037642281) (lf 66528037642281)) (lf 3440987)) (node (node (lf 7046897705) (lf 8043744285419708792884) (lf 7046897705) (lf 7046897705)) (node (lf 52232104534087) (lf 1022407285701640218) (lf 52232104534087) (lf 52232104534087)) (lf 13577312605488242360368) (lf 100064618266629))) (node (node (node (lf 1646725) (lf 126452897726548) (lf 1646725) (lf 1646725)) (node (lf 11363446580124630417428) (lf 123159664312398) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 136903762043081) (lf 8560181040999756775438) (lf 136903762043081) (lf 136903762043081)) (lf 1148555360443678910)) (node (node (lf 10256777044238889312262) (lf 1117018060974129252) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 16711622837) (lf 1008926177660452950) (lf 16711622837) (lf 16711622837)) (node (lf 827491) (lf 8560181053094384680996) (lf 827491) (lf 827491)) (lf 3375413)) (node (node (lf 2617548835) (lf 9150548926545760272430) (lf 2617548835) (lf 2617548835)) (node (lf 127008023044291) (lf 9372081021903331885156) (lf 127008023044291) (lf 127008023044291)) (node (lf 9150634525732254580904) (lf 127558113624156) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3424615)) (node (node (lf 1400995) (lf 1144037462735044660) (lf 1400995) (lf 1400995)) (node (lf 132506252353681) (lf 1022425978070679588) (lf 132506252353681) (lf 132506252353681)) (lf 2007251) (lf 1080959577141149742))))) (node (node (node (node (node (lf 155653) (lf 1144009971790233646) (lf 155653) (lf 155653)) (node (lf 11812552868) (lf 9372062981116543303732) (lf 11812552868) (lf 11812552868)) (node (lf 6107619411) (lf 1044959919260631078) (lf 6107619411) (lf 6107619411)) (lf 1859795)) (node (node (lf 1646745) (lf 136348502523988) (lf 1646745) (lf 1646745)) (node (lf 134702591025317) (lf 123159932780622) (lf 134702591025317) (lf 134702591025317)) (node (lf 1008925627905540248) (lf 122055320911886) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3195139)) (node (node (lf 14429642899) (lf 1144039658738401380) (lf 14429642899) (lf 14429642899)) (node (lf 4094058523) (lf 9371927891819419615318) (lf 4094058523) (lf 4094058523)) (node (lf 1892579) (lf 96768163708966) (lf 1892579) (lf 1892579)) (lf 3522871)) (node (node (lf 11476983971) (lf 8855419035764380090414) (lf 11476983971) (lf 11476983971)) (node (lf 1035945575395639430) (lf 9372063008604333998182) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 893003) (lf 3359083))) (node (node (node (lf 1335431) (lf 100064618463286) (lf 1335431) (lf 1335431)) (node (lf 105015240155303) (lf 1116992771199762486) (lf 105015240155303) (lf 105015240155303)) (node (lf 51133264076821) (lf 12751495230) (lf 51133264076821) (lf 51133264076821)) (lf 17114783927)) (node (node (lf 9961593089371192508422) (lf 1080981567373705302) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 34638307581975) (lf 1135033558256894030) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224371956933029675210) (lf 84672461881366) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3244301)) (node (node (lf 12416393365) (lf 1144046255673950320) (lf 12416393365) (lf 12416393365)) (node (lf 69823216672815) (lf 9372062999808240975958) (lf 69823216672815) (lf 69823216672815)) (node (lf 1099004218327990436) (lf 118759067680816) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3195205)) (node (node (lf 1368103) (lf 9150666020136072118318) (lf 1368103) (lf 1368103)) (node (lf 14027399365) (lf 124807857881100) (lf 14027399365) (lf 14027399365)) (lf 1663147) (lf 3473779))) (node (node (node (lf 1105927) (lf 1144014369836744758) (lf 1105927) (lf 1105927)) (node (lf 1450153) (lf 1035951071812173878) (lf 1450153) (lf 1450153)) (node (lf 12617996332616565440534) (lf 10066509836) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 136904835801273)) (node (node (lf 14026940559) (lf 1144034160575987717) (lf 14026940559) (lf 14026940559)) (node (lf 9076653869361651925158) (lf 1026940568519524436) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2072797) (lf 91269800181786) (lf 2072797) (lf 2072797)) (lf 3277079)) (node (node (lf 14765211796) (lf 819750794927980590) (lf 14765211796) (lf 14765211796)) (node (lf 12752191664) (lf 9372026973210245202010) (lf 12752191664) (lf 12752191664)) (node (lf 9076870067985174806694) (lf 15570108476) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408215)) (node (node (lf 8486322024707295297670) (lf 9371765743541136310324) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120960239354052) (lf 1022408384810631188) (lf 120960239354052) (lf 120960239354052)) (lf 16175194343) (lf 3473789))) (node (node (node (lf 598033) (lf 139647037456462) (lf 598033) (lf 598033)) (node (lf 12282388627) (lf 9372062982216054931510) (lf 12282388627) (lf 12282388627)) (node (lf 1777753) (lf 82472901722126) (lf 1777753) (lf 1777753)) (lf 16980590836)) (node (node (lf 1220629) (lf 138553498501125) (lf 1220629) (lf 1220629)) (node (lf 12416639157) (lf 1144039658134208596) (lf 12416639157) (lf 12416639157)) (node (lf 17114587351) (lf 13959299104) (lf 17114587351) (lf 17114587351)) (lf 3162407)) (node (node (lf 122056126677134) (lf 963865983540953134) (lf 122056126677134) (lf 122056126677134)) (node (lf 15369543875) (lf 1135043460572610680) (lf 15369543875) (lf 15369543875)) (node (lf 136905372803303) (lf 8560226107782356140102) (lf 136905372803303) (lf 136905372803303)) (lf 3162463)) (node (node (lf 11879653541) (lf 9371909858729212428340) (lf 11879653541) (lf 11879653541)) (node (lf 100949364644899552838074382) (lf 90166597550112) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 132507124957360) (lf 810743599364210734)))) (node (node (node (node (lf 548871) (lf 98961684070407) (lf 548871) (lf 548871)) (node (lf 1441956) (lf 981884780365332534) (lf 1441956) (lf 1441956)) (node (lf 14698602707) (lf 15235153968) (lf 14698602707) (lf 14698602707)) (lf 16980582645)) (node (node (lf 1812045835) (lf 138547525812308) (lf 1812045835) (lf 1812045835)) (node (lf 1098979476296319140) (lf 1117012562409111630) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1794139) (lf 90169885884436) (lf 1794139) (lf 1794139)) (lf 3416479)) (node (node (lf 1677910037) (lf 1117019160351539302) (lf 1677910037) (lf 1677910037)) (node (lf 3422904347) (lf 1135030265761988694) (lf 3422904347) (lf 3422904347)) (node (lf 57731139018789) (lf 108862791794726) (lf 57731139018789) (lf 57731139018789)) (lf 3277113)) (node (node (lf 1351717) (lf 1026943872020545582) (lf 1351717) (lf 1351717)) (node (lf 5973286983) (lf 9372081028500401651824) (lf 5973286983) (lf 5973286983)) (lf 909355) (lf 3506539))) (node (node (node (lf 1597579) (lf 123157517213750) (lf 1597579) (lf 1597579)) (node (lf 8781505959783715651750) (lf 1008923976489680950) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12544200349672429731860) (lf 1044959921408114758) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 2039929)) (node (node (lf 1187857) (lf 1144031962157006934) (lf 1187857) (lf 1187857)) (node (lf 101717107957927) (lf 1144046255204073550) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956382669815962) (lf 96767089967126) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3244303)) (node (node (lf 6107127827) (lf 1135043453861691399) (lf 6107127827) (lf 6107127827)) (node (lf 1564847) (lf 1080987070501879898) (lf 1564847) (lf 1564847)) (node (lf 13208364209916567371814) (lf 12348522552) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3260743)) (node (node (lf 88859811084653856798556166) (lf 9372062977818008420398) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638077641) (lf 124809468690444) (lf 15638077641) (lf 15638077641)) (lf 8389501029) (lf 3375481))) (node (node (node (lf 581639) (lf 117656804573262) (lf 581639) (lf 581639)) (node (lf 16174686353) (lf 1144037462869262390) (lf 16174686353) (lf 16174686353)) (node (lf 135804250415255) (lf 11140382732) (lf 135804250415255) (lf 135804250415255)) (lf 9187586568371679461560)) (node (node (lf 1812127763) (lf 125359359041636) (lf 1812127763) (lf 1812127763)) (node (lf 9076653868811560468630) (lf 1135026961187029076) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825364451407) (lf 108861986488346) (lf 69825364451407) (lf 69825364451407)) (lf 3244315)) (node (node (lf 1802388) (lf 8412535048407959912494) (lf 1802388) (lf 1802388)) (node (lf 13356277955) (lf 1035953273654001764) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642343) (lf 8117540274411494113342) (lf 66528037642343) (lf 66528037642343)) (lf 3178841)) (node (node (lf 3825541159) (lf 1116991671688085556) (lf 3825541159) (lf 3825541159)) (node (lf 14765654212) (lf 1044959918052671508) (lf 14765654212) (lf 14765654212)) (lf 16040911023) (lf 3383707))) (node (node (node (lf 1187975) (lf 15033073671) (lf 1187975) (lf 1187975)) (node (lf 29140480991253) (lf 15033073742) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526426865689) (lf 90169483231246) (lf 66526426865689) (lf 66526426865689)) (lf 2089087)) (node (node (lf 10182981059645284720644) (lf 139653010202750) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12416639145) (lf 1144040757645852756) (lf 12416639145) (lf 12416639145)) (node (lf 123710025179345) (lf 15570108448) (lf 123710025179345) (lf 123710025179345)) (lf 3309863)) (node (node (lf 158331889188880) (lf 1080959575597416494) (lf 158331889188880) (lf 158331889188880)) (node (lf 47834058006599) (lf 9298194966416557129828) (lf 47834058006599) (lf 47834058006599)) (node (lf 136904835899593) (lf 122059079008326) (lf 136904835899593) (lf 136904835899593)) (lf 3375461)) (node (node (lf 15637815465) (lf 9298140896832749518900) (lf 15637815465) (lf 15637815465)) (node (lf 1513271052884049936) (lf 120952923586592) (lf 1513271052884049936) (lf 1513271052884049936)) (lf 811091) (lf 963865986829303854)))) (node (node (node (node (lf 286739) (lf 1035926879268028468) (lf 286739) (lf 286739)) (node (lf 26941189316623) (lf 1080963973643878454) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698569875) (lf 1044959920468590648) (lf 14698569875) (lf 14698569875)) (lf 16980549813)) (node (node (lf 13624270987) (lf 981902375571374166) (lf 13624270987) (lf 13624270987)) (node (lf 1098979476296204436) (lf 126458870415438) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 51133398278171) (lf 9932603412) (lf 51133398278171) (lf 51133398278171)) (lf 3383707)) (node (node (lf 2214797333) (lf 1144040757645852677) (lf 2214797333) (lf 2214797333)) (node (lf 1414163271698956314) (lf 9298185951520720978006) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 134705812644037) (lf 122056931524646) (lf 134705812644037) (lf 134705812644037)) (lf 3440955)) (node (node (lf 10773348927598900822020) (lf 1135030263077634094) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7047028805) (lf 124804636262412) (lf 7047028805) (lf 7047028805)) (lf 13355938164704931299370) (lf 3441009))) (node (node (node (lf 7158066364012550996100) (lf 1035927976698888197) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 62125695688745) (lf 1008926175512969270) (lf 62125695688745) (lf 62125695688745)) (node (lf 48934106587159) (lf 13959454800) (lf 48934106587159) (lf 48934106587159)) (lf 206716306915384)) (node (node (lf 5435957263) (lf 1026940570868416602) (lf 5435957263) (lf 5435957263)) (node (lf 135802102669463) (lf 981902372551442516) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101305051) (lf 108861718052886) (lf 15101305051) (lf 15101305051)) (lf 3195157)) (node (node (lf 1269899) (lf 1144052852743716988) (lf 1269899) (lf 1269899)) (node (lf 140200551833775) (lf 9150612001129799385178) (lf 140200551833775) (lf 140200551833775)) (node (lf 128108608413863) (lf 120958627840056) (lf 128108608413863) (lf 128108608413863)) (lf 3490127)) (node (node (lf 100617059360931) (lf 7896026217641687826484) (lf 100617059360931) (lf 100617059360931)) (node (lf 6107553867) (lf 1022398488803180558) (lf 6107553867) (lf 6107553867)) (lf 7584211023) (lf 3473785))) (node (node (node (lf 1630343) (lf 126450682937349) (lf 1630343) (lf 1630343)) (node (lf 450611) (lf 9298185933928534933558) (lf 450611) (lf 450611)) (node (lf 135804653068439) (lf 1044943972181000204) (lf 135804653068439) (lf 135804653068439)) (lf 2089211)) (node (node (lf 12013707411) (lf 126458870669414) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136297) (lf 131956428636244) (lf 66524279136297) (lf 66524279136297)) (node (lf 123710025195735) (lf 11140382752) (lf 123710025195735) (lf 123710025195735)) (lf 3277089)) (node (node (lf 12819062927) (lf 95663149400110) (lf 12819062927) (lf 12819062927)) (node (lf 14161633475) (lf 1144039664711090276) (lf 14161633475) (lf 14161633475)) (node (lf 66528037642341) (lf 122058542137406) (lf 66528037642341) (lf 66528037642341)) (lf 3342681)) (node (node (lf 7046766629) (lf 1116991671688134708) (lf 7046766629) (lf 7046766629)) (node (lf 52232238784583) (lf 1022425977131155478) (lf 52232238784583) (lf 52232238784583)) (lf 13577312605488510992464) (lf 3506559))) (node (node (node (lf 1187973) (lf 125353386082388) (lf 1187973) (lf 1187973)) (node (lf 33538661720085) (lf 136347495596110) (lf 33538661720085) (lf 33538661720085)) (node (lf 123709622509769) (lf 1044913185855340558) (lf 123709622509769) (lf 123709622509769)) (lf 1720444884026638398)) (node (node (lf 1237015) (lf 1080989263820882020) (lf 1237015) (lf 1237015)) (node (lf 136901614297241) (lf 1135043453861691476) (lf 136901614297241) (lf 136901614297241)) (node (lf 123709958095056) (lf 11006345252) (lf 123709958095056) (lf 123709958095056)) (lf 3457327)) (node (node (lf 158331889188880) (lf 1008923975952810030) (lf 158331889188880) (lf 158331889188880)) (node (lf 98530627489893313900199942) (lf 9372026978707803340900) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9150666052579048063176) (lf 127557308317776) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3506533)) (node (node (lf 352291) (lf 1080987067951743028) (lf 352291) (lf 352291)) (node (lf 15101206673) (lf 2056224) (lf 15101206673) (lf 15101206673)) (lf 2023669) (lf 1035923578652311557)))) (node (node (node (node (lf 1335429) (lf 1116991671687872519) (lf 1335429) (lf 1335429)) (node (lf 91277957943850287122169894) (lf 981884780365381686) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 48933972369429) (lf 120952923586620) (lf 48933972369429) (lf 48933972369429)) (lf 16712130775)) (node (node (lf 1171471) (lf 1035945568885194757) (lf 1171471) (lf 1171471)) (node (lf 34638441930775) (lf 139653010145358) (lf 34638441930775) (lf 34638441930775)) (node (lf 12765570287955624935450) (lf 108861583835156) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3260681)) (node (node (lf 5973155865) (lf 1117024658043895920) (lf 5973155865) (lf 5973155865)) (node (lf 1564735) (lf 9150666042126304673878) (lf 1564735) (lf 1564735)) (node (lf 1099005867797004484) (lf 104465416306736) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3195197)) (node (node (lf 12148088997) (lf 9150611976940543574062) (lf 12148088997) (lf 12148088997)) (node (lf 13490512069) (lf 124805710135308) (lf 13490512069) (lf 13490512069)) (lf 1859787) (lf 3539313))) (node (node (node (lf 565253) (lf 1116992772206690358) (lf 565253) (lf 565253)) (node (lf 16174686383) (lf 9150566945342316298294) (lf 16174686383) (lf 16174686383)) (node (lf 52232641372183) (lf 14764761180) (lf 52232641372183) (lf 52232641372183)) (lf 136905775325369)) (node (node (lf 3288604689) (lf 1135026961187028997) (lf 3288604689) (lf 3288604689)) (node (lf 135802505322663) (lf 1080981565829988436) (lf 135802505322663) (lf 135802505322663)) (node (lf 16980353243) (lf 122055857782806) (lf 16980353243) (lf 16980353243)) (lf 3326229)) (node (node (lf 14698111123) (lf 8043591159733843034158) (lf 14698111123) (lf 14698111123)) (node (lf 12752191664) (lf 9298194960918998990938) (lf 12752191664) (lf 12752191664)) (node (lf 9076870068535266394310) (lf 13959299132) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3375445)) (node (node (lf 6715398561535624495238) (lf 8486322028001467220020) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1663115) (lf 15234875406) (lf 1663115) (lf 1663115)) (lf 7449927727) (lf 3375485))) (node (node (node (lf 335879) (lf 136348502523982) (lf 335879) (lf 335879)) (node (lf 12282405043) (lf 9150666024534118629430) (lf 12282405043) (lf 12282405043)) (node (lf 9076798002144061571222) (lf 14898937868) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 208915598770236)) (node (node (lf 14161207443) (lf 136354475212805) (lf 14161207443) (lf 14161207443)) (node (lf 11511025036863824265240) (lf 1035953265466703956) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15101321431) (lf 120952453562400) (lf 15101321431) (lf 15101321431)) (lf 3195173)) (node (node (lf 14966513807) (lf 1026916379263615022) (lf 14966513807) (lf 14966513807)) (node (lf 11953940559313576148996) (lf 1144040764222718054) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108807751456828358694338600) (lf 108864805060676) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3473755)) (node (node (lf 11342766245) (lf 1008923976355463220) (lf 11342766245) (lf 11342766245)) (node (lf 43435743043599) (lf 1022425977399590938) (lf 43435743043599) (lf 43435743043599)) (lf 13577312604388730732592) (lf 125353386082309))) (node (node (node (lf 1253521) (lf 131950321729620) (lf 1253521) (lf 1253521)) (node (lf 101716973740197) (lf 1035945568885194830) (lf 101716973740197) (lf 101716973740197)) (node (lf 136903762043033) (lf 108861181181966) (lf 136903762043033) (lf 136903762043033)) (lf 1148555360443547838)) (node (node (lf 12282175639) (lf 1135032458745249797) (lf 12282175639) (lf 12282175639)) (node (lf 16711622825) (lf 8412697199984778100822) (lf 16711622825) (lf 16711622825)) (node (lf 843875) (lf 108862657576996) (lf 843875) (lf 843875)) (lf 3424565)) (node (node (lf 2885984291) (lf 9298122879135705120814) (lf 2885984291) (lf 2885984291)) (node (lf 963880284776317062) (lf 9150666050922397696102) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9150666052579047833768) (lf 127558247841886) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3457383)) (node (node (lf 1400971) (lf 9150666023434607001652) (lf 1400971) (lf 1400971)) (node (lf 1080987069898621072) (lf 1022435873675477028) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 2007219) (lf 1116988374025961518))))) (node (node (node (node (node (lf 548869) (lf 1144009971924451374) (lf 548869) (lf 548869)) (node (lf 11812552868) (lf 9372080995515052818484) (lf 11812552868) (lf 11812552868)) (node (lf 5839151171) (lf 1022418282294476848) (lf 5839151171) (lf 5839151171)) (lf 1859763)) (node (node (lf 1646761) (lf 138546787287045) (lf 1646761) (lf 1646761)) (node (lf 134702591025301) (lf 1026940568519524430) (lf 134702591025301) (lf 134702591025301)) (node (lf 1117015867454570648) (lf 127552879132686) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3227907)) (node (node (lf 14429905047) (lf 1080990361923141637) (lf 14429905047) (lf 14429905047)) (node (lf 4093992987) (lf 1035951073959657558) (lf 4093992987) (lf 4093992987)) (node (lf 1859779) (lf 101166210285606) (lf 1859779) (lf 1859779)) (lf 3178809)) (node (node (lf 12013854883) (lf 9150566940944269787182) (lf 12013854883) (lf 12013854883)) (node (lf 1646665) (lf 9372081023002843512934) (lf 1646665) (lf 1646665)) (lf 892971) (lf 3391851))) (node (node (node (lf 1597575) (lf 100064618512438) (lf 1597575) (lf 1597575)) (node (lf 97318524477583) (lf 1135007169977679926) (lf 97318524477583) (lf 97318524477583)) (node (lf 48933972254741) (lf 15235317828) (lf 48933972254741) (lf 48933972254741)) (lf 16577781975)) (node (node (lf 9961593105863934074886) (lf 1117010364392734806) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 11437260579666835947558) (lf 1144040757645852750) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 9224371956933029675162) (lf 10066591766) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3260685)) (node (node (lf 14563877013) (lf 1144046255808168048) (lf 14563877013) (lf 14563877013)) (node (lf 12819292335) (lf 9372081014206750490710) (lf 12819292335) (lf 12819292335)) (node (lf 1892455) (lf 120958090969136) (lf 1892455) (lf 1892455)) (lf 3260741)) (node (node (lf 30239724216359) (lf 9298239972726016966702) (lf 30239724216359) (lf 30239724216359)) (node (lf 14564270277) (lf 124808529051660) (lf 14564270277) (lf 14564270277)) (lf 1126030763894587562) (lf 3506547))) (node (node (node (lf 122887) (lf 1144014369366392839) (lf 122887) (lf 122887)) (node (lf 1450129) (lf 1080987068085960758) (lf 1450129) (lf 1450129)) (node (lf 119311441748119) (lf 10334978060) (lf 119311441748119) (lf 119311441748119)) (lf 1121531563521933528)) (node (node (lf 14027202705) (lf 1144034161046044762) (lf 14027202705) (lf 14027202705)) (node (lf 9076653869361651925142) (lf 1035947767908483156) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826911) (lf 96767358402586) (lf 1826911) (lf 1826911)) (lf 3293463)) (node (node (lf 14765211796) (lf 819750795330633774) (lf 14765211796) (lf 14765211796)) (node (lf 1507504) (lf 9298276025712291807322) (lf 1507504) (lf 1507504)) (node (lf 1908841) (lf 107764890763326) (lf 1908841) (lf 1908841)) (lf 3424599)) (node (node (lf 1384489) (lf 981883680853704756) (lf 1384489) (lf 1384489)) (node (lf 13960298692) (lf 1022425976996937748) (lf 13960298692) (lf 13960298692)) (lf 17114734831) (lf 3506557))) (node (node (node (lf 335897) (lf 117656804573268) (lf 335897) (lf 335897)) (node (lf 819754100241744018) (lf 9372080996614564446262) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 66526426882133) (lf 84671925010446) (lf 66526426882133) (lf 66526426882133)) (lf 139105000128732)) (node (node (lf 10182836929063844724740) (lf 138553498574972) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101717107974313) (lf 1080990361923141716) (lf 101717107974313) (lf 101717107974313)) (node (lf 1144037465621479638) (lf 14496235552) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3211559)) (node (node (lf 122058542629014) (lf 981880382318870574) (lf 122058542629014) (lf 122058542629014)) (node (lf 15369576645) (lf 1144050659827368056) (lf 15369576645) (lf 15369576645)) (node (lf 132506789404873) (lf 114362497499206) (lf 132506789404873) (lf 132506789404873)) (lf 3244383)) (node (node (lf 12416524453) (lf 1008926175378751540) (lf 12416524453) (lf 12416524453)) (node (lf 1712209) (lf 124806918242336) (lf 1712209) (lf 1712209)) (lf 1085498367650955440) (lf 819750798753185838)))) (node (node (node (node (lf 155659) (lf 963869285364187188) (lf 155659) (lf 155659)) (node (lf 1433647) (lf 123157516763190) (lf 1433647) (lf 1433647)) (node (lf 14430134467) (lf 16845766704) (lf 14430134467) (lf 14430134467)) (lf 16712114405)) (node (node (lf 1812062219) (lf 139646903238740) (lf 1812062219) (lf 1812062219)) (node (lf 1098979476296319124) (lf 1135026961187029070) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 52233044189267) (lf 91269397528596) (lf 52233044189267) (lf 52233044189267)) (lf 3482023)) (node (node (lf 2214797335) (lf 1117019160485757030) (lf 2214797335) (lf 2214797335)) (node (lf 1414164371881738282) (lf 1144037465016746070) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 13134568226422340206660) (lf 114360350015526) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3309881)) (node (node (lf 10773132748219717271556) (lf 1035951071275302958) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 7047028807) (lf 9372081032898448162936) (lf 7047028807) (lf 7047028807)) (lf 811083) (lf 3285391))) (node (node (node (lf 1335443) (lf 123157517230134) (lf 1335443) (lf 1335443)) (node (lf 8781505959783715618958) (lf 8412679167994082541622) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12544182333624451366932) (lf 13288366150) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 66527500640313)) (node (node (lf 1140973581) (lf 123159933132890) (lf 1140973581) (lf 1140973581)) (node (lf 101717107957911) (lf 1135043453861691470) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810525) (lf 101165136543766) (lf 1810525) (lf 1810525)) (lf 3260687)) (node (node (lf 6107127819) (lf 1135043454599921784) (lf 6107127819) (lf 6107127819)) (node (lf 17114325167) (lf 1117015867520909402) (lf 17114325167) (lf 17114325167)) (node (lf 13208364209366475784230) (lf 8117423177522647384120) (lf 13208364209366475784230) (lf 13208364209366475784230)) (lf 3342663)) (node (node (lf 88859811120682653817520134) (lf 9372080992216517935150) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638143177) (lf 127558583386124) (lf 15638143177) (lf 15638143177)) (lf 1957999) (lf 3408249))) (node (node (node (lf 1171591) (lf 119855827861582) (lf 1171591) (lf 1171591)) (node (lf 1466419) (lf 8486529194683838267446) (lf 1466419) (lf 1466419)) (node (lf 122609976631447) (lf 11811553292) (lf 122609976631447) (lf 122609976631447)) (lf 1121531562716496056)) (node (node (lf 3422740499) (lf 125359358771207) (lf 3422740499) (lf 3422740499)) (node (lf 1515577) (lf 1144034160575987796) (lf 1515577) (lf 1515577)) (node (lf 69825364418639) (lf 114359544709146) (lf 69825364418639) (lf 69825364418639)) (lf 3178785)) (node (node (lf 10403111055) (lf 8855256906177794457646) (lf 10403111055) (lf 10403111055)) (node (lf 14161584323) (lf 1080989269927788644) (lf 14161584323) (lf 14161584323)) (node (lf 62129454243913) (lf 118760007204926) (lf 62129454243913) (lf 62129454243913)) (lf 3211609)) (node (node (lf 7046766631) (lf 981883680853753908) (lf 7046766631) (lf 7046766631)) (node (lf 44535523139655) (lf 15234924564) (lf 44535523139655) (lf 44535523139655)) (lf 17114718383) (lf 3408255))) (node (node (node (lf 1253511) (lf 15033491540) (lf 1253511) (lf 1253511)) (node (lf 33538930286629) (lf 125351037141070) (lf 33538930286629) (lf 33538930286629)) (node (lf 12691760790363645214744) (lf 91268994875406) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 210015244632158)) (node (node (lf 12147925139) (lf 139653010219134) (lf 12147925139) (lf 12147925139)) (node (lf 12416639129) (lf 1117024657037197396) (lf 12416639129) (lf 12416639129)) (node (lf 123709890961617) (lf 91270471270436) (lf 123709890961617) (lf 123709890961617)) (lf 3326247)) (node (node (lf 158331889188880) (lf 1116988373153251374) (lf 158331889188880) (lf 158331889188880)) (node (lf 56630151028807) (lf 9371981942711529554020) (lf 56630151028807) (lf 56630151028807)) (node (lf 136904835899561) (lf 127556637229126) (lf 136904835899561) (lf 136904835899561)) (lf 3391845)) (node (node (lf 15637881001) (lf 9371927873127721943092) (lf 15637881001) (lf 15637881001)) (node (lf 15101206729) (lf 122052435230752) (lf 15101206729) (lf 15101206729)) (lf 811059) (lf 981880385338818606)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080962875541815348) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 34637904994319) (lf 1116992771199713334) (lf 34637904994319) (lf 34637904994319)) (node (lf 981902380672499858) (lf 15235219512) (lf 981902380672499858) (lf 981902380672499858)) (lf 16443547829)) (node (node (lf 909820593553129611) (lf 123159664697430) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 1499191) (lf 131956428636238) (lf 1499191) (lf 1499191)) (node (lf 51133398212635) (lf 8191237155624174780436) (lf 51133398212635) (lf 51133398212635)) (lf 3178761)) (node (node (lf 3825410069) (lf 1144040758115811430) (lf 3825410069) (lf 3825410069)) (node (lf 1414164371210584090) (lf 9371972927815693402198) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 134705812644005) (lf 127554489745446) (lf 134705812644005) (lf 134705812644005)) (lf 3473723)) (node (node (lf 12148056227) (lf 1144037462332391470) (lf 12148056227) (lf 12148056227)) (node (lf 5973352521) (lf 124804904730636) (lf 5973352521) (lf 5973352521)) (lf 1958115) (lf 3457393))) (node (node (node (lf 106501) (lf 1035927978913873974) (lf 106501) (lf 106501)) (node (lf 62125695688721) (lf 8412697182392592056374) (lf 62125695688721) (lf 62125695688721)) (node (lf 52232775721031) (lf 1044959922616074328) (lf 52232775721031) (lf 52232775721031)) (lf 1693419987324829752)) (node (node (lf 2214731789) (lf 1035947767908483077) (lf 2214731789) (lf 2214731789)) (node (lf 105015642841255) (lf 123159664312404) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101305051) (lf 114359276273686) (lf 15101305051) (lf 15101305051)) (lf 3227925)) (node (node (lf 1794203) (lf 1144052852273938439) (lf 1794203) (lf 1794203)) (node (lf 17114325175) (lf 9298185953719744233562) (lf 17114325175) (lf 17114325175)) (node (lf 135805726941383) (lf 12751192124) (lf 135805726941383) (lf 135805726941383)) (lf 3244369)) (node (node (lf 127005338427555) (lf 8043600170231632674868) (lf 127005338427555) (lf 127005338427555)) (node (lf 5302214667) (lf 1022407284896333838) (lf 5302214667) (lf 5302214667)) (lf 7584210991) (lf 3506553))) (node (node (node (lf 57349) (lf 126452897726542) (lf 57349) (lf 57349)) (node (lf 3691405347) (lf 9371972910223507357750) (lf 3691405347) (lf 3691405347)) (node (lf 135804116066455) (lf 13288128524) (lf 135804116066455) (lf 135804116066455)) (lf 2056411)) (node (node (lf 14161191059) (lf 126458870685798) (lf 14161191059) (lf 14161191059)) (node (lf 66524279136281) (lf 136354475212884) (lf 66524279136281) (lf 66524279136281)) (node (lf 140202833862875) (lf 11811553312) (lf 140202833862875) (lf 140202833862875)) (lf 3293473)) (node (node (lf 14966546575) (lf 963865983540903982) (lf 14966546575) (lf 14966546575)) (node (lf 1613893) (lf 1080990369439416422) (lf 1613893) (lf 1613893)) (node (lf 62129454227497) (lf 127556100358206) (lf 62129454227497) (lf 62129454227497)) (lf 3359067)) (node (node (lf 3825606697) (lf 1135006070466052148) (lf 3825606697) (lf 3825606697)) (node (lf 44535523106831) (lf 1022431474689376278) (lf 44535523106831) (lf 44535523106831)) (lf 13577312605488510992432) (lf 3539327))) (node (node (node (lf 1253509) (lf 126450682986501) (lf 1253509) (lf 1253509)) (node (lf 11363464596172608782372) (lf 138546787287118) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 136904298930391) (lf 9529950222) (lf 136904298930391) (lf 136904298930391)) (lf 1720444884026638398)) (node (node (lf 10256632912558071889926) (lf 1117018060839911524) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12416622761) (lf 1144050653250650196) (lf 12416622761) (lf 12416622761)) (node (lf 123709958062288) (lf 104464611000356) (lf 123709958062288) (lf 123709958062288)) (lf 3522863)) (node (node (lf 158331889188880) (lf 8412679163596036030510) (lf 158331889188880) (lf 158331889188880)) (node (lf 98531217821732469624815622) (lf 9298276031209849946212) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9150666052579048063144) (lf 120960775323736) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3359079)) (node (node (lf 352267) (lf 1117015864970772532) (lf 352267) (lf 352267)) (node (lf 16174948497) (lf 1022408385884373028) (lf 16174948497) (lf 16174948497)) (lf 2056437) (lf 1035923580867362862)))) (node (node (node (node (lf 1597573) (lf 1135006070465789957) (lf 1597573) (lf 1597573)) (node (lf 91277957943850287122169870) (lf 123157516812342) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 51132995625029) (lf 811068) (lf 51132995625029) (lf 51132995625029)) (lf 16712130743)) (node (node (lf 43433863553039) (lf 1035945568885194759) (lf 43433863553039) (lf 43433863553039)) (node (lf 31339772698647) (lf 1080989262411497550) (lf 31339772698647) (lf 31339772698647)) (node (lf 12765561280206010400794) (lf 118757188632596) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3293449)) (node (node (lf 10268893333) (lf 1135039056419192944) (lf 10268893333) (lf 10268893333)) (node (lf 4228309039) (lf 9298239994716249522262) (lf 4228309039) (lf 4228309039)) (node (lf 1099005867797004452) (lf 107763951239216) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3244349)) (node (node (lf 15369314469) (lf 9298185929530488422446) (lf 15369314469) (lf 15369314469)) (node (lf 14027399367) (lf 124806918242316) (lf 14027399367) (lf 14027399367)) (lf 1859755) (lf 3359091))) (node (node (node (lf 1220741) (lf 1135007170581987382) (lf 1220741) (lf 1220741)) (node (lf 11879702697) (lf 9298140897932261146678) (lf 11879702697) (lf 11879702697)) (node (lf 12617996333166656897094) (lf 15571116136) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 136905641238745)) (node (node (lf 5436088337) (lf 1135026961791287386) (lf 5436088337) (lf 5436088337)) (node (lf 135802505322647) (lf 1117010363385823316) (lf 135802505322647) (lf 135802505322647)) (node (lf 16980386013) (lf 127553416003606) (lf 16980386013) (lf 16980386013)) (lf 3162391)) (node (node (lf 14698111115) (lf 1008905284254859310) (lf 14698111115) (lf 14698111115)) (node (lf 12752191664) (lf 9371981937213971415130) (lf 12752191664) (lf 12752191664)) (node (lf 9076870068535266394278) (lf 14496235580) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424597)) (node (node (lf 8486285992611741450374) (lf 8855256909476329340980) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14698504387) (lf 16845488142) (lf 14698504387) (lf 14698504387)) (lf 8523735119) (lf 3391869))) (node (node (node (lf 598023) (lf 138547391594574) (lf 598023) (lf 598023)) (node (lf 12148170915) (lf 9298239977124063477814) (lf 12148170915) (lf 12148170915)) (node (lf 9076770979996205891734) (lf 15570108428) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 208915598639164)) (node (node (lf 12013756563) (lf 136354475319416) (lf 12013756563) (lf 12013756563)) (node (lf 94300641405253634983526424) (lf 1080989262411497556) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 17114603743) (lf 491552) (lf 17114603743) (lf 17114603743)) (lf 3227941)) (node (node (lf 14966841495) (lf 1116988373153202222) (lf 14966841495) (lf 14966841495)) (node (lf 97926681115941660810297348) (lf 1117024664016584816) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132506789404901) (lf 8560226106682844512324) (lf 132506789404901) (lf 132506789404901)) (lf 3490139)) (node (node (lf 11879653543) (lf 8855401024664405458996) (lf 11879653543) (lf 11879653543)) (node (lf 52232104501263) (lf 1022431474957811738) (lf 52232104501263) (lf 52232104501263)) (lf 132507192074449) (lf 126452897726469))) (node (node (node (lf 1384593) (lf 131950455947348) (lf 1384593) (lf 1384593)) (node (lf 101716973740181) (lf 1080981565829988430) (lf 101716973740181) (lf 101716973740181)) (node (lf 136904298930377) (lf 114358739402766) (lf 136904298930377) (lf 136904298930377)) (lf 1148555359906676926)) (node (node (lf 14429659287) (lf 1135032459349426276) (lf 14429659287) (lf 14429659287)) (node (lf 16711622809) (lf 8855419057754612645974) (lf 16711622809) (lf 16711622809)) (node (lf 811075) (lf 120957285662756) (lf 811075) (lf 811075)) (lf 3408183)) (node (node (lf 11208532131) (lf 9371909855430677545006) (lf 11208532131) (lf 11208532131)) (node (lf 1035937878814244998) (lf 9298240003512342544486) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 9150666052578913616040) (lf 3506535)) (node (node (lf 11745452195) (lf 9298239976024551850036) (lf 11745452195) (lf 11745452195)) (node (lf 1728595) (lf 1044959919126413348) (lf 1728595) (lf 1728595)) (lf 2023651) (lf 1116988374160179246))))) (node (node (node (node (node (lf 90119) (lf 819754097153851444) (lf 90119) (lf 90119)) (node (lf 1441962) (lf 100061195911222) (lf 1441962) (lf 1441962)) (node (lf 6107586627) (lf 1044959919931719728) (lf 6107586627) (lf 6107586627)) (lf 1728691)) (node (node (lf 7379454317793767374980) (lf 138547391594580) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 134702322458773) (lf 1035947767908483150) (lf 134702322458773) (lf 134702322458773)) (node (lf 1117012018962432152) (lf 990873288056242196) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3260675)) (node (node (lf 7896026202252887867526) (lf 1080990363332509798) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4228276267) (lf 1080987070233444438) (lf 4228276267) (lf 4228276267)) (node (lf 1859747) (lf 11140562982) (lf 1859747) (lf 1859747)) (lf 3211577)) (node (node (lf 12013887651) (lf 9298140893534214635566) (lf 12013887651) (lf 12013887651)) (node (lf 4899528773) (lf 9298276037806919712880) (lf 4899528773) (lf 4899528773)) (lf 909411) (lf 3441003))) (node (node (node (lf 1204363) (lf 963870384875814966) (lf 1204363) (lf 1204363)) (node (lf 131403519221927) (lf 1144014369366638646) (lf 131403519221927) (lf 131403519221927)) (node (lf 51132995510293) (lf 1022431477910601798) (lf 51132995510293) (lf 51132995510293)) (lf 16577781943)) (node (node (lf 11745222795) (lf 1135024762902249558) (lf 11745222795) (lf 11745222795)) (node (lf 11437260579666835947542) (lf 1117024657037197390) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 9224371956933029609626) (lf 90170020102166) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3326221)) (node (node (lf 14564139161) (lf 1135043453861691397) (lf 14564139161) (lf 14564139161)) (node (lf 1564855) (lf 1026943874973335642) (lf 1564855) (lf 1564855)) (node (lf 57731273252903) (lf 122057602613296) (lf 57731273252903) (lf 57731273252903)) (lf 3342661)) (node (node (lf 56628540203047) (lf 9372026949020989390894) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638012101) (lf 124809065988108) (lf 15638012101) (lf 15638012101)) (lf 7584194661) (lf 3539315))) (node (node (node (lf 188423) (lf 1144014369970962486) (lf 188423) (lf 188423)) (node (lf 1974449) (lf 1117015865104990262) (lf 1974449) (lf 1974449)) (node (lf 122610110881943) (lf 262156) (lf 122610110881943) (lf 122610110881943)) (lf 1121531563521933496)) (node (node (lf 1543675923) (lf 1144034160575987719) (lf 1543675923) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 1080983764853276756) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909938767) (lf 101165404979226) (lf 52232909938767) (lf 52232909938767)) (lf 3326231)) (node (node (lf 1802394) (lf 8043600166933097791534) (lf 1802394) (lf 1802394)) (node (lf 1597507) (lf 9372063002007264231514) (lf 1597507) (lf 1597507)) (node (lf 62129454243941) (lf 108864402407486) (lf 62129454243941) (lf 62129454243941)) (lf 3473751)) (node (node (lf 2751782949) (lf 123157382545460) (lf 2751782949) (lf 2751782949)) (node (lf 14765654218) (lf 1022431474555158548) (lf 14765654218) (lf 14765654218)) (lf 16175194287) (lf 3539325))) (node (node (node (lf 598057) (lf 15033073669) (lf 598057) (lf 598057)) (node (lf 1482805) (lf 117653516222542) (lf 1482805) (lf 1482805)) (node (lf 66526426882121) (lf 9529720846) (lf 66526426882121) (lf 66526426882121)) (lf 16980590812)) (node (node (lf 10182981044251920580612) (lf 138553498501127) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101717107974297) (lf 1117019159478976596) (lf 101717107974297) (lf 101717107974297)) (node (lf 123710025212121) (lf 14764703776) (lf 123710025212121) (lf 123710025212121)) (lf 3227943)) (node (node (lf 122058542629006) (lf 123156979941422) (lf 122058542629006) (lf 122058542629006)) (node (lf 1026930679425286276) (lf 1144052858850623612) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136904835915977) (lf 118760544075846) (lf 136904835915977) (lf 136904835915977)) (lf 3318163)) (node (node (lf 15637749925) (lf 8855419039062914973748) (lf 15637749925) (lf 15637749925)) (node (lf 62127843434513) (lf 104460248924192) (lf 62127843434513) (lf 62127843434513)) (lf 132507124760752) (lf 95666571952174)))) (node (node (node (node (lf 286731) (lf 123157382996020) (lf 286731) (lf 286731)) (node (lf 26941189349415) (lf 1026920777310126134) (lf 26941189349415) (lf 26941189349415)) (node (lf 14430134419) (lf 1022425979412856888) (lf 14430134419) (lf 14430134419)) (lf 16712114357)) (node (node (lf 2885804043) (lf 139647037456468) (lf 2885804043) (lf 2885804043)) (node (lf 9002839869819446395028) (lf 1144034160575987790) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52233044189259) (lf 96766955749396) (lf 52233044189259) (lf 52233044189259)) (lf 3514795)) (node (node (lf 3825410071) (lf 1135033558256893957) (lf 3825410071) (lf 3825410071)) (node (lf 1414164371881738266) (lf 8855464093750886432854) (lf 1414164371881738266) (lf 1414164371881738266)) (node (lf 13134568226422340206628) (lf 118758396592166) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3359035)) (node (node (lf 10773348921001831055364) (lf 1080987067549089838) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5436416069) (lf 124804099325964) (lf 5436416069) (lf 5436416069)) (lf 811051) (lf 3375473))) (node (node (node (lf 1597587) (lf 1026920779524898870) (lf 1597587) (lf 1597587)) (node (lf 8781505959233624260750) (lf 8855401025763917086774) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12544200348022960848916) (lf 1022435876628267088) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 206716307046488)) (node (node (lf 2214731791) (lf 123159933149274) (lf 2214731791) (lf 2214731791)) (node (lf 105015777091735) (lf 1144050653250650190) (lf 105015777091735) (lf 105015777091735)) (node (lf 68725718605909) (lf 10066821142) (lf 68725718605909) (lf 68725718605909)) (lf 3326223)) (node (node (lf 1270064574753816586) (lf 1144050653720461432) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 2089151) (lf 1135030266030424154) (lf 2089151) (lf 2089151)) (node (lf 131407277777095) (lf 108863999754296) (lf 131407277777095) (lf 131407277777095)) (lf 3408207)) (node (node (lf 88859811120685952419553286) (lf 819754093462863924) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1663051) (lf 1859596) (lf 1663051) (lf 1663051)) (lf 7584211047) (lf 3424633))) (node (node (node (lf 1237127) (lf 15033491534) (lf 1237127) (lf 1237127)) (node (lf 3691421747) (lf 8855464076158700388406) (lf 3691421747) (lf 3691421747)) (node (lf 118211661586583) (lf 12348489740) (lf 118211661586583) (lf 118211661586583)) (lf 1121530463204868280)) (node (node (lf 10134659219) (lf 125359359058020) (lf 10134659219) (lf 10134659219)) (node (lf 31339772813353) (lf 125359358771284) (lf 31339772813353) (lf 31339772813353)) (node (lf 1576312102422495310) (lf 118757591285786) (lf 1576312102422495310) (lf 1576312102422495310)) (lf 3211553)) (node (node (lf 12819062935) (lf 9150404811357684154414) (lf 12819062935) (lf 12819062935)) (node (lf 13624729795) (lf 1117018066946818148) (lf 13624729795) (lf 13624729795)) (node (lf 62129454243881) (lf 8560280146579838173246) (lf 62129454243881) (lf 62129454243881)) (lf 3227993)) (node (node (lf 3288670245) (lf 123157382594612) (lf 3288670245) (lf 3288670245)) (node (lf 52232238784587) (lf 1022407285433204758) (lf 52232238784587) (lf 52232238784587)) (lf 1144046262788341934) (lf 3441023))) (node (node (node (lf 1384583) (lf 125353251864660) (lf 1384583) (lf 1384583)) (node (lf 33538930286613) (lf 126450682986574) (lf 33538930286613) (lf 33538930286613)) (node (lf 12691900403601495359512) (lf 96766553096206) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 210015244632126)) (node (node (lf 12147957909) (lf 1035953267547095140) (lf 12147957909) (lf 12147957909)) (node (lf 16711622839) (lf 1135039055815114836) (lf 16711622839) (lf 16711622839)) (node (lf 1013431976714764496) (lf 96768029491236) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3408175)) (node (node (lf 19327623192) (lf 1135002771931168814) (lf 19327623192) (lf 19327623192)) (node (lf 56630687899719) (lf 9150666049822886068324) (lf 56630687899719) (lf 56630687899719)) (node (lf 136905372803273) (lf 120960238452816) (lf 136905372803273) (lf 136905372803273)) (lf 3424613)) (node (node (lf 1400875) (lf 1026943872423198772) (lf 1400875) (lf 1400875)) (node (lf 16174948553) (lf 811040) (lf 16174948553) (lf 16174948553)) (lf 679987) (lf 123156980359214)))) (node (node (node (node (lf 1138821) (lf 1080962875676033076) (lf 1138821) (lf 1138821)) (node (lf 25841409253391) (lf 1135007169977630774) (lf 25841409253391) (lf 25841409253391)) (node (lf 51133264076883) (lf 104460248924220) (lf 51133264076883) (lf 51133264076883)) (lf 17114800375)) (node (node (lf 1206973497100812292) (lf 123159664713814) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 34638441930803) (lf 136354475212878) (lf 34638441930803) (lf 34638441930803)) (node (lf 50033349713947) (lf 107762072190996) (lf 50033349713947) (lf 50033349713947)) (lf 3211529)) (node (node (lf 3825475609) (lf 1144040758250029158) (lf 3825475609) (lf 3825475609)) (node (lf 8389107765) (lf 8855473100950141190230) (lf 8389107765) (lf 8389107765)) (node (lf 128108474179749) (lf 101166881374256) (lf 128108474179749) (lf 128108474179749)) (lf 3506491)) (node (node (lf 15369281699) (lf 8486529190285791756334) (lf 15369281699) (lf 15369281699)) (node (lf 7047094345) (lf 6644039692) (lf 7047094345) (lf 7047094345)) (lf 1958091) (lf 3482023))) (node (node (node (lf 172037) (lf 1080963975053443126) (lf 172037) (lf 172037)) (node (lf 1369121227842846736) (lf 8486484158687564480566) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 52232775720983) (lf 14496325720) (lf 52232775720983) (lf 52232775720983)) (lf 1693419987324829752)) (node (node (lf 3288473613) (lf 1080983766262743130) (lf 3288473613) (lf 3288473613)) (node (lf 100617327796375) (lf 1026938369496236116) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980353243) (lf 118757322850326) (lf 16980353243) (lf 16980353243)) (lf 3277077)) (node (node (lf 14698111123) (lf 1144052852877934716) (lf 14698111123) (lf 14698111123)) (node (lf 17114325167) (lf 9371972930014716657754) (lf 17114325167) (lf 17114325167)) (node (lf 131407143297191) (lf 13153894460) (lf 131407143297191) (lf 131407143297191)) (lf 3260753)) (node (node (lf 127005875298467) (lf 1008906384169156660) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663171) (lf 1022425976594284558) (lf 1663171) (lf 1663171)) (lf 8523735143) (lf 3187075))) (node (node (node (lf 139271) (lf 131950321729614) (lf 139271) (lf 139271)) (node (lf 417827) (lf 8855473083357955145782) (lf 417827) (lf 417827)) (node (lf 9076798002144061571270) (lf 13959299084) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2072701)) (node (node (lf 10403111059) (lf 131956428808304) (lf 10403111059) (lf 10403111059)) (node (lf 66524279119913) (lf 138553498501204) (lf 66524279119913) (lf 66524279119913)) (node (lf 15101321435) (lf 990893079265738784) (lf 15101321435) (lf 15101321435)) (lf 3326241)) (node (node (lf 14966841499) (lf 981880382318821422) (lf 14966841499) (lf 14966841499)) (node (lf 55531042054213) (lf 1117019166458445926) (lf 55531042054213) (lf 55531042054213)) (node (lf 66528037642313) (lf 7674737355146901635140) (lf 66528037642313) (lf 66528037642313)) (lf 3391835)) (node (node (lf 7046832169) (lf 1144013269855010868) (lf 7046832169) (lf 7046832169)) (node (lf 52232238784527) (lf 1044959918186889238) (lf 52232238784527) (lf 52232238784527)) (lf 13577312605488510795824) (lf 98965106622469))) (node (node (node (lf 1384581) (lf 126452763508820) (lf 1384581) (lf 1384581)) (node (lf 11363464596172608782356) (lf 139646433132622) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 123709622509721) (lf 107761669537806) (lf 123709622509721) (lf 123709622509721)) (lf 1148555360443678942)) (node (node (lf 10256777027746147745798) (lf 1117018059967332359) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12416622745) (lf 1144052852273938516) (lf 12416622745) (lf 12416622745)) (node (lf 123709823844560) (lf 107763145932836) (lf 123709823844560) (lf 123709823844560)) (lf 3309873)) (node (node (lf 1335331) (lf 8855401021365870575662) (lf 1335331) (lf 1335331)) (node (lf 127008023060679) (lf 9372063007504822370404) (lf 127008023060679) (lf 127008023060679)) (node (lf 8855486620552901755048) (lf 122060555403356) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3408231)) (node (node (lf 1433771) (lf 1135030263480287284) (lf 1433771) (lf 1433771)) (node (lf 132506252353737) (lf 1022418281489170468) (lf 132506252353737) (lf 132506252353737)) (lf 2007267) (lf 1080959577006932014)))) (node (node (node (node (lf 1138823) (lf 1135006071070359604) (lf 1138823) (lf 1138823)) (node (lf 91277957943849737030778894) (lf 1026920777310175286) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51132995624981) (lf 2056252) (lf 51132995624981) (lf 51132995624981)) (lf 17114783975)) (node (node (lf 43433863536651) (lf 1035945571099918422) (lf 43433863536651) (lf 43433863536651)) (node (lf 34638307680295) (lf 1117018059967332430) (lf 34638307680295) (lf 34638307680295)) (node (lf 12765570287405265141786) (lf 120956211920916) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3326217)) (node (node (lf 12416393367) (lf 1135039055815114759) (lf 12416393367) (lf 12416393367)) (node (lf 8523341879) (lf 9372026971011221946454) (lf 8523341879) (lf 8523341879)) (node (lf 1044961022799544484) (lf 108863462883376) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3350935)) (node (node (lf 15369412773) (lf 9371972905825460846638) (lf 15369412773) (lf 15369412773)) (node (lf 14564270279) (lf 15234203660) (lf 14564270279) (lf 14564270279)) (lf 2056395) (lf 3391859))) (node (node (node (lf 1351813) (lf 1135007170716205110) (lf 1351813) (lf 1351813)) (node (lf 11879702673) (lf 9371927874227233570870) (lf 11879702673) (lf 11879702673)) (node (lf 12617996333166656897046) (lf 9529573388) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 136905641238713)) (node (node (lf 5436219409) (lf 1135026961187028999) (lf 5436219409) (lf 5436219409)) (node (lf 135801968320663) (lf 1135024762163740756) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843421) (lf 10335027226) (lf 1843421) (lf 1843421)) (lf 3211543)) (node (node (lf 14832328853) (lf 8855247898978539700270) (lf 14832328853) (lf 14832328853)) (node (lf 1556664) (lf 9150666044325327929434) (lf 1556664) (lf 1556664)) (node (lf 8781695141208057757862) (lf 14764703804) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3490133)) (node (node (lf 8486322021408760414342) (lf 9150404814656219037748) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14698504331) (lf 1022401787740766228) (lf 14698504331) (lf 14698504331)) (lf 8523735087) (lf 3416479))) (node (node (node (lf 204817) (lf 138546787237895) (lf 204817) (lf 204817)) (node (lf 12148170899) (lf 9372026953419035902006) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061472918) (lf 8559955861018387841038) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1711436585126035516)) (node (node (lf 14161240211) (lf 136354475212807) (lf 14161240211) (lf 14161240211)) (node (lf 11511308765289750265880) (lf 1117018059967332436) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 14967070935) (lf 12751192096) (lf 14967070935) (lf 14967070935)) (lf 3260709)) (node (node (lf 14966841487) (lf 1135002771931119662) (lf 14966841487) (lf 14966841487)) (node (lf 13490495683) (lf 1135039062526099568) (lf 13490495683) (lf 13490495683)) (node (lf 136904835916005) (lf 118760409858116) (lf 136904835916005) (lf 136904835916005)) (lf 3539291)) (node (node (lf 12416524455) (lf 9150548929844295155764) (lf 12416524455) (lf 12416524455)) (node (lf 100949364644900102929465414) (lf 1044959918455324698) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 132506789224625) (lf 136348502523909))) (node (node (node (lf 1646737) (lf 136348368306260) (lf 1646737) (lf 1646737)) (node (lf 99517816152213) (lf 1117010363385823310) (lf 99517816152213) (lf 99517816152213)) (node (lf 136904298930329) (lf 118756785979406) (lf 136904298930329) (lf 136904298930329)) (lf 9408965512754617893054)) (node (node (lf 118209782161559) (lf 1135032459483644004) (lf 118209782161559) (lf 118209782161559)) (node (lf 9150418326558640242840) (lf 9150566962934502342742) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 811043) (lf 122056797306916) (lf 811043) (lf 811043)) (lf 3424567)) (node (node (lf 11476967587) (lf 1008926174976098350) (lf 11476967587) (lf 11476967587)) (node (lf 8486466154191170060422) (lf 9372026979807314968678) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 909421) (lf 3539303)) (node (node (lf 11745452171) (lf 9372026952319524274228) (lf 11745452171) (lf 11745452171)) (node (lf 5839167571) (lf 1022418281623388198) (lf 5839167571) (lf 5839167571)) (lf 2023635) (lf 1135002772535476270))))))
set_option maxRecDepth 524288 in
private def p23998 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x194433346638ca2198a330c6510cc13b3601f8ecc9c3b014470e4d838082360a340c68100293b5e0d3854b1a29103e1bf850506a21822206c40d081e00ca04ac59d0b3602547074ed58b6e14aa769c5f70bfa1912179c05308b10bc617982f09da32a642668b0a9d9f03f423d861b08b2116c1ce835106f9193e54c84cb165d193632685f30c9d0bc617880869d9b01bc01181a09d97013c02882ca9d930c941a14ec789f616ec7634ea98c3a3aa2762c3211d893a9e1238ea69d8f069c2954ec58b7e1f22761c5f9088a1922760c5ab0cb53afe30b8eaa9d7b33cc64982711a553aee1d98d849b1b07c46c64eb9834637ae118821a8f93196c6f587c88e631e5c398470f899219b2349c6930e1d3ade0f8831d06193ad6123820a9d67207c758c2f905113abe2cc85e69d5b071c6014e8780d23a1c04c4eab8b8a19e2754c2ef064e0b0a753c2ef1d4b0c9c1a14ea38b8614f2750c4e30f793a7e30d84750c893a762e382410bc53a6e1238e99807e082a74bc7cd1b1e0c323b8c7970ee13a5612385e68d5301143db86a901453a4e2db85288d331ea434c80688daf1ce40b6871f0dad39960348e6503193a463b787b10f813a3e08f80869d1b088c0de4e7382e639cc2374e8b8e961af63db86bc85430a843cfc7bf0f3e17c2744c16d1ce339c436046b38f721aca743ce6d0d2d3a1636881749d07031c07b4e819d022a6c2638b0c9d0313242658a789cff2cc473eca83099a2be26ebc16b0d43375c3504e7b87f2021a37fc7b10dfd1e863d887a10be11d3e3d4874e9cf31b3473bc7b70d5139d60b68e738e9e39c63d486d08e8f10f43a385289cdf131c5584e6d8f721a82125ce6d0992092a736cb01099a2a32735c5691cd3091c2f14e678d421ee435f48b1916622c404346f78e7610aa36ac6f702ea1d9c36a4e658db61a5a34dc0690d361d42731c74f0f521cd236ec7a90db9240e4808903010d398606180869cbf049c0434e5d84820d0a125c4cb150109261258249010d396e7158d8486230c443af849e9cb3102c1a8837a9caf073c0c64e458caa129c25285971c89390672084a90b4a104c20881fb1cab07e4019475f8e321c843af4e538ca6187c2e486789ca30c7c33847458f621d12399c7690e65393e2d884c91b11393606280869c971c8438c4e49847208aa380c7010ef71e5c3bd4d8789ba361a6fac31f1be91f263e4866e88bf0f9422f4e479b421eea722c5ff0cfd37e627d8df89c8716dc3364e418b36180c2544e3f86e214a271ec3a7010d1b263db86c89c771b4c71cc69b00d11c263d487088e1b1d9c3864e378a6615e271ac5b10cd938ce2e385e68f131e242c947bd8b8a19da345c68b0f7938c61f883c68d271a4c3dd865a9c47388c3a247558f961d52717c5bd0ce538b62e2867c9c57160c32c4e29859a1216118833a8903120404184849c4f18a408282ca88bf08c42eb445988be17fc22c4e258b7e0c8c3374e238f621f3a710c5b70cdd14b627d852c86670ccc33c4e1f83c2076c28e4e1d8a06141c0de4d899b1219b270dc2ed067d1e0e34987830b251d762c987bb0f961e0a347c68f0eb9386626586590f761a4c3e48d949c2f366c24c47578f7e1d5a70ac3bb076e00ca709c66d1b37366c3ab4e118ef21f3a707c5050a0e00ca706c40b09be12aa705c4cd0cd9382625e86669c0f1754702c7bd0f7e1e42701cd810f1d38062d8866e8e2318a408282c48deb37ac3e4468d89f61c4438a868b0d1a1bbc3bb8789043e1bd42964dff8c0e118237ac3db0b251a4634886f48ef31ec43bc4dfd83e2086a6fdc7cf0cd91e163c285929bf30dc429647478ef61e5c3a34df78996272a6f3c6751bce086a6fac253061937ce0f88253062937c61ff843c9bdf102c31484df020a11826f6c7551bd71f2c3dd46f38f2e1bca6f4c1f10642087c33a8de78de61e5c3e84de58376172c0df4de3819e03c26f0c2df00d21c2c34dc78d0d35377e131860901b60b12298c34b06f9089e0288531044e06f2149c03f03b605f40d04289851217ec1494ddd80a2077411181ba9bb7044c06480e502de37663598dd78f721b3a6eac40b0949374e05a816a9ba3035406986089b9f096c1624d7f8c4e35fa6e6c03d0246021a6dfc533074236fa6e3c0531b8d372e02881f703f206f26e4c1dd03b6080a6e3c34f06f536fe0288dbe9b8b01440ef80869b87075416d4dc1877216926dfc1bf00620dfa36dc7b90db536f60ed805102fa06fa000c011000e000403483730d2a1ca63db87289b77194c30b8db49b730fb40434db789ba13c26dac5cd065a19e26d9c6510c22198a332c6510982182c3324db185f60bf40434daf85de36b6192833e9b570eac0434da987fe369e6d2865f0f761a4c387879d061a163c2f84da58b0216142f8830d0f421ec4389413d80f6120a09dc13b027a00ca6d1c40b0caa12ac1de837c9b431f2c3874d9f84a60c546cecd910cdd366e34587cc8a37140428d4d998d821ea43554d97820a05926cac5bd0cd919a632883b90cd217e42544d9386c600ca6c8c7cd1b1f1efc3884d8d84a20c326c5c7550eae1a4c34587bb0f9a19642bf866c9b13164c3e687858f7e1e126c3c653065e19f26c2c401095e12626c1c34b073618341b34d818f961f226bfc5030b9606e42a14d7d869e0e0a2bac6230cfd15ce2b980850ae9) (q (ReplayFast.packedGroup 6 0x3c427cfc3a107013e762cb83c69f37021403e83fa9c0f16a47034f99871a1a626ffc629020a37fc71346618c4e172c0dc853c8593184c33042c1859218041604f978ef61e1a7cac51706cd037606e86089f2706040d04f918a2a0682159cf8d01c90ab615982ad0c113e3e06480e69f1b003404b46b1818e039c35886bd0f393e2e37186d89f131b8435c4f87869636542af83668d97032c09780f70d821b2a7c2ce6d012d3e0e6c0866e9f0318142fe82c69eff3df43c487d10cdd3df62f68e979d2e19ba7bdc1e30341381e70386589ef318741614e3d808238f23dac7670c611d263a487b49eef13246c54f758afe19ba7b9c69f0f553a46748850c9ee3032c07a4f6f811a028a7b6c39518613dae773865c9ed312fc2774f679c4238443cb4d95873636527b2c1f90b493d8e3b387ce9ec305e40c646f58dea19727afc5bf0ce93d761278f209eb7074c71c4f438c3a3d0a7acc1b905953d5e12782a69e87183c7a14de78b7e379a7aac18b0a1d3d4e12787a09ea3164418a4f4f862e36327a6c2ef067d3d2e16682c49e93188c2e683329e8f184c3314f4584c206f27a1c2e90c913d060fb82069e7f02d404c493f862e24fa79ec19f05213cee1d985c107c53b6630a8ed89e73185428d4f378b1a126279ac5451d8d3cce30b867a9e2b173478a4f31833e082a17dc60d05f53cbe30c8f269e5b186c7934f2b8c2e3c9a794c465087d3c9e30782f90c913c960cf851c9e4738447634701834e3b1c38082a49e4313ec3d04f1f8b821e0a78ec1f70472081a78dc69f0f753c6605e8e3b9c7605aa78bc5a3040d3c5619686689e27067c2914f1187720f1a787c3b9097212a2134c73d0ece1e8421582690c653c363e6868b0cb13c2e2d586589e1306541014f0788023c02743c3b91d0d3c162af86448cef187c2e486769b17362c24c85830b12196437a866c9e0312bc72d8d8b09321f347804f039b021264780c5890cd93bfe2a283690a753bf637a865a85f718642af86450c8e118c17d843d06d214ec2a08de502fa147277dc34b06f53bb677084651b0a0da43ac8eed0a7512f625e86608acf11f42b386449df3338c67083d518cd3bde391835a9deb07840dd4ef39c7e3bc63178eef8ed21eaa776c7670a8a18ba775cce519c210e4652436586ca146a774c79f0f993b9e34587ac9dcb182c33143df87ca0f7a771c5490c613b8620184651b0a3b7e21e87450eb13b760e686989db733ac672862d19b13b660cf828a9dab37b432f4ecf897e13da761c1d903961e9272dc7570d16396a11fc6bd0d0d08f611f823d010d3afe19685cd0cf93a8612883149d2718846be4e8d9bda1972261c4c30ccd3a1e25984a29d0707ac2bb4e57880239061d984989be7091412180869bd307c418a4da38e8a10f26cfc4af1cb5343e68785271acd36561a5837e8f971194317468d8b821a323dfc0351d0d1ee632a8e408f6f01b4767474789f61d1a3d8c5bf1bd11ebe0298da28f53132c6ca47a7863e367a3d2c4fb1da91e8e2ff8ec28667194c199479d808e3a0a3cbc4fb1d251e563298ea08f1b014474647818072395a3bac31d1be5143627c850c81cb00dc072452989f614a20c9c0390325063e01c818e832300e40c8418d807206321adc03b06b50d6601d835886bb00ec1ae4097806a025a04cc035013103de02380f681f3011c07c40f5808e03d2074c03701d1028602280a08147011405140a5808a02920d5c049035506b602481ac835301240d440eb806e03aa0d7c049035d039e01b80e686eb012c1ba437380960dca295c4fb0a551db63df876c8d3f1f2c34f47698f961dd23a0c7cb0e8100563c680148e4b1e3439246e98f1a1ba236fc78d0dbd1a963c686a48d5b1e3435647378f1a1cda395c78d0e551a163d486848e431ea43c046e78f521b9a360c7a90d811ad63d486b48e071c8438147498ed21d2239fc7690e7d1e263cb87888edf1e5c3ca47678f621eba37dc7b10df51cf63d8873c8e4f1ec43b7471f8e3e1c9a3a9c71f0ea51ce638f87388e5b1c7c39646eb8ece1baa370c7670dc11a0e3dc86828e471ee4391471b8f721c6a340c7b70d011d8e3db87628dc71edc37145f18f4e17c23c5c7a50be11e1e3d185f08d3f1e742f845938f16164a34ec7870b2501a634f80688d2f1a7403446958d2e01a2343c69500d1005634380148d131a2400a46858d0a0052341c68300293aae0c585108e331c6439087d50ce9143e27c850e8a2313e42884ea38ca63afa72cc6531d5538b62818ea29c3f014c72c4e0d8ca638b23dec6530f79089e0ee82269bcb01446f24e098a02387a6f1c03d1bc514c602985308ca319447044e0b8b7a382a6eac6551c1936fe32a8dd49b6b07846df4d7d8ca636d20ddc051037506f602881bc837f01440df41c380a2070a1bfc05306fd0e0e029838286fb014c1be437b80a60dea1c0c053070119fe0298d7c8cf7194c33d46798ca619e233ec6530cf919de32986768cd3194c33f45758ca615d20e0c0510381129e32a84a6894b195425244ab8caa12aa251c655094512a632a84a8896f12dc33441898a0e0622054c04d0151150e2818542820f013c08340f1807a03c228ec5010a39148628085208a83140c2a0453f8a0614fa29ec5030a7914ee281853a834300fc0d0436780820d9a28fc5010a3d148e28085228ccf) (ReplayFast.packedGroup 6 0xe041c1807f005602a209ec07f027906460e3817903211ac608586b09bb302ec71d40e782da37640734e8587363bea6d5c0c51b5539f611281bd005202a2739c03b072238e271bc08d0141383e21c8bd69b9337243c682c5037d375e0488e0e97a716745e94c1585d207925fac1331c1d2f4e104881b040d2ef62a58ada977702e404c48f784de045407248cd8216031c07a480b90163ab45fe489984e63d82440c03f041121c605a808b8116025a40dc5010a0e3dea408c1250911202e0e981cd17e91cb605a80bd17490ace35982b28e4b0a040f246398b4e18e235dcadf0a8e2b9a34dc0f71d1611b231ec0b50116375c04b41e58a02141c0f2455b8ab62d2c2a98b548ab715242a58b4c8a73043407b45378096011c5e94519987a30e43168c148a2b30942128c388a2714042828366881f1b8c34341e583ca06821aec66b1d0239f215bc083010215da0c2c0c507f503a630a8f248013011c0048c6280bb1a6c2364057830a0992005c1210892041a004c04918da012c63d805700120ac4638800b0c1e185402c8c7f01d20e841cd8c8500ba31da074c6150c1e0124636804b18f60ddc63b8537190a0176316840f110231ac212828718c10166090844900ab0e7c243400b809231b400482b118e2015c0258c7b1bc631840058c7f024211241cf84871b06183431e8c7705260adc642400b9bc631840248c6d00120ac46388057009631ec02a842518ee0e6c0054055809231b4405827118d60a4c28a860d190a18b4440400b9bc6318402b804b18f6360c1a5800b06ed002602b804b18f601542248c7f06ba14e4630800918ee360c1a583770c2a002e28985191909002629c8c61009631ec02a844918fe10c402b804918da1094004880b001614241498c6b0a1609c46428c710c7e3eb2004c4250862002402c805d04ce03a435d875308d914e61ae804b18f601542248c7f00ae01246368de3050e0a14307861518d631c41bb8c77081e321429bc1e11c6d103e316850b11ed0dde1a5836686bb012c63d8055089231fc228843100ae0124636837707420e741cd8dbd190a31dc635850b001610946308de30c2a13d4466400b8016016402e846d06ba0dfe392875080ab015c0248c6d009631ec02a8db5190a103c63f837f010602141cd810718ee00b406b80cf037e31946308537084a22043168c711f5a099c6ed8c6686ff103c63f804b18f601246368db5190a0dfc083811d023e3184638864d0c5a22042128efb18ed0dfe02b804b18f600bc01680cf06fe318429b85190c2a0d9c63b8425110221c4316850b18e20a0c635451980ae01246368fad18e218b4440881b084a09c463b8c6b0a320d9a29bc04b18f6012463685370be6183c6c1860d200e31dc63584250a1621c2207c04b18f601246368db5190a015c090839f020e121c067860f1b0619043068c6118ee31c414982b798d609c4285881080af0124636804b18f62ef45dd8057024211241cf8487056e041c017872d0a720dfa15bc04f057e0adc15886470a66103a02bc05718cd016e1a8837a80af0124636804b18f62ef45dd805b089e115430482b7030a015c0df81c303ba077c290c32b0685015e0258c7b17762ef422a844f0c1210c463f804918da002402b80590a66402c64285210c5a31c47d6826704fa31840b9c1730d9e1acc072452180ae016402e8e7280b731fc0248c6d009631ec02b805900b6148429285330a72402c642855b052a0ac4638862d0e430b7c3848e848ab72eec5de872d009231b40258c7b00ae016402e805b113231c43168881020e020c08e8c6102e610943688c770e420d2c2ad850906cd226608f8fad020e097c06d86088a4331fc0248c6d009631ec5de8bbb1b2a31dc80790131b7a36d46358521190a142c438889908ca23da809c2bf056e1824808c3510705403e8088db5201e047c3265011857e0ac4324500f820e36d4016864d201b077c0df500b8a6614e43224de3823a378a804c1dd03d61502803c1a10526079c29e4ef58a863bd429d500586c6148a1f7c0c506810d7e1f7835f0789400e1dc84b3094d40060948fff8806127a780c40109963c027dccfb90f553bf677e866c9ffb0fc42f04ffb89f638fa7fcc6591bda39027fbc02d03753bce2d984fb0a963bca3b4c7690f753fd62a9862e9fe7154c3184ff189a636fa7f7c4d31d0d3f267e4862e9fdb19bc2c5830c9fd71bec3b387a104ee106c3194fe98c621d9c3c94fe78c4a14ea7f2c55d0b8617827f1c47709e93f863c487869fbf3d8c3374fdd849e1a7a7edc3710e8d3f6632986231faf096c3044fd58a8a3f4e11885d49c1338247e8c17d037518e62d885530c7219ba7e7c60105153ef67de87d09f9b067c101476d8eda1e423dac7b50f9d3f2e2a9850c9f931db43d64fc78ee23d527e2c25f01da0a327e1c31f1a693f060778df29f7f082c103819503f600ca7dec76f0ba93eee0798dce9f7336043364eab862e196a701c3551d5518e670185d281b3036406d863d0c7218227dbc0af02d53ed6138818c9f67041c396c0db01b21822357c3730e5a1aba7d8c5cb04553ebe2cb83c48daf02f436b83e88d73039416d870d0d713eb608f81df05620bfa7d5c5a3078d17762ee85a49f530a040784fa78e5a1b1a38fc5c90cd11a9e38f86a69f4b03d400981a89f4704d42524fa18972))) (q (ReplayFast.packedGroup 6 0x8ca0c4c1f9031143662d18208a1af07dc7e64f3d8c2a3cf286ac465098e10fa0cac1950411434e140820aa1a312fc0a54d938c2a364a3b6c5a70aa63f2c3b685d4a19f1a7c3b550cd8b2e0f0a6c9c51b1b261472865c4650c65432609280f0a18f014c1bc803283bf077c0de50c587ca0f2a7d8c1b91f613d663138f58a187100424e4415809e01340b4435386a61052860cb47155e131c59150bf898e2c7a85ecb3d1632131c55250bb8b5e152c2958eef0c6142e61e583c70082385285bc7ad216b10043cf4d938332364a70bc70f0806132470b4fc78aa6169c8528e0104621f447e38202a16707b41d0c3a10af93ae62e185e51d7238b27e7c5f31f9d3c260fc8f08a16306e43138661058615141668630a15f172c1158fd50a79387e2e3823b0bc6080c2a2818b2159371e3308d7f0742387c6e384a8a15b16ac2874e03896a104e208813b094a129c20983bf0065104620883bd0945370e1dc83c8831306540c44db987e23eac1e58e03041108ce1f98db8843f42947008233046a1f446e186f30092011410f4dc39c021f443b88fcb0f9e1d9c8528553215618bc08d8e730e16370a855c55321531ed470050a78be6198a852c5b10b4e38047dec5531f79428e2a9909a9fdf102c7f750a18b6a16fc5784fe99fd2175284fc135095539ee1fb8e7aa13b3aac7238f4e977b154c5de509b85a218c280ac4fb202942662d4825ea12f16a43e4506b822641aa809c1232025039e08980e68d73045435c507b823641ea813c0cb204d4256086816ca127045c7db4f7d8b0e3df26edc0371bb50dfe2e4837ea1070484841506185c64182792c1151e493eb60598faca01702cc8054899838e2262846c10d0c7939f60608e7c9f6b07447da4fe389b63f8a7c3c3a71f0d159e30c85669cb712bc72d50858c3e4232838c1212109403e0f390709f23079c7c84ffb89d6403a7b0c1c71ec10d7e1db835e9f97169c7e54fa982463ea27e8c5b91ff51e76085879c8f1b07743c64f1383b63f42004c04500110dde1cd83769e1b0e94289471f8c3e1c7a72ac6151e2514c61cd85309b3b0c7c6ce8df486ff187c77a425f9e1a19ba09cc25f06fd04de28083b90f720f242d2813702720d8c72a509182521ee27a0c23b1e811f1e72587c70cb9401630b87bc9c7f18540cf8209200a07ec0fc803304be03b41484e09877212e4253449b8996126a199ce3f0e2a3824567909115ae16a4569824706662b642c08585212642543c3830d063641947068ab5080613845604e3fa1222b5c2d48ad31c122b3c123833315b217142f1855d15a229ac2a285810afe1dec71f8ab50f2b18843ca4333a1222b5c2d48ad3048e382456783332126425476c831b0642259c2e381f7045542561298251143a3a744e75093862e3cc44e750919c1236cc5674e098b5637062618ad68ebf1d7c189433386662b5c6e08acf0b4e424c5694dc1866636cc56b43338b5216ac5698acf048e370456c85c50bc607842ae8dcb040a05f46de81bd0c460cca6e0c5ab159e14042d48ad3034615fc7048a1d1d3a273c12883171db20c844b381b90b8e07dc5688a6b212219b42658ac10caa3702848c5810afe16143e887cf0f9a1dec3d08d8f0d1614b4189865d06d20dc42498ab51bde2b0276cc57f0b0a3a5a74ec25b05c63b62704c5ab159e16a45698295063e424456a85690c1a1a9c74e8e08a12315fc848866ea1273d1c6d982931d6942460d18a1d0fa21f3c3bd86ff2122273c12782d1054942460d1857f1e8e2b5c2d485ab15a62b3c07485450aba14ac568508f8c4e150a846c4e30e3d422e7638ad09cbf07a472f50898b9614fa843c3ab0bbe07ac2be50858896041a841c2b1088a041a840c51d06cd1a1e1ca80bf0d0d41fe1d48486a0fb0e741c0507b8c5a0b7a83cc6250a8141de0428083037600b40835075808e044434c46a78c1a1472033c06700c20264353835aa0e711d422c50718a2e0682350c6a11ba51aa6366800d0d5141be3528760a0db084c71b506b884e039a834c5990405419e06180a89b5707ac6d5437f84ba00ca1acc38f08420dfc1ac50658c423962831ce050bad418612d828aa0bf17e42ff86488f47116430d87a308ad41761ce837ca0b739dc35e80a3045b003407a4229845a1664114421d8b6a087282cc4fb0b5e1e0a82bc4dd20ab138c53c50538ee21442828c2e31b9d3bce2328ef2a09f16a4755504d83e21e9a825c5c30a7541261b885490e8d037e270867a81bb037c06e5047811202b404b504582f206a2821c03b071e38e2820c39f010d3eb60468faca07f043480b503d8c7619046e8503b809638ea81cc02f08920dea81bcfa706e90dfe1bf846ca06b0e9c1b35033873a0dea818c51b034140be0938643075a121a816c3a106f540ae1d28482a05302e404b501b8226406a813c10d1d133a2407b502583da021a386c0f505be1c343625023811202b405150218d66407280fc39f06f540763678174a037031c07350198c4619ea7ccc04b1f3106060c0826485070a0c13d8608856739b41595017808e38ea80ac79f0eee14b2809c0f104fa0a143044f8f82263e3a807c3a90242111c241500b87ae028a7cac3a71f29401e10c80a09f5b0f540514f7b85723772792c0c904e2039277dc70d05b53ab6040808506ce00bc0784e8b821a032c74480f48057) (q (ReplayFast.packedGroup 6 0x3ca67ba86589dff18ac746848106ba15d460c8d4d13b60c5c12881351e1e0ff48ac4d4d88ca353216cc46b05b218ca6d4c5490f4915d60db8e8d161a18ac2408da90ae93a361ae8d9789be04d46cb4da986ba12b409a814691cb0ffc3a287671e5223948654d8b8b32081a314cf1d132914b62db852c86bb0c9c77f86291b521004746835d1b153a363158481036e2c342bacc1913f20c5c128865d0aea1f026d4ceff0c5206dc5988af907fe30644f2831704a219747468da89dff18a40db84af16622be41ff8c1913ca0c5c1288eff22b23a363e083210ece3c844bf91090f953066171833e8c530c9c31481b71d1a041482881650252306486a840121de362c872914ea1df43944fc4e2b8eae1a2c71590c2a1cb0c5c128865d0f761d546d090ef2185435659889e5062e094432e87c10f76368418783130642163c4bf8feb9fd60b3411c833a983312bc59889e5062e094477f87bb1b4230642c583129dff094418b8eff1d5530666c08c190cdd3d2e190914a9d1b18a40db84c5020a41447a590d50802362c4fc83171d1943565418b3113ca1bd62de83170dea19b27a5c4af15062cc44f285bd062e094477e8eff9db230661908b059e3a25fa472c0f31e951f1e23283ff0e8a1d9c21e8eff0f951d266f18140836f451c0db457587fe119460c87a0887f12e46e141b7865206da134c3170f8d06de311843f0e9245ac2ba85c90dd21c7c13489f704a22c2c2328b2f080223944fb84c50c56120454c81b71c821d6439e87670f4210ac865826f183106de2568147029604c40a880f1010601ec17683fb05820f1c0db8e1484d3188c58284af098a172477685a90cb21f043dd875504d12c16315848116562be44f285a907fe119418b82511d56306478d4575887e1d248b590e52252100425791350b5219643e187c10f761dbc3a287670eaa45b4166833b046208e412282690aea454c2d680f30baa152c58290d5152509a62578401098a09a289aca95160e2d541d984c71dc30dc477050e5965e27dc5af8b0b16b209442a590e50f5a1f2a894cb2b15f22ca44f285a907fe13ec7ddc2511e363aaa7d8c9931b9707dc11c8fb08e9344d427181051d26166489491530182081a21fc62322de45ac6e585c90e3e131474e905101e61d24200843f095e3eec2d48eec887f2d7c585843f16a11d265958af9164e0ffc21fc4650aa610fc3a487ca9b97188c12d8f1d05c60b0c19d81dd1b9606540de516f8c46041482850578b4e1e22134d0571d76126423289c70b1a09a2776cb2b152a2c1c1d98eeca2db432c87c8b049cfb077473e4fbb898a188c32c87c10f761d547dd516b8c460ca472c42638c52102c08284df08b5098613082629b7f04d46df4e1f83ee387a1dfc5a3077a0efc4408032a16342c45824dbf89be36fa8b4c03f007a0a428b3d1050f813eee7dd9056993f327c6ba84251ac145960d3852ca2c7132c72b51618f42333e3ab8f368bdb363c2f644a7877212e409a8ccf094d457e2648f06a29716fc3374ccf82ae05740af8ccf196e33948a58c7ea16325cc19890b0a2bb189c71651518b7e454284bc5b1212d456e2a98fcb084218ba6cdcd9b1c813fb63898feca2b33df42f887a11c963fb63e78feca2af388487287cc9efb163c7be5155895e19628a9c16902ca02440544e8d96623a3454d51518b7a25623e3c7c71b19453e4f289f90996271a8a6cd3d1a6e1094649464f8c9e2d9a8a5c0af1d1543c627d83b321e145262708574a28f188c19a80dea28b138c33d51438eaa415a746cebb095e3a328a0ce3f164d3eee1ff8fba8bdb17b43cf5057898a2be475d90569f771d9c3a284651f7544fe27081351c113eee86582cd1f7610fa89dc36906e244ea89ec369227735fc5ac513983de07c4103823b132515d619a8574a26f04a40a25135866a138c2ba423f847e03da884d1091651449e2329126a267431c77a5131a1b20f22173c25b01de0b9c146512f9ee61f2a896c5b50bad44ae020803f0a4544a619a810509c605a2893c371087944961ff8f28a24718bc210850ca24313ec2dc83b30f11442e23287cb221610a288fc4f90f4137b66f68f0aa23b094c6d4511b826a12d426b81651bc6051288cc1190c79445e1ff8f208bdb163c2f6830ca22b0f94277511381e6068c1655111898e3aea857c1b5215d443e23f8475020d430e25790c2a21b0e5c34c510b8a8a0d5428d46198c3214ea82cc5c10f11391609a8e4486131d542d484af093a0ecc1849058883318bc20c8fcaa213151433046e980a2014c2a146c383521ba43615107a20a1f0432e449d88021272882c24f1fd5440e2d7854b0a5543161aa90c4a20324ec0748980a1ff028c87ece7902d943ee0648173822605ca217c037007610ba87cc54b0c6143de3bd8fd0a1eb03b414450f39f56081a85bc4f9216d129609a84d7094943c62dc87828c6f136c6cb426384c600ca2a0c6270a8109de37d876704ee108c31b50ef8b220c4a876c367079542ce0dc82c2a00719848598d7e882302f4813413b89ae400c208813aa1d7135c09a9002874314f41d08542a1d3119458e50e783460b3416150db897e437486d50e589f642d2871c4bf028d1a263708688831309740c450e18b92187c29e50df81a203c2829c35520a5437607790d0893b0ecc24e50db8b323e7410488810336) (ReplayFast.packedGroup 6 0xc6c5b38b2f0802455c5ac832b0b8618944c981f10b7e38943e887cf0de61cc43d084f90b1a2d442ae853b1d720da432783df153127c67e1829906362d2c195825316b623b44ca88eb16c22cc42d48401095e427458289f113f12d6e1298b5b095a12bc595897f0b6207c48294b5b9a9a097c2008b2a96973f0c14c831b04a6091c74c832b1b3a26545988401095e2c141348b5313f203a45a5855d09f62d6a12fceff0b02161c12f4d9d848e081c75a81ef201e067c8a88d9d062e271c78089e4a01f403c2df897f131610042578b04a01f19bc3d387cd02521a2c0a384ad0cb23c2c2c090b5164d3fce09487749fdb068c1524feb8b52196458287c30f821dc43b38418826f362c09b4dc3848e12e41038dc31d6a07e48074629862e18a27e1c1351f6312e40a34f7d8b861f1a7bac5a90cb13c461e483a307f53bb603680f09dc30bdc17a8249010e0fd42f34b0589f2435257cc04f009a0582521c23921ad0a662618298802b13fc00a4895825604b40b74015825604b400a86d300be2f9a314c2d1063e094c7f68f7d22090fbe44a8e00861310041ff8af8853306dc1f78f110c520a645248a33095e2c1452285a90cb21f043dd87551eea290c1848a0c960b06dc5198e0d1ca641942628a43145628341d98ee085330fbc18e82991e3a264a0b7c01502dd0a661f78277063a18a47888b051e3a0c744bf84af05312c16842871f0b92187c2628eed0b522c143e087bb0f8e450a582c659095e2c1279bc7c10f761e843aa8f368c533c440db862914923ec45194171825604b400a8bef02df1b4c02fc16f00be05c2788d13f036e18a452583211e3a2522314c31f063a18a214cc31d131e26342d486590f861f043bd876721f20a6488141fd83fa42ba3c5c7130ee90fbe1f7878a9b3f047c08343ef84ee12e46e18f1107460fbc1fd4d4d8b62426246cc4e11c19234e25c8dbe9057165c84f478b90563fcc611878b165e42d43e688d316ce193c72848d38f16234c46bc6212289234e3158b0b090235323c5cc231fe61e2c4698401095e369c77f831711d62d2c4fc48d38f163fcc4158b3111b23f0c59583170b62279482a90988f173fcc6118feb080212bc3c587a10d1e1f046cf84c51c1a234c46b4feb905609dc7f5482b9fe606dc5198401149212bc416882b184634d418b89b71c7e290486acf1b1e153fce12981b721aa06dc12889b7149212bc416882b1a6a0c0c7158e3f0f5a290413b833f148a0b347f950d584a628ca858c4ad22723d048a89053828e04a43d34e8d9ca23a343e785870f41305e20090b50f421f343898e5109220c525a5ceff0f4223b43e08f0b13e338fc5a948d984a62cbc59888ad13ca0b4418b8fed182e4412456cb2f11b222b432c87bb1b0219bc2df8b04915b22b445785ab2281236612388ad115e2cbc2568f41040e38fc8a885a31d6a2c9c33783c9031616ac82987d091af10046d3831713e616a432c87c10f763c843aa8f7513e1234e20088d70b5219643e087bb0f423c843aa84f91eea2d2c46988d51c7d235e20088d70f821eec79087551eea2d5246bc8d711b23c2c71f8b4c9fd7094c5978b2b0b523fac4f282d1062e3aac60b91669fd72cbc59585a9115a22bc82a86590f861f043b887671fd61e848a084198aa6106282acb2f115a22bc7f58e3f20aa2c9c20b9059883a3f262a98fc91f9541562d488ad115e1e1c3cf87710f5a38fc593855322453fae45688af09f245027d8ca4b1e0228327bac4010e3e172430f84c50f8e390482a4f2983c2070277fc79f0f421f343e08f289da3152c294473f8f16118c39f842a9d2f16c43874e8d8cda1f3c8b087cc9c8b0ffc8974e338a0615cc61e4e0987fe442a6fdc3211c01368e1208e329b2f094419085bf03e23a5a37bc3ff08ca1a7c37b4c218e6e1c2a247cfe10f42123c6fd4bd18252051a53cc3270e2127de193827691cb131433844998f421d6424c48958aa613e43e887cf0ee21d9c20c87a0896f04d425b46e584b60b8c16141b7898606da2bac4e11c8907fe0ff822e876315742f143078766416213bc247068106de19383070aea06dc5b38321132609dc6cb8b0b07fe11941d84277860e15d40db8b670642264c1ae89f704a22cbc20082771616119426486e50f9e1d14790913d08791b967058a98845309041144277860e041459784010aea0d744fb81b716ce094419089930c9e1b943e787cd0f423c843ab858d16b2127c24c81b90cc20c041608545059a09da372c66d0b7a2a622bac575060e0d744fb8251036e2d9c315848116160ffc2328c210f421f3c3378e210b7e3ec45ac4575860e0d744fb8251036e2d9c14a84311b2e0414597840122ae2d646e589930b7e19bc3e787670f420b645f38bd102de0ef673880f887633b4454c8e0b2276368c3e7435d864e3062183c32706b9096625c8fa284af16dc27d83210ef60c1c12c82570f120ed41d883d90d0614b43cb86e5039a06a21aec35d09720d742ba862b1d1a120477f8c19077a23942328d74877b239444b889513b60c8418b8251026a25cc32e87c10f761d9c6c08a79098a059c05383bd216213ec7f543bd8c0e09841de84aa94f319b42de8a7891cb12b47ba813521aa189c6e391511c123c3c262860711ca37ea86ace091e1e131430385ff11ca1f3c7058e4315253dd61908f1d12e5)))) (q (q (ReplayFast.packedGroup 6 0x1e0618f82531c560c544b781ef0472172c77045f18dba42942a987810a1d14d67a8849e8763130c29a83b1123e0ec429a84c30be22b5c436886916960c5c71f89ce8be317c445d455d8da2017a1d8c55d09860c7c12981b71b860ec478e90e31d7226921d8c31f04a6157420091591b86455c29a850909860ec46fa84cb0766366c3e787cd095a1bec37f87670f421d5c27f8bef093e017c09486cf028a1b6c38d80e306320b4484d8279054a07340c743b1848e0ec4551468787e23f022aec53509860c7c10e868715ae3d5c5a58317139e091c85880e921ae1f442a2855d12ce1dec845468789861a1c48fcaef10f621f45a583171c7e2742343d0af0be31f3c1238767068a0b34343453584a614d42f88e2d1eae0ccc567824709f2081c7a081ef12ce16fc7128e2b0fa21f3c48f87889c5b122c261831f182e13e439f8aef0b563c747168a7112d61f441d99054917722ec7284c1795ba1cfe25f83f11f3a3a522f8c53509860c7c3158253036e10046e1909909f242d42f8869f0f9a392c39d866f1ca2162c2628315182e1cfa29ac4c3043a427c29a8f57158221b443482471e3a0ee425c820712ce3c862cc90911c5514d6261821d0a6a2b1c78e8fb11d7225aa29ac4c3043a18ac29a90af0f9a1a2c78584ad1e4243365e88e2aa16319bc2de8a6aa15f18ac7128f2193d63c8229ac4c30a69427e261821d0c562b0c4f58ace923f125c3d0473f885e04a4096812b097e10b448f873ea1332dc4832c3f1097e3f0627984f709b63cc6807904d090d14d629a8aca874f03a40cf8e550a8a0e9c31882cd05123f0479850558b7e07c43c450538ca206da826c127024a0cfc0ab8144a01f0fc41d683a5219a3ff2344c689031d1cfe0a2816f09e2038c39f4d9b9bea132c6cd4fe7809e01340b149eb896a36fc4f54fe385ee39ea7abc30915a53c867a089649dff392c3ea87170d1e100c26486750b12127a77bc3f11b453b86195822a9db3152c7e84e2d958e37d453848fb8072207428880e911f537d62de84cb0ce9376e2de84cd0ce9367619581649697094c18f8ed90cb636746fa45359fde2d2a10ec21d0a6a06dc5a5c62b13d712d426b813511ca13c40928144938b239409384f0927718942e5853c91cb13c483f84f28a6b14d410e46298402169229acfef036d0f861a28ddd067d08760db8253063e0f8429a862911ca279c700821d0f9e27641ff84650f4243448718c3701a24322472c247068a271416685bd0cde1f3c3b386878c6215141f885e88a6b0c7c12989eb05a214d458083ff08ca1a1c5a08f41130e16fc12586750f9e1bfc3a287671e420a9421e86351676068c1b485450a7f170c29f46879c023d8c343453593d608745a08f41130e091c26d82d1063e094c71287cf0dfe1d9c15382a5213618cc07981a3034e151423184591676178c29a8e2c87c30c7c0db83e112763b8447287310a8a091c74c83450bd20b3417b82f52196224c73d4b358b863ff2472c7ab1b022394216493b836e1b2c77047318e6218c20d2c1a51c75230609490e2917f0fc445ec2470bd122ee262842c8493136c7f184f508e60922398c247059a0d12365c4db085b12fc1f884f287c3099c18f8253036e16c41f78e010f9e1cf436585a911761cc41f0855707fe11943d0858f09fa2fbc3d38ddb00be10b477b86ce91770c7c6a684ad1c021f342d482531b1e1f3c3b387d10ede0fbc2d88efe8e6338043e8876f0b6242a42ea82cd04620d12365c31f04a60fbc45e8b348d0f2c045a589ea87c3224444983b59c7e2bea10ec31f1c021f346c7821d0c5235342568f1d1dda24ea10ec31f1c021f346c787cf0ece1bfc3e887310de616c42188253117e22ec4f582d121360b6415390f90c660a942a285591676068c31290790a7a2a341b485cb130e07c43ba80cb0d9603dc04683b50d7a087434383e0917b230445e8e3e9dff099c26d84a70a8a3c748718ff322013bb67f981469dc33c7487189831d7304a4715c5bf209904ce09980a702cd1476098810302c9095627f82550d3d0666099814681c3185428d83630a3a06646c9840d027203b4098810301c1129e31785d308c644521ddc3bb078d0a6670a829900650f0e08e810685330d8c1e141b789860a641978309036e292414c831b1496129c51984af1b860cac4a485bf1c5619ba253c309036e0a6431588d3090228ac23284a69c571f34181c68b1c560c0c32e4e4785a23d5a20cc76709f210626faced90f91370e20088e29b3b1eec2c58da11be922b60f888ac883310643d04b5b8b963f9a5a5c2d121952c360108eec82df13f427f816f17d527c6366805e87bf091c103859907bd239e12383df1b86178a456c30d1c8e197a1d8c5c30761193e20e87a086130a64197830887bf091c2f18e9507563b841a24309898622b41298fc307be0c2431584810c9e239c5b08b31161a16a425784650cb230dc78d48e785320c6c7e188ad0c9e3c745ad48ad8986094c7e183df06120a6418d88ad16ce23b44758b31161a12bc582911d16a60c5c71f89f8915b094c18482990636456445688e3161613248588e8c91c712bc12f48ad965e0c5c45689e487bf3f0c4f883df0986193e12982990636239c4718b67165e2d7c2008e0106561f3c3e689930f42363c3ba817189fa13fc0b843df93e23f0c26182530532) (q (ReplayFast.packedGroup 6 0x3dac31940b78d9602da070c2490bd102de184818f076203845a48b430b520fb427c8b3703560fbc3e187c10ede1d9c25684f9166e161c46188c70862136c13c84a708c611a4235855909de0f942eb8dd917da13443b28b97016e1a620d5c18f01c20fb41d88b49168616a432c87c30f821eec3b787671b42063c27d8b3d0c4a161c2c785a9118a094c26d83a713da0c5c84d80e3061a15144c4831b16b604cc0fe81aa874f13e459b88c9118a0e9a1f6c18f01c20ec45a48b430b52094c1f684ad07e6105c20e8fc9166e0fbc3e0876704f10fbe46488c51d560fba13cc8c9118a09e21f9c5a9119223143cf869f0f5a1dac3dd915b1d560fbc59b43ed897e094c0c783b101c22d245a185a90cb21f043d0818f076203845a48b430b5219643e087670f861dbc1298feb07da2cda1f7ce3f13d90fb646488c507da09e6319862f05a2151413c89ec87db136c1fe88c91186231c231846908d6106c2778a8f07ca0fb41f985b30ba6175c316854b0ab22cf46ec8625190e335c22d8de305ea3732070c3b101c20c22182c40716e504b60c782530a6a1022070c4bf01c1038e1298eb681c30c1407080e3095e124c60e842a81c70384129840118361a7c3dd865d07dd0386182818f0926038c2578b8b126a24c421585810b0e136c0cc80e11b4204b43ba8f1d135904b627f84fd025a04ac248868113e22fb2070c4db126e24cc3c787ab094e18cc2a282d101c22812215c18f126e24cc12990b50f5a18cc1688e3f1409038e24983050802063c1298557062e101c2d486590f821eec39e87a10eaa10ac2c680e32185155e61d85358802063c12990b50d3e1eb439d862f0c6610a42a282d106aa3ce4502449388c6136c278448f831e094c3d087131e3a438c7f989ac82df0c04096812b0c7205ba203c925124638fc4ff43ef831e094c55883ef17d6017c3678e6d1e7e2ea21f7c4010f421d64460849c860b10040c78253060a0fbc20484af0cba306c78d43ef860a094c0c7840108d211ac1f78cdb183642d434f87910f5a1cec3dd842f0cba2e2c49a8b790aa6169c31882d3156238ec2d983e70ba50c16129818f080e1024257830488132e2c5bc90b71fe9101e129818f060a0fbe20084af08422e2c5bc8fcb09f2433a182c253031e0c145bc8b730b52196478e87bb21c6267c6d08ff2860b100427c8b0517162ac42d384010f421d642d983b3093a0c147f043b18ca20c221acc5b3151d038e09480e302890c6627c8f731fe90c3e26082c885b304d40b142a79b1e1d5c29a42798332038210ec4e502c506ae28e90c6832702d471d418f89860c7c1d88e010f9a1a2c0c783090326413c56b41938986063c1848ad7063e0ec41298e010f9e1bfc31c818f0612064c3b08d4d095a16a43e8876f0b6206ac0948ac110da21a44e78acf1c5a16642d187b883570c7c1d882531c021f3c37f8639031e0c240c987610b521f346c787d10ede16c418a81ef139e38b4567419384a60c7c1d88d4d095a16a484b818f061216c40c983050926123c27c9137007a21b44e78e3f159d064e129831f076235342d4818f061238043e68d8f0fa21dbc2d88e2b062a07bc0c98e2d06b1064e78e893c831f08740c9812b025a04a40c78253063e0ec470087cf0dfe18e43b386fb03560b44851909b054e18cc2ac855705b2100c2648f531d1a13f427f84ad028a038c13c80390d110b66088869a835706ac0c784c30be2222c4438e3f13a906ae0c98129063e0ec46a684ad028d064e16c8253063e0ec470087cd1b1e0c540f981f50b1e16141878e2b031e08743e786ff0c721d9c26187a10812101c201819305a2426c87c82a7054a18cc2ac8557022206ac23687530dd9064e70087d10ee20c6438e874f0d0a064c01d854511f50b66129831f076238043e68d8f062a16140f78e2b031e1a2c3e8876f0b623aac2f88e2d1e3a24e20c9ce010f9e1d9c3e8876f0b62174c31790a9072a0b54236418f843a094c18f83b11c021f3c37f86390ece1bec3e685b109860fbc2008dc30be242d48ac858f09fa13fc3d3812d0256064c168909b05b20a9c865855901ee1b1435f86e10d06063c01b8278832713fc27e83190e3a1c6c36e86850d9e064c40e805f033e2f8a31cc049008e0aa22f8c21d063e0ec412985f11b8635342568bd106b30c7c70087cd1b1e1f3c3b387d10ee2094c71583150b1e1e8420384030f0242ac31c8fcb1fea0b541ac47819e3a25a22f8c21d0762230418f8e010f9a363c2618253062a1e042c790b50be11e06129831f1c021f346c783150b1e38ac3e787670dfe0b44851909b1ea643e415382a50c6626742a28b6b0866068c49d8b12843b130c10e831f076238043e6868b0f0216a46a68eab095a22ec5e8831f1c021f346c787d10ede1f3c2d88253062a07bc2c787a107fa247c716c0e91faa3f3248fc4a5139922ee3c083b1063e35342568bd10f020ec418f8d4d095a38043e684c3043a363c3e78253062a07bc2c787a11f8e0ff42528ac28ec3353470087cf0ece1f443b890a5215618e47e58ff5017e0b541698e730ec212c23c0c4c3043a0ec45658781117617c626189d5063e38043e68d8f0fa21dc41298e2b061e0c544b783190b0a07cc521871d0be22b823c0c31f1c021f346c787cf0ece1bfc261825305a243e41528ae903461e0445dc1291f61) (ReplayFast.packedGroup 6 0x13343e387ce8a77083c37b83030d1218542fc83ef0df63c0429d46f785c60c942b94303841e0c0c33b81b709ba0c0a29dc0b7141d0c0e30a83030a750e86789819b07410c0e19383028dc3090c11945738bf617cc85943d9898e3fe2181c6150dc1097e1718342841f02dc10785730c2a06dc60c882f10620d0412190dd04663e82107c5730c2a0f6430a86890dee083c12f857306061b8660c853a86070c84370425f895e10045b685bf0642097c181866e8d9708c46fe4573836e18e410786890c2a02dc2b98327146915ce05b831b0d9615cc370cdc31c420c0e18187cc8d970c9c5264573864e14ea107c1b7041e361a1ecc0b70e35083e10784dd036d083e30a860f0b8a15cc2d685970be61bdc34485f90cf60ca4365871d0dc216a432c87c30ef613ec2a58d7b0d7e381c0d3820f141e1e241ec85288e3b12b425784a30df702dc51a46f78c2a06dc37b871d132e267c2f986150df6256c194916b0cf6266426c8ef312e91c7639e871d18311cf638e86f70c2a14ec2f987318b9a19e238ec6f70c2a0c94196853a8def3c7437b4303895e0c0a38dcc1914691bde34481b70c2a265c37b871b1302132c4ad471b8c2a1a242fc86f7098a3a1a37dc0b712951bde7838e4313021f3c3a28fef12ea256c1ff91268ddb0c941718e5c8dcf3bc43d246e1816e2932365c0b7149d1afe2d491030ed2196235dc2e314f11a7e26e867a8d37137425246898c2a183c3098b7515c21a6c19386888d371854307861316ea2b8460c8689816e294a342c7d10f9e1dc43b3915a8d0716c426583b31c9e1e24590875b0fa2127c72881290c6e2982340c1f11e3a26a231cc5f907dd14f63da8e348a7702dc52a43cb8b6616d44b041b187960ddc0d843cb8a7640241198f9c83630f241e585971c2a08cc0d8853c86b312bc1ac84af0b5212b431c87b30ede17542e9823107ca43ca31cc615166e18c431782cd08420cf4118876c8be32b74576854915c916365de86ba8b032bbc579855315c1156612385690bd1155e1aa843e8a6b091c10344ef87aa32d2273c3ab204913561978ea289a30cbc79944a5866a406222fc0fb05da0b12110c34108be13ca0c1c1dd030608840dd44938d821b9c7d2448f81120282219c16d1ce22332214c403098e390220ec4330c69106e2808e328813076483d4407816241b21f7c4b509490ed61928dca81b7036c84143b189ba3afa1b2c3450bce0bd47f14319820e009c06b80a902cd0c3e19788d88613429c33d42d585020502169c401095e3cdc32f85810b061e843ac8d8484ab091c1f7416f87e20f1c1e58f9d076e40d47fe412d84920b5205bc30902de04b425680b70c560b520b7c30902de0ffc129825505a60b4486587ad0d161e7c2c08eaa85a704b412a84af05a6063c87589ec84ab0ec40b783ff05a6063c12989351262281416890cb0f5a1eac87587570f3e09545a4858d09fa2fbc44a830e82df0c2405b818f025a43ac0b7430f9cde127a169c3090c5602dc09684ad05a60b5619784dd138a0cfa169c3090c5627ac09682d3095e02dc0c7825316062324462846505aa0f7c5a142d5895e231446483191c7e2cda169c62b13d604b425680b70c560b4c16a83f11e6213da16ac18f061e2d2412980b7025a12b41698b2508ca0ffc3158409091e185461b904d090e0eb41b242d38c564374472416f960612bc8298b24825b05bc1ff8407080202dc169812d13b10b4e16a816f025b0ff409682d306110b5618482d502de0ffc200812d016e094c1da845b15f90ed644988911fd60ed2203c2d502de17ac1688317220d0b56184816f07fe100409680b705aa18ac3288b0113c2135425a82d1138a34ca16ac0b7025a05bc1ff840107fa0c3c58082d389aa09620b7c0b70c56106c203841d0b0219643e0873d0e8a1d9c21784290c6618bc1c982d505a613440b78c3718761204276849289a3160432c87c10ece18cc16982d50c5e0e4c27d812d016e18ac61b8c3b0902139c276867717de30cc44e8f1889272fbc78c8c32880f106c12980b7025a11940db8407160a1e843cf87c10f5a197432c83170b52124c2e28e690a8a1cc2249cb0f1146228471f89dc88b717146c3441b8612106c0968651083a13ec61d8c3709ce19dc75f89a1063a0cbc611441d84a604b420d879f0f5a18cc166832f067d106e0968463035606da20bc32f1ca506ae25f8db6825b063c05b812d082e0ff4215412d825a106c20e81aa888317e4215c1351e1d107605b862b04a606dc1f884bf1aea35bc61d8ce7201e121c05e8e450dee044c093812102ea0e5c01b8d3319721b4416980470d3106ae0c780b7025a106c12984c3115222ac5928b0503562c5471f89e28837118c0db830587e23b3a096c12d061105be0258047088104b6875812d04a6063c05b8417160a0c143e0873d0ece05bc5818b3708ca06ac704861513d905be129818f160a0c143e087a10b1a1cf421787bb0eaa1bfc25f90c302de306a182c6590cba16a418b8304882f10041ff8b02825b19440c78b49016e063c5928465025a101e25f8c3a87e71a343ba43ef840e166447341379d32195425c813687db108464b40b786123fbc05b43a7865e396218cd059063102de05b830884f30cbc84240b783fa02da124c621065e45120fec62109b20cbc33d40b7816e0c220d5c2d1062e))) (q (q (ReplayFast.packedGroup 6 0x217c34c48c38aa62aa2460c20f1177183c83281b6913b1d547814687841e040430786130bf6227445484ad036e1a143438b1d0d7622ce0c78a5c915316f47098e56913b0ecc2de8e17041e06dc30984ad0202119411d860f0bf617cc343818f14ba0c9c17182c501e6449471187a891230fbc0db476986421da243fc18f144921be3098ad6905f06dc107482b831e284240ec61315511f1e19c85e88d0b1a1471a47bd8b56152472187d10f9e1f343b887670d161ed68918f0a8f37390c3c0c7cf0edb1d9c3bc820f020217ec2f98da921ce3b8a3b4c1f11bcd1c461718344881f0a0c56342598b6216fc4b5423b9c6a3d8c7fa41af881e06ba107c60f0e2208ec1078b648477183c1078a97047616f4336860f041e17e426284cb04b22cb2107c20f0507185430785f90bee17d42f982471d320d1414182f505ee12148348e7b07ee178c37485788ecb0c7c4a7423b8f9a1a2c11d81010c1e3c2c3b288e111ba1c3c39e8b2c8ecb08ec3e6868b02023c2c256820f0c1e1a1a3b0d11308851c760f883068e23117c107470f895e2b521b2c24706c91bc675d84af1da91a0e25f8db88477183c30985f3041e08ec5c68b6309ba1ef211dc60f0c261a0c4d4832104751bbe2bc85e8890b41a42f3423b8c26183c34189a9047617ec2f986ef14c20b8c35d832705862c840d18485099a2ab2242c4851bcd1bbe309860f155a094c309860f15e6040427c86ef16420ffc7748dda8ddf184c307868313522bcc0808e2504a613e43e68d8f216a1dd45a2812907723752341c6130c1e083c77b8b628477083c309860f03e226a411d81ef040d1a061718ec88ce70b8436f870a844312d4279420f8c1e083c3408ac90bf20fbc56a420f8ce61a043078a8b0ce61a043078f1d130a083c11084cd15fe2cb42fd86bb21c63ae451d4673844213142fc8258844319cc110860f11c2237439e467384421a043078b2c84431a043078639041e1a0c2d8810109f2088457f83ff0cda1f3c3d0825306ba28ea110c60f0c721a043098b450202083c34185b1044219cc3e6868b1e1612b46c785fb09b6354c35d832b14763bb44c242218c261a043078639168a083c34185b10202169c18d86ef0fa21f343b7868b1e1612b426d82208ddf19b410746e18bf61aea341c6830c1e1a0431c8b3e8d07183c5ae4681841e183c340868309962a5a341c6830c1e1a0456a46838dc204042d584af0d121a0a370c6810c1e184c5b14681841e040430786130d022bcc441887f14e616ac70c84ad21a2437414390d9078e1b841054681841e040434085ab095e3864341c20f0202183c2fd8aa70b623c2c3dd8d810e1e29fc35d8a15063e3532340c20f0c1e184c5c38aad0202169c27c860f0c260ecc26585b308021a043c486830fa20c6c717469f8b6219ca344c401095e3fe22c8c59121850fce30a860f0662400c2b9433789f212bc18383038f863c2a107c60f0c2617cc1078b8d025a2d8a107c60f0be6083c181812d15aa183c2f9812d165a0cdc5ae43d9a1ee1d6a19bc5f3025a183c54b84af02023c2c3e184010b5613e430785f3076616cc7fc8789098a3c540f889908607183c1078b4715ea12bc0808f0b0f761d54557849d11822d92107c60f041e18e45b2420f8bf217cc19784e1105619a20d8c32f01bd04b6197869e8203183c30a810115be1a242fd812d14a206c45bb82e322d62dbc2d48a79153e2c441ff820f166612bc1ec41b18202183c30a81b11666083e30781010c2a23d447c873c836304043078615025a29441718adf0d1217ec78384c9064e1c44588412d8c1e18540808adf0d12094c0968b33080206c45bb831f11c506c608086150c1e06c44cd812d16662b7c344832b095e10042f98f151cb2131454f8b6f0b523fe20d8c60f020218540f8831d0d122b7c0968b33095e100412985f31b862ddc1978e59153e2dbc2e083b30b523f847fc84fb098a1c7c5b4412d8c1e040430a85f9025a2ddc78e899b1c5604a4787412d8c2a040430785f3025a0cdc4cd412d8c1e040430a86890bf217cc18e81f1065e13841878a9f0cd21c7c5b7859716d216a425581a702520fca080c20f0c2a040450f812d031e2b8a096c6890c2a083c22f8add0b520c0c4b4860f03e20cbc3778ac314da06c4256812d159d1bbe10786150202287c18189690d1217e42f984e10cd21c7c2cb8adb0946069c25686be88bf17cc1d341b18cb21eec3aa90f108522b6c8428ab682031d84171871d041e1854181896910e621bc34485fb0be60c9c16282c308be0cec08081a30462091c56e85b51bfa1bc437786910ef21a2c3cd91030cb2175456d84ad0a8a06c456747618636306239ec4b91f4210fc1d1814b050e03bc6f9820a8e3b083c30a86890b52305c567453b8f821d9c3e1877b0bf617cc29590e70c610c0e18182e31b590c0e10786150606287a19bc4e11e290c0e10786150be6063c57185cd066e19a426e8ace841f06dc181820f0f7636047a5853a8df70c84337453b841e1eec6c0853b0606185437d866f0b7a256a37dc31b041e1f043a2853b060618542fd85f3016e252c17190510e2203cc4ba9125099a256a107c5f907de1a24181820f095e3c0432c85a90c2a12fc8688a9d050e4364718420f8606083c30a85f3116602dc86d8a35150a1bec57d81050e370c9c82846fb9c16) (ReplayFast.packedGroup 6 0x1d5420c9123016e20bc0808357066e16ac05f84f90bf20fbc51f8a190b660ecc24e830b0f110cde0808357066e038405f820f0dc22c7c1ac87c30ede11a44be833107e62c642d7853a88d316ac2da85d504621c421acc357041e0d640db4357866e02fc10786130bf60d5c5924337817e083c3098337058617e4080820f017e03843e587ad0d160cdc0bd81b708830fbc05b8a3e866f083c0db81010bf2184c10780bf01c21f2c3d6868b066e1eac3a085f307de0d645a4871b01e639bc89243598bf20fbc07080bf041e0404785832706b10cde5c5817b036e0fbc5a140e181c202fc1078297836e2b62070c54501c22cd4070820f017e04042a9854515e211a44d381f1017e083c08085530a8a2bc423489a708822d0c14b85ab066e2aaa234c661081d038622082970202083c2a485530a8a02fc5bf8b3d122a245c57583f1095e37b4552911101c22c62207c0b714bd0a5e10780bf0c262bdc14b81b686af1aec16142978c26083c0808553017e2e2c2a48b85052e1a1a161c0b714c90a5e05f8613041e04042a983f11715096614a8f1284773b9c32d41b38652394a05fc20f0bf206cc44880be843f15243cb417b895e3c2a05fc20f0bf6063c11d80bf0d7605ec78e894682f717ec11d86bb017e083c080818f0366099c2df81f10642087c45d8a38817f040412c820f036610042578f0b0f861eec6c08f4b0f821d9c3b78771160a05ec265823b031e099c2fd86bb017e284c7a089428477083c12c8101036605ec133823b052e100426584af1e162c143e187c10f761dc43b787671b0202fc53e8f411e96255214bc20f0476063c1ae8a288477083c080818f036605ec3078267099213340db823b12ae16fc0f88321043e4194544423b841e063c0bd84c9099a282c0d98465020217cc19886f70dca2a1c0d1823a84b305ec309824b0bf61aec107817b04b2132c0c78613142d0966107817b0c2617ec0c78a3d0d76092a11dc5490dcd073e0d186ca817f16ac2d885531f9617542e98ff51c0242b43188357039e02fc235829707d2308416d41b3847609640d9817b098a04042fc840f0586259a207c639047708ec14a820f020206cc0bd82670bf611a42df8573158207c4190821f081d15ce11d817b0bf6132435d85fb02f606cc11d84690b7e0a54107810104ce2ad40f88321043e0a0c55d446992ca1aec26489628477083c0bd857304750b0e2df86fb0b5613e43e887cd0d163c2c25684a3075e415212cc20f0c2621fc309817b0bf61aec55f84cd14e906ce0bd84c5041e184c2fd85f304b2221c4458ad7031e28941718325058606cc2348e03159511a62658a7484b317cc0bd82590b021a142fd83250be60b8c16181a3052a083c08085ab041a05ec2628f410d8a11a456385490b6e1db46d486bf0f261dec25687b3094d1b162fd86bb02f6132c2648a668d0b2b0417183250992373c0828ab48b030964107817b0477063c11d425984b215ce1078639067b063c50e425984b205ec26285fb0be60b8c19286f705863b2c0d9833d10ee380c568433d8f02388212cc20f031e05ec26285f904b23a1c50e4259863609643e0817b041a1bdc3b68573099a29ba12cc17b098a04042fc8f0b095a3e8a11dca1b0996281a0bdc23b041e1a1412c832702f509660c78f1d128905ee307858120ca08ec107817b020216ac171833d04623c7412c896b1f7a19b2342c685041e063c2c0823b02f604042d584f90c1e099c2df832103e219b410f87d10e3a41945384685841e063c2c085f907de08ec080860f143641941718327158e0cec3cd823108d2185619090a48b0305ec08085810b7a19b43e6868b1e1612b40a582870416082486c8eb5048a3c447d54581847629aa2b9c5fb0d760b8c55c857312c511a64b28a1b0dee2b12142c1d1215908ee10781b702f60a1433685bd04763c1c2fc83ef1416083c0bd82850cda16fc2de8f0702021ef42fc83ef12ae1bdc543442f9df61b12142c285059a083c080817b0f9a1a2c0db8f0b0d0a08ec78385f907de183c217833e850b17e4107810102f61f3434581b707de3c2c34287cf0ece08ec783860f0c66432c142842f864e419451c4285867e0a141718a2909b618542fc85f308c61084211845706ee325211dc18f041d05ee107810109f21854307861304ce10bc444888514ea16f42348acb07661cd42c08aef1c6a169c11d853d0fa21f343c2811b0ee21dbc7e5850f0ba60e440e8817b07ce399239ac42f0c261cd4231830515ad1cd6217861314ea11a4565820f02021ea43e787670c5e15142a48ae9166a2b5a234c42f0c2617e41f78ad6885f184c21784690e6a2a34469885e913b063c50b485f841e184c0c7885f142e2a8c193879a90bf17cc107818f0c262a047be87cf0cda16fc309895f0dee285a39ac469085e083c39a81b6903b063c52c4735841e184c2fd85f907de1cd458086bb0e77063c51e47358bf20fbc30983f10b7a083c080846507fe412459d86878b863a52234c42f041e040430985f908d216f441783ef168238d42d3855304761f4423184650ede2c042e984db07ca3da2234c20f036e10bc30985f907de2a32217c20f0202184c34388c1085e1a14554442f8c2604041078687080222743b5873b0f1e1eac21788c30c5e11a4235881d0b4e16c42e985d50a1e073c05f83e90e6a)) (q (ReplayFast.packedGroup 6 0x206a11bc0bb0daa08da342c5d51c0a102a2c0c2470bfa140428185f70b02191a340c03d0a0e141404880d10065083e05790fd0141025630285f7041e0254146467f815e43f471b42c385862bda33ec67d07320e5c617467d9eda30d2337c5030a0e4032334c847122e069c402465b8b3a080a2afca65062e270a0f6c1ed0abd162e28984bf0b15145628a8bcc847708ec31841e183c206f231cc5fd0bee1922309c5fd0c0a140c28382c50f1a3e02307c2311fd117be13886b88b8f074471d45b78b360f222c9c07f00fa15da04ac0cf0129162e2cd83a3078d160632483ad1d0515ce06b8dd68adf0ea41fd4297852e038a2afc3ab02f5155e26c867a8a77044c0b5452d87523982288c5a91c31143e0db80e28963157c35344ab8ade15c404343a78be617e41d342d9809a013c16c449b98fa0f746b244719ae235ac1ea8c8288d701b4038848288c301b4038848688bf172430f86e88883158c30c44198846025c83784b080170e7c81c800a874f013c029846086bf216442b803286af014c82042638e9e11c20d8c0e304c606c45c4426381c619445c390eb167e246c48c826313f60d7c78e89a3061638fc5538b6f07660d5c27c85ab20aa1d6a131c651170e43ac59f83171e3a098c87189a3154e04a40f885bf0766132c141831086bf43ac59f84af15d906c626e832f03610c4e18f911c861704a40a382a7897e038a131c3211e3a268a115c4c908063bfc15383150f9a162c33a41b18e3e2dec75f867d0cf640644d185ad0c42296c5538b1b034e0f7c3bf86910e060c741298dfd1c520a9207fce211c221e92071c0e3165a12dc5b1822b0bfe06c407f422b81c610ac59640e395aa098c5b2822b16c6038c3478667095a458c54b430388021e82134c4f920ad098e54b826304922c22131c22b16c6038c3478429095a199a12bc4f90b561d74760422b845603fc197841884831a4c189422b81c61a3c47088dd152e38fc07f8b4f0e1e16ac2148b09065e3c744c881f109c6188484286691cb22a5c5ab859916ba151c87882090ed63d520bdc5030a0215e207fc0ff0b562d3c1318b5d16ca2384123817b13ea3d0409b8991165a0c84387826881ff2b545b2826316ba03fc1208a4704a60c5c4fa82470456370c59688e111ba3d0429a83b909723c844c84241862e27d41238f09017e238446e82e31d3a41841738ad51f8a2d3c0cd85351c2a16647df835f010e0fd42f28fa1078a15145968355061508ae190831f13221a0452340ff84c62d745b2825706420c7c4c88a47076a2d5c32d83211322171c120831f148e0c6c3e187bb0ef636046d080ff03de08ac0d18a970a5a1ea47058369088103fe1908991063e03fa12bcb6508be1f245b240ff952e390c52388df11b61ea412b8b2d062604a407f426396ca0c0c52385a9074e27d482783170f861eec762877b1b0226441da832516ae2a5c3d48e0b165a2c246f7810504c60da4298839f0f2e14b41be8545034600c47138547058217ec5a782eb2062148a1d3cb6506060d7452343038b62094c18f866f0f9e1f34345904f13ea05ec5a784f91e161e84256830282f7238446e8e3e81c71f4c1d38b5d02f6291c0718b6507430c7c70040e382f6291c2618b6301c60c5c4fa83a716ba16a438b87c511c223741d0846b165a3c741048e3f132207bc5a785b50eea13e478584950b2511ae1d084c316c60e9c5ae85a90f323c747d0820b13220f94118912c874305ec2618b6301c60c5c4fa83a716ba16a43b9818b033e2d3c287854716ae187c2e48f1d074105ee2618b6301c60c5c4fa80bf074e2d742d487c50ee6418474e8ad503162d3c0bd85110aae2cb2234ce530379038e071899109862d8c1d38b5d0f8a3b048278b4f148627d2071c4c316c60e9c5ae87170f8a038c5238ec1209e2d3c74e89f481ff238446e84691612098c6f784df1baa0e7c3d781b9127614bc2d180fe88d3382c54b440b8b52196a1d3cf1d0efa26444fb8a47048e102c5b285c50bc615147638b570c3e0e9a205c99113ee291c18e87170eea04a43e985bf0cea131424d8b2d08d2102c235449b8fa627dc523831d1bea2a5a235c3b9095511a65848ddb152d117e2de8a9688832cb46f78b08883327d47298b5711ae2c2454b8371083234e433f8d9520fa0f1220cc31709862d8a1f9c6790b32082211ec1f704790d8e1b183c887bf16e46fc435988063dda1abc3b3093508f62e68e4881ff0c94115823d01fe0bb4160430395aa0ffc58484011b7e2cb2141c5ef06421c646f4420f817e00fc01e828e81c3096c35d40bf817e083c07081b6820302dc52e40bf817e04040708ad2817f117c05f41019e3a0a0c10780e102020c0c53585b30aa616ac27c8ac112ce0ecc38e81f10f0a1a743e187910e4e3c2c2e98fcb095a4312181c0e110da21a439e42878f120c0a141c86f01c302fc2f9812c817f02fc1418ad9050602fc78e8971020203843098af7111e223439e8acd06ae428457885ab09f229dc86883b3050e07c43c1820b0f1e3f4a1abc88f111a0f7a19bc5c31de90c2e2d58e9102f50a0e10781b7050602fc1078337081e0cdc1ab80bf041e04042fc882f06161eb43458358861720bc080820f06ae0cdc05f85f906161f041acc17b08810c2e080820f06ae16ac07087270f6a040407083570b561c9c10787c30f76) (ReplayFast.packedGroup 6 0xdfa25dcf470976184440744bb897614dc2ad807500e6005c00d803f008201dc03c82671dca198c30a8cf31a6e09c469582ff22d60ca42be8e531a6a350c0de850b1a0e02a43f8821918e918567728267097601d403b86148cc73b9413384bb00ea00f403b8c930c2b185417f8623065219e42cc88808c2b1bdc331460b836220dc05b887a89b30f3c33744bb8292184447543cf8aa61524483437b8cee13641bd4149879e3b940a4865101c5052633e81490df618520a4c3cf0a6e3a6c305803d11e6205427c832104a2452c3e68d8f1bd221ec09490b5029212ec45b4615879e14dc30a86511195185630a860a8cfb3d1c1e7c68f007a00fc1e78513107a063c7588928879f1a3c40f868f079e24a437d8e9b123a182c2df803f00820c8430a8e0111fa1f443b7851f0a8a17641f286ca879f19f401e803f079e1c4464543cf8c163a6c190868f123a148c47e85a70df616fc0f88d8d1efe3e0c725878f0faa175c34f83cf10b91c46388867d0c161a3c01f826f0cc60bbc19c883d064633d2388c6fb0cfa00fc677467d8cfa1bee1188e988cfb1bec347803d007e3acc3478e9b123a1bec29188fd0b4e00f402087110f1e19f42858c9704e634da388c60b0e1f16fc1908f828df71a3c494868f1d36247430586fb0c2a23f237dce9b0d1e2474305803f0082395428f881f0a8a0c846cb826d21511bde01e803f04da09bc6454663807a00fc67882731921182e347855b0ffe198c333860b0fd2156c3fd84c1036d1a3e34785b10b5200fc020820b21b208c41e483c5095a0f948318f748de30c5c76246cba1b20f12347ce9b0d1d11062e184408d1f21ec74d868e8d87132c378468f8d1e22dc78088568d1f010421f468184a2447a33ec5b10ba9148e01f80410a45184626086108cdf152c477423b84e609c411d46138b521a22291c60d0a45184601e814a8c0b0ec407145df86e237c22d1c843111a02dc497458b807e01042b9d12b0a3e18342bd455b84723a6229bc6112255144e05f825b22d11416028804f0c0e17fc165422f80a201342d18597045d0dd67da8f891e490c060599042854f3d8c865428f80c6000405a80af054e1cb45c784330d762eb45cd848f17460d242938301172614dc5ca80cb051e14141ba8fa70a7114162478ba3086210ec21c8bab174e13ac1d4812509050a3e05a83011726018c39680af171e0a9c35d8b9b08662eb42478ba30a4e14140008349009a02ac30285030bee2e442898439174e0ea472f868f173a0a3c3098b9904e20a744dd45378002123c5d183490d0205545c88bab0876144e81b879c860302d4153872d08662eb40578b8f0d762e6c2478ba30a4e141402685730601141600085010a0600fc28288ee860302d40578b8f172a2e7c1808159174114162858b98891f140c282905c88670eac2ef44118d8603d2153c0bb181501a60348f8e837f032407340eb871238e204ac38d1c7101a635986cf00bd019681080ea800330947868c250df600040df81cd00d202545f8806500d200040df81d3012a071415980610e1e0a9a159c59d040d0a9e2818507037a08343378295184a1aec1538bc117322f3c5da848f1b322332153cc151e82162c365406580ca01845e18b9b1016079413382a6837f01a4000806500c202545f88bcb037e07941338bad054f0acc80e41bf80ca01845f8880b0cde0a54158843317ad01a60008095184a156c1e08bf10a021c941bb880b027e19bc158806908221c94405866f056201840e281d30e9e2f3c8138bd880d330d40e98bfa800330e4612855b07822fc4396855b184a0f0433e80950eb600040df8bf102320b3403482a7175e1a54736808b0a262f1409f8bda8a270f04289813f17c1144e5e38bbf07aa0f4c5d98155179101a62ad8c25078219f404a875b037e2fc408c80370e8100060df8bf102320b3461283c10082144c038872d054e1a540348e6d0e720fa46138ba501162f7404b904700022ee421c857317a90a9e01b8039006a1c445c841bf8bc21c3c29b40958ab6025437b8bad0ab6025437b85fd0bee192c5d38b9d0c5a0a9a04ac5fd0b3a181428085030a0e07140df81d703b2074c0e68c0517ee2ffc0d0868f00a21aec04a8dc8837f071428085030a0e304c0ea81cb03a2301c6018bfd00a206fc35d81a10d1e184c04ac13f01291bde5f8873d184a156c1e0867d0dee2fc405a8035184a14041bb903b18551bde612855b07821d745f880b5006a1cf433e86f72076303a3aecbf10bfa17dc325873d184a156c1e0867d0dee1d74316858b01c51d7661481d917e202d402587be8eb71bdc612474f8a06141c392880b17f206fc21c82b1179d1c465cc8725173911b61ca83e91cc611b22adcc250a02141481a8c250e22156a3a0ce3b17e1178602580491801156e2ca84f71da6038c2f0855b1879146628c80e28e7b046439ac11718211c9e5688549159d1c6e07181b7139d10465ef8c3117ae104438ccc351c1e30aa38bc13117e91c461d185128bbf140428185df1d051c3e158866e8df7140428290348def140c29846e7853a209a370c6bd13e1180e2fe860308bb013c029845c8dab02d474546cb8ab6038a362c3a91021156e28085030ab51a0602686808d7f11b40db846e8d7707741128e1c8d3b022404b469389d6120a348c0bd02d91a3e30285f7051a))))) (q (q (q (ReplayFast.packedGroup 6 0x21a16ec29d05b91b2e3658d73071a3592365c397071235b22edc61d0d9517660578c7c8aff176c2bf85d88d0b16a4342439b80a60e6c0434291823e0a4209cc05102710a461588106827304e4019817d05210256025809480cb044c03247ad81ae041a2cfc60d0a350f162cf83c48f570c7c19089468b37166c1e242bd857a41c23d2c0bf04fe18223cdcd050392345a3ccc17d1bb91e5e1578d9e86af04841ab478f83b244320ddc22503ba06ea3c1c50f06662b04535912115a1003e109800e8f0331bc1ea8d1e8ee711c41eb83d318f51db627184a48b7316e47ed476588063b7c214475f9dca038a3aecb511dca143c567475b9e463892296c04d0a5904560ec8037022a3e623acc17d044e01442bb86288e9f0dc43cf87431be11d0606080868e7f013c02882c08e7b054c1a04739941a0c7c54d472d8e5a292c18e89948e5b0c8418f89488e573a0473f471782c636740544711810a020424146fb862e2d2a37bc3030eb11ba617c833e8d9702fc17486468bdf075471d45cb8b7645921a6c34d06cd162606485ee84bb0de4145825d0375161e06388f6861b0c5c18644998b12161c24c4585819604ba208c5010c1a1822142c1d905090de612d828a801f072424986ab01420034007841086630494815426186423d7a0ffc2ef03730c9c19f403d895e0ecc01e849d0b0a1d7a053c331020a35fc0dc85cb1eb20de413080a703fd1ae686c83c68d5b0a74745469f8c2e1922347cc4318b210e462a468d859a19322abc3230aad19f632183448b830be41a244b38966243c32888d089673c74468867d0b82173c48987dd0076000434688b5027719541dc84b31eca04ea346c8531e0221d22e0c67d120a16a442987f30b820cbc46884dd025a0cb425285ff113620cc1f788b503e2094c18e83b30806308c7f0467d8e7e234233bc21509d109ce44c82730dbe1adc072466f84de1ae200bc0170e2d14b600b852c8957005c2554357802e0d5a1b2c01706c9095600b82548cc7005c8994299802e0a62130c01704c1197e00b90c68c6b005c6c9413b802e04ea119c0170465104e00b84128c2b005c73d460b802e38fa09cc017027117d600b8e5e8be7005c6d5440d802e10322d1c0171be50bc600b82f08b17005c3dc4577802e38522b9c0171b8900ce00b8032810f005c0434557834e155a2adc3210ec9155e1ef8e111bb506f62e685c9037911a67a484688a47005c1d48e4c8a43043c07a40eb809603aa28fc2510b15144e05a9094867b06dc19e4301808a0c02141c5bf0505039608580e4838f071c82244e9815e38da196c6210aad08f6196823c879716c41e542e7817e0b9a273c0bf20c1136605f8eac897702fc7e24419817e3f62145c0bf05150a4605f8290851b02fc14643f3817e3e421e7c5f50bee17e42f9901286ff0d2c819437da1fa402a072c0c701c903ae05e80ea861b1a2c6c782511d561614186437b84721482162c6250dd109f64118e2b0fcd05e60bc837484d739d435f4257817e378a11dc0171b6107ae00b84e681471ab439580a300220dca0d9c5a70b52294a02bc27d00ad068609280f1017e3ea41d28487205e18ec840834d202505fe1608f45058905261c783971ab1044601c8f5a813f044407b40798416081c0bf81a080ef005c11983c680eb005c0438e5f03d6191a039c017018a36ac72f86468083005c0278e8e807f0a6c466403d895e3b54861401d806a02d481f4017802e144c00e81490b4600f400b80bf22d2180401f8e9906720fca01ec017007a00fc144401b87aa35b200cc1b31909005e1bd84bb0ab600f401f801900f2006c03980170ffe16a400e87fb194208ec680401b807e010428f401780f2006c03b855b00ea027c72981bd0366005a03cc075013e394c74d807700f215cc2bb41b39aaa086468a407380ea027c72980191d36136400e890b0a8e23d200ec09f00ea3a6c00e40178ab6005c03980a906f600f401f8c6918be09cc639409f865e01d200cc0751d36027c1948019106d027e74d809f0a4623cc03a854503660f3c0d8801d80e6010403c8f3306fe165c7d783c909d20fea00cc55b1d361fdc03a809f0a8a06cc48381a70976247429188f30b56006c00b8019003a0d7c1bd831b03e21a347a741b38ab6006c03b8e5321c20ca40dd409f9d3612ec48e852311e616ac27c801b002e006400e835f0ab61fdc03a807700f2095c0d9837d0aee241c30581b1013e0924450409f86f6005c039855b015200f401f8fd106e21ddc3bd8c53193231e467c868b0f6609ac139809f013a09c431a87870cbe100c20c460b80ea184412bce9b0a4623cc00d8017003200741af855b0fee1704039807907f6095a2c5c3171159148e74d807500ee01e4291858b1ca60ca4305425780823a6c25d891d0ab61fdc1bd83c5062e07c41d782568c23185c0964573807e010403b80790ae501d60a488eb029212ec4998041111a01d4257843f118901d625f81491d36248c3088615125e01d4039803f008201dc03c8523120635842858cfc8c2b052401f80410a8a154c28f89008c2312ec0a489330ab6200c2da86fb1c0d15f62d48537863a42721bfc6170cf10dee407837b1d3620542ad87e30292208400d807700f2187c30b8623037a204c40c857b1dae201a1bdc149025a20820d9c55b0036007403c81b306f6) (q (ReplayFast.packedGroup 6 0xb761ec842885672d0c0c78a38851f20745c241898dd60a3a09cc13903110aae4178a20851f16bc768426ba1d206c2120c5fb114108de18b824081ab035443a4045821e011202bc2ab00ad07b608c826a80ef12fc03b41e581761a9a0bdc117046d046e2638764808b072c16e401783a21622000c5b7000212fc0f2806d00e2122400084bf03ca05ec029804f0a02140c30188970b2a1c62000c017056600040f2859b0d8a10cc0f2859d0a3100062cd800103da10cc27685030a0e167408d833f0f1a16045f8848f0722011414740018b3607b4123800083db07b431c834483db166c0f2800103da0d12000c4ed03ca00041aa85150836079428085030b1a17c2147c00100760a3a2f8c1e50a02140c2f845818b0207640e68bfe8b03304c0e58c02802f005c0a041e583ca1c9c2c045e181a2051a0f2c5e10bfa17dc323865b05f207922f0c67d0bc118e6392865a8bc31c9c31c4045808a1aec2f0459d8e4a1672147c28f1c751c9e17c8bd287230e44000411b82361cd45f44045809601145db411b823604645f245e381c606dc3934399873241d22cac0e3119e152446a41ed8b2a07b42f1417b80e201bc0bd41ed83da179a3cdc10f022e3292229c453078518b6445879a88d3353c6a5862d1a590bae19482eb0c4611a21c8c387072230a2234c4690595231e7ef8632918b073404a48c3864e0bfa460c7d3015a311a45dc4f1052d078629981e0913b02cc1eb8f6e8b9f22744f441c3820a0c9c0b4407d83860704014807d015111be1ca83e91cc611ba23dc47b08f2021a297c52f0b9d04060808aee916f25ac05b894c916b038c0db896688df0e5423748ad898e272a093c12709051cae272872a913b273405b89b48def1bdc72b464b8c1a15ac2cf83a50c9521fe43f84cb099229f243fca89099a2bf21efc3710f860f7c3e0482b9592063c50d4819951602dc50547ad89f62062375ceef21f11a5e0b487ad02cd047e08f8fb28d0b063c5044187830e2cca2e9c2191e7514a64e0818f1401102e43f8af2879b227455641f3955e29dc05b8a1883531834322405d89f616a42a5840b0d0a1f0c3e0877b0ede1d9c88185290ba643e431781c906da0f9c1e6811b0d2e1e2402e86eb03e207cc05b81a88ec320ac55045678d163dd2258c19f096111fe05f8f2f0ace170423f85a287bf1dec3a2876107bd101627e84050f412286300864891371f3c3e68ccf060510de69e8caf086e350244cc24704bd15962e186270aca17941ce904a91230ffc7cb488d84a61e82409c3211026363242fc2611b22217a069c0d318a11cae3958d40902b20545b34557909e155c3f7488b8396075468140ad8fa602b4633459b80020d542cd407b810601ea42ec61d10b9222612385c0860f0c1c5354887886a0e2c237423783aa08da440c5530b6238d429e87d1059a1dbc7e9833a90f708e4192834090ef063c51948758bfe417c79382fd01e10906128824090df109c64e407b80f60fea137c0af018e09bc0b94869815e09bc87d46a18d423cfa42fc3211bd1103e20781b090bb02fc7eb4857815e43fa161c2c31719214e7dc8630908717e42ff8644806707e40194699815e1a6241ecb31095e2b62207c40f15e120be0c780b715e120862cb85e68c4b20845b343378c4a0cda377c5c3105e1bba2dbc00106aa16da40dc50f10360ccc56c8ec512cd20de6598cbd0a4e32a2419cd6b1af6149c689473b968a1cec5a4482f875a0ea42f44821831e292240fc32705d60d0a40dc50f15ad20667748e42902b264c7158a4890273644130481186061f02407c31f14711f1619089a4876f0edc1e34075809a01d21dbc3b721d915b636686cf0d7a39b47c680f689a3032c744437d817a0df20d0cf0d0341034e08987c480af034c02b41db8ada13420dec1db037901ce1d480728cc71894331480b8a8e2c9a3b9c77312cd0cf643688e9095e22ba14bc0e3067a0a5a403c0c30add1ffe35e86cd0a75161604685848ee725fc25789928d4f0754390455b8ab61a9c18e8a628d4f156c4d54265a182099426584c914fd099654584cd15fd061e0c78a34830306041328187040513460ce86a6893700bc1b34471870a38ea198c773093611c2007c7ff001d0c6605a809680ff13441988ebf094a01fc197915302420c62401c1d1039633b2235c46b1a15134619884d08fff32d4686829d1a610cc626e848109ba0cc42e8813d0add1f4e05780b5187d11ae14e8cb28663185c19881570cf23ebc1d2846b027a08ec19f433189ba0cc23e4c1491c761f4c3e447fb99b2329414e8cd28037006c6b943318ba204f42b78330816302c469443318902185c19786791f5e0cc40a047f7821a045c65640b19a06149c68f400f9a4234346988cb518fa02c4087800e8fe70be4145417f85de0ca47a4817e8fe307a43a04075818201d21e1c0cf07851f4e0a487d31c7501fe03f807b090d1fa609087ac837b05f40de459d8b3a0822149c1e31f260a4c7bc47e3873e0e023eec0370fab044c71d47d387260e346ab47cb8b460cea390c1170e411f266b183871ab90a6e14d8e8a82ff188c0bf4699811a43fa0a4c0bd02da1b44369869901d605221dec10d077a05aa3e2cdd31cf2408a05cc0b9015a31f23dec0b9017a311a2ecc0bd0bb11ee662b869d18f91d0602687408f6b21c462647af80a2) (ReplayFast.packedGroup 6 0x424c66a42af85ae0ae466a84e91cee1b3409480af0136059c15782bf019e303412bc0570522113412b848e85af33542748e770d9a02bc180429f853a0a7a15cccd5015e13a468182d719de1aac1a38e770d9a1b7415c82671ec10d1e73b86cd0602335216bccd509d239dc36680af05ae0c0629d8c8e85af33542748e770d9a02bc15c82812126345a15cccd51bc6425465542af9a2e045c0b5429f821a3dc20f0c04b00760e1c71d41098c3619246c187a2816302c40848d2302323352084c0b108ba32ac6068cd5022e044c68b8c8f019e07840588cd5022e345c22e8cab0226323c0678109020e1e5c60c8de283c3112c097c4450a3102c622e8cab0162105c66240b199aa12fc16b8d2303c213ac69380b10d3231bc69284910252117465582b908ea3fc4082881914d102c625f8d2505ae348c0f084eb1a4e12441d4812908ba32ac090804f181a302409781590186346c15782b9089611d42228ff1020604141a182cd03d615cc28c80b120f2340c6478a3716722b1414f8633083e3dca15cc45d195612fc16b8d2303c213ac6938d2509220abc0ac8d1b01860ea4090804f0572041c01680270826419c1d8834303d615cc0589089146e0c7c85e42b988ba32ac16b8d2303c2048440f852c855f0484296881f001504be25f8d2505ae348c0f084eb1a4e12440948cd508ba32ac6378167011a3edc1ee86cd1a3e1b2437184490fc6002c0978525052a0ae415780131a0618b40d641e1897e335416b8d2308ba32ac69084f3017a1a4422386cd0d9e1b4c73b87230e6e0ff40ae815b1a3631bc3c08e37203e3a14106821900620d1c68e8d0306020e3c1ad81e107d6155469443fd897e335469086910d9a39dc05e84f308ba32ac7b783fc85af335425f845d1956118c27881510919098e36882d704c512560ac8340891b331488c8c4c88bb335462685130d9e39b479f4429821a3edc3678e6d208e313220ec63d1899105e0a7834087f341c41fc43fd82b631ba1fcc445091d0fde05c8bbb0f710bf667486a118b509e623a861b04f23a7c2fc845d0c9a0bf42f483f707f208ea17ec47504f219340f4861b1d3e17e422e82fd097e185427b427989b609e42b8856308ea13d43db861484f311d426d827882df22fc2b484bf02dd018e031816c87eb36f40be8de50c310cee7c286ce866b0854107433398da0a74631430f916e06c2183c4bf09e10bce07182e7836e017214bc33f068a0c6c6f54279809e0bca134c1b70ebd017678e827915b20b9c5698307143a0e843e6868b1b1e16c414b8ee515ae1f444b381f10eea01745678f0b04d212547e18ac080bb09e456c82e715a60c1c50e83a10fa21dec14b805d139e03a42588545211509e61738ad300ba273c13c824900fe3caa13cc2e715a601744e784c304f22b5a183c05d06ba273a173c2e715b245ac50e8253065e09241878e53156a2b045358f4115a2100c1b88967034e16ec80a42e785ce017444489ce85cf19ac6e0805d139e0a5c17384e703160c1c4b3832122961f4474e824703361dc456790ad0a8a178c8ae85c30aca1ebc1fa85e4860f19ac14b805d0dda273a02ec05d060e2b4c1998ad71dca27dc14b433380ba195c18b8333052e21ec40d4333866a017456c833b143a0c7c18b830715a60ccc2df81f10a3e3d3c40984ad0e2a1c4c262841715a213ec7ae878907fa12341d784a31581105e2e185631cd10cee18389f715a50c1e02e8ad906660c1c56b86f106690c1e56c85b106663b940718297037236cc19382cd159e0d042a9860e80bb0174569832f04ed0176199805d1dca36ec56b8967213a01746dd89670b6a07c47728ad7062e094418d8e531e662b4426284e109c629ac56085d31569017612884170636394c56884fb00ba287418e89671d7e3a4c270833b09862ad43c1830715ad105e20b805d1439105e071841d12ce0944168841715a2152c380441d84a235f47498f490c3e2ad450e8ad109f6152c20e8fd114d50cee07181b703e20cd678e8966860f0ccc3e186590f0e12b42018575158109e607181b7227e2b0402e8a1d04a621b478e860b116a2b3c2da81f109f209e40948147095a3dd458287c3092e09a213cc1f101c606dc02e8a1d06661dd4183871480bb038c0db833310da194c19a862309862b5c02e8eab139e02fc17186e509ce140c19d817d037a15dc2c0405d81c606dc02e8ab514d60cd43e187bb0ef61d5476c8ad10b921c7c8a484c515820ecc2018429093e12b45e8405d81c606dc2618ad714d616cc433886b086209e40708ad10e360c5c02e44c18982143a2f8c4dd1e65174e1b884fb08060ecc3cf90151fc21cbc2e98da48bbb13ec4488fd0883b1dec3d9877f0e061ddc1688e47083a1e7a229c2510ded0afe15f8452806707ec019411b86e2046a2dbca3d016e2d122d2cac7036202dc51c42d585aa082a263c4c70d110aae15581b08b3b25c405b89508123024483340018002177208fc001023d166e00087a48b2b000442e458980021d6209dc001027516060008628855b000415640dd8002037228cc00120251456000903c8833000420c40d980020362283c0011ba1140e0008dde8a0300042d2448f80021822244c2f505ee1852219c1f11d41106e26588a887b325744a180b712a50e4676381a70a8a1a341524355856606c2080c1010361))) (q (q (ReplayFast.packedGroup 6 0x218c0298ef90bb20cc43f08051009e22ac04e88c909ca100c1828463008630b46598d0b199610f474582a10e85010e02685d9008a0144021804f07aa0dac65a8d0d199a043433f81a51d150276029804d10c60cc426b88ec801f130c0b7804d008a0c6c028804f00de01c407f8e2f0fa21f3c3e6877b0ece003c0e3809d016623fc0c583d5196a343414e883f039215e416389108317014c028804f08d6087c41f81c9122102ce3b885bd009a011418d805300a2013c0378071031606bc2a285790c5e07242e182c5042e0f541ca8c2d1a1611ac0e588310fb216ac059421780a601440278d65196a343421c86e6835f16f4026804500a60144365853f096623c427c85ab050a02cc6b28d0d07b61e1410b8e1f0fe902ce026804500a60144021804f01660f541e88cb31a1611ac3c2810f042e06ba0c5c77b009a011402980510086013c03780710a4a15e441b810f058e1f6c0c582d71aca02cc3c786a3009a01140298d6501661a7462a42d787aa149c686418b83163d9a163c549043e062e1ea8d72813b05bc00781c7063638bc3e6868b0fa21dc449688f91d82062c04e890c83170b3402980510a7e170c2a185450c0242b40c5826d051602620e3c5bd009a011402982bf038e0b1c343890c858f01bc03885250af21f1a0e3c1c710a5003e7f2816f001e2434193818f1069003e18d8e2f0fa21dec0b7804d008a014c007809d057e368c3fe8339064e17a479a883a813b05bc04e8da30ff9027618d8e2f0fa21dec76182cd0fbe014c02680450086013c04e8ef90fee38ec390836d0b95071e2a287c6832306447c581c6801f0c6c71787cf0ece0b1c00742bf9a620f54697400f809a0114028804f0c623d9c16683d5048e003a07fc04d008a0c6c42d88610ce21f443e787cd0ee21d9c34582bf10a23f9442a82d701fe368c3f38213048e015a16bcfe510aa1f34427805300a21514419885b00da01c442482df09a6212c24384651a1d0afe02980511e160afc2a285490a7e215215fc5ab0c5e1434210884882df014c02682bf066205bc42742bf80a61104335831b1dca05bc15f87cd05ae137c19e82df11d219ac16b84df00a6110418d82bf0f9a1a2c3ab806d00d601bc0388f0b060215644584301a2c6156443942df909a218472d884885af05bc7d084e4858f151445e42bf9c8638bc42a42bd826a2be215cc8291c561fb2114c051009a08a20c2c135030909c6138888e855f249449b88c90c26223a13dc5510a9a06c2139c4af10c909c60c788248493169c44041c980a601442e1908e830b0c9c57c412f83e2174a04cc0e3013219445004099813227a44f580e281733e8421f83a31f36061409b8078815b094c42f40998132280c0568605128102b604c8a03015a092445689de815b026450180e30d36137419789bf063a354a04cc0e313a612bc8af89df09b612fc6fb8d7680cf033c0839071025d011663a8c6700a631ec0278c63021a011404c8c6b1d9a142461f87d3015a31dc1a4806700a631ec63b8387009e318c08680090f7d02b60298c7b00a231b40048517190a07341c687be813302646308045161902660288c6d009e09cc63140458fa6099c0278c630132318407286b70d4a1acc01b810d008a31c40298c7b00a231b400488c5190a02e4635827b04e21a5479e805118da072402b804518e2014c63d8c3f07ee02b4843864318fd09c60298c7b004a0e1c15e40b984ce013c631809918c2039435b86df00a23d84636409984ce0114638805118da0a0463587d3187e3d8436e86a301310116633804500a2013c1998c630fa60ef2022c04f18c6014c63d806d00e210c421c843b18fe320c3498045009e318c0298c7b087231fc2188051066631b40e5810f00da01c415c870b090e18ac16f4045809e318c0298c7b087231fc2188461055e0114133804f059a0144012862b0c3a0b1c58685fb18c2191c13880b918d60af67ca8c76808b0abc15e804f18c6014c63d843918fe10c40288c6d055e0ae438580450c56118215cc05318f631f4028804f06661f646318c6d0396043c15c42bd809e318c0298c7b087231fc2188c7d08c2014c63d804f00a20b346318c6d0396043c315861d008a0b1c385825b0fae0ae60758c66817300ec0298c7b18fa0e240278c6300a20ccc63681cb021e00246f080b9187d0abe0298c7b009e318c21c8c7f00e201b4218843b0d26320a056c3ab038a02b40e48c7100ae03140208c6308720abc212842318ee0f0464042af8756031402086b118c502b61c58c67022602b400481cb0f7d095e0248edc82cf38ac05240b18d5e3dba031c6c70d7a1d4c36680630d7d015e02b8c6f01621cf466240b199aa02c4655810d0839036e21a81ec8163015c24a8c6e80af335402b8cc50682053c2148caa80af335406d8cab021a04a404d816300ae02bc0588167065e05ac27286cd09161b242c2416781b632ac66a810d015e10c426840db80ae036c66a8c0d019e059c08c81171a46345c15e812f0f2d059e66a8fb70d9e39b43da405781b6015c094809b181a346c0b381610432340c1a182bf019e095a06dccd5191e02bc29d86cf1cda1ed466a405799aa13a402b8cab021a39dc3668fb680af0ae466a84e91cee1b3460682d7055e0c0468b805701b6348c08c8fb681b7033c1e780db057a123a180ce770d9a) (ReplayFast.packedGroup 6 0x13e42d58077158e3d04718868312ca0ebc3b581f11e3d01de0d28a690b6612fc1648acb00d62b0c2d584f921ba071c32c87c30ede1e241d783c700ee0f940cd85d70462082a0d2c1f10349071e56581a514d216cc25681ef028e2734094806f1b0e2b343d381c7143507be0f884ad0b5207ae5e88236839321ec5658965038f071c56385a90de20d744e641c7864e0c848a587cd061a22644e641af9596273418b8295035e2b34415831f00ba425c563827915663d044b28813099a29a20d7c9cd159601740e381af08b62b1a0e3c31d076225920d7c5a904a6184456482d1061a14dc37e89651fda08f20d2cf1d12c9062e09080fe817313e42d58286801f003c05c40a7801e029a019c00f00650616007848882ff003c23d4167801e11fa09dc00f217104de00787ca825f003c09d4077801e01da07fc00f0a4501ce007807281d3003c0f540cd801e12aa059c00f06c902b600782548143003c09b409d801e0a62047c00f077d021e007863480e3003c119406f801e436a036c00f082501ae007860a80a7003c2fa4051801e17ca027c00f1c790136007840c808b003c2d14025801e0bc2011c00f0b1500860078086803708ec007c00f00360084029804f004a13ac77580230d421a3a012c025009e33a465d810d05f9008e0868119196d006e010865100460084028884b09ae224c00d88a7009a1fac195822911460114288404d801e008402884eb0046009400d804d009e0c84035812902c20c9c413818f04a6098445287d10f9e1f343bd86ff1b1e0e447a7889f1e5e2032035c02303e2006c190802100a2135c449884b0766009414180ad0622209c18b835d10190146011802500363f9c20a8129064e0cac41380ad0fd50096011801b098a00942648fe702521054193832b104e38ac3f54025898a006c026804f00da058c20a8129064e0cac15c4021804a20b4011889700360084457866b009a013c18f8253045604a410e402585e60bbc193873e8043003c179802111aa008c44b801b030a0af4416832b0aad008e035802500a6013c02884590036003c02690730046070c037402580a6013c0288459003619ac007804d00d641cc27680710386058c20a812906560ae401284af04e2220a038cfef00d7013c028801b009a070c0b18415105a04a41958e2b0fdd0146007806b00e2136c1fd84db109e006c04784db025213140ab822900a20c843f74051803638bc3e68d8f00a2027412682531c4e20b204ec31503de14d2047c04d009e058418d84db0986137c19e88af109e006c6cd840100b901be41f818f125901b626282d8804301ac0298071004101164498273114d009600d804d009e01146738d77197202bc265810d02da1b3473b816720b5008e33280230979008622083fa8037006c01280208087341c14e8d2a804b184422d845f00de01c42bd832f097e01b4012806f00e2052c19f869b05fe03a414083672261008e036807109d6010a010c01b0ca2003c00d8021098a0fc443184d7055d008649b888f0036014c026804505b2232425784bf10c635a41ee8d76803f0c5c6d3401b801e01ac03888ed07f61354179400f8036003c04e89250042007c011802506be16f4047409d825e16cc047c18b013a006c05984c5009a01140298ef90bb204340b586cd1cee1af40bf80ff064e0cac066829d057e0ce402b8213080e0284402808f0f4d0336086816b0d9a1af474580f5108e1f94066885e82ff0a8c1169006825f006c05984c5009a01140298051009e218c2d8812f15f204a40bf88230e7e0b34177885b0a7a15142a5854110a905fe18f87a71962337c0fa810d10ad04be026804500a2013c193832b10461f9c056818f10b63b9443085a90a6e202417c87fb0fee1a62059c06b00a6007c026804f0662218c20a8717064e0cac094827c8037006c059884e8037003c00d8053009a011419780fe81670cbc19685f10165006e22f8053009a01bc03881af02fe18ac2bd801b0ff21fd42a580451ada35cc1ea87e6803701bc22f807102fe18ac2bd801b009a04bc0e4804504320272097c31b08be008c02789090b760c7441c873f0a0a10648a382eb094a1db440b88b9049a13144518859062e04ba0bfc1af063605fc3fe85f10fdd05fe18e831b11ae069418d85f108be013c037817f1059006e00d81f7038e21820fbc01b035e117c010801f0046009403780710c5615ec3f3835f0393117c0e4854b10a9072618d8051009a006200dc1af08be013c037801b038e2004496831d02fe20fa0e3cee511061944134401b8636117c0e384fb003624843338f47061221f425b84ad102e131422988b88037117c0e3806f00e218ac2bd801a838f18ac4888667098221e200dc053009a152c00d8044835f0c6c11785cd0ca607dc28041a58166038a0c5c04d008a014c027818a801f003c13b418b89de32ca07fcd4907aa351a059c06d00e2137407f400f80a6013400784c5066202cc42784c5200a218c13c884b09920b6442640b3898a02cc0b7c4bf09e503fe24384f48167014c02684c50662216c0db884880870e9c243400f80861354021800f10c60cac04e805308820c9c334409d809a011402980511a160f546864043801e01b40298023009a01bc038832f10c60cc4195832702ae010c12383370bd23abc10183450af2067c4614043809a)) (q (ReplayFast.packedGroup 6 0x1fa40838067199200b40a4869903ae073463a8d190376341a003c0a31a7a004404a8cdd00ae0164003902f1f0e01446958d371a76045c1c786d6800f028c69e8cdd0406015c00580591a86176c0528de3192600dc089816d0d9e39b4060834b1a6e109c1c98d3f1c7613b40038d3b20523142060c011203d015e0208d3900ae05ba052c1d9039a029205dccdd0bb6378c649811302da02ec368405799ba080c0518d3d02420044276907f00a2350c1c680c10226019c0fe8c9280a30484008907f0c56337460f902f00a203646958057020e0a540f240c1814634f40088cdd02da1b4406083c30fd20512060c121002241fc3158cdd052a02ec8178051018234aa05dcd430bb6378c6498037022a095c052cd2b0562341a051c04108c60c1c66e811908c6004404a80411a8206dc17980a3192645342118d3f1d0a34e41c588870ea21cdc1e080bb1a75028e1e18f431bc5004660f80a50146004469c8455089e030c06281b7229a378c07180cf017e146432440c5814a0172061c0111a72113c22a804119ba028c69e80a50862025460f80c31a760f040a3814b01ae017428785190211030e08c80bd08da06dc237401199ba028c69e8119014a10c404a838b0d7e1d2c3a687291cda0dcc0088cdd0632314205dc0bd07d1028e05d80a28183079402b40bb820a019a051c0a500ba06dc0718479012a33740608d3b018a332434c8c750186056405180bb1a32014c19f40a3818234ec090809519ba03142248d3919921a6463a852d038a028c0f08d3f078234da062c0c11a76025466e814d18ea02bc0518d3f027e034c64940c18892031469c40a599ba030464981130082029427a84491a7234ec062c389012a1b5c66e40c1814a34ec02084f5089234e41c4804b088a112c66e80bd183e033c28c8de3020a34ac2cd8c5100ce33cc01a85c6814b01041838cdd040613b469f80a38242112469c8431020a028c033c12119ba307c08b81131a56019c64940a3812a33740208d4102da1b343698e770ec6133c2488cc9029e053469a8c75014602941c682151a86014468c4095812a03140208d410182053463a83d71a760c1c276814a818303140a04095818a050404a80411a82053c06b814d026a31d439583d7094a383469d807b020d025608280fd19ba03146498113006e01046a0805d036e038c06d8449018234e463a83d31a76080c061852d100e05b40e280cd0da602546a140db8c36324c69e914d084634fc06d83770a62360c78240db9a8234e41e983c11a75031608e80cf19ba01046a08c1f1bc602fc0628d3d01d60f0c18382f30c3619243228519089e34e41e980db1a7602ac07440eb80823d0c18382f2818b378c08e80411a82307c0628d3907a60f7469d8c7502b214b419f82e500cd03162248059203e002c1a88594818301046a083dd001634e2046ce852299016e1cf863b023e016c156404182f633740208d39018205440ae8cc91a6a02340ad8c75018a044c64983c31bc60ba402c40c58cfe086468382b10015023666e817b01820544664815d1a6a07b469e811902da1b3473b815b18ea023433f8677200e083468c8d0703d20ac47fb82908183057419f404181d634ac0208151199203146498cdd022600dc090804b03da43ec0b68ebd0d9a1b4473b81151ff6350c69d83ad03ce0e247d680210bde31d40608d1881d701040a88cc9018a324c66e8113006e04840bd81ed02da1b343698e771ff640bc69d8d431f5a03ac46281d718ea07146838d190e8208941589076818b0544664812102f6307c067815d0786056c69a829518ea03141488de30342341c13382811a6e08648178cf31a86142c0c840c5811a337469581170d32083c19a83d50432346469d81dd1a0d01060bd8cdd03da34f408c8041023a05741e1815102b634d414a8cc902da31d436686d10cfe39dc384821504323eb468c8d071a760ac40288d2b0812350a020cd3d0716337402581ed192603140a88cc901920574073914d19ba07b469e811902a233240b686cd1cee34d40ad8c751f5a19dc69d80411a310316649803719ba34f408c8213229a38ec69581d10189084e66e8037023238ec6958cdd023205d41318064818b0314679417b99ba05ec0f6c0af02b631d20bdc4471a7a114469c838b19ba10c426d81ec81b70e2c06d403f9a56045c0bd8d35007e1af43668dd318a105ee106811702f6341c14e81cb09261b4484a80af02a631d20bdc20d044605ea0eac17d1e263774106817b82f6015a062cd2b183e072c0ea81d91a0e34640628d42840702d462841fd8bb6378a062cf95005e1622020c1e907460314020408f8b02023c1a941dd83ba03fa0fbc2db0e121572058c3dd016107d60fe81ef80fe06aa0e4c4c316cd071e20184c90f5906be23283ff09f61d3a0cac1f9032906966c083a081bb141c06e814082cf0b940cd83788167141c078407780ba02cc03b8a1a8167059c34d8acc80ef02cc03b8ac6816706940d78167159a17140594167834a072450d882b035e059c4448ac682cf07bc4b285bf03e2069402e81c9143606bc41582f9063e38043e886f302ce071c14b41ef834a072450d81af105607ae17c837a834b069433341c7834e2b1203bc077034b12fc02e407789862b2c78e896503e216a402e807703d6273203bca69097e0b240358acb1586) (ReplayFast.packedGroup 6 0x6e403b4027865a137433d8e0d0d3617c4729812503620c1c013846309da1f8c18780c500fa02ec509407d818a069c03e80b714e101f6198807d0121031652b80b715c902ee25685ff0d3628bc08d83ef017502466898d0b07a63432013c30709e6009c0628696804f02448338165004e41c2092c32d03dd02ae28e8133015503fe09280fe80af015c02e41bd84a6042209cc029005a04e2036c4d700d9028e26180a2804b130c012401189860042080c4c3020106ee26183cc8373130c2db41b78986102a0dac4c304d506ce261873a8357130c40a41a989860b0a0d0c4c30c49065626187c48323130c3b9418f8986157a0bdc4c3049505ce261892682df130c495416d8986261a0b4c4c312f5059e2618b7482b7130c556415589862c820a8c4c316bd05362618b2e8293130c5a2414589862cea09dc4c313f904be261896e825b130c524412789862d62091c4c31615047e2618a60823b130c4d4411989862e3208ac4c31531044e26189928223130c551410b89862c72084c4c314b903de2618b7081eb130c55440ed89862692075c4c3171503a62618b4081cf130c5be40e589862bca06dc4c315c103662618aee81af130c57440d389862afa067c4c313a9033626188848193010c063c09905ce026406480c708b6033404c80cf016e032406389bd00fe06ac4db40cf813203240638621025a1c6a066c0990192031c19782f303ea137470689d081930264064818f1361032626180c9013214a40c780cd0b9e3c044d740cd8132063c7f789b6819319ac2618099018e063c4d9852922be173c04c818f21d626da063c9c3016e275a062c12102d1012e02580470885030e1ff805c81830ffc44640bd84a217b205dc6170c46169202bc057193e21bc6af40ab92762d6c0da865e814b0c9c0dc87f10681028e4598b8a813f09443d0409582ce023686e8071032a04ea03dc599037a39f41024075824a0112039c673031900061d5800107f501be1fc83c280cf03b40a0406580ca294c3288a4080cb019451a806714aa287c257841b141d019e0378a2d00ce1e54527406580de0194516406f948219445298a4100de137452a84d7146a457c50f406f9482019c2168a4e80cf290403381f514a9019e261806680d311d4183406794a601a452089b9209e1eec6c08067146a1ea450740679fde019a034c0690f76360470083211e3a252a034c06914a6290450f81b30cb212bc51a806f025d01a605f84bd1481019e5168e0b141d01967f78a4080c711d402a405b8ba201ea02cc12321bd015e64f842307d9015626d830680a3185c0d44043862e001a020c0c70cdd00fe200889a806f0ccc6384025851e2e02008c5b50b5e2682005c20b0d7244c41d18044800f00940088cdd006e001c657800b2036324a01bc0371a7a001c65784391a7210c4005808c806f001c657800b1926031c0858c1d19ba080c01b80e702da1b3436786bd0d661e7446680e508620ffc12782cf1fba34ac37c902f04ea074c6a14037807e33741018007195e002c64980c7021600dc0208d3b09d613b46a08d3f02da41ac3668d370d7a1e74218843b06fe34e2020ccdd0406001c657800b1926042c1c483971a72350c0b686cd0d7a1e744668431008100de66e8203000e32bc0058c93021600dc80b403f808634ec0038caf0016324c01f8085070a0e941cf83ad00aa1e744668431090201440218cdd052a350c0038caf0016324c0858037008e015c68383f519e6074c3e44057806e011c0e687d480ab34ec0058c930d7a1b34028853b19b9014605e8cdc807f010c69d8007195e002c649810b19ba02f40288cc90d221b3435e879d086200fa028ccdd0016324c0218d3b017a001c65780c70216014421887ff01ed014666e80431a7602f40038caf024e3a2c0038caf19ba002c6498d3b017a34ac14d8d35052a0a7468390fb03aa3af2021c00b0282010c21880108087337410183a9007f049c6958007195e002c64980c702e6425475e803f0d9a1af44668295053a3c4c683400b99ba002c6648c51000e4234657400b99ba080c0058007195e04340aa8c7502da1b3c736869d18a1002e66e8203000e32bc086816d0d9a1b3c35e8e6d001603d4006809718a1002e0058011086235040038caf087634e40288cdd021a080c0b686d3008e010c71d8125000e32bc0238c1f00aa01046a181d9022234ac67985151f51014601a8c50808701046a18393072e34dc1bf8d3a80830a540038caf205e36d40214011800e32bc66e810d040605b42b68c5080170c1c00384371a7a33740038caf021a018c04f800d18a2144c05a833a800f004400383c3001603ac6f14007804a324c66e800b1a7a04640038095008231d47db86a901cd010666e8007192600940df814d199100961018cdc8017001c0088cdd00160f0c3f48c9300d23322005c00b0242001c008804100ba12fc472400b800e002c23e805c8017004466e8c1f00160ac432180250c820ba46838d430156016c6f18049039a34e4649838d0fb9002e30e862b052a001c66e8d2b022e079468c800b017e18346f18c93040601940738ebd01920a4c0a78cc88017048466e80411a8201cc03a8d3b18ea3144044837c800f004404a8cdd014634f4090800705e604f4388848306ae0e141d283a9075a34e469b8d3b1a86012c01d80bd0176)))) (q (q (ReplayFast.packedGroup 6 0x31143568e8b00430964625401da12a1b3c73686cd0d7a025c438800d0a420c9c14e8f131985005e017879b194a310c05a816b0d9e39b404b88710112328c0a98c6280130a543cc87fa800b08e4121802f000e0ce400b8005194a3344087826d03a2002416d87050e0e1af436d818d00261482004c2950ff6097402b4005800a054c0178007022e002414a87d302ea1b3c3688e6d0e12007413681d105b50076635869d1891002600e802f022e005c00281530012091411c8243000e0cbc19c8157007600e413681d100e6097403d803701de02bc23880208077045c0038ca718d633fc057804f212a33ec36686d10e1200ec4018ced053a0ef482d82db099a099c0c7403b81a209740e085332192193409f88ba803b005c0028153005e001c19c828900e6329c635826f1915005e0a78005848a08e41218339002e099c87a84e705163f3c12e82890c0e03bc010801d020e05640ae8005197e33446698c6719d23d8436c8e77113a338c0c5839d08ad001611c801709ce00740ac8009067243d414480ef020e10c40ae8243048a00841c2802f04ba200c08b87d31c7600ec01c800519ee33046358cff01620e6c67d401d8472005c0178339048609744018267003a329466887fb021e01ea00ec243048a005c19c828901de00841c28239005e09744018267022e014401c807b003a012414e81931885007601780170672090c11c825d1006091414480ef00420e14654801d189501ee16d87050e0e1af436d818d1ec2004c2908ca880a3045c4018ca7198233b414e842f053d005e0178339064e005c028805700e6329c14e8ced03060822039c02f022e0c9c003833904da0744063862b05c21c1c38486db0da206347b08dd302ee0f846254057800e329466887fb021e09b40e883e1018e05dc315807280a30c9c017833902b2378c0288cbf19a232241ba817902ee3dec6694051800e045c03f826d03a2031c31582e10e0e1acc36d8057031a05dc1f04017805e001c03d81591bc6005c028807f998231ac4348c8a80f70c9c003802f00f601446538cc10daa3122028c26d00a101ee6528cbf19a2043c065826d03a21c3431580c680af06347b0801311ee323200bcc89197e005c668405183a2045c0fb402f867200bc627404f815e05ac36686bd07ba10ec42b800d0a7100be19c8cd9016a017c3678e6d0116025c663808902a631c2015c0271ca63a8c30b873103720064015807f12ee2c5c19f82ef145e03140d3831d1a1100ae75181b9003200ac0138b068057009c30b87311e9a3c9c00c81b9024625cc4ed857d145500660138e5300323a8c30b8f33098a037c0938b550b522a4c594868900b900660c881b90c2e19e42d68f33098a1cc47518e53004e00bc0a8811500fe0dc400c8d47005615147e887770efa1de43ab87330f26013c2ea857f0b06169c1f383e30eba08643068d0b0c92037c79482b119c2053414a8cb31d163ffa027c211042a342c03d8c7a805735b402885470eb900660dc8ea3004e054403f86170e62394c015838307023e7c01880c10c9a077c3ae8547003100be0dc86171ca6009c329811b095a013c7cf802e809f009c7298ea31e66131430b86790b5a046c02b80c3009e194c02e83ff095e04f41b885b90bba35b4211824d0c7e326c06a848e827b3ccc01384e11505013e27d86170ca6090434f864d20be104402e80bf0b260adc1ff804f06e22a544e385a91f75013e1ff87470842108c6ad8c9b09b2013a061c05703723ccc2628ea3004e118c03f8a95018616e202bc11b095a06e430b86790b2e3a8c72980270ca615140e28371005e015c09e856f1f39015e2a284ad0c2e1914421864d00a2359c05f805d095e108c64d80590952202c595402f87061f8c8088d95005e193428c8056823706440dc86170cf216b43988ea31ca6009c08d8d51037e15140e283711ad200ac1c187e3190200c4326821903be34420dfcd791f3e35a41b88a95037e14ac1088e06837f159c3bb411b83723a8c013805d07fe06fc2a281c5039a074c231811b09722caa0e9cf33098a185c751802700a219145a685fb017e3c2c58283df13e6093c52241cd804e3a8c0dc805d037e07142a283ff1e66131403f85a90a8e01447fc84b9164d07162a28a9500fe151c0288a90837f064430b8f331d46009c32981bf152a3dd43e1877b1d8e3d3450641bf9fa20b743bb868b1e1617747ba824d16562d342508410832306e430b87311ca6009c0df807f022626344ac85a9038a3f443bb868b0cb2185c01387311e6613840c841c58a8a151c028898a837f185c3988ea3004e263a0dcc4e31e6500ce01982068337147c4ca4185838e039a0aad11701b104960e4831f0259031638881c0818315ac1b0859e8177096c754409189f20302046c5eb1b11014e0aa80530087010c04c4071865e009a029c09102aa06c42d480e3017608c411c824312f216d402983e500e2175c25d8791011a159a029c0bb0486038c0aa81b1157a3b3c03f8b2300a60cfc25d831b1a9a0236256808c80a706c403f8b23048a08e40aa833905c6014c51883a50ab638041298d4d1846351432787ce8177038c0aa81b1068a0d0418d80711d9e01fc5918d4d095a43ca038c2f705ea01c2048c2470122038c0c283448123091c24285e70336067c3778ecf05e5009e1d8802680fb) (q (ReplayFast.packedGroup 6 0x51c2568025029a106c02e400d801a044c00b82e701c6187417781c9064200642d88e010fa21bcc3258ea5039e007200cc0230056166400c402b802e0084016402380460bca012cfa1087e0e8c25c8655026a43ac21585f90bfe0d3402d806b0055006e30d860d000219142b5801a802f005c01240158806094404f8433080a005201cc7cd1b1e10ca01bc2cd000100d600185c0806300c409c402790ee2cc2012c07105e500462ad8035023206cc0128173023e004408e816f1c021d6c0d38e2b03e2094c3e887cf0a9e009c09586f30dfe086c15482a5046a043c0e3823e806b00d42d4855b006e2d1c5c18af504a613ec4089154806f16a470087cd0d1600e48aa86fb006e026201cc985061638aa01bcae712da1d6c035858c806b16a42ad8a63147638043e6868b22aa288a017c197013900b60d080e2805702cc0a1400589760012014c2a71d2d003e2e8800e8007091c00140278ba209ea011cea7000500867358002803f208400140198a6a000a004c0ad0005001e1f88002800b12fc04a4003800629c400280070012132c1d980031e3a25ac190801f1576376c3e687570031007e038800300c6136c6a9832705550066003800321c6400455d400980e2000c5784007800601dc875800580060172000c34500020cfa001c009000601c400284af095a43ac5a180070032279c18b8d971e3a260a00cc2e309760252003c071168600141aa880f00c6004c57e89e707fe0c5c05e87cd1bb62a22001c009000e06c4001800521d601c405b801905663c0450940198012001c0d880b7000643ac1ae801f097e339c02f86cd0d7a00644728431020a32e408680f8803f00142628f0715121bd44f34019864e386a001d0eb00e2103c038835d13fe09440028317168612fc1938005003204a431b82d3098a23940018306803301c4002803d1555001e0388005097e018c009801f003227fc18b825100e22d0c002800705a5007e009911b00da135c09a832b064e00a40168221060e419c88781628033004c03181ff000a00644f38a3915fa0c5c1894019800a100400c84c9003e26f4128831705a5007e2648401000a094c24c82d31e3a24fc191803f0ce900660028a2f13ba094c18f801e802f0cbc015400980120bcc015832f00132d841798005002e27cc00c898f064200243f984e7049a181c5228e2b1b8604a47878b2a80130014004819f169a3c2c38787ba8033005c4f981eb05e5005e00286fb148a0c5c004865d0f761c3c4c7800d9b5e0bca004c005095e2cac256800d000a002400b8a45095e2cac1dc84ad00023c746c5898f0142008c5a6812901221e2a00bc327001100366df8b0680130bcc0048005095e2cac21f83b9095a0f1c1d1800d062e27cc035834d0855003678e898f000a2d2c7628a450b562d3474e800e801300ac5b0400790fe42fc555400582a20014004847708e6001c26d80a50385002602a8004800f001426d800500d20402002c10b001a03ac00381a3002e03b40028109064e00240ca82610ed21f341188d8f003204a4219825f02750066085800502120c9c00680eb0012005c076800703461ec404d8769046205841588342801b00140068108800f0014084800701d60036194800c800f042c00480190216005c07680050212008406c80bb04c206d43e78745000d008609d8019002e03b4085826104a205543e740198216005c07680050212039c31383270dca04ec13087cf003217ec00e802101ee1a041ff80d8804315842a08e850a350076193801d05da01141a0401d864e0b0407d81368033042c00b80ed000a04240738627064e09843e7874505963aa407981b1224a036200bc00502120c9460c8005021236bc085813b002e03ac002810904a206c40a8800901ea00640748135096a371c06c81af01cd00660858005021204ec00b80eb04a20ed40c2401780e20542006c02702a1002626680f4800b0a5400280a3036203ac0858151063e43ac07484c900121f3c3a28403052a06f400680f705f6036488b80e68027170400086e8801b1f3c04880d88013376c07a40078bbe03d2002c10b065e0a5400c8100800704840b24001864e002405f8001029e001400380fd008a040c0f1814104fe000c0c583a5078a01ba004c001029e1d22003c3c30281000e000815d060e0ce414683c31e5a0bca000c017000a091c11c802f0f36078c003832f06720004460800317e600246238c67006a022404b86a30d6a1b042c380f9191210c40068ceb00263bac297902d069e1602009c3ad00e9003602381d90f1e0e6467180ff19c9000e0238007212a1b3436786d10d7a1b8c73686b30e12161c00e8021001a2ec462080d1006e0ef429084310006004c01c8c4b02fa3c4c15a82bb0076076462e83f3044e023c247403b9c761c8416d846704ce432462c40398862072c0d68e3b0a4a0dbc1c2838118a900de14a829d1e26312a006c6cf1cda1b3435e8097001a022429082951e2600da010cc450d3a319200ec6ad1d16022c0104001802e001411c802f02a6007400080b5188a0c9c7898c4b0dc20a7a000c005003a1ef40308153002e08041228239005e1e6c0f1800706722fcc0048cbf19c601040658c890e1a057c05480ff01263b6c1838000803b054c00b8005047200bc19c801d0012311c65f80cb0116399c290401d803a) (ReplayFast.packedGroup 5 0x14dc03b800f0766005c05c806b001900660088001001200f401d90eb0b52008c012801b004e455425787c30f761c743aa81710939004600c87bb1b02380400887a9005a007419083d8803b00643dd8d81003a151471a84c51c020c6c01c80ab006100e601680190f7636040088e9700021ea43424031805a00643dd8d81000200443d4801d0a961d82016c0190f7636040088e9700021ea400e854b0a8a380418d8755001216a40168661006229ec31b8a6f025227242c882368063038453d402d80321eec6c080111d2e1ea46fd802101c22552008c01106ba008601980088023032400490eb000200742a981870a8a00643dd8d811c6a1314700831b0f5604cc008401d800200643dd8d811c6a13143e087670f861dbc2d880090b5212fc253401980163dd2008c0870262019a000c5a9002200040298fc3003a0064263802080230044064801700220004029800921d616a432c83590f76069451d4011801216a42d890eb00020d7404c8317005a3bf2000c0430012000425f819880030004004805508e611dc07090eb008a0b5478e8d8b0262434c00880310cc500ce25f803e805f00e4700400b895a00bc0408085002e090c005819d006603c40a540339e2e126c1e4402f895a00bc2f0814a805f12b4019814b0006010400b80f10106016c0174041802e12b401fd0d1028e0164000402f876e1ae41dd802e8067005c2568f1700660d8c03c4017895a052c077800b05020002008c017002100f600b859c8077005c0f94035802e06a2016c01704c900ae00b83ca804f005c5134025802e2112011c0171081008600b8aae803b005c5a3401b802e28fa00cc01715e9003e00b89d6801b005c5714009802e00240078295001a0064071814d16620c7c78e897f0df6279401a8d4d095a4332006c05d002e006c00781c9052a04942008253001a13e43d087cf1bea045200dc4af0802003c1298b050019003e00b800900ba143c00d8a33025a292c257800f006a1444506400f802e003400d812d0b5601740048a33149626dc18b86c314190026004801305e500260078008801b003400dc1ff05e5003600682f28033005c013400d801a004c00e80210b52009400d805d00321f343459155001e00ac4f24019802e16c4700866d0046006200dc60d0c36006c12282070b4207e40fd80dd009a0604208401b83b605fc00d402b84a2017437d8317209e28cc60e8810804b008400780210b52009400b89f91e3a1cb40cd4025802e20f2011c4cd0e7100860018d8b0041007600b801300ca2d4c4f786fb0019006618f8a2a801b1d7400b800d003204a478e81aa8033005c00c81c9022a))) (q (q (ReplayFast.packedGroup 3 0x1984053854502f614f2008d0eb028a0444005c00b0835003e193800921d60014000854b2176062429e81a306d213146ff817a801b0024875800d001e005c00a801100ed005e1938009000a00040708637019e04a4190802e802b003400080d28023003c0068327000a00042648e9708061f3c3e687451b1e012c1248321019a036c00a8e9d019d003e0068001025d003600490eb000200340b6800f02d20384019400f80520012006c327001200142d883212152231c2a28463097e002c01982e308d10016010800106ba00d2000c00900020084171800480033c740088001001200f401d802b21d616a40f88019016e) (ReplayFast.packedGroup 2 0x3e000800b01ca0014004800100160e843e7825321d605240b9816f0b620c0c2c781710f4d003600480010016169c0b3806b0065002e0068005000206dc000800d001243ac03e8005001606ea006c03700020044006800f01ad0036006800921d60014000801480230034002800921d600040078011002b)) (q (ReplayFast.packedGroup 1 0x600080050b620024875800b02de05cc0a4800d001e047c1938f1d023a0c840f8815b09960ecc6fa808d0fa21f343c4875709fa13fc5f38895093d) (ReplayFast.packedGroup 0 0x30012000425f8007003e0f1a001c0030003000400480130065))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23998 : (runProg 6 (evenMask 217) (s23998,get4 s23998 0) p23998).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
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
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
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
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h29 h48 h58 h59 h64 h78 h79 h86 h96 h102 h103 h106 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u70 := (R u102 (R u86 (R u78 Z274 78) 86) 102)
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u22 := (R u86 Z1076 86)
  have u93 := (R u29 Z1447 29)
  have u94 := (R u96 (R u86 (R u78 Z1540 78) 86) 96)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u117 (R u102 (R u86 Z2789 86) 102) 117)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u29 Z3123 29) 53) 57)
  have good : Claims4 f s23998 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4248,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u86 Z1103 86),Z5415,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u57 Z2089 57),Z6422,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u68 Z171 68),(R Z4579 u106 106),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1328,(R Z5723 u103 103),Z1328,Z1328⟩,⟨(R Z2289 u106 106),(R (R Z7033 u64 64) u128 128),(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3317⟩,⟨⟨(R u79 Z531 79),Z4690,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u29 Z1450 29),Z5794,(R u29 Z1450 29),(R u29 Z1450 29)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7566 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3577⟩,⟨⟨(R u65 Z845 65),Z5286,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1816 u103 103),Z5866,(R Z1816 u103 103),(R Z1816 u103 103)⟩,(R u53 Z2722 53),Z3795⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4310,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1156,(R Z5469 u106 106),Z1156,Z1156⟩,⟨Z2147,Z6581,Z2147,Z2147⟩,(R u121 Z3037 121)⟩,⟨⟨(R Z302 u15 15),Z4606,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1355,(R Z5744 u103 103),Z1355,Z1355⟩,⟨Z2322,(R (R Z7172 u64 64) u128 128),Z2322,Z2322⟩,Z3373⟩,⟨⟨(R u68 Z581 68),Z4716,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u29 Z1568 29),Z5814,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2610,(R (R Z7677 u64 64) u128 128),Z2610,Z2610⟩,Z3620⟩,⟨⟨Z914,Z5305,Z914,Z914⟩,⟨(R u68 Z1854 68),(R Z5994 u70 70),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2750 117),Z3837⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4365,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u96 Z1217 96),(R Z5488 u48 48),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z2213 u59 59),(R (R (R Z6747 u64 64) u70 70) u128 128),(R Z2213 u59 59),(R Z2213 u59 59)⟩,Z3094⟩,⟨⟨(R u68 Z366 68),Z4644,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1388,(R (R Z5761 u48 48) u106 106),Z1388,Z1388⟩,⟨(R u78 Z2390 78),(R (R Z7319 u64 64) u128 128),(R u78 Z2390 78),(R u78 Z2390 78)⟩,Z3425⟩,⟨⟨(R (R (R u78 (R Z699 u70 70) 78) u80 80) u94 94),Z5205,(R (R (R u78 (R Z699 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z699 u70 70) 78) u80 80) u94 94)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),Z5833,(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128)⟩,⟨Z2663,(R (R (R Z7767 u64 64) u94 94) u128 128),Z2663,Z2663⟩,Z3716⟩,⟨⟨Z968,Z5325,Z968,Z968⟩,⟨(R u102 Z1961 102),Z6114,(R u102 Z1961 102),(R u102 Z1961 102)⟩,(R u53 Z2822 53),Z3876⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4548 u103 103),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u121 Z1276 121),Z5506,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2241,(R (R Z6900 u64 64) u128 128),Z2241,Z2241⟩,(R (R Z3205 u118 118) u128 128)⟩,⟨⟨Z436,(R Z4664 u48 48),Z436,Z436⟩,⟨(R Z1420 u32 32),(R Z5777 u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u79 Z2443 79),(R (R (R Z7473 u64 64) u80 80) u128 128),(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3495⟩,⟨⟨(R (R u79 Z752 79) u80 80),(R Z5267 u103 103),(R (R u79 Z752 79) u80 80),(R (R u79 Z752 79) u80 80)⟩,⟨Z1741,(R Z5849 u48 48),Z1741,Z1741⟩,⟨Z2695,(R (R Z7814 u64 64) u128 128),Z2695,Z2695⟩,Z3746⟩,⟨⟨(R u68 Z1006 68),Z5388,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2000,(R (R Z6290 u64 64) u128 128),Z2000,Z2000⟩,(R (R Z2906 u118 118) u128 128),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4272 u103 103),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R (R u86 (R Z1127 u70 70) 86) u94 94) u118 118),(R Z5455 u103 103),(R (R (R u86 (R Z1127 u70 70) 86) u94 94) u118 118),(R (R (R u86 (R Z1127 u70 70) 86) u94 94) u118 118)⟩,⟨(R u57 Z2102 57),(R (R Z6489 u64 64) u128 128),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u1 Z176 1),(R Z4583 u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1335 u94 94),(R Z5728 u103 103),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R Z2294 u106 106),(R (R (R Z7081 u64 64) u80 80) u128 128),(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3325⟩,⟨⟨Z546,Z4696,Z546,Z546⟩,⟨(R u29 Z1461 29),(R Z5799 u48 48),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2560,(R (R Z7604 u64 64) u128 128),Z2560,Z2560⟩,Z3583⟩,⟨⟨Z859,Z5291,Z859,Z859⟩,⟨(R u4 Z1825 4),Z5870,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2728 53),Z3806⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4340,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1176,Z5473,Z1176,Z1176⟩,⟨(R Z2157 u58 58),Z6634,(R Z2157 u58 58),(R Z2157 u58 58)⟩,(R u121 Z3041 121)⟩,⟨⟨(R Z330 u103 103),Z4618,(R Z330 u103 103),(R Z330 u103 103)⟩,⟨(R Z1367 u59 59),(R Z5748 u103 103),(R Z1367 u59 59),(R Z1367 u59 59)⟩,⟨Z2346,(R (R Z7226 u64 64) u128 128),Z2346,Z2346⟩,Z3382⟩,⟨⟨Z599,Z4722,Z599,Z599⟩,⟨(R u96 Z1586 96),(R Z5818 u48 48),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R Z2634 u59 59),(R (R Z7687 u64 64) u128 128),(R Z2634 u59 59),(R Z2634 u59 59)⟩,Z3642⟩,⟨⟨Z938,Z5310,Z938,Z938⟩,⟨(R u68 Z1862 68),(R Z6013 u70 70),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u53 Z2755 53),Z3854⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4516 u103 103) u106 106),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u96 Z1226 96),(R Z5492 u48 48),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2224,(R (R (R Z6805 u64 64) u70 70) u128 128),Z2224,Z2224⟩,(R Z3101 u128 128)⟩,⟨⟨(R u1 Z392 1),Z4648,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1392,(R Z5765 u106 106),Z1392,Z1392⟩,⟨Z2413,(R (R (R Z7361 u64 64) u94 94) u128 128),Z2413,Z2413⟩,Z3441⟩,⟨⟨(R (R u78 (R Z703 u70 70) 78) u94 94),(R Z5215 u48 48),(R (R u78 (R Z703 u70 70) 78) u94 94),(R (R u78 (R Z703 u70 70) 78) u94 94)⟩,⟨(R u1 Z1663 1),Z5837,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2668,(R (R Z7786 u64 64) u128 128),Z2668,Z2668⟩,Z3722⟩,⟨⟨(R u4 Z976 4),(R Z5368 u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u118 118),Z6158,(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118)⟩,(R u117 Z2843 117),Z3880⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4562 u48 48) u106 106),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1291,(R (R Z5709 u103 103) u106 106),Z1291,Z1291⟩,⟨Z2256,Z6957,Z2256,Z2256⟩,(R (R Z3209 u94 94) u118 118)⟩,⟨⟨Z464,(R Z4668 u48 48),Z464,Z464⟩,⟨Z1424,(R Z5781 u106 106),Z1424,Z1424⟩,⟨Z2482,(R (R (R Z7487 u64 64) u80 80) u128 128),Z2482,Z2482⟩,Z3503⟩,⟨⟨(R (R u79 Z756 79) u80 80),(R Z5271 u106 106),(R (R u79 Z756 79) u80 80),(R (R u79 Z756 79) u80 80)⟩,⟨Z1765,Z5854,Z1765,Z1765⟩,⟨Z2703,(R (R Z7829 u64 64) u128 128),Z2703,Z2703⟩,Z3763⟩,⟨⟨(R u68 Z1013 68),Z5394,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R Z2052 u38 38) u48 48),(R Z6330 u80 80),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,(R (R Z2911 u118 118) u128 128),(R Z4214 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4291,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1134,(R Z5459 u103 103),Z1134,Z1134⟩,⟨(R u121 Z2126 121),Z6514,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u65 Z212 65),Z4590,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1339 u94 94),(R (R Z5732 u48 48) u103 103),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2299,(R (R Z7127 u64 64) u128 128),Z2299,Z2299⟩,Z3339⟩,⟨⟨(R u4 Z555 4),Z4704,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R u29 Z1471 29) u61 61),Z5804,(R (R u29 Z1471 29) u61 61),(R (R u29 Z1471 29) u61 61)⟩,⟨(R Z2585 u58 58),(R (R Z7629 u64 64) u128 128),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3591⟩,⟨⟨Z888,(R Z5295 u48 48),Z888,Z888⟩,⟨(R u4 Z1833 4),(R Z5958 u70 70),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2735 53),Z3827⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4348,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1182,Z5478,Z1182,Z1182⟩,⟨Z2189,Z6666,Z2189,Z2189⟩,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R u4 Z340 4),Z4626,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1375,(R Z5752 u103 103),Z1375,Z1375⟩,⟨(R (R (R Z2370 u14 14) u38 38) u48 48),(R (R Z7264 u64 64) u128 128),(R (R (R Z2370 u14 14) u38 38) u48 48),(R (R (R Z2370 u14 14) u38 38) u48 48)⟩,Z3412⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4729,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R u79 Z1596 79),(R Z5822 u48 48),(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨Z2646,(R (R Z7722 u64 64) u128 128),Z2646,Z2646⟩,Z3684⟩,⟨⟨Z947,(R Z5317 u106 106),Z947,Z947⟩,⟨(R u53 Z1883 53),(R (R (R Z6028 u64 64) u70 70) u128 128),(R u53 Z1883 53),(R u53 Z1883 53)⟩,(R u53 Z2808 53),Z3861⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4532 u103 103),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u57 (R u29 Z1242 29) 57),Z5496,(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨Z2233,(R (R (R (R Z6847 u64 64) u70 70) u94 94) u128 128),Z2233,Z2233⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u65 Z418 65),(R Z4653 u48 48),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1398,(R (R Z5769 u48 48) u106 106),Z1398,Z1398⟩,⟨(R (R Z2424 u15 15) u48 48),(R (R (R Z7410 u64 64) u80 80) u128 128),(R (R Z2424 u15 15) u48 48),(R (R Z2424 u15 15) u48 48)⟩,Z3471⟩,⟨⟨(R u79 Z744 79),Z5221,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u65 Z1700 65),(R Z5841 u48 48),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2674,(R (R Z7793 u64 64) u128 128),Z2674,Z2674⟩,Z3729⟩,⟨⟨(R u4 Z984 4),(R Z5378 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1981,Z6197,Z1981,Z1981⟩,Z2859,Z3884⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4567 u106 106),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1302,(R (R Z5713 u103 103) u106 106),Z1302,Z1302⟩,⟨(R Z2268 u48 48),(R (R Z6991 u64 64) u128 128),(R Z2268 u48 48),(R Z2268 u48 48)⟩,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z490 u106 106),Z4676,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1429,(R Z5785 u106 106),Z1429,Z1429⟩,⟨(R (R Z2503 u80 80) u128 128),(R (R Z7521 u64 64) u128 128),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3539⟩,⟨⟨(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R Z5276 u106 106),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48)⟩,⟨Z1782,Z5858,Z1782,Z1782⟩,⟨Z2710,(R (R Z7841 u64 64) u128 128),Z2710,Z2710⟩,Z3780⟩,⟨⟨(R u53 (R u29 Z1038 29) 53),(R Z5398 u48 48),(R u53 (R u29 Z1038 29) 53),(R u53 (R u29 Z1038 29) 53)⟩,⟨(R u102 Z2070 102),(R (R (R Z6346 u64 64) u80 80) u128 128),(R u102 Z2070 102),(R u102 Z2070 102)⟩,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4230⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4302,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1146,(R Z5463 u103 103),Z1146,Z1146⟩,⟨Z2138,(R Z6549 u94 94),Z2138,Z2138⟩,(R u121 Z3027 121)⟩,⟨⟨(R (R (R Z254 u14 14) u22 22) u38 38),Z4599,(R (R (R Z254 u14 14) u22 22) u38 38),(R (R (R Z254 u14 14) u22 22) u38 38)⟩,⟨Z1346,(R (R Z5736 u48 48) u103 103),Z1346,Z1346⟩,⟨(R Z2316 u61 61),Z7156,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3353⟩,⟨⟨(R u4 Z564 4),Z4710,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R (R Z1526 u14 14) u22 22) u32 32),Z5810,(R (R (R Z1526 u14 14) u22 22) u32 32),(R (R (R Z1526 u14 14) u22 22) u32 32)⟩,⟨Z2606,(R (R (R Z7651 u64 64) u94 94) u128 128),Z2606,Z2606⟩,Z3596⟩,⟨⟨Z899,Z5299,Z899,Z899⟩,⟨(R u4 Z1838 4),(R Z5974 u70 70),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 Z2745 117),Z3831⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4356,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u96 (R u86 Z1210 86) 96),Z5484,(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨Z2198,(R (R Z6686 u64 64) u128 128),Z2198,Z2198⟩,Z3086⟩,⟨⟨(R u4 Z347 4),Z4636,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1384,(R Z5756 u106 106),Z1384,Z1384⟩,⟨(R u102 (R u78 Z2383 78) 102),(R (R Z7289 u64 64) u128 128),(R u102 (R u78 Z2383 78) 102),(R u102 (R u78 Z2383 78) 102)⟩,Z3418⟩,⟨⟨(R u78 Z634 78),(R Z5198 u106 106),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u96 Z1637 96),Z5829,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2659,(R (R (R Z7753 u64 64) u94 94) u128 128),Z2659,Z2659⟩,Z3696⟩,⟨⟨Z961,Z5321,Z961,Z961⟩,⟨(R u117 (R u102 Z1905 102) 117),Z6078,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,(R u53 Z2818 53),Z3868⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4540 u103 103),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u57 (R u29 Z1254 29) 57),Z5501,(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨Z2237,(R (R (R Z6877 u64 64) u70 70) u128 128),Z2237,Z2237⟩,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z427 65),(R Z4660 u48 48),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1410,(R (R Z5773 u48 48) u106 106),Z1410,Z1410⟩,⟨Z2433,(R (R (R Z7443 u64 64) u80 80) u128 128),Z2433,Z2433⟩,Z3488⟩,⟨⟨(R u79 Z748 79),(R (R Z5261 u48 48) u103 103),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1734 u38 38),(R Z5845 u48 48),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2684,Z7801,Z2684,Z2684⟩,Z3737⟩,⟨⟨(R u4 Z990 4),Z5382,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1988,Z6238,Z1988,Z1988⟩,(R Z2884 u64 64),Z3914⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4572 u106 106),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1312 u58 58),(R (R Z5718 u48 48) u103 103),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2276,Z7020,Z2276,Z2276⟩,(R Z3259 u128 128)⟩,⟨⟨(R Z518 u15 15),Z4684,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u96 Z1433 96),(R Z5789 u48 48),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7550,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3563⟩,⟨⟨(R u1 Z814 1),Z5282,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1805,Z5862,Z1805,Z1805⟩,⟨Z2716,(R (R Z7851 u64 64) u128 128),Z2716,Z2716⟩,Z3787⟩,⟨⟨(R u117 (R u86 Z1056 86) 117),(R Z5402 u48 48),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2076,Z6374,Z2076,Z2076⟩,(R u121 Z2933 121),Z4240⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4250,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R u86 Z1124 86) u94 94) u118 118),Z5416,(R (R (R u86 Z1124 86) u94 94) u118 118),(R (R (R u86 Z1124 86) u94 94) u118 118)⟩,⟨(R u57 Z2095 57),Z6442,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u68 Z172 68),(R Z4580 u106 106),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1329,(R (R Z5725 u48 48) u103 103),Z1329,Z1329⟩,⟨(R Z2290 u106 106),(R (R Z7035 u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3319⟩,⟨⟨(R u79 Z532 79),Z4692,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u29 Z1453 29),Z5795,(R u29 Z1453 29),(R u29 Z1453 29)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7577 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3579⟩,⟨⟨(R u65 Z849 65),Z5288,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1817 u103 103),Z5867,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u53 Z2724 53),Z3801⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4328 u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1160,(R Z5470 u106 106),Z1160,Z1160⟩,⟨Z2149,(R (R Z6597 u64 64) u128 128),Z2149,Z2149⟩,(R u121 Z3038 121)⟩,⟨⟨(R Z303 u15 15),Z4608,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1358,(R Z5745 u103 103),Z1358,Z1358⟩,⟨Z2342,(R (R Z7187 u64 64) u128 128),Z2342,Z2342⟩,Z3375⟩,⟨⟨(R u68 Z586 68),Z4718,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1571,Z5815,Z1571,Z1571⟩,⟨(R Z2611 u118 118),(R (R Z7681 u64 64) u128 128),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3633⟩,⟨⟨Z917,Z5307,Z917,Z917⟩,⟨(R u68 Z1857 68),(R Z6002 u70 70),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u117 Z2751 117),Z3839⟩⟩,⟨⟨⟨Z88,Z4366,Z88,Z88⟩,⟨(R u96 (R u86 Z1219 86) 96),(R Z5489 u48 48),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨(R Z2215 u59 59),(R (R (R Z6763 u64 64) u70 70) u128 128),(R Z2215 u59 59),(R Z2215 u59 59)⟩,Z3098⟩,⟨⟨(R u68 Z367 68),Z4645,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1389,(R Z5762 u106 106),Z1389,Z1389⟩,⟨(R u102 (R u78 Z2394 78) 102),(R (R Z7331 u64 64) u128 128),(R u102 (R u78 Z2394 78) 102),(R u102 (R u78 Z2394 78) 102)⟩,Z3427⟩,⟨⟨(R (R u78 (R Z700 u70 70) 78) u80 80),(R Z5211 u103 103),(R (R u78 (R Z700 u70 70) 78) u80 80),(R (R u78 (R Z700 u70 70) 78) u80 80)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),Z5834,(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨Z2665,(R (R (R Z7768 u64 64) u94 94) u128 128),Z2665,Z2665⟩,Z3718⟩,⟨⟨Z969,Z5326,Z969,Z969⟩,⟨(R (R u102 Z1971 102) u118 118),Z6118,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,(R u117 Z2833 117),Z3877⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4552 u103 103),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u121 Z1277 121),Z5507,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2242,(R (R Z6916 u64 64) u128 128),Z2242,Z2242⟩,(R (R (R Z3206 u94 94) u118 118) u128 128)⟩,⟨⟨Z440,(R Z4665 u48 48),Z440,Z440⟩,⟨(R u96 Z1421 96),(R Z5778 u106 106),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u79 Z2446 79),(R (R (R Z7478 u64 64) u80 80) u128 128),(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3498⟩,⟨⟨(R (R u79 Z753 79) u80 80),(R Z5268 u106 106),(R (R u79 Z753 79) u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨(R u102 Z1744 102),(R Z5850 u48 48),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2697,Z7821,Z2697,Z2697⟩,Z3750⟩,⟨⟨(R u68 Z1008 68),Z5389,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2003,(R Z6293 u80 80),Z2003,Z2003⟩,(R (R Z2907 u118 118) u128 128),Z4190⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4275 u106 106),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R (R u86 (R Z1128 u70 70) 86) u94 94) u118 118),(R Z5456 u103 103),(R (R (R u86 (R Z1128 u70 70) 86) u94 94) u118 118),(R (R (R u86 (R Z1128 u70 70) 86) u94 94) u118 118)⟩,⟨(R u121 Z2121 121),(R (R Z6490 u64 64) u128 128),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u1 Z180 1),(R Z4584 u106 106),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1336 u94 94),(R Z5729 u103 103),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2295,(R (R Z7094 u64 64) u128 128),Z2295,Z2295⟩,Z3331⟩,⟨⟨(R u4 Z548 4),Z4698,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u29 Z1464 29),(R Z5800 u48 48),(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨Z2576,(R (R Z7617 u64 64) u128 128),Z2576,Z2576⟩,Z3585⟩,⟨⟨Z864,(R Z5292 u48 48),Z864,Z864⟩,⟨(R u4 Z1827 4),Z5871,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2729 53),Z3808⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4342 u48 48),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1177,(R Z5474 u48 48),Z1177,Z1177⟩,⟨(R Z2159 u58 58),Z6646,(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3052⟩,⟨⟨Z334,Z4620,Z334,Z334⟩,⟨Z1369,(R Z5749 u103 103),Z1369,Z1369⟩,⟨Z2347,(R (R Z7237 u64 64) u128 128),Z2347,Z2347⟩,Z3385⟩,⟨⟨(R u29 Z618 29),Z4723,(R u29 Z618 29),(R u29 Z618 29)⟩,⟨(R u96 (R u79 Z1587 79) 96),(R Z5819 u48 48),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨(R Z2635 u59 59),(R (R (R Z7696 u64 64) u94 94) u128 128),(R Z2635 u59 59),(R Z2635 u59 59)⟩,Z3647⟩,⟨⟨Z940,Z5311,Z940,Z940⟩,⟨(R u68 Z1863 68),(R Z6018 u70 70),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u53 Z2758 53),Z3858⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4520 u103 103),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u96 Z1228 96),(R Z5493 u48 48),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2225,(R (R (R Z6817 u64 64) u70 70) u128 128),Z2225,Z2225⟩,Z3102⟩,⟨⟨(R u1 Z398 1),(R Z4650 u48 48),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1393,(R Z5766 u106 106),Z1393,Z1393⟩,⟨Z2415,(R (R Z7382 u64 64) u128 128),Z2415,Z2415⟩,Z3445⟩,⟨⟨(R (R (R u78 (R Z704 u70 70) 78) u80 80) u94 94),Z5216,(R (R (R u78 (R Z704 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z704 u70 70) 78) u80 80) u94 94)⟩,⟨(R u65 Z1689 65),(R Z5838 u48 48),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2671,Z7787,Z2671,Z2671⟩,Z3725⟩,⟨⟨(R u4 Z978 4),(R Z5370 u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u118 118),Z6162,(R (R u102 (R Z1976 u70 70) 102) u118 118),(R (R u102 (R Z1976 u70 70) 102) u118 118)⟩,(R u117 Z2845 117),Z3881⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4563 u48 48) u106 106),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1296,(R (R (R Z5710 u48 48) u103 103) u106 106),Z1296,Z1296⟩,⟨Z2258,(R (R Z6958 u64 64) u128 128),Z2258,Z2258⟩,Z3211⟩,⟨⟨(R Z466 u14 14),(R Z4670 u48 48),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u96 Z1425 96),(R Z5782 u106 106),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2485,(R (R (R Z7488 u64 64) u80 80) u128 128),Z2485,Z2485⟩,Z3505⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z5273 u106 106),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1770,Z5855,Z1770,Z1770⟩,⟨Z2706,(R (R Z7831 u64 64) u128 128),Z2706,Z2706⟩,Z3775⟩,⟨⟨(R u68 Z1015 68),Z5395,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R (R Z2056 u38 38) u48 48),(R Z6333 u80 80),(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,(R u57 Z2926 57),Z4220⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4294,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1135,(R Z5460 u103 103),Z1135,Z1135⟩,⟨(R u121 Z2128 121),Z6526,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u65 Z214 65),Z4592,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1340 u94 94),(R (R Z5733 u48 48) u103 103),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2302,(R (R (R Z7136 u64 64) u94 94) u128 128),Z2302,Z2302⟩,Z3341⟩,⟨⟨(R u4 Z557 4),Z4705,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R u29 Z1472 29) u61 61),Z5805,(R (R u29 Z1472 29) u61 61),(R (R u29 Z1472 29) u61 61)⟩,⟨Z2600,(R (R Z7631 u64 64) u128 128),Z2600,Z2600⟩,Z3593⟩,⟨⟨(R Z889 u22 22),(R Z5296 u48 48),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u4 Z1834 4),(R Z5962 u70 70),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R (R u53 Z2736 53) u61 61),Z3828⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4349,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1189,(R Z5481 u48 48),Z1189,Z1189⟩,⟨Z2193,(R (R Z6669 u64 64) u128 128),Z2193,Z2193⟩,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨(R u4 Z341 4),Z4628,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1377,(R Z5753 u106 106),Z1377,Z1377⟩,⟨(R u102 Z2376 102),(R (R Z7277 u64 64) u128 128),(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3413⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4730,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1597,Z5825,Z1597,Z1597⟩,⟨Z2649,(R (R Z7729 u64 64) u128 128),Z2649,Z2649⟩,Z3686⟩,⟨⟨Z954,Z5318,Z954,Z954⟩,⟨(R u53 Z1885 53),Z6030,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u53 Z2809 53),Z3862⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4533 u103 103),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u57 (R u29 Z1248 29) 57),Z5497,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2234,(R Z6867 u70 70),Z2234,Z2234⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u65 Z421 65),(R Z4654 u48 48),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1403,(R (R Z5770 u48 48) u106 106),Z1403,Z1403⟩,⟨Z2428,(R (R (R Z7422 u64 64) u80 80) u128 128),Z2428,Z2428⟩,Z3472⟩,⟨⟨(R u79 Z745 79),(R (R Z5258 u103 103) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u65 Z1703 65),(R Z5842 u48 48),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2677,(R (R Z7795 u64 64) u128 128),Z2677,Z2677⟩,Z3732⟩,⟨⟨(R u4 Z986 4),(R Z5379 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1982,Z6206,Z1982,Z1982⟩,(R Z2880 u64 64),Z3885⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4568 u106 106),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1305,(R (R Z5714 u103 103) u106 106),Z1305,Z1305⟩,⟨Z2273,(R Z6999 u94 94),Z2273,Z2273⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z493,Z4678,Z493,Z493⟩,⟨Z1430,(R Z5786 u106 106),Z1430,Z1430⟩,⟨(R (R Z2504 u80 80) u128 128),(R (R (R Z7530 u64 64) u94 94) u128 128),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3540⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),(R Z5278 u48 48),(R (R (R Z783 u15 15) u32 32) u48 48),(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨Z1787,Z5859,Z1787,Z1787⟩,⟨Z2713,(R (R Z7842 u64 64) u128 128),Z2713,Z2713⟩,Z3782⟩,⟨⟨(R u53 (R u29 Z1041 29) 53),(R Z5399 u48 48),(R u53 (R u29 Z1041 29) 53),(R u53 (R u29 Z1041 29) 53)⟩,⟨(R u102 Z2071 102),(R (R (R Z6348 u64 64) u80 80) u128 128),(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R u121 Z2930 121),Z4233⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4303,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1151,(R Z5465 u106 106),Z1151,Z1151⟩,⟨Z2140,(R Z6553 u94 94),Z2140,Z2140⟩,(R u121 Z3028 121)⟩,⟨⟨Z281,Z4601,Z281,Z281⟩,⟨Z1347,(R (R Z5737 u48 48) u103 103),Z1347,Z1347⟩,⟨(R Z2319 u61 61),(R (R Z7157 u64 64) u128 128),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3355⟩,⟨⟨(R u4 Z566 4),Z4712,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1553,Z5811,Z1553,Z1553⟩,⟨(R Z2607 u118 118),(R (R Z7659 u64 64) u128 128),(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3599⟩,⟨⟨(R u86 Z901 86),Z5300,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u68 Z1848 68),(R Z5978 u70 70),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2747 117),Z3832⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4360,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1212 86),Z5485,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2207,(R (R Z6697 u64 64) u128 128),Z2207,Z2207⟩,Z3088⟩,⟨⟨(R u4 Z351 4),Z4641,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1385,(R Z5757 u106 106),Z1385,Z1385⟩,⟨(R u78 Z2384 78),(R (R Z7291 u64 64) u128 128),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3420⟩,⟨⟨(R u79 Z638 79),Z5200,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u96 (R (R Z1653 u80 80) u94 94) 96),Z5830,(R u96 (R (R Z1653 u80 80) u94 94) 96),(R u96 (R (R Z1653 u80 80) u94 94) 96)⟩,⟨Z2660,(R (R (R Z7758 u64 64) u94 94) u128 128),Z2660,Z2660⟩,Z3707⟩,⟨⟨Z964,Z5322,Z964,Z964⟩,⟨(R u117 (R u102 Z1907 102) 117),(R (R Z6098 u64 64) u128 128),(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,(R u53 Z2819 53),Z3873⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4544 u103 103),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u121 Z1265 121),Z5503,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2238,(R (R (R Z6882 u64 64) u70 70) u128 128),Z2238,Z2238⟩,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z428 65),(R Z4661 u48 48),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1415 u32 32),(R Z5774 u106 106),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u79 Z2434 79),(R (R Z7449 u80 80) u94 94),(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3489⟩,⟨⟨(R u79 Z749 79),(R Z5262 u103 103),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1735 u38 38),(R Z5846 u48 48),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2690,(R (R Z7802 u64 64) u128 128),Z2690,Z2690⟩,Z3738⟩,⟨⟨(R u68 Z999 68),(R Z5383 u48 48),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1990,Z6266,Z1990,Z1990⟩,(R Z2885 u64 64),Z3950⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4574 u106 106),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1316,(R Z5720 u103 103),Z1316,Z1316⟩,⟨Z2278,(R (R Z7021 u64 64) u128 128),Z2278,Z2278⟩,(R Z3260 u128 128)⟩,⟨⟨(R u79 Z525 79),Z4685,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R u96 Z1438 96),Z5790,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7551 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3566⟩,⟨⟨(R u1 Z817 1),Z5283,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1813 u103 103),Z5863,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2717,(R (R Z7852 u64 64) u128 128),Z2717,Z2717⟩,Z3789⟩,⟨⟨(R u117 (R u86 Z1059 86) 117),Z5412,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R Z2081 u103 103),Z6382,(R Z2081 u103 103),(R Z2081 u103 103)⟩,(R u121 Z2934 121),Z4242⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4252,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R u86 (R Z1125 u70 70) 86) u118 118),Z5417,(R (R u86 (R Z1125 u70 70) 86) u118 118),(R (R u86 (R Z1125 u70 70) 86) u118 118)⟩,⟨(R u57 Z2097 57),Z6450,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u68 Z173 68),(R Z4581 u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1330,(R Z5726 u103 103),Z1330,Z1330⟩,⟨(R Z2291 u106 106),(R (R Z7036 u64 64) u128 128),(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3321⟩,⟨⟨(R u79 Z538 79),Z4693,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u29 Z1455 29),(R Z5797 u48 48),(R u29 Z1455 29),(R u29 Z1455 29)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7587 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3581⟩,⟨⟨(R u65 Z851 65),Z5289,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1818,Z5868,Z1818,Z1818⟩,(R u53 Z2725 53),Z3803⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4332 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1161,(R Z5471 u106 106),Z1161,Z1161⟩,⟨Z2151,(R (R Z6626 u64 64) u128 128),Z2151,Z2151⟩,(R u121 Z3039 121)⟩,⟨⟨(R Z306 u15 15),Z4612,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R Z1363 u59 59),(R Z5746 u103 103),(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨Z2344,(R (R (R Z7201 u64 64) u80 80) u128 128),Z2344,Z2344⟩,Z3376⟩,⟨⟨(R u68 Z587 68),Z4720,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1584 96),Z5816,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2613,(R (R Z7684 u64 64) u128 128),Z2613,Z2613⟩,Z3637⟩,⟨⟨Z922,Z5308,Z922,Z922⟩,⟨(R u68 Z1859 68),(R Z6006 u70 70),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R (R u117 Z2752 117) u118 118),Z3840⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4367,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u96 (R u86 Z1222 86) 96),(R Z5490 u48 48),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2219,(R (R (R Z6778 u64 64) u70 70) u128 128),Z2219,Z2219⟩,(R Z3099 u128 128)⟩,⟨⟨(R u68 Z379 68),Z4646,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1390,(R Z5763 u106 106),Z1390,Z1390⟩,⟨Z2401,(R (R Z7342 u64 64) u128 128),Z2401,Z2401⟩,Z3428⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u94 94),(R Z5212 u106 106),(R (R (R u78 Z701 78) u80 80) u94 94),(R (R (R u78 Z701 78) u80 80) u94 94)⟩,⟨(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),Z5835,(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128)⟩,⟨Z2666,(R (R Z7775 u64 64) u128 128),Z2666,Z2666⟩,Z3719⟩,⟨⟨Z970,(R Z5365 u103 103),Z970,Z970⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u118 118),Z6142,(R (R u102 (R Z1973 u70 70) 102) u118 118),(R (R u102 (R Z1973 u70 70) 102) u118 118)⟩,(R u117 Z2834 117),Z3878⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4556 u106 106),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z1282 u93 93),Z5508,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2245,(R (R Z6931 u64 64) u128 128),Z2245,Z2245⟩,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨(R Z461 u14 14),(R Z4666 u48 48),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1422,(R Z5779 u106 106),Z1422,Z1422⟩,⟨(R Z2448 u103 103),(R (R (R Z7482 u64 64) u80 80) u128 128),(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3500⟩,⟨⟨(R (R u79 Z754 79) u80 80),(R Z5269 u106 106),(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨(R u102 Z1750 102),(R Z5851 u48 48),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2698,(R (R Z7822 u64 64) u128 128),Z2698,Z2698⟩,Z3753⟩,⟨⟨(R u68 Z1010 68),(R Z5390 u48 48),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2030,(R Z6306 u80 80),Z2030,Z2030⟩,(R Z2908 u118 118),Z4196⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4280,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1129,(R (R Z5457 u48 48) u103 103),Z1129,Z1129⟩,⟨(R u121 Z2123 121),(R (R Z6492 u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u1 Z186 1),(R Z4586 u106 106),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1337 u94 94),(R Z5730 u103 103),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2296,(R (R Z7106 u64 64) u128 128),Z2296,Z2296⟩,Z3335⟩,⟨⟨(R u4 Z551 4),Z4700,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R u29 Z1469 29) u61 61),(R Z5801 u48 48),(R (R u29 Z1469 29) u61 61),(R (R u29 Z1469 29) u61 61)⟩,⟨(R Z2581 u58 58),(R (R Z7622 u64 64) u128 128),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3586⟩,⟨⟨(R Z885 u22 22),(R Z5293 u48 48),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u4 Z1828 4),Z5872,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2731 53),Z3823⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4344 u48 48),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1180,Z5475,Z1180,Z1180⟩,⟨(R Z2160 u58 58),(R (R Z6649 u64 64) u128 128),(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3072⟩,⟨⟨(R u4 Z335 4),(R Z4622 u48 48),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1370,(R Z5750 u103 103),Z1370,Z1370⟩,⟨Z2348,(R (R Z7247 u64 64) u128 128),Z2348,Z2348⟩,Z3386⟩,⟨⟨(R u29 Z619 29),Z4724,(R u29 Z619 29),(R u29 Z619 29)⟩,⟨(R u96 Z1588 96),(R Z5820 u48 48),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R Z2639 u59 59),Z7701,(R Z2639 u59 59),(R Z2639 u59 59)⟩,Z3651⟩,⟨⟨Z941,Z5312,Z941,Z941⟩,⟨(R u68 Z1864 68),(R Z6022 u70 70),(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z2806,Z3859⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4524 u103 103),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1235,Z5494,Z1235,Z1235⟩,⟨Z2228,(R (R (R Z6828 u64 64) u70 70) u128 128),Z2228,Z2228⟩,(R Z3103 u128 128)⟩,⟨⟨(R u1 Z401 1),(R Z4651 u48 48),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1394,(R Z5767 u106 106),Z1394,Z1394⟩,⟨Z2418,(R (R Z7387 u64 64) u128 128),Z2418,Z2418⟩,Z3469⟩,⟨⟨(R u79 Z742 79),Z5218,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u65 Z1694 65),(R Z5839 u48 48),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2672,(R (R Z7790 u64 64) u128 128),Z2672,Z2672⟩,Z3726⟩,⟨⟨(R u4 Z980 4),(R Z5374 u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1978,(R (R Z6166 u64 64) u128 128),Z1978,Z1978⟩,(R u117 Z2847 117),Z3882⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4564 u48 48) u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1299,(R (R Z5711 u103 103) u106 106),Z1299,Z1299⟩,⟨(R Z2264 u48 48),(R (R Z6970 u64 64) u128 128),(R Z2264 u48 48),(R Z2264 u48 48)⟩,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u78 Z472 78),(R Z4672 u48 48),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u96 Z1426 96),(R Z5783 u106 106),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2491,(R (R Z7500 u64 64) u128 128),Z2491,Z2491⟩,Z3506⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R Z5274 u106 106),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨Z1771,Z5856,Z1771,Z1771⟩,⟨Z2707,(R (R Z7832 u64 64) u128 128),Z2707,Z2707⟩,Z3776⟩,⟨⟨(R u68 Z1016 68),Z5396,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u102 Z2067 102),(R Z6337 u80 80),(R u102 Z2067 102),(R u102 Z2067 102)⟩,(R u57 Z2927 57),Z4224⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4298,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1137,(R Z5461 u103 103),Z1137,Z1137⟩,⟨(R Z2131 u106 106),(R (R Z6530 u64 64) u128 128),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u121 Z2981 121)⟩,⟨⟨(R Z225 u70 70),(R Z4594 u48 48),(R Z225 u70 70),(R Z225 u70 70)⟩,⟨Z1341,(R (R Z5734 u48 48) u103 103),Z1341,Z1341⟩,⟨Z2304,Z7149,Z2304,Z2304⟩,Z3351⟩,⟨⟨(R u4 Z560 4),Z4706,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R u29 Z1473 29) u61 61),Z5806,(R (R u29 Z1473 29) u61 61),(R (R u29 Z1473 29) u61 61)⟩,⟨Z2601,(R (R Z7632 u64 64) u128 128),Z2601,Z2601⟩,Z3594⟩,⟨⟨(R u86 Z895 86),(R Z5297 u48 48),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u4 Z1836 4),(R Z5966 u70 70),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2742 117),Z3829⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4352,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1192,Z5482,Z1192,Z1192⟩,⟨Z2194,Z6682,Z2194,Z2194⟩,(R (R Z3076 u58 58) u59 59)⟩,⟨⟨(R u4 Z345 4),Z4629,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1378,(R (R Z5754 u48 48) u106 106),Z1378,Z1378⟩,⟨(R u78 Z2378 78),(R (R Z7282 u64 64) u128 128),(R u78 Z2378 78),(R u78 Z2378 78)⟩,Z3415⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4731,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u79 Z1598 79),Z5826,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2656,(R (R (R Z7740 u64 64) u94 94) u128 128),Z2656,Z2656⟩,Z3691⟩,⟨⟨Z956,Z5319,Z956,Z956⟩,⟨(R u53 Z1887 53),Z6046,(R u53 Z1887 53),(R u53 Z1887 53)⟩,(R u53 Z2810 53),Z3863⟩⟩,⟨⟨⟨(R u4 Z143 4),(R Z4536 u103 103),(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R u57 Z1250 57),Z5498,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2235,(R (R (R Z6868 u64 64) u70 70) u128 128),Z2235,Z2235⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u65 Z422 65),(R Z4656 u48 48),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1404,(R (R Z5771 u48 48) u106 106),Z1404,Z1404⟩,⟨Z2430,(R (R (R Z7433 u64 64) u80 80) u128 128),Z2430,Z2430⟩,Z3473⟩,⟨⟨(R u79 Z746 79),(R Z5259 u103 103),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1712,(R Z5843 u48 48),Z1712,Z1712⟩,⟨Z2679,(R (R Z7796 u64 64) u128 128),Z2679,Z2679⟩,Z3733⟩,⟨⟨(R u4 Z987 4),(R Z5380 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1984,Z6210,Z1984,Z1984⟩,(R Z2881 u64 64),Z3886⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4569 u106 106),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1310 u58 58),(R (R Z5715 u103 103) u106 106),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2274,(R (R (R Z7000 u64 64) u94 94) u128 128),Z2274,Z2274⟩,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R Z514 u15 15),Z4682,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u96 Z1431 96),(R Z5787 u106 106),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R (R Z2505 u80 80) u128 128),(R (R Z7538 u64 64) u128 128),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3543⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z5279,(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1789,Z5860,Z1789,Z1789⟩,⟨Z2714,(R (R Z7845 u64 64) u128 128),Z2714,Z2714⟩,Z3784⟩,⟨⟨(R u53 (R u29 Z1043 29) 53),(R Z5400 u48 48),(R u53 (R u29 Z1043 29) 53),(R u53 (R u29 Z1043 29) 53)⟩,⟨(R u102 Z2072 102),Z6350,(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R u121 Z2931 121),Z4236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4305,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1153,(R (R Z5466 u48 48) u106 106),Z1153,Z1153⟩,⟨Z2141,(R (R (R Z6565 u64 64) u94 94) u128 128),Z2141,Z2141⟩,(R u121 Z3029 121)⟩,⟨⟨Z291,Z4603,Z291,Z291⟩,⟨Z1349,(R Z5739 u103 103),Z1349,Z1349⟩,⟨(R Z2320 u61 61),(R (R Z7166 u64 64) u128 128),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3357⟩,⟨⟨(R u68 Z574 68),Z4714,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u29 Z1564 29),Z5812,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2608 u118 118),(R (R Z7666 u64 64) u128 128),(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3601⟩,⟨⟨(R u86 Z903 86),Z5301,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u68 Z1851 68),(R Z5986 u70 70),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 Z2748 117),Z3833⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4362,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u96 Z1213 96),Z5486,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z2210 u59 59),(R (R Z6710 u64 64) u128 128),(R Z2210 u59 59),(R Z2210 u59 59)⟩,Z3092⟩,⟨⟨(R u4 Z352 4),Z4642,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1386,(R Z5758 u106 106),Z1386,Z1386⟩,⟨(R u102 Z2388 102),(R (R Z7292 u64 64) u128 128),(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3422⟩,⟨⟨(R u79 Z640 79),(R Z5201 u48 48),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z5831,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2661,(R (R (R Z7762 u64 64) u94 94) u128 128),Z2661,Z2661⟩,Z3710⟩,⟨⟨Z966,Z5323,Z966,Z966⟩,⟨(R u117 Z1914 117),(R (R Z6100 u64 64) u128 128),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u53 Z2820 53),Z3874⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4546 u103 103),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u121 Z1270 121),Z5504,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2239,(R (R (R Z6883 u64 64) u70 70) u128 128),Z2239,Z2239⟩,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z430 65),(R Z4662 u48 48),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1418,(R Z5775 u106 106),Z1418,Z1418⟩,⟨(R u79 Z2437 79),(R (R (R (R Z7452 u64 64) u80 80) u94 94) u128 128),(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3491⟩,⟨⟨(R u79 Z750 79),(R Z5265 u103 103),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1736,(R Z5847 u48 48),Z1736,Z1736⟩,⟨Z2693,Z7806,Z2693,Z2693⟩,Z3739⟩,⟨⟨(R u68 Z1002 68),Z5386,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1995,Z6270,Z1995,Z1995⟩,Z2891,Z3954⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4576 u106 106),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1317,(R Z5721 u103 103),Z1317,Z1317⟩,⟨Z2285,(R (R Z7026 u64 64) u128 128),Z2285,Z2285⟩,(R Z3261 u128 128)⟩,⟨⟨(R u79 Z526 79),Z4686,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u96 Z1439 96),Z5792,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z7563 u64 64) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3574⟩,⟨⟨(R u65 Z840 65),Z5284,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1814 u103 103),Z5864,(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2718,Z3791⟩,⟨⟨(R u117 Z1062 117),Z5413,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2083,Z6394,Z2083,Z2083⟩,(R u121 Z2936 121),Z4244⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4254,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R (R u86 (R Z1126 u70 70) 86) u94 94) u118 118),(R (R Z5454 u103 103) u106 106),(R (R (R u86 (R Z1126 u70 70) 86) u94 94) u118 118),(R (R (R u86 (R Z1126 u70 70) 86) u94 94) u118 118)⟩,⟨(R u57 Z2100 57),Z6486,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u68 Z174 68),(R Z4582 u106 106),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1334,(R Z5727 u103 103),Z1334,Z1334⟩,⟨(R Z2292 u106 106),(R Z7078 u80 80),(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3323⟩,⟨⟨Z543,Z4694,Z543,Z543⟩,⟨(R u29 Z1458 29),(R Z5798 u48 48),(R u29 Z1458 29),(R u29 Z1458 29)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R (R Z7596 u64 64) u94 94) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3582⟩,⟨⟨(R u65 Z854 65),Z5290,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1822 4),Z5869,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2726 53),Z3805⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4336,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1162,(R Z5472 u106 106),Z1162,Z1162⟩,⟨Z2154,Z6630,Z2154,Z2154⟩,(R u121 Z3040 121)⟩,⟨⟨(R u79 Z321 79),Z4616,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R Z1364 u59 59),(R Z5747 u103 103),(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨Z2345,(R (R Z7214 u64 64) u128 128),Z2345,Z2345⟩,Z3380⟩,⟨⟨(R u68 Z592 68),Z4721,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 (R u79 Z1585 79) 96),(R Z5817 u48 48),(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,⟨Z2623,(R (R Z7686 u64 64) u128 128),Z2623,Z2623⟩,Z3641⟩,⟨⟨Z935,Z5309,Z935,Z935⟩,⟨(R u68 Z1860 68),(R Z6010 u70 70),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2754 53),Z3841⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4368,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u96 (R u86 Z1223 86) 96),(R Z5491 u48 48),(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨Z2222,(R (R (R (R Z6792 u64 64) u70 70) u80 80) u128 128),Z2222,Z2222⟩,(R Z3100 u128 128)⟩,⟨⟨(R u1 Z389 1),Z4647,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1391,(R Z5764 u106 106),Z1391,Z1391⟩,⟨Z2412,(R (R Z7352 u64 64) u128 128),Z2412,Z2412⟩,Z3430⟩,⟨⟨(R (R (R u78 (R Z702 u70 70) 78) u80 80) u94 94),Z5214,(R (R (R u78 (R Z702 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z702 u70 70) 78) u80 80) u94 94)⟩,⟨Z1659,Z5836,Z1659,Z1659⟩,⟨Z2667,(R (R Z7781 u64 64) u128 128),Z2667,Z2667⟩,Z3721⟩,⟨⟨(R u4 Z973 4),(R (R Z5366 u48 48) u103 103),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u118 118),Z6146,(R (R u102 (R Z1974 u70 70) 102) u118 118),(R (R u102 (R Z1974 u70 70) 102) u118 118)⟩,(R u117 Z2836 117),Z3879⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4561 u48 48) u106 106),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1288,(R (R Z5708 u103 103) u106 106),Z1288,Z1288⟩,⟨Z2250,(R (R (R Z6945 u64 64) u80 80) u128 128),Z2250,Z2250⟩,(R (R (R Z3208 u94 94) u118 118) u128 128)⟩,⟨⟨(R Z462 u14 14),(R Z4667 u48 48),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1423,(R Z5780 u106 106),Z1423,Z1423⟩,⟨Z2481,(R (R (R Z7485 u64 64) u80 80) u128 128),Z2481,Z2481⟩,Z3501⟩,⟨⟨(R (R u79 Z755 79) u80 80),(R (R Z5270 u48 48) u106 106),(R (R u79 Z755 79) u80 80),(R (R u79 Z755 79) u80 80)⟩,⟨(R Z1762 u106 106),(R Z5852 u48 48),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2700,(R (R Z7826 u64 64) u128 128),Z2700,Z2700⟩,Z3756⟩,⟨⟨(R u68 Z1012 68),Z5393,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2040,(R Z6313 u80 80),Z2040,Z2040⟩,(R (R Z2909 u118 118) u128 128),(R Z4212 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4286 u48 48),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1130,(R Z5458 u103 103),Z1130,Z1130⟩,⟨(R u121 Z2125 121),Z6506,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u1 Z187 1),(R Z4588 u106 106),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1338,(R Z5731 u103 103),Z1338,Z1338⟩,⟨Z2297,(R (R Z7117 u64 64) u128 128),Z2297,Z2297⟩,Z3337⟩,⟨⟨(R u4 Z554 4),Z4701,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R u29 Z1470 29) u61 61),Z5803,(R (R u29 Z1470 29) u61 61),(R (R u29 Z1470 29) u61 61)⟩,⟨(R Z2582 u58 58),(R (R Z7626 u64 64) u128 128),(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3589⟩,⟨⟨(R Z887 u22 22),(R Z5294 u48 48),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u4 Z1831 4),(R Z5954 u70 70),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2732 53),Z3826⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4346,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1181,Z5477,Z1181,Z1181⟩,⟨(R Z2161 u58 58),Z6654,(R Z2161 u58 58),(R Z2161 u58 58)⟩,(R (R (R Z3073 u58 58) u59 59) u64 64)⟩,⟨⟨(R u4 Z339 4),(R Z4624 u48 48),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1373,(R Z5751 u103 103),Z1373,Z1373⟩,⟨Z2354,(R (R (R Z7256 u64 64) u94 94) u128 128),Z2354,Z2354⟩,Z3390⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4726,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u96 (R u79 Z1589 79) 96),(R Z5821 u48 48),(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨Z2645,(R (R Z7717 u64 64) u128 128),Z2645,Z2645⟩,Z3682⟩,⟨⟨Z942,(R Z5316 u103 103),Z942,Z942⟩,⟨Z1871,(R (R (R Z6026 u64 64) u70 70) u128 128),Z1871,Z1871⟩,(R u53 Z2807 53),Z3860⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4528 u48 48) u103 103),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u57 Z1239 57),Z5495,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2230,(R (R (R Z6838 u64 64) u70 70) u128 128),Z2230,Z2230⟩,(R Z3104 u128 128)⟩,⟨⟨(R u65 Z415 65),(R Z4652 u48 48),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1396,(R (R Z5768 u48 48) u106 106),Z1396,Z1396⟩,⟨(R (R Z2423 u15 15) u48 48),(R (R Z7391 u64 64) u128 128),(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,Z3470⟩,⟨⟨(R u79 Z743 79),Z5219,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u65 Z1698 65),(R Z5840 u48 48),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2673,Z7792,Z2673,Z2673⟩,Z3727⟩,⟨⟨(R u4 Z982 4),(R (R Z5375 u48 48) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1979,Z6178,Z1979,Z1979⟩,(R Z2857 u103 103),Z3883⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4566 u106 106),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1300,(R (R Z5712 u103 103) u106 106),Z1300,Z1300⟩,⟨(R Z2267 u48 48),(R (R Z6981 u64 64) u128 128),(R Z2267 u48 48),(R Z2267 u48 48)⟩,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u78 Z478 78),Z4674,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u96 Z1427 96),(R Z5784 u106 106),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2502 u80 80),(R (R Z7511 u64 64) u128 128),(R Z2502 u80 80),(R Z2502 u80 80)⟩,Z3538⟩,⟨⟨(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R Z5275 u106 106),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48)⟩,⟨Z1773,Z5857,Z1773,Z1773⟩,⟨Z2709,(R (R Z7839 u64 64) u128 128),Z2709,Z2709⟩,Z3778⟩,⟨⟨Z1023,(R Z5397 u48 48),Z1023,Z1023⟩,⟨(R u102 Z2068 102),(R (R (R Z6345 u64 64) u80 80) u128 128),(R u102 Z2068 102),(R u102 Z2068 102)⟩,(R u57 Z2928 57),(R Z4228 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4300,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1141,(R Z5462 u103 103),Z1141,Z1141⟩,⟨Z2137,(R Z6533 u94 94),Z2137,Z2137⟩,(R u121 Z3026 121)⟩,⟨⟨(R (R Z250 u14 14) u38 38),(R Z4596 u48 48),(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨Z1342,(R (R Z5735 u48 48) u103 103),Z1342,Z1342⟩,⟨Z2313,(R (R Z7151 u64 64) u128 128),Z2313,Z2313⟩,Z3352⟩,⟨⟨(R u4 Z563 4),Z4708,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u29 Z1507 29),Z5807,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2602,(R (R Z7642 u64 64) u128 128),Z2602,Z2602⟩,Z3595⟩,⟨⟨(R u86 Z897 86),Z5298,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u4 Z1837 4),(R (R Z5969 u70 70) u80 80),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2744 117),Z3830⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4354,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R Z1203 u22 22) u32 32),Z5483,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2196,(R (R Z6685 u64 64) u128 128),Z2196,Z2196⟩,(R (R Z3078 u58 58) u64 64)⟩,⟨⟨(R u4 Z346 4),Z4634,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1381,(R Z5755 u106 106),Z1381,Z1381⟩,⟨(R u102 Z2382 102),(R (R Z7286 u64 64) u128 128),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3417⟩,⟨⟨(R u78 Z632 78),Z4732,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u79 Z1599 79),Z5827,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2658,(R (R (R Z7747 u64 64) u94 94) u128 128),Z2658,Z2658⟩,Z3692⟩,⟨⟨Z958,(R Z5320 u48 48),Z958,Z958⟩,⟨(R u117 (R u102 Z1903 102) 117),Z6074,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,(R u53 Z2817 53),Z3866⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4538 u103 103),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u57 (R u29 Z1253 29) 57),Z5499,(R u57 (R u29 Z1253 29) 57),(R u57 (R u29 Z1253 29) 57)⟩,⟨Z2236,(R (R (R Z6873 u64 64) u70 70) u128 128),Z2236,Z2236⟩,Z3158⟩,⟨⟨(R u65 Z424 65),(R Z4658 u48 48),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1409,(R (R Z5772 u48 48) u106 106),Z1409,Z1409⟩,⟨(R u79 Z2431 79),(R Z7440 u80 80),(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3475⟩,⟨⟨(R u79 Z747 79),(R Z5260 u103 103),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1726,(R Z5844 u48 48),Z1726,Z1726⟩,⟨Z2683,Z7797,Z2683,Z2683⟩,Z3735⟩,⟨⟨(R u4 Z989 4),(R Z5381 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1986,Z6226,Z1986,Z1986⟩,(R Z2883 u64 64),Z3910⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4570 u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1311 u58 58),(R (R Z5716 u103 103) u106 106),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2275,(R (R Z7015 u64 64) u128 128),Z2275,Z2275⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z515 u15 15),Z4683,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u96 Z1432 96),(R Z5788 u106 106),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R Z2506 u80 80) u128 128),(R (R Z7545 u64 64) u128 128),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,Z3550⟩,⟨⟨Z811,Z5281,Z811,Z811⟩,⟨Z1799,Z5861,Z1799,Z1799⟩,⟨Z2715,(R (R Z7850 u64 64) u128 128),Z2715,Z2715⟩,Z3786⟩,⟨⟨(R u117 (R u86 Z1053 86) 117),(R Z5401 u48 48),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z2073,Z6358,Z2073,Z2073⟩,(R u121 Z2932 121),Z4238⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4306,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1155,(R Z5467 u106 106),Z1155,Z1155⟩,⟨Z2143,(R (R (R Z6568 u64 64) u94 94) u128 128),Z2143,Z2143⟩,(R u121 Z3036 121)⟩,⟨⟨Z297,Z4604,Z297,Z297⟩,⟨Z1352,(R Z5740 u103 103),Z1352,Z1352⟩,⟨(R Z2321 u61 61),(R (R Z7169 u64 64) u128 128),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3359⟩,⟨⟨(R u68 Z580 68),Z4715,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u29 Z1566 29),Z5813,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2609 u118 118),(R (R Z7672 u64 64) u128 128),(R Z2609 u118 118),(R Z2609 u118 118)⟩,Z3613⟩,⟨⟨(R u86 Z908 86),Z5302,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u68 Z1853 68),(R (R Z5990 u70 70) u94 94),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2749 117),Z3835⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4364,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u96 Z1216 96),Z5487,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2212 u59 59),(R (R (R Z6730 u64 64) u70 70) u128 128),(R Z2212 u59 59),(R Z2212 u59 59)⟩,Z3093⟩,⟨⟨(R u4 Z353 4),Z4643,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1387,(R Z5759 u106 106),Z1387,Z1387⟩,⟨(R u102 (R u78 Z2389 78) 102),(R (R (R Z7306 u64 64) u80 80) u128 128),(R u102 (R u78 Z2389 78) 102),(R u102 (R u78 Z2389 78) 102)⟩,Z3424⟩,⟨⟨(R u78 Z685 78),Z5204,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),Z5832,(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128)⟩,⟨Z2662,(R (R (R Z7765 u64 64) u94 94) u128 128),Z2662,Z2662⟩,Z3713⟩,⟨⟨Z967,Z5324,Z967,Z967⟩,⟨(R u117 Z1917 117),Z6106,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u53 Z2821 53),Z3875⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4547 u103 103),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u121 Z1271 121),Z5505,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2240,Z6899,Z2240,Z2240⟩,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u65 Z431 65),(R Z4663 u48 48),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1419 u32 32),(R Z5776 u106 106),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u79 Z2440 79),(R (R (R Z7460 u64 64) u80 80) u128 128),(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3493⟩,⟨⟨(R u79 Z751 79),(R Z5266 u103 103),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1739 102),(R Z5848 u48 48),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2694,(R (R Z7811 u64 64) u128 128),Z2694,Z2694⟩,Z3741⟩,⟨⟨(R u68 Z1004 68),Z5387,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1998,Z6286,Z1998,Z1998⟩,Z2904,Z3962⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4578 u106 106),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1322,(R Z5722 u103 103),Z1322,Z1322⟩,⟨Z2287,(R (R Z7030 u64 64) u128 128),Z2287,Z2287⟩,Z3263⟩,⟨⟨Z529,Z4688,Z529,Z529⟩,⟨Z1444,Z5793,Z1444,Z1444⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z7565 u64 64) u128 128),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3575⟩,⟨⟨(R u65 Z843 65),(R Z5285 u48 48),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1815,Z5865,Z1815,Z1815⟩,(R u53 Z2721 53),Z3792⟩,⟨⟨(R u117 Z1065 117),Z5414,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u57 Z2086 57),Z6406,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2937 121),Z4246⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23998 ok23998)

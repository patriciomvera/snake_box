import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s33722 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539291) (lf 990900780410650656) (lf 90117)) (node (lf 1351717) (lf 981886979388424220) (lf 1351717) (lf 1351717)) (node (lf 1597507) (lf 963872582892437562) (lf 1597507) (lf 1597507)) (node (lf 108203214782563297027211302) (lf 990883187016384526) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1646761) (lf 102258473926661) (lf 8560136023695180660784) (lf 1646761)) (node (lf 11745452195) (lf 8264979109117012951084) (lf 11745452195) (lf 11745452195)) (node (lf 14832722117) (lf 1135024762298269782) (lf 14832722117) (lf 14832722117)) (node (lf 974965) (lf 6936714443421567451156) (lf 974965) (lf 974965))) (node (node (lf 12013707411) (lf 8926462006) (lf 7969885260326791331908) (lf 12013707411)) (node (lf 3691421747) (lf 95665967972398) (lf 3691421747) (lf 3691421747)) (node (lf 9003002018649834406084) (lf 7010402336126691033100) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1711436586065756220) (lf 8560009908611962896406) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 12550627467) (lf 119855223881733) (lf 12550627467) (lf 12550627467)) (node (lf 34638710399003) (lf 9298194940028278063156) (lf 34638710399003) (lf 34638710399003)) (node (lf 1794139) (lf 7969786150348663422988) (lf 1794139) (lf 1794139)) (node (lf 3457327) (lf 7969840201240773361690) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1204359) (lf 3457387) (lf 8560081973902582349860) (lf 1204359)) (node (lf 56628540153895) (lf 116556286296092) (lf 56628540153895) (lf 56628540153895)) (node (lf 1745093) (lf 102263038083130) (lf 1745093) (lf 1745093)) (node (lf 8121032777) (lf 7674701296663068655630) (lf 8121032777) (lf 8121032777))) (node (node (lf 7453250302387237781643) (lf 8455946245) (lf 7674692312553558081592) (lf 7453250302387237781643)) (node (lf 90673421238057828838834188) (lf 9298113870836938735660) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12322920481182758551566) (lf 1135033558391292006) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2023635) (lf 990888684977258516) (lf 2023635) (lf 2023635))) (node (node (lf 117110136283283) (lf 1135009369605242938) (lf 1044956074325377112) (lf 117110136283283)) (node (lf 33538930286613) (lf 1008901982096457774) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311441748119) (lf 7674512144379207122956) (lf 119311441748119) (lf 119311441748119)) (node (lf 3293443) (lf 7231970436092025864214) (lf 3293443) (lf 3293443))) (node (node (lf 10805797015) (lf 8926511224) (lf 10805797015) (lf 10805797015)) (node (lf 33539064504365) (lf 119852807864374) (lf 33539064504365) (lf 33539064504365)) (node (lf 14832853205) (lf 990896381021896716) (lf 14832853205) (lf 14832853205)) (node (lf 3309881) (lf 6789140497428692369440) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1613957) (lf 3408249) (lf 990888686185218086) (lf 1613957)) (node (lf 1384489) (lf 126451891093532) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 1135030259721961550) (lf 1646665) (lf 1646665)) (node (lf 614443) (lf 5903633724897170210836) (lf 614443) (lf 614443))) (node (node (lf 11745239183) (lf 94567060717612) (lf 1044957171689521208) (lf 11745239183)) (node (lf 34637904994343) (lf 94566456688684) (lf 34637904994343) (lf 34637904994343)) (node (lf 6107619411) (lf 855771896774901792) (lf 6107619411) (lf 6107619411)) (node (lf 2007253) (lf 999902481301864468) (lf 2007253) (lf 2007253))) (node (node (lf 14429642899) (lf 9060728910) (lf 14429642899) (lf 14429642899)) (node (lf 103915996881045) (lf 7822257255745224917044) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798002144061571222) (lf 6125012663782550487052) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3326223) (lf 1044957169407819798) (lf 3326223) (lf 3326223))) (node (node (lf 14966513807) (lf 94566456066076) (lf 14966513807) (lf 14966513807)) (node (lf 139100906021045) (lf 117656200593462) (lf 139100906021045) (lf 139100906021045)) (node (lf 123710025212121) (lf 6051198666989325418510) (lf 123710025212121) (lf 123710025212121)) (node (lf 3195205) (lf 7010555469509138186272) (lf 3195205) (lf 3195205)))) (node (node (node (lf 598041) (lf 3441023) (lf 999903582021468198) (lf 598041)) (node (lf 12416524453) (lf 8264952087519248678956) (lf 12416524453) (lf 12416524453)) (node (lf 14564270277) (lf 1008922872817385556) (lf 14564270277) (lf 14564270277)) (node (lf 909359) (lf 999883789603913748) (lf 909359) (lf 909359))) (node (node (lf 11879456911) (lf 963869285364187188) (lf 8560262131081817030716) (lf 11879456911)) (node (lf 8781505959783715651726) (lf 1008901980485500974) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12544308436063486623812) (lf 972880880249536572) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 66528440164409) (lf 1044956069761974292) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 14563877015) (lf 117655797940229) (lf 14563877015) (lf 14563877015)) (node (lf 93696104730989123407855638) (lf 8265096207105371308084) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103971162662587912732344344) (lf 7969714092754625363980) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3178785) (lf 999890387076431898) (lf 3178785) (lf 3178785))) (node (node (lf 1297089471455625232) (lf 98964099989532) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12819325103) (lf 981886979388588090) (lf 12819325103) (lf 12819325103)) (node (lf 843875) (lf 999883789201260558) (lf 843875) (lf 843875)) (node (lf 3375445) (lf 7231970441589584003104) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 155655) (lf 3440993) (lf 999913477223612448) (lf 155655)) (node (lf 11342749859) (lf 1135009369000722460) (lf 11342749859) (lf 11342749859)) (node (lf 13624729795) (lf 8486484160886587736122) (lf 13624729795) (lf 13624729795)) (node (lf 135805324288167) (lf 7674638246268285353998) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1812045835) (lf 116553869918215) (lf 7674728336952530599984) (lf 1812045835)) (node (lf 12550758539) (lf 837764097147093036) (lf 12550758539) (lf 12550758539)) (node (lf 14027366541) (lf 1035947769116541018) (lf 14027366541) (lf 14027366541)) (node (lf 974947) (lf 990882087907393556) (lf 974947) (lf 974947))) (node (node (lf 14161207443) (lf 8926511158) (lf 999913479639531588) (lf 14161207443)) (node (lf 3959840787) (lf 9298113871936450363438) (lf 3959840787) (lf 3959840787)) (node (lf 9003002017000365523092) (lf 990869992742436876) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980549821) (lf 7231871356900223533078) (lf 16980549821) (lf 16980549821))) (node (node (lf 981886983751221386) (lf 1035951066443415557) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 94905178115550791936065562) (lf 1135006070600597556) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1558312547386998810) (lf 7010591487311040937996) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3309873) (lf 990896381961420826) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597579) (lf 3441009) (lf 7010609514903689986084) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 1008923970718318620) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 56630687899719) (lf 1008922871206674510) (lf 56630687899719) (lf 56630687899719)) (node (lf 15638257833) (lf 999906878945787918) (lf 15638257833) (lf 15638257833))) (node (node (lf 80999653353768227677749252) (lf 783720902088310828) (lf 8560136028093227171896) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 9298122878036193493036) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510223439) (lf 138003474382860) (lf 6510223439) (lf 6510223439)) (node (lf 1728691) (lf 7231952420594004721684) (lf 1728691) (lf 1728691))) (node (node (lf 7822230218758660702340) (lf 116557292929102) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93091568025198314593337364) (lf 1135002772065714222) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804250415303) (lf 8559955859918876213260) (lf 135804250415303) (lf 135804250415303)) (node (lf 3178761) (lf 999902481436082198) (lf 3178761) (lf 3178761))) (node (node (lf 12819112087) (lf 138547525828732) (lf 12819112087) (lf 12819112087)) (node (lf 68723570860077) (lf 8456355894) (lf 68723570860077) (lf 68723570860077)) (node (lf 16980353237) (lf 990899679556829196) (lf 16980353237) (lf 16980353237)) (node (lf 3473723) (lf 6494001599448057430048) (lf 3473723) (lf 3473723)))) (node (node (node (lf 319495) (lf 3187075) (lf 7305739406784581795878) (lf 319495)) (node (lf 7046766631) (lf 8456699932) (lf 7046766631) (lf 7046766631)) (node (lf 7047028807) (lf 8456699982) (lf 7047028807) (lf 7047028807)) (node (lf 1958059) (lf 7674521155976508391444) (lf 1958059) (lf 1958059))) (node (node (lf 1140973581) (lf 837765197128482862) (lf 7969849227131725791292) (lf 1140973581)) (node (lf 91277957943850287122169894) (lf 810743595673223214) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14698586323) (lf 846767996055027750) (lf 14698586323) (lf 14698586323)) (node (lf 8523817079) (lf 999903580813508628) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214797335) (lf 1008922871206674437) (lf 2214797335) (lf 2214797335)) (node (lf 9002839869819446395028) (lf 8486340042399976734772) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777753) (lf 7010456379322219577356) (lf 1777753) (lf 1777753)) (node (lf 3277077) (lf 6936696432321592819738) (lf 3277077) (lf 3277077))) (node (node (lf 999887088542466190) (lf 954858784151683100) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 16980091053) (lf 119855223881782) (lf 16980091053) (lf 16980091053)) (node (lf 123710025179297) (lf 6936642382528994508814) (lf 123710025179297) (lf 123710025179297)) (node (lf 3342661) (lf 990888685782564896) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1253511) (lf 9060139013) (lf 999913477626265638) (lf 1253511)) (node (lf 15637881001) (lf 837764092583657516) (lf 15637881001) (lf 15637881001)) (node (lf 15638143177) (lf 116556689244244) (lf 15638143177) (lf 15638143177)) (node (lf 8523735119) (lf 6789122476433113088020) (lf 8523735119) (lf 8523735119))) (node (node (lf 14026940557) (lf 98964973010996) (lf 7969876249829001691198) (lf 14026940557)) (node (lf 3288719405) (lf 837765193437495342) (lf 3288719405) (lf 3288719405)) (node (lf 12544308434414017740820) (lf 1044938474623098940) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 13872496543863466033208) (lf 7010456384819777716246) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12416458905) (lf 117656200593413) (lf 12416458905) (lf 12416458905)) (node (lf 66524279136309) (lf 954862085505450036) (lf 66524279136309) (lf 66524279136309)) (node (lf 119311441764553) (lf 6789140486433576091660) (lf 119311441764553) (lf 119311441764553)) (node (lf 3326241) (lf 7674638252865355120666) (lf 3326241) (lf 3326241))) (node (node (lf 1843361) (lf 5234933788) (lf 1843361) (lf 1843361)) (node (lf 1564857) (lf 1135009369000886330) (lf 1564857) (lf 1564857)) (node (lf 16443580581) (lf 6936696425724523053070) (lf 16443580581) (lf 16443580581)) (node (lf 3539285) (lf 990895282852429856) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 548875) (lf 3408231) (lf 8560262115688654241824) (lf 548875)) (node (lf 99517413531813) (lf 123151745400860) (lf 99517413531813) (lf 99517413531813)) (node (lf 1459205866317692932) (lf 8486511182484352008250) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1108016365787996358) (lf 6936804512115580141582) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 10403029131) (lf 8053293061) (lf 990900781484392496) (lf 10403029131)) (node (lf 26941055082509) (lf 94566053691436) (lf 26941055082509) (lf 26941055082509)) (node (lf 114362766885004) (lf 119855224127578) (lf 114362766885004) (lf 114362766885004)) (node (lf 811059) (lf 6936723450620822208532) (lf 811059) (lf 811059))) (node (node (lf 1220629) (lf 954865384510095418) (lf 999917877820325958) (lf 1220629)) (node (lf 12550824099) (lf 963865985822670894) (lf 12550824099) (lf 12550824099)) (node (lf 48934106587159) (lf 5903624713299868942348) (lf 48934106587159) (lf 48934106587159)) (node (lf 14093884496544902529086) (lf 8560036930209727168534) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 15944730714125) (lf 123154363039840) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916399583387) (lf 981886979388424246) (lf 103916399583387) (lf 103916399583387)) (node (lf 121510733373595) (lf 7010609501709550452748) (lf 121510733373595) (lf 121510733373595)) (node (lf 3473717) (lf 990899680496353306) (lf 3473717) (lf 3473717)))) (node (node (node (lf 7158066364012550996100) (lf 3359091) (lf 999902482375606308) (lf 7158066364012550996100)) (node (lf 127004935774371) (lf 1008926169741606940) (lf 127004935774371) (lf 127004935774371)) (node (lf 98531217821732469624815622) (lf 981902372551442510) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 893003) (lf 999907978457432078) (lf 893003) (lf 893003))) (node (node (lf 11610988683) (lf 837764097616855084) (lf 7969876246530466807864) (lf 11610988683)) (node (lf 103915460010125) (lf 9298140892434703007788) (lf 103915460010125) (lf 103915460010125)) (node (lf 15101206729) (lf 120956211978260) (lf 15101206729) (lf 15101206729)) (node (lf 8121131093) (lf 999900282278576148) (lf 8121131093) (lf 8121131093))) (node (node (lf 10256632912558071889926) (lf 126452897726542) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 101716973740181) (lf 963869282075590708) (lf 101716973740181) (lf 101716973740181)) (node (lf 122609976631447) (lf 6789077436038792790028) (lf 122609976631447) (lf 122609976631447)) (node (lf 3293449) (lf 7674728322658879438870) (lf 3293449) (lf 3293449))) (node (node (lf 14966841505) (lf 837764092583575580) (lf 14966841505) (lf 14966841505)) (node (lf 68723570810909) (lf 116556286296118) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101321431) (lf 990900779068473356) (lf 15101321431) (lf 15101321431)) (node (lf 3277117) (lf 7231871362397781671968) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1368199) (lf 3416479) (lf 7010609516003201613862) (lf 1368199)) (node (lf 3825606697) (lf 8264925065921484406828) (lf 3825606697) (lf 3825606697)) (node (lf 5973352521) (lf 963886876543598676) (lf 5973352521) (lf 5973352521)) (node (lf 137454927036586) (lf 6051225691885624573972) (lf 137454927036586) (lf 137454927036586))) (node (node (lf 2214731789) (lf 1008901983103090734) (lf 7674728343549600366652) (lf 2214731789)) (node (lf 97318524477583) (lf 810743598491795502) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430134467) (lf 120958091026480) (lf 14430134467) (lf 14430134467)) (node (lf 8523800679) (lf 999906879348441108) (lf 8523800679) (lf 8523800679))) (node (node (lf 3825410069) (lf 116556286296069) (lf 3825410069) (lf 3825410069)) (node (lf 31339772796951) (lf 954862082686828596) (lf 31339772796951) (lf 31339772796951)) (node (lf 66526426882121) (lf 999883789067042828) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211543) (lf 990879889286758426) (lf 3211543) (lf 3211543))) (node (node (lf 999903581216882830) (lf 1135002771930857500) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 34638576148527) (lf 123153758814262) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101305049) (lf 6124994650483552600078) (lf 15101305049) (lf 15101305049)) (node (lf 3260743) (lf 7010591498306157215776) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1253509) (lf 95666437472284) (lf 8560118009296671146032) (lf 1253509)) (node (lf 3959791659) (lf 981879282806997036) (lf 3959791659) (lf 3959791659)) (node (lf 6107521091) (lf 9298140915524447191126) (lf 6107521091) (lf 6107521091)) (node (lf 16040902830) (lf 7305631310497920057364) (lf 16040902830) (lf 16040902830))) (node (node (lf 1204243) (lf 116553870131205) (lf 990906279982137406) (lf 1204243)) (node (lf 11215841098488869093392) (lf 8264979110216524578862) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 121510599237829) (lf 122060287008856) (lf 121510599237829) (lf 121510599237829)) (node (lf 1007707) (lf 6493974572352735019030) (lf 1007707) (lf 1007707))) (node (node (lf 1269787) (lf 1035947767908483077) (lf 1269787) (lf 1269787)) (node (lf 66524279119897) (lf 963869284760207412) (lf 66524279119897) (lf 66524279119897)) (node (lf 123709622493385) (lf 6789149493632830849036) (lf 123709622493385) (lf 123709622493385)) (node (lf 3309861) (lf 6936804518712649908250) (lf 3309861) (lf 3309861))) (node (node (lf 2617548835) (lf 123151745204252) (lf 2617548835) (lf 2617548835)) (node (lf 1548473) (lf 8265096210403906191418) (lf 1548473) (lf 1548473)) (node (lf 16376463524) (lf 990879888481452046) (lf 16376463524) (lf 16376463524)) (node (lf 3227993) (lf 7969849211738563002400) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3228009) (lf 6789194542823244169252) (lf 77978150488493595035746308)) (node (lf 6641602578041397330052) (lf 963886874261880860) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1614019) (lf 1035930176930496570) (lf 1614019) (lf 1614019)) (node (lf 1108016365720617126) (lf 7674692289463813898254) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 11476787339) (lf 138546786828293) (lf 8560226095687728234544) (lf 11476787339)) (node (lf 90671650296583557193433100) (lf 8043735273822407524396) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535523139655) (lf 123153759010912) (lf 44535523139655) (lf 44535523139655)) (node (lf 2056437) (lf 6789194534027151147028) (lf 2056437) (lf 2056437))) (node (node (lf 46732801187861) (lf 1008908580172857402) (lf 8560262142076933308496) (lf 46732801187861)) (node (lf 33538930286643) (lf 981880384332185646) (lf 33538930286643) (lf 33538930286643)) (node (lf 12618104419557713788950) (lf 6789068428839538032652) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2064608) (lf 7674674279463350894614) (lf 2064608) (lf 2064608))) (node (node (lf 33537319477269) (lf 126452897923174) (lf 33537319477269) (lf 33537319477269)) (node (lf 9224227824150619963546) (lf 1135009369000722486) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224362949183415074970) (lf 990895281510252556) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178809) (lf 990910675612794906) (lf 3178809) (lf 3178809)))) (node (node (node (lf 565253) (lf 3506547) (lf 6789194543922755797030) (lf 565253)) (node (lf 8486285992611741450374) (lf 119855223881756) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023044291) (lf 119854821228622) (lf 127008023044291) (lf 127008023044291)) (node (lf 909387) (lf 8560226076996030562318) (lf 909387) (lf 909387))) (node (node (lf 9961448974183116652550) (lf 94566926450732) (lf 999913478834225208) (lf 9961448974183116652550)) (node (lf 846771849111306380) (lf 1008900882987483180) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5839167571) (lf 972862188551864346) (lf 5839167571) (lf 5839167571)) (node (lf 7852433461) (lf 7305757411287486660628) (lf 7852433461) (lf 7852433461))) (node (node (lf 10256777044238822162438) (lf 138547391594574) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 103916265447573) (lf 98964100005940) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804653068439) (lf 7969669056758351577100) (lf 135804653068439) (lf 135804653068439)) (node (lf 3260685) (lf 990906277297782806) (lf 3260685) (lf 3260685))) (node (node (lf 12819062927) (lf 981879282806915100) (lf 12819062927) (lf 12819062927)) (node (lf 12685107381) (lf 1008923970718318646) (lf 12685107381) (lf 12685107381)) (node (lf 53332287299617) (lf 990910674673270796) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309887) (lf 999890387479085088) (lf 3309887) (lf 3309887)))) (node (node (node (lf 204817) (lf 3539325) (lf 999902482509824038) (lf 204817)) (node (lf 11879653543) (lf 6862999537914772619308) (lf 11879653543) (lf 11879653543)) (node (lf 14027399367) (lf 981901275053113428) (lf 14027399367) (lf 14027399367)) (node (lf 1957999) (lf 6936669407425293664276) (lf 1957999) (lf 1957999))) (node (node (lf 5436088337) (lf 1135002772669693998) (lf 990906279847919676) (lf 5436088337)) (node (lf 131404458745999) (lf 95662746550318) (lf 131404458745999) (lf 131404458745999)) (node (lf 1744981) (lf 855787289937690684) (lf 1744981) (lf 1744981)) (node (lf 7986798647) (lf 990906277163565076) (lf 7986798647) (lf 7986798647))) (node (node (lf 5973155865) (lf 116557159055444) (lf 5973155865) (lf 5973155865)) (node (lf 31339772698647) (lf 1135006070466002996) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287332377) (lf 6936696424625011425292) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326231) (lf 999889287564787738) (lf 3326231) (lf 3326231))) (node (node (lf 1297054836503805968) (lf 98961281417244) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 1432179320012849198) (lf 8456699958) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 15101272273) (lf 6789095451536813932558) (lf 15101272273) (lf 15101272273)) (node (lf 3457359) (lf 990893083829141536) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1384593) (lf 3624108037) (lf 7674692308155511570480) (lf 1384593)) (node (lf 11745468587) (lf 94566456148012) (lf 11745468587) (lf 11745468587)) (node (lf 14698504387) (lf 1035945570093285462) (lf 14698504387) (lf 14698504387)) (node (lf 1657385143260479536) (lf 999887088138846228) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 5570207763) (lf 119855827861558) (lf 122060556189758) (lf 5570207763)) (node (lf 11879686313) (lf 954858784151945262) (lf 11879686313) (lf 11879686313)) (node (lf 134704738771093) (lf 6124958620587021942796) (lf 134704738771093) (lf 134704738771093)) (node (lf 2056379) (lf 7674566193072293806102) (lf 2056379) (lf 2056379))) (node (node (lf 50031738707979) (lf 1135026961187028997) (lf 50031738707979) (lf 50031738707979)) (node (lf 12416622761) (lf 981883683269722164) (lf 12416622761) (lf 12416622761)) (node (lf 1008925627905638552) (lf 6789194529629104635916) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3260711) (lf 990893083426488346) (lf 3260711) (lf 3260711))) (node (node (lf 11476983971) (lf 8456159260) (lf 11476983971) (lf 11476983971)) (node (lf 1515697) (lf 954865384040333370) (lf 1515697) (lf 1515697)) (node (lf 1892455) (lf 6789149494732342476814) (lf 1892455) (lf 1892455)) (node (lf 3391835) (lf 7969876233336327274528) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 8560181050895361425440) (lf 155653)) (node (lf 88253503491431971867082756) (lf 1008908577555300380) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4765294659) (lf 9298122885732774887482) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777095) (lf 999890386271125518) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7379454317793767374980) (lf 102263641554972) (lf 7674701315354766327856) (lf 7379454317793767374980)) (node (lf 12550791339) (lf 8486340038001930223660) (lf 12550791339) (lf 12550791339)) (node (lf 13624713357) (lf 8486511200076538052698) (lf 13624713357) (lf 13624713357)) (node (lf 958563) (lf 7010501419716539875348) (lf 958563) (lf 958563))) (node (node (lf 14161191059) (lf 138547391594550) (lf 999907982081310788) (lf 14161191059)) (node (lf 3959857203) (lf 8043735274921919152174) (lf 3959857203) (lf 3959857203)) (node (lf 8117540287063797563540) (lf 7305550241306580729868) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1711436586065690684) (lf 7674584207470803320854) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 14698111115) (lf 119855693938778) (lf 14698111115) (lf 14698111115)) (node (lf 94905178124558541550665770) (lf 1035926878798266420) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 50033349713947) (lf 990888684440387596) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178801) (lf 990895282449776666) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597575) (lf 3285391) (lf 7010591500505180471332) (lf 1597575)) (node (lf 30239724199971) (lf 1135023662652096540) (lf 30239724199971) (lf 30239724199971)) (node (lf 1630279) (lf 1135009369135480890) (lf 1630279) (lf 1630279)) (node (lf 8121032745) (lf 990896381156114446) (lf 8121032745) (lf 8121032745))) (node (node (lf 1155085) (lf 8926511132) (lf 7969840217733447778360) (lf 1155085)) (node (lf 90673421238059478307602444) (lf 954857687458938924) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12322920480632667160590) (lf 138546921832568) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2023603) (lf 999895884231999508) (lf 2023603) (lf 2023603))) (node (node (lf 117110136316053) (lf 1135009369739460666) (lf 1044957173837004888) (lf 117110136316053)) (node (lf 31339638464533) (lf 1008901982499110958) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110881991) (lf 7969660049559096819724) (lf 122610110881991) (lf 122610110881991)) (node (lf 3416479) (lf 7674692293861860409366) (lf 3416479) (lf 3416479))) (node (node (lf 10805797007) (lf 9060728952) (lf 10805797007) (lf 10805797007)) (node (lf 33539064504349) (lf 123151745400886) (lf 33539064504349) (lf 33539064504349)) (node (lf 139103053766869) (lf 999903580276637708) (lf 139103053766869) (lf 139103053766869)) (node (lf 3359035) (lf 6936714450018637217824) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1105927) (lf 3424633) (lf 999895885439959078) (lf 1105927)) (node (lf 2751782949) (lf 1135033558256893980) (lf 2751782949) (lf 2751782949)) (node (lf 4899528773) (lf 123153758814286) (lf 4899528773) (lf 4899528773)) (node (lf 109412288176133264657432618) (lf 6493929535256949604372) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11745222795) (lf 810743599364210734) (lf 7231979464182001549372) (lf 11745222795)) (node (lf 26941189316623) (lf 1135001672554086444) (lf 26941189316623) (lf 26941189316623)) (node (lf 5839151171) (lf 138003474546720) (lf 5839151171) (lf 5839151171)) (node (lf 2007221) (lf 8560136008302017871892) (lf 2007221) (lf 2007221))) (node (node (lf 963853893275631750) (lf 963886877550231636) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 6936804533563976614036) (lf 7896044232040197341236) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076770979996205891734) (lf 6493947545257412608012) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3178773) (lf 6125039693076896153626) (lf 3178773) (lf 3178773))) (node (node (lf 14966841495) (lf 810743593928343580) (lf 14966841495) (lf 14966841495)) (node (lf 139100906021037) (lf 1008926169741606966) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101321437) (lf 6124985643284297842702) (lf 15101321437) (lf 15101321437)) (node (lf 3227973) (lf 7231916398394055458848) (lf 3227973) (lf 3227973)))) (node (node (node (lf 598057) (lf 3473791) (lf 999907980068044838) (lf 598057)) (node (lf 15637749925) (lf 810742498980167724) (lf 15637749925) (lf 15637749925)) (node (lf 15638012101) (lf 9298167936022699835476) (lf 15638012101) (lf 15638012101)) (node (lf 8523735143) (lf 6051252713483388846100) (lf 8523735143) (lf 8523735143))) (node (node (lf 14026940559) (lf 981883683873701940) (lf 122060556173372) (lf 14026940559)) (node (lf 8781505959783715618958) (lf 95665565122606) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12544182333624451366932) (lf 120958896332860) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 66527500640313) (lf 1044957169273602068) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10805780629) (lf 117655797940231) (lf 10805780629) (lf 10805780629)) (node (lf 93696104703966975552176150) (lf 8486457135990288580660) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103972048106303450790821912) (lf 990879888347234316) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3211553) (lf 6789194537325686030362) (lf 3211553) (lf 3211553))) (node (node (lf 10625756950164750401552) (lf 1135006070465789980) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1564861) (lf 1008908577555464250) (lf 1564861) (lf 1564861)) (node (lf 811075) (lf 6125039686479826386958) (lf 811075) (lf 811075)) (node (lf 3391829) (lf 7305757417884556427296) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548871) (lf 3490145) (lf 8560226086891635212320) (lf 548871)) (node (lf 99517413499043) (lf 102263037575196) (lf 99517413499043) (lf 99517413499043)) (node (lf 14161600707) (lf 981886981401952314) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 7969786151448175050766) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5033271307) (lf 116557292929052) (lf 7969876242132420296752) (lf 5033271307)) (node (lf 1417261) (lf 963864884029276204) (lf 1417261) (lf 1417261)) (node (lf 14832771213) (lf 9298194960918998990938) (lf 14832771213) (lf 14832771213)) (node (lf 974931) (lf 8560027921910960783380) (lf 974931) (lf 974931))) (node (node (lf 12013756563) (lf 8456159239) (lf 8560226106682844512324) (lf 12013756563)) (node (lf 12550840499) (lf 954858786970566702) (lf 12550840499) (lf 12550840499)) (node (lf 9003002018649834291348) (lf 8559928838321111941132) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16980353213) (lf 7674593214670058078230) (lf 16980353213) (lf 16980353213))) (node (node (lf 18143888236565) (lf 123154228772960) (lf 18143888236565) (lf 18143888236565)) (node (lf 94905178124557991190806554) (lf 102259816349750) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12765696388194831515674) (lf 7231952416195958210572) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3375413) (lf 999903581216161818) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1335443) (lf 3457393) (lf 7674692301558441803812) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 117655797940252) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 56630687948871) (lf 116556286296142) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108541313192) (lf 8560172033800502018062) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 9887580933094851559428) (lf 810742499852582956) (lf 7674701319752812838968) (lf 9887580933094851559428)) (node (lf 103915460059277) (lf 963864886713696300) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436465169) (lf 846754801915494414) (lf 5436465169) (lf 5436465169)) (node (lf 1126035163149123762) (lf 7674674278363839266836) (lf 1126035163149123762) (lf 1126035163149123762))) (node (node (lf 954862087049461892) (lf 117656804573262) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 93091568007182266614972436) (lf 837768490630168628) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 119311441649815) (lf 5682272791614206427148) (lf 119311441649815) (lf 119311441649815)) (node (lf 3211529) (lf 8560136009401529499670) (lf 3211529) (lf 3211529))) (node (node (lf 14966595735) (lf 783720896249823260) (lf 14966595735) (lf 14966595735)) (node (lf 68723570860061) (lf 963886874261880886) (lf 68723570860061) (lf 68723570860061)) (node (lf 1135030266232520916) (lf 8560172032700990390284) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3506491) (lf 6789149504627947126816) (lf 3506491) (lf 3506491)))) (node (node (node (lf 581639) (lf 3219847) (lf 7674674288259443916838) (lf 581639)) (node (lf 3288670245) (lf 138546921832476) (lf 3288670245) (lf 3288670245)) (node (lf 5436416069) (lf 138546921832526) (lf 5436416069) (lf 5436416069)) (node (lf 2056395) (lf 990874391325884436) (lf 2056395) (lf 2056395))) (node (node (lf 2214731791) (lf 95666571952174) (lf 990896384243122236) (lf 2214731791)) (node (lf 91277957943850287122169870) (lf 7822230230848925761582) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14295916739) (lf 846773493613166640) (lf 14295916739) (lf 14295916739)) (node (lf 8121147495) (lf 8560145015501272629268) (lf 8121147495) (lf 8121147495))) (node (node (lf 3825410071) (lf 1008922871206674439) (lf 3825410071) (lf 3825410071)) (node (lf 9002857884217955877012) (lf 837768494790950964) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348821) (lf 7674539165976971395084) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293461) (lf 7010483408616565243930) (lf 3293461) (lf 3293461))) (node (node (lf 999903581619568790) (lf 981880382318559260) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 139100905971885) (lf 1035951066443415606) (lf 139100905971885) (lf 139100905971885)) (node (lf 15101321425) (lf 7010429358823966933006) (lf 15101321425) (lf 15101321425)) (node (lf 3162439) (lf 999895885037305888) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1384583) (lf 126452897726469) (lf 6936804530807277813808) (lf 1384583)) (node (lf 8560118009301034123428) (lf 94563234922540) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1663051) (lf 1135023662786642004) (lf 1663051) (lf 1663051)) (node (lf 8523735087) (lf 6936696429023057936404) (lf 8523735087) (lf 8523735087))) (node (node (lf 14027071633) (lf 102258474139653) (lf 7674737351848366751806) (lf 14027071633)) (node (lf 3288719377) (lf 7822257252446690033710) (lf 3288719377) (lf 3288719377)) (node (lf 12544308436063486509076) (lf 972881979761164350) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 13872496542763149099064) (lf 7674539171474529533974) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 14563942553) (lf 117656200593415) (lf 14563942553) (lf 14563942553)) (node (lf 66524279136297) (lf 8043744285419708792884) (lf 66524279136297) (lf 66524279136297)) (node (lf 119311441764505) (lf 6936714439023520940044) (lf 119311441764505) (lf 119311441764505)) (node (lf 3195173) (lf 7969786158045244817434) (lf 3195173) (lf 3195173))) (node (node (lf 15100813465) (lf 116553870131228) (lf 15100813465) (lf 15100813465)) (node (lf 1564849) (lf 102263037739066) (lf 1564849) (lf 1564849)) (node (lf 15637979301) (lf 7305631307199385174030) (lf 15637979301) (lf 15637979301)) (node (lf 3424599) (lf 999902482107170848) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 286739) (lf 3424615) (lf 122060555943968) (lf 286739)) (node (lf 11611218085) (lf 8053702684) (lf 11611218085) (lf 11611218085)) (node (lf 11953868501719538221060) (lf 1008908579166224442) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1108016365787996326) (lf 7674674275065304383502) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 11476770955) (lf 8926461980) (lf 7969930285327948841008) (lf 11476770955)) (node (lf 33538393350157) (lf 1135001672419491884) (lf 33538393350157) (lf 33538393350157)) (node (lf 120960239353996) (lf 1135026961321525338) (lf 120960239353996) (lf 120960239353996)) (node (lf 679987) (lf 7010510426915794632724) (lf 679987) (lf 679987))) (node (node (lf 29139004465171) (lf 963872583899070522) (lf 122060556255302) (lf 29139004465171)) (node (lf 12550824083) (lf 9298122879135705120814) (lf 12550824083) (lf 12550824083)) (node (lf 48934106488855) (lf 6051198665889813790732) (lf 48934106488855) (lf 48934106488855)) (node (lf 1720444884832141374) (lf 6936768487716607623190) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 33537051025429) (lf 126451891093509) (lf 33537051025429) (lf 33537051025429)) (node (lf 105015911276699) (lf 1008908577555300406) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224371956933029675210) (lf 7305757406889440149516) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3522869) (lf 7969930273233320935450) (lf 3522869) (lf 3522869)))) (node (node (node (lf 106501) (lf 3391859) (lf 8560136017098110894116) (lf 106501)) (node (lf 127005338443943) (lf 1035947767908483100) (lf 127005338443943) (lf 127005338443943)) (node (lf 98531217821735768226848774) (lf 117655797940302) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 892971) (lf 8560181040999756775438) (lf 892971) (lf 892971))) (node (node (lf 11611021453) (lf 837764097751072812) (lf 999907981276004408) (lf 11611021453)) (node (lf 846773498580123812) (lf 981879285223211052) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 15101206673) (lf 138003474448404) (lf 15101206673) (lf 15101206673)) (node (lf 8121131061) (lf 8560117993903508357140) (lf 8121131061) (lf 8121131061))) (node (node (lf 10256777027746147745798) (lf 8053702661) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 103915996995749) (lf 981883680853508148) (lf 103915996995749) (lf 103915996995749)) (node (lf 118211661586583) (lf 6936651388628737638412) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326217) (lf 7969876227838769135638) (lf 3326217) (lf 3326217))) (node (node (lf 10403111055) (lf 94563234840604) (lf 10403111055) (lf 10403111055)) (node (lf 68723570745373) (lf 1135023662652096566) (lf 68723570745373) (lf 68723570745373)) (node (lf 14967070935) (lf 7969930265536739541004) (lf 14967070935) (lf 14967070935)) (node (lf 3162431) (lf 7674593220167616217120) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1630343) (lf 3441021) (lf 7674692302657953431590) (lf 1630343)) (node (lf 7046832169) (lf 783720901215895596) (lf 7046832169) (lf 7046832169)) (node (lf 7047094345) (lf 9298122900026426048596) (lf 7047094345) (lf 7047094345)) (node (lf 1024109) (lf 6125012668180596998164) (lf 1024109) (lf 1024109))) (node (node (lf 3288473613) (lf 1035923578652311557) (lf 7969876248729490063420) (lf 3288473613)) (node (lf 131403519221903) (lf 9297969756748374245422) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430134419) (lf 846777891659677752) (lf 14430134419) (lf 14430134419)) (node (lf 8523800663) (lf 8560172037099036901396) (lf 8523800663) (lf 8523800663))) (node (node (lf 5972893717) (lf 116557159006292) (lf 5972893717) (lf 5972893717)) (node (lf 34638441930791) (lf 963869282075787316) (lf 34638441930791) (lf 34638441930791)) (node (lf 66526426882073) (lf 6125039685380314759180) (lf 66526426882073) (lf 66526426882073)) (node (lf 3227927) (lf 999887088541499418) (lf 3227927) (lf 3227927))) (node (node (lf 1318945) (lf 95665967710236) (lf 1318945) (lf 1318945)) (node (lf 69823216705591) (lf 126451891093558) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709890961569) (lf 7969669057857863204878) (lf 123709890961569) (lf 123709890961569)) (node (lf 3342663) (lf 7305739403486046912544) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1384581) (lf 95666571690012) (lf 7010609521500759752752) (lf 1384581)) (node (lf 3959808043) (lf 1008900880973873196) (lf 3959808043) (lf 3959808043)) (node (lf 1663171) (lf 981902374967394390) (lf 1663171) (lf 1663171)) (node (lf 7315726417) (lf 7674566191972782178324) (lf 7315726417) (lf 7315726417))) (node (node (lf 1543675923) (lf 116557158711350) (lf 999913479236878398) (lf 1543675923)) (node (lf 11879702701) (lf 837765196256067630) (lf 11879702701) (lf 11879702701)) (node (lf 134705007239381) (lf 122060287205464) (lf 134705007239381) (lf 134705007239381)) (node (lf 1007675) (lf 6789122477532624715798) (lf 1007675) (lf 1007675))) (node (node (lf 50029725442067) (lf 1035947770123173978) (lf 50029725442067) (lf 50029725442067)) (node (lf 11511025036863824265240) (lf 8265123228703135580212) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 123709622493337) (lf 7010510422517748121612) (lf 123709622493337) (lf 123709622493337)) (node (lf 3162407) (lf 7010591495007622332442) (lf 3162407) (lf 3162407))) (node (node (lf 11208532131) (lf 126450682740764) (lf 11208532131) (lf 11208532131)) (node (lf 1548465) (lf 8486457139288823463994) (lf 1548465) (lf 1548465)) (node (lf 15570862244) (lf 999887087736193038) (lf 15570862244) (lf 15570862244)) (node (lf 3277145) (lf 990896382364074016) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1138821) (lf 3309929) (lf 6936768495413189017636) (lf 1138821)) (node (lf 1368103) (lf 981901273039798300) (lf 1368103) (lf 1368103)) (node (lf 14295802051) (lf 9298194943326812946490) (lf 14295802051) (lf 14295802051)) (node (lf 1908841) (lf 7969840194643703595022) (lf 1908841) (lf 1908841))) (node (node (lf 13624270987) (lf 138547391594524) (lf 990910677089189936) (lf 13624270987)) (node (lf 90673421238059478307651620) (lf 8265096202707324796972) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535523106831) (lf 1135030259856408672) (lf 44535523106831) (lf 44535523106831)) (node (lf 2007251) (lf 6936768486617095995412) (lf 2007251) (lf 2007251))) (node (node (lf 83417800140907063963435012) (lf 1035930175722176517) (lf 122060556337232) (lf 83417800140907063963435012)) (node (lf 31339638579221) (lf 9298140893534214635566) (lf 31339638579221) (lf 31339638579221)) (node (lf 12618104419557713690646) (lf 6936642381429482881036) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3162371) (lf 7969822184643240591382) (lf 3162371) (lf 3162371))) (node (node (lf 33537319477261) (lf 138546787581957) (lf 33537319477261) (lf 33537319477261)) (node (lf 9224218816401005428890) (lf 102263037575222) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224371956382669815962) (lf 999902480764993548) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211577) (lf 999917874867535898) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1155205) (lf 3539315) (lf 6936768496512700645414) (lf 1155205)) (node (lf 1035920284480454790) (lf 123153356161052) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 963880284776317062) (lf 1135026961187029070) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 909355) (lf 990910674807488526) (lf 909355) (lf 909355))) (node (node (lf 9961593089371192508422) (lf 94567060668460) (lf 990910677626060856) (lf 9961593089371192508422)) (node (lf 846773498580074636) (lf 1035922480349102124) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6107603027) (lf 138003474497562) (lf 6107603027) (lf 6107603027)) (node (lf 2072821) (lf 7674692292762348781588) (lf 2072821) (lf 2072821))) (node (node (lf 10268893331) (lf 8456355845) (lf 10268893331) (lf 10268893331)) (node (lf 101716973625493) (lf 1135006070465806388) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116066455) (lf 990874390789013516) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162383) (lf 999913476552523798) (lf 3162383) (lf 3162383))) (node (node (lf 14966546575) (lf 1008900880973791260) (lf 14966546575) (lf 14966546575)) (node (lf 12685107373) (lf 1035945568885194806) (lf 12685107373) (lf 12685107373)) (node (lf 193520556769360) (lf 122060555780108) (lf 193520556769360) (lf 193520556769360)) (node (lf 3350935) (lf 8560036935707285307424) (lf 3350935) (lf 3350935)))) (node (node (node (lf 335889) (lf 3359103) (lf 7674701309857208188966) (lf 335889)) (node (lf 12416524455) (lf 810742496161595436) (lf 12416524455) (lf 12416524455)) (node (lf 14564270279) (lf 9298140914424935563348) (lf 14564270279) (lf 14564270279)) (node (lf 909415) (lf 7010456383720266088468) (lf 909415) (lf 909415))) (node (node (lf 5436219409) (lf 95666438127662) (lf 999913479102660668) (lf 5436219409)) (node (lf 7010555477762724118670) (lf 954858784151748654) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48933972369429) (lf 882808887701962812) (lf 48933972369429) (lf 48933972369429)) (node (lf 7986667575) (lf 999913476418306068) (lf 7986667575) (lf 7986667575))) (node (node (lf 10268893333) (lf 116557293273172) (lf 10268893333) (lf 10268893333)) (node (lf 65424767508503) (lf 98964502855732) (lf 65424767508503) (lf 65424767508503)) (node (lf 66526426865737) (lf 7010483400919983849484) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244315) (lf 6789149501329412243482) (lf 3244315) (lf 3244315))) (node (node (lf 10625756950164750401552) (lf 954862082686615580) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12819325103) (lf 138546921832502) (lf 12819325103) (lf 12819325103)) (node (lf 123709622460577) (lf 6936669404126758780942) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244369) (lf 999900283083882528) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1646737) (lf 8925921308) (lf 7969840213335401267248) (lf 1646737)) (node (lf 11611234467) (lf 837764093925867564) (lf 11611234467) (lf 11611234467)) (node (lf 14698504331) (lf 1035945570495938646) (lf 14698504331) (lf 14698504331)) (node (lf 1657385143260282928) (lf 8560009907512451268628) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1812127763) (lf 123154228576310) (lf 1044956072580546622) (lf 1812127763)) (node (lf 11879686289) (lf 963865983540903982) (lf 11879686289) (lf 11879686289)) (node (lf 121510330671253) (lf 6493893502061884063756) (lf 121510330671253) (lf 121510330671253)) (node (lf 2072701) (lf 7969714098252183502870) (lf 2072701) (lf 2072701))) (node (node (lf 10404368996933625331722) (lf 1135026961791287386) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 12416622745) (lf 1008905280631341108) (lf 12416622745) (lf 12416622745)) (node (lf 977398781112287384) (lf 6936768482219049484300) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3309863) (lf 999900282681229338) (lf 3309863) (lf 3309863))) (node (node (lf 12013854883) (lf 102259816349724) (lf 12013854883) (lf 12013854883)) (node (lf 1515681) (lf 8043744288718243676218) (lf 1515681) (lf 1515681)) (node (lf 57731273252903) (lf 6936723447322287325198) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440987) (lf 990899680899006496) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 548869) (lf 3375457) (lf 7969930276531855818784) (lf 548869)) (node (lf 10773096719422698307588) (lf 1035930175722176540) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13356277955) (lf 963872583295090746) (lf 13356277955) (lf 13356277955)) (node (lf 131407277777063) (lf 6936768483318561112078) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1138699) (lf 9060335644) (lf 990896383437815856) (lf 1138699)) (node (lf 11745452171) (lf 837764096744439852) (lf 11745452171) (lf 11745452171)) (node (lf 14832722061) (lf 1008926171352268890) (lf 14832722061) (lf 14832722061)) (node (lf 958547) (lf 7231862348601457147924) (lf 958547) (lf 958547))) (node (node (lf 10403111059) (lf 138547525812278) (lf 8560181070686570725444) (lf 10403111059)) (node (lf 3959873587) (lf 8265096203806836424750) (lf 3959873587) (lf 3959873587)) (node (lf 9003002018649834406036) (lf 7674485122781442850828) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 14020088513050675347516) (lf 6789149499130388987926) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14698373275) (lf 119855223881735) (lf 14698373275) (lf 14698373275)) (node (lf 94905178124558541550665754) (lf 1135006070466347060) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1558312547387064394) (lf 999895883695128588) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3244337) (lf 999902481704517658) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1204363) (lf 3375473) (lf 7674674287159932289060) (lf 1204363)) (node (lf 56628540203047) (lf 116556688949276) (lf 56628540203047) (lf 56628540203047)) (node (lf 47834058006599) (lf 963886874261880910) (lf 47834058006599) (lf 47834058006599)) (node (lf 13282196222757367775272) (lf 999903580410855438) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 24740957888523) (lf 8455946247) (lf 990895284463042616) (lf 24740957888523)) (node (lf 97318390292645) (lf 8043744281021662281772) (lf 97318390292645) (lf 97318390292645)) (node (lf 1712209) (lf 138001326563388) (lf 1712209) (lf 1712209)) (node (lf 2056403) (lf 6936804515414115024916) (lf 2056403) (lf 2056403))) (node (node (lf 810731505810817156) (lf 102263507894330) (lf 127558248792168) (lf 810731505810817156)) (node (lf 33538661720085) (lf 1135002771931463726) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804653084887) (lf 990873291277369356) (lf 135804653084887) (lf 135804653084887)) (node (lf 3514795) (lf 7969840199041750106134) (lf 3514795) (lf 3514795))) (node (node (lf 14966595739) (lf 138546921832453) (lf 14966595739) (lf 14966595739)) (node (lf 68723570860085) (lf 8053702710) (lf 68723570860085) (lf 68723570860085)) (node (lf 16980353243) (lf 8560145011103226118156) (lf 16980353243) (lf 16980353243)) (node (lf 3391803) (lf 7674584212968361459744) (lf 3391803) (lf 3391803)))) (node (node (node (lf 122887) (lf 3449251) (lf 8560081975002093977638) (lf 122887)) (node (lf 3288670247) (lf 126452293746716) (lf 3288670247) (lf 3288670247)) (node (lf 5436416071) (lf 126452293746766) (lf 5436416071) (lf 5436416071)) (node (lf 2056431) (lf 6789077440436839301140) (lf 2056431) (lf 2056431))) (node (node (lf 783705509597364358) (lf 95666437537838) (lf 7305766440476973973564) (lf 783705509597364358)) (node (lf 34637904994319) (lf 810743594062610478) (lf 34637904994319) (lf 34637904994319)) (node (lf 5839151123) (lf 122056528912416) (lf 5839151123) (lf 5839151123)) (node (lf 16443416757) (lf 7674701299961603538964) (lf 16443416757) (lf 16443416757))) (node (node (lf 1253401) (lf 981901275925528660) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424759972) (lf 8043618184630142189620) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061472918) (lf 6789095450437302304780) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3195157) (lf 6493974574551758274586) (lf 3195157) (lf 3195157))) (node (node (lf 14966841487) (lf 95661135872028) (lf 14966841487) (lf 14966841487)) (node (lf 12685058221) (lf 119854821228598) (lf 12685058221) (lf 12685058221)) (node (lf 123710025179345) (lf 6493920524759159963662) (lf 123710025179345) (lf 123710025179345)) (node (lf 3260741) (lf 7674638256163890004000) (lf 3260741) (lf 3260741)))) (node (node (node (lf 79791760605869320014184452) (lf 3506559) (lf 7969930279830390702118) (lf 79791760605869320014184452)) (node (lf 12416589993) (lf 9297969755648862617644) (lf 12416589993) (lf 12416589993)) (node (lf 14564335817) (lf 1008922873220038740) (lf 14564335817) (lf 14564335817)) (node (lf 7449927759) (lf 6125039689778361270292) (lf 7449927759) (lf 7449927759))) (node (node (lf 10805715085) (lf 1035926877187244037) (lf 1044957171957956668) (lf 10805715085)) (node (lf 8781505959233624260750) (lf 1135002771930923054) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12544308436063486623764) (lf 138003474776124) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 13872496543863466164312) (lf 5903651740395191353366) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12416393365) (lf 117656804851798) (lf 12416393365) (lf 12416393365)) (node (lf 1515577) (lf 954862085102796852) (lf 1515577) (lf 1515577)) (node (lf 103972048137830297584074776) (lf 999887087601975308) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3244321) (lf 6936768489915630878746) (lf 3244321) (lf 3244321))) (node (node (lf 1319065) (lf 98964502642716) (lf 1319065) (lf 1319065)) (node (lf 12819308721) (lf 1035930175722340410) (lf 12819308721) (lf 12819308721)) (node (lf 811043) (lf 6493974567954688507918) (lf 811043) (lf 811043)) (node (lf 3424597) (lf 7674692299359418548256) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 155659) (lf 3514795) (lf 990910676015448096) (lf 155659)) (node (lf 11611185315) (lf 116553870327836) (lf 11611185315) (lf 11611185315)) (node (lf 945866985711370435) (lf 9298140900131284402234) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 131407143297191) (lf 990888684574605326) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1812062219) (lf 119855827861532) (lf 8560172052492199690288) (lf 1812062219)) (node (lf 24741897609229) (lf 981879282807193644) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832672909) (lf 1035947769519194202) (lf 14832672909) (lf 14832672909)) (node (lf 974899) (lf 6494001592850987663380) (lf 974899) (lf 974899))) (node (node (lf 14161240211) (lf 9060728886) (lf 8560262135479863541828) (lf 14161240211)) (node (lf 12148170915) (lf 8043744282121173909550) (lf 12148170915) (lf 12148170915)) (node (lf 1761367) (lf 5534689831825006821388) (lf 1761367) (lf 1761367)) (node (lf 1139548161054572732) (lf 7969741119849947774998) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 18143888236557) (lf 123154362990688) (lf 18143888236557) (lf 18143888236557)) (node (lf 105016045559963) (lf 954865381221548086) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610379350171) (lf 7969822179145682452492) (lf 122610379350171) (lf 122610379350171)) (node (lf 3391797) (lf 7674728324857902694426) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597587) (lf 3482023) (lf 7969840206738331500580) (lf 1597587)) (node (lf 88859811120685952419553286) (lf 1135024762163740700) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 98530627489893313900199942) (lf 1135023662652096590) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909421) (lf 7969885230639977381902) (lf 909421) (lf 909421))) (node (node (lf 9887652990688889487364) (lf 94566925910060) (lf 990896383974686776) (lf 9887652990688889487364)) (node (lf 97318390243469) (lf 8265123224305089069100) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510223433) (lf 846758100450377748) (lf 6510223433) (lf 6510223433)) (node (lf 2007157) (lf 7969822183543728963604) (lf 2007157) (lf 2007157))) (node (node (lf 954862087250813060) (lf 119855827861582) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 93091568025196665124454420) (lf 98961281433652) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804250415255) (lf 5903633720499123699724) (lf 135804250415255) (lf 135804250415255)) (node (lf 3227913) (lf 7674701301061115166742) (lf 3227913) (lf 3227913))) (node (node (lf 12819112079) (lf 810742494416699420) (lf 12819112079) (lf 12819112079)) (node (lf 33538661785629) (lf 981901273039798326) (lf 33538661785629) (lf 33538661785629)) (node (lf 123710025195735) (lf 7674737324360576057356) (lf 123710025195735) (lf 123710025195735)) (node (lf 3522875) (lf 6936723457217891975200) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1171591) (lf 3375485) (lf 990893084231794726) (lf 1171591)) (node (lf 3825541157) (lf 783720896786710572) (lf 3825541157) (lf 3825541157)) (node (lf 5973286981) (lf 8043744303011894837332) (lf 5973286981) (lf 5973286981)) (node (lf 2056363) (lf 8559964871516177481748) (lf 2056363) (lf 2056363))) (node (node (lf 3288473615) (lf 954858787440328750) (lf 999903583497863228) (lf 3288473615)) (node (lf 97318524510351) (lf 8043591159733843034158) (lf 97318524510351) (lf 97318524510351)) (node (lf 14295916691) (lf 846773495223779376) (lf 14295916691) (lf 14295916691)) (node (lf 8121147479) (lf 7969876226739257507860) (lf 8121147479) (lf 8121147479))) (node (node (lf 5972893719) (lf 1008922873824018516) (lf 5972893719) (lf 5972893719)) (node (lf 9002857885867424645268) (lf 9297996781644673400884) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 66526426882133) (lf 7969687071156861091852) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326229) (lf 7674566195271317061658) (lf 3326229) (lf 3326229))) (node (node (lf 999903581619568782) (lf 1008901980485435420) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 1135011022429913260) (lf 123153356161078) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 15101321377) (lf 7969660050658608447502) (lf 15101321377) (lf 15101321377)) (node (lf 3211591) (lf 8560081971703559094304) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1646727) (lf 94566925828124) (lf 7674674293757002055728) (lf 1646727)) (node (lf 1400875) (lf 954857684640120876) (lf 1400875) (lf 1400875)) (node (lf 6107553867) (lf 8265123247394833252438) (lf 6107553867) (lf 6107553867)) (node (lf 7449731119) (lf 7010483405318030360596) (lf 7449731119) (lf 7449731119))) (node (node (lf 14027202705) (lf 102263507337270) (lf 999907981678657598) (lf 14027202705)) (node (lf 3288703017) (lf 7896044228741662457902) (lf 3288703017) (lf 3288703017)) (node (lf 119311307530389) (lf 122058542178366) (lf 119311307530389) (lf 119311307530389)) (node (lf 1024123) (lf 990876590483390486) (lf 1024123) (lf 1024123))) (node (node (lf 14564139161) (lf 117656804900950) (lf 14564139161) (lf 14564139161)) (node (lf 66524279136281) (lf 963869284357554228) (lf 66524279136281) (lf 66524279136281)) (node (lf 123709622509769) (lf 990882087370522636) (lf 123709622509769) (lf 123709622509769)) (node (lf 3227941) (lf 990888685379911706) (lf 3227941) (lf 3227941))) (node (node (lf 15100813457) (lf 117653515976732) (lf 15100813457) (lf 15100813457)) (node (lf 1564833) (lf 7896161328929044070458) (lf 1564833) (lf 1564833)) (node (lf 16443285669) (lf 7674566188674247294990) (lf 16443285669) (lf 16443285669)) (node (lf 3178841) (lf 8560136014899087638560) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 548883) (lf 3457383) (lf 1044956070567280672) (lf 548883)) (node (lf 12148088997) (lf 138546787237916) (lf 12148088997) (lf 12148088997)) (node (lf 1459212463588810756) (lf 9298167921729048674362) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1071984270166769830) (lf 990893082621181966) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 13624254603) (lf 8053293063) (lf 990906279042613296) (lf 13624254603)) (node (lf 33538124849165) (lf 94566456344620) (lf 33538124849165) (lf 33538124849165)) (node (lf 120959836651660) (lf 1035951067651424352) (lf 120959836651660) (lf 120959836651660)) (node (lf 111830139851395718072385586) (lf 7674593213570546450452) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 29139004497941) (lf 981886982274367546) (lf 990910679236673616) (lf 29139004497941)) (node (lf 837768498751226002) (lf 963865986225324078) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 47834326425623) (lf 6124985642184786214924) (lf 47834326425623) (lf 47834326425623)) (node (lf 1720444884832075838) (lf 999895884366217238) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 33537051025421) (lf 1135033558256893957) (lf 33537051025421) (lf 33537051025421)) (node (lf 9224227824150620029098) (lf 1035930175722176566) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956933029675162) (lf 7674692288364302270476) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3408183) (lf 990906277566218266) (lf 3408183) (lf 3408183)))) (node (node (node (lf 172037) (lf 3424627) (lf 999903581887250468) (lf 172037)) (node (lf 127005338427555) (lf 119854821228572) (lf 127005338427555) (lf 127005338427555)) (node (lf 118210990497987) (lf 1135024762163740750) (lf 118210990497987) (lf 118210990497987)) (node (lf 909411) (lf 990906276760911886) (lf 909411) (lf 909411))) (node (node (lf 774698310208405636) (lf 954857687928700972) (lf 7969930289725995352120) (lf 774698310208405636)) (node (lf 792728653582860428) (lf 1008900882584829996) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 123159329702032) (lf 846759199962005526) (lf 123159329702032) (lf 123159329702032)) (node (lf 8389566549) (lf 7010609506107596963860) (lf 8389566549) (lf 8389566549))) (node (node (lf 84023517546404981246148614) (lf 8926462030) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103915996995733) (lf 1008905279020384308) (lf 103915996995733) (lf 103915996995733)) (node (lf 135804653068487) (lf 7010438364923710062604) (lf 135804653068487) (lf 135804653068487)) (node (lf 3195149) (lf 999907978994302998) (lf 3195149) (lf 3195149))) (node (node (lf 12819062935) (lf 954857684640038940) (lf 12819062935) (lf 12819062935)) (node (lf 11658617006051033448476) (lf 116556688949302) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 123160269373654) (lf 990906276626694156) (lf 123160269373654) (lf 123160269373654)) (node (lf 3244351) (lf 7969741125347505913888) (lf 3244351) (lf 3244351)))) (node (node (node (lf 598023) (lf 3473789) (lf 7969840207837843128358) (lf 598023)) (node (lf 7046897705) (lf 783720901618548780) (lf 7046897705) (lf 7046897705)) (node (lf 7047159881) (lf 963886876946251860) (lf 7047159881) (lf 7047159881)) (node (lf 892973) (lf 6493947549655459119124) (lf 892973) (lf 892973))) (node (node (lf 5435957261) (lf 95666438078510) (lf 999906882032795708) (lf 5435957261)) (node (lf 105015105872015) (lf 810743598894448686) (lf 105015105872015) (lf 105015105872015)) (node (lf 14698569923) (lf 972878681226281016) (lf 14698569923) (lf 14698569923)) (node (lf 8523800631) (lf 990900779605344276) (lf 8523800631) (lf 8523800631))) (node (node (lf 3825475609) (lf 116557293224020) (lf 3825475609) (lf 3825475609)) (node (lf 34638441930775) (lf 981883680853704756) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332287332425) (lf 6493974566855176880140) (lf 53332287332425) (lf 53332287332425)) (node (lf 3277079) (lf 6936714446720102334490) (lf 3277079) (lf 3277079))) (node (node (lf 53328528777241) (lf 98959670804508) (lf 53328528777241) (lf 53328528777241)) (node (lf 69823216705583) (lf 1135033558256894006) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101305041) (lf 999881590177972238) (lf 15101305041) (lf 15101305041)) (node (lf 3359055) (lf 7674674284960909033504) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1646725) (lf 98964972404764) (lf 7231970450385677025328) (lf 1646725)) (node (lf 3959775267) (lf 94566053494828) (lf 3959775267) (lf 3959775267)) (node (lf 1794251) (lf 1008923972329013334) (lf 1794251) (lf 1794251)) (node (lf 7047094321) (lf 7969714097152671875092) (lf 7047094321) (lf 7047094321))) (node (node (lf 1812111379) (lf 117656804573238) (lf 990910678028714046) (lf 1812111379)) (node (lf 11879702697) (lf 9297996778346138517550) (lf 11879702697) (lf 11879702697)) (node (lf 121510599237781) (lf 14899970147) (lf 121510599237781) (lf 121510599237781)) (node (lf 2072827) (lf 6936696430122569564182) (lf 2072827) (lf 2072827))) (node (node (lf 50031738724379) (lf 119854821228549) (lf 50031738724379) (lf 50031738724379)) (node (lf 11511308765289750265880) (lf 981883682867068980) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1008925627905638600) (lf 7969741114352389636108) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3211559) (lf 7674674281662374150170) (lf 3211559) (lf 3211559))) (node (node (lf 11476967587) (lf 8053506076) (lf 11476967587) (lf 11476967587)) (node (lf 1548449) (lf 954865383637680186) (lf 1548449) (lf 1548449)) (node (lf 134155989450916) (lf 7305649321597894688782) (lf 134155989450916) (lf 134155989450916)) (node (lf 3342681) (lf 8560145022098342395936) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1204357) (lf 3359083) (lf 7674638258362913259556) (lf 1204357)) (node (lf 30239724216359) (lf 1008922871206674460) (lf 30239724216359) (lf 30239724216359)) (node (lf 14295834821) (lf 1035930177333149754) (lf 14295834821) (lf 14295834821)) (node (lf 8121032807) (lf 990895281644470286) (lf 8121032807) (lf 8121032807))) (node (node (lf 11476885643) (lf 138546786828295) (lf 122060556075056) (lf 11476885643)) (node (lf 90673421184014633310388236) (lf 8486457131592242069548) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12322920481182758551622) (lf 1135033558257041510) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2007219) (lf 7010555462912068419604) (lf 2007219) (lf 2007219))) (node (node (lf 83418980732527781374738436) (lf 1035930175722176519) (lf 1044956073788506192) (lf 83418980732527781374738436)) (node (lf 29140480991253) (lf 981880384734838830) (lf 29140480991253) (lf 29140480991253)) (node (lf 12618104419007622332438) (lf 7010429357724455305228) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3195139) (lf 990893083158052886) (lf 3195139) (lf 3195139))) (node (node (lf 33537050976269) (lf 138547391594616) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227823600260169882) (lf 116553870327862) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709890978005) (lf 8560136003903971360780) (lf 123709890978005) (lf 123709890978005)) (node (lf 3227961) (lf 122060555894810) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1220741) (lf 3252619) (lf 7231916401692590342182) (lf 1220741)) (node (lf 1035923583082487942) (lf 1135030259721961500) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1035937878814244998) (lf 119855223881806) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 811083) (lf 999917874062229518) (lf 811083) (lf 811083))) (node (node (lf 81605370723237347941498886) (lf 1135001673158066220) (lf 122060556140600) (lf 81605370723237347941498886)) (node (lf 1433647) (lf 1035922480751755308) (lf 1433647) (lf 1433647)) (node (lf 5704933443) (lf 792721501991600160) (lf 5704933443) (lf 5704933443)) (node (lf 16980549845) (lf 7969840197942238478356) (lf 16980549845) (lf 16980549845))) (node (node (lf 118207768879251) (lf 8926511182) (lf 118207768879251) (lf 118207768879251)) (node (lf 134702591025317) (lf 98964502659124) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061571270) (lf 8559964867118130970636) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3244303) (lf 999917874599100438) (lf 3244303) (lf 3244303))) (node (node (lf 14966841499) (lf 94566053412892) (lf 14966841499) (lf 14966841499)) (node (lf 16980091067) (lf 117655797940278) (lf 16980091067) (lf 16980091067)) (node (lf 193520556769312) (lf 1044956069225103372) (lf 193520556769312) (lf 193520556769312)) (node (lf 3547567) (lf 6789194540624220913696) (lf 3547567) (lf 3547567)))) (node (node (node (lf 598033) (lf 3383707) (lf 7969849215037097885734) (lf 598033)) (node (lf 15637749927) (lf 7822230229749414133804) (lf 15637749927) (lf 15637749927)) (node (lf 15638012103) (lf 981901275455766612) (lf 15638012103) (lf 15638012103)) (node (lf 1040495) (lf 7674539170375017906196) (lf 1040495) (lf 1040495))) (node (node (lf 9731956877) (lf 95666572345390) (lf 990910677894496316) (lf 9731956877)) (node (lf 8781505959783715651750) (lf 963865983540707374) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48933972254741) (lf 891816086956720188) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781975) (lf 990910675210141716) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805780631) (lf 981902375571374166) (lf 10805780631) (lf 10805780631)) (node (lf 34638307581975) (lf 7896161325630509187124) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426865689) (lf 7305631306099873546252) (lf 66526426865689) (lf 66526426865689)) (node (lf 3375389) (lf 6936723453919357091866) (lf 3375389) (lf 3375389))) (node (node (lf 1297089471455658008) (lf 981883680853491740) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 1564859) (lf 954865381221711930) (lf 1564859) (lf 1564859)) (node (lf 15101206689) (lf 7010456380421731205134) (lf 15101206689) (lf 15101206689)) (node (lf 3260753) (lf 8560118000500578123808) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1384601) (lf 3624108039) (lf 990895283926171696) (lf 1384601)) (node (lf 12550774955) (lf 7822257251347178405932) (lf 12550774955) (lf 12550774955)) (node (lf 14832771275) (lf 1135024762164019286) (lf 14832771275) (lf 14832771275)) (node (lf 1657385142991847472) (lf 6493992585651732906004) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 10134659219) (lf 123154362794038) (lf 1044957172092174398) (lf 10134659219)) (node (lf 797232803100295312) (lf 981880382318821422) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 134705007206549) (lf 6789041407241773760524) (lf 134705007206549) (lf 134705007206549)) (node (lf 1711436586065756268) (lf 990879889018322966) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12550627475) (lf 1135026961187028999) (lf 12550627475) (lf 12550627475)) (node (lf 101716906541208) (lf 9298167918430513791028) (lf 101716906541208) (lf 101716906541208)) (node (lf 1008925627905540248) (lf 7010555458514021908492) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3457325) (lf 7010609509406131847194) (lf 3457325) (lf 3457325))) (node (node (lf 12013887651) (lf 954865381221548060) (lf 12013887651) (lf 12013887651)) (node (lf 1450145) (lf 8265105217603160948794) (lf 1450145) (lf 1450145)) (node (lf 108203214782563847118798918) (lf 7231871352502177021966) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473755) (lf 7674737335355692335136) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 90119) (lf 3408225) (lf 990906277968871456) (lf 90119)) (node (lf 10773132748219717271556) (lf 102262634922012) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13624713411) (lf 8265123232001670463546) (lf 13624713411) (lf 13624713411)) (node (lf 135805324288199) (lf 7305703364793423233038) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1006739467) (lf 116557158711324) (lf 999903582692556848) (lf 1006739467)) (node (lf 12550758563) (lf 9297996777246626889772) (lf 12550758563) (lf 12550758563)) (node (lf 14832771269) (lf 1008926171754922074) (lf 14832771269) (lf 14832771269)) (node (lf 958515) (lf 7674584206371291693076) (lf 958515) (lf 958515))) (node (node (lf 12013723795) (lf 8456159237) (lf 7969930296323065118788) (lf 12013723795)) (node (lf 3691405347) (lf 954858786567913518) (lf 3691405347) (lf 3691405347)) (node (lf 9002984002601856041108) (lf 7969633027961332547596) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16980549853) (lf 6936723451720333836310) (lf 16980549853) (lf 16980549853))) (node (node (lf 120409073868947) (lf 119855828156506) (lf 120409073868947) (lf 120409073868947)) (node (lf 94905178124558541550600218) (lf 98964503199796) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1558312547387064346) (lf 6936804511016068513804) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3260721) (lf 8560136011600552755226) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1335435) (lf 3408241) (lf 990893084097576996) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 981902372551442460) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 56630151028807) (lf 981901273039798350) (lf 56630151028807) (lf 56630151028807)) (node (lf 15638257865) (lf 7305793436785970806798) (lf 15638257865) (lf 15638257865))) (node (node (lf 24740957921293) (lf 9060728860) (lf 999902483717783608) (lf 24740957921293)) (node (lf 97318390292621) (lf 963864886311043116) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465225) (lf 846753702403866636) (lf 5436465225) (lf 5436465225)) (node (lf 2056371) (lf 7010591491709087449108) (lf 2056371) (lf 2056371))) (node (node (lf 954846693886673028) (lf 102263642112058) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 93091568025198314593337380) (lf 95665968316462) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122610110881943) (lf 999880490532110348) (lf 122610110881943) (lf 122610110881943)) (node (lf 3383707) (lf 990895282181341206) (lf 3383707) (lf 3383707))) (node (node (lf 10805764239) (lf 138547391611004) (lf 10805764239) (lf 10805764239)) (node (lf 33539064438813) (lf 138546787237942) (lf 33539064438813) (lf 33539064438813)) (node (lf 15101305045) (lf 7969876222341210996748) (lf 15101305045) (lf 15101305045)) (node (lf 3440955) (lf 990882088712699936) (lf 3440955) (lf 3440955)))) (node (node (node (lf 188423) (lf 3506553) (lf 6936804525309719674918) (lf 188423)) (node (lf 3825541159) (lf 138546787581980) (lf 3825541159) (lf 3825541159)) (node (lf 5973286983) (lf 138546787582030) (lf 5973286983) (lf 5973286983)) (node (lf 1958091) (lf 6936651393026784149524) (lf 1958091) (lf 1958091))) (node (node (lf 1187857) (lf 95666571755566) (lf 7674701321951836094524) (lf 1187857)) (node (lf 34637770711055) (lf 6862999539014284247086) (lf 34637770711055) (lf 34637770711055)) (node (lf 14430150867) (lf 846766896543399972) (lf 14430150867) (lf 14430150867)) (node (lf 2023543) (lf 990896381558767636) (lf 2023543) (lf 2023543))) (node (node (lf 1677910037) (lf 981901276059746388) (lf 1677910037) (lf 1677910037)) (node (lf 9002857885867424759956) (lf 8264979113515059462196) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798001593970114710) (lf 6936669403027247153164) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227925) (lf 6789122479731647971354) (lf 3227925) (lf 3227925))) (node (node (lf 855771900466610318) (lf 837765192095219740) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 16980091061) (lf 1135026961187029046) (lf 16980091061) (lf 16980091061)) (node (lf 15101321433) (lf 6789068429939049660430) (lf 15101321433) (lf 15101321433)) (node (lf 3293509) (lf 7969786161343779700768) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1187975) (lf 3539327) (lf 990906278371524646) (lf 1187975)) (node (lf 15637815465) (lf 810742499382820908) (lf 15637815465) (lf 15637815465)) (node (lf 15638077641) (lf 1035944470984310868) (lf 15638077641) (lf 15638077641)) (node (lf 7449927727) (lf 6493974571253223391252) (lf 7449927727) (lf 7449927727))) (node (node (lf 11879456909) (lf 1135006071070359604) (lf 7674728344649111994430) (lf 11879456909)) (node (lf 1450033) (lf 95665967775790) (lf 1450033) (lf 1450033)) (node (lf 102762974708232082422267924) (lf 122058407960636) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 13872496543863466164280) (lf 6936669408524805292054) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14563877013) (lf 1135024762902249558) (lf 14563877013) (lf 14563877013)) (node (lf 31339772813353) (lf 9298113875234985246772) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709622509781) (lf 8560009903114404757516) (lf 123709622509781) (lf 123709622509781)) (node (lf 3277089) (lf 7010555466210603302938) (lf 3277089) (lf 3277089))) (node (node (lf 1319057) (lf 102258474139676) (lf 1319057) (lf 1319057)) (node (lf 12819308705) (lf 102262635085882) (lf 12819308705) (lf 12819308705)) (node (lf 16443580613) (lf 6789122473134578204686) (lf 16443580613) (lf 16443580613)) (node (lf 3490133) (lf 7969840204539308245024) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 286731) (lf 3359079) (lf 999917875270189088) (lf 286731)) (node (lf 12148056227) (lf 119852807864348) (lf 12148056227) (lf 12148056227)) (node (lf 1613893) (lf 981886981804605498) (lf 1613893) (lf 1613893)) (node (lf 135805189808295) (lf 999895883829346318) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 9597722763) (lf 126450682527749) (lf 7674737344151785357360) (lf 9597722763)) (node (lf 33538393350181) (lf 1008900880974069804) (lf 33538393350181) (lf 33538393350181)) (node (lf 120960239354052) (lf 1135026961187274842) (lf 120960239354052) (lf 120960239354052)) (node (lf 811091) (lf 6789149498030877360148) (lf 811091) (lf 811091))) (node (node (lf 7748434236364146507923) (lf 102263641718842) (lf 999913479773749318) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 8265105211006091182126) (lf 12148170899) (lf 12148170899)) (node (lf 48934106587207) (lf 5682263784414951669772) (lf 48934106587207) (lf 48934106587207)) (node (lf 1720444884832141422) (lf 990883187553255446) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 33537319477275) (lf 123154228822112) (lf 33537319477275) (lf 33537319477275)) (node (lf 103916399648923) (lf 963872580610506806) (lf 103916399648923) (lf 103916399648923)) (node (lf 121510733439131) (lf 990893082486964236) (lf 121510733439131) (lf 121510733439131)) (node (lf 3424565) (lf 7969876230037792391194) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597603) (lf 3539313) (lf 990895283120865316) (lf 1597603)) (node (lf 96218610196643) (lf 117656200593436) (lf 96218610196643) (lf 96218610196643)) (node (lf 98531217785703672605851654) (lf 116556688949326) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 893027) (lf 990900779202691086) (lf 893027) (lf 893027))) (node (node (lf 9887652997286160605188) (lf 94567060127788) (lf 999903583229427768) (lf 9887652997286160605188)) (node (lf 103915728511117) (lf 981879284820557868) (lf 103915728511117) (lf 103915728511117)) (node (lf 12396644407632502259728) (lf 846758102060990484) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8389599349) (lf 990893083023835156) (lf 8389599349) (lf 8389599349))) (node (node (lf 1237015) (lf 126450682937349) (lf 1237015) (lf 1237015)) (node (lf 101716973740197) (lf 954862082686631988) (lf 101716973740197) (lf 101716973740197)) (node (lf 122609976631495) (lf 6493929530858903093260) (lf 122609976631495) (lf 122609976631495)) (node (lf 3260681) (lf 990896381692985366) (lf 3260681) (lf 3260681))) (node (node (lf 14966595727) (lf 94561624227868) (lf 14966595727) (lf 14966595727)) (node (lf 68723570810925) (lf 1008922871206674486) (lf 68723570810925) (lf 68723570810925)) (node (lf 15101321435) (lf 7969885229540465754124) (lf 15101321435) (lf 15101321435)) (node (lf 3244349) (lf 7010510433512864399392) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1237127) (lf 3391869) (lf 8560118003799113007142) (lf 1237127)) (node (lf 7046766629) (lf 6862972516317008347180) (lf 7046766629) (lf 7046766629)) (node (lf 7047028805) (lf 8265105231896812109908) (lf 7047028805) (lf 7047028805)) (node (lf 1663147) (lf 5903651739295679725588) (lf 1663147) (lf 1663147))) (node (node (lf 5435957263) (lf 981880385338818606) (lf 8560145037491505184828) (lf 5435957263)) (node (lf 105015240155303) (lf 8264952088618760306734) (lf 105015240155303) (lf 105015240155303)) (node (lf 14698602707) (lf 1130506872374657072) (lf 14698602707) (lf 14698602707)) (node (lf 8121147447) (lf 990899680093700116) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214797333) (lf 1035944469373550597) (lf 2214797333) (lf 2214797333)) (node (lf 31339772796967) (lf 837768495193604148) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526963769431) (lf 990876589812301836) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162391) (lf 7969714100451206758426) (lf 3162391) (lf 3162391))) (node (node (lf 999903581619536014) (lf 95665565057052) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 1564735) (lf 1135030259721961526) (lf 1564735) (lf 1564735)) (node (lf 123709890961617) (lf 990873291411587086) (lf 123709890961617) (lf 123709890961617)) (node (lf 3227975) (lf 6936804522011184791584) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1187973) (lf 94567060045852) (lf 999900284157624368) (lf 1187973)) (node (lf 3154485291) (lf 963864884029079596) (lf 3154485291) (lf 3154485291)) (node (lf 5302214667) (lf 981902374564741206) (lf 5302214667) (lf 5302214667)) (node (lf 16040911023) (lf 7231844334202947633172) (lf 16040911023) (lf 16040911023))) (node (node (lf 7674638256168252850316) (lf 9060335670) (lf 7969930293024530235454) (lf 7674638256168252850316)) (node (lf 3288702993) (lf 8043618181331607306286) (lf 3288702993) (lf 3288702993)) (node (lf 117112149942421) (lf 120960775381080) (lf 117112149942421) (lf 117112149942421)) (node (lf 1040507) (lf 6125039690877872898070) (lf 1040507) (lf 1040507))) (node (node (lf 7969822190145161576596) (lf 1008926172358901850) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 66524279119913) (lf 9298122882434240004148) (lf 66524279119913) (lf 66524279119913)) (node (lf 123709622509721) (lf 999889286625263628) (lf 123709622509721) (lf 123709622509721)) (node (lf 3260709) (lf 999895884634652698) (lf 3260709) (lf 3260709))) (node (node (lf 1335331) (lf 119852807667740) (lf 1335331) (lf 1335331)) (node (lf 12685090977) (lf 8043735281518988918842) (lf 12685090977) (lf 12685090977)) (node (lf 16376463556) (lf 7969714093854136991758) (lf 16376463556) (lf 16376463556)) (node (lf 3211609) (lf 7674701306558673305632) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 548899) (lf 3211625) (lf 1044957170078908448) (lf 548899)) (node (lf 12148121765) (lf 8456355868) (lf 12148121765) (lf 12148121765)) (node (lf 14295802051) (lf 1008908579568877626) (lf 14295802051) (lf 14295802051)) (node (lf 1108013067185733798) (lf 7010609502809062080526) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 10403045515) (lf 9060679708) (lf 999913478297354288) (lf 10403045515)) (node (lf 59926403915789) (lf 7896161321232462676012) (lf 59926403915789) (lf 59926403915789)) (node (lf 120960239304844) (lf 1135030259722158176) (lf 120960239304844) (lf 120960239304844)) (node (lf 2023669) (lf 990883187419037716) (lf 2023669) (lf 2023669))) (node (node (lf 46731190542357) (lf 981886982408585274) (lf 999917878491414608) (lf 46731190542357)) (node (lf 1482805) (lf 8265123225404600696878) (lf 1482805) (lf 1482805)) (node (lf 12618104419557713788998) (lf 6493920523659648335884) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2072801) (lf 6936804516513626652694) (lf 2072801) (lf 2072801))) (node (node (lf 18143888187405) (lf 126452293746693) (lf 18143888187405) (lf 18143888187405)) (node (lf 9224227824150620029082) (lf 102262634922038) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029609626) (lf 7969840193544191967244) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3424567) (lf 999913476820959258) (lf 3424567) (lf 3424567)))) (node (node (node (lf 303109) (lf 3473779) (lf 1044956070835716132) (lf 303109)) (node (lf 783718705347707014) (lf 1135026961187029020) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 127008023060679) (lf 117656200593486) (lf 127008023060679) (lf 127008023060679)) (node (lf 1007727) (lf 999913476015652878) (lf 1007727) (lf 1007727))) (node (node (lf 1171471) (lf 1035922479140667397) (lf 990906279579484216) (lf 1171471)) (node (lf 846773498580123788) (lf 9298167914032467279916) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1728595) (lf 846761398985261082) (lf 1728595) (lf 1728595)) (node (lf 8389566517) (lf 7231970434992514236436) (lf 8389566517) (lf 8389566517))) (node (node (lf 10256777044238889312262) (lf 9060679758) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 99517816152213) (lf 1035926877187260468) (lf 99517816152213) (lf 99517816152213)) (node (lf 122609976533143) (lf 7674521151578461880332) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244301) (lf 7969930271034297679894) (lf 3244301) (lf 3244301))) (node (node (lf 14966546583) (lf 963864884028997660) (lf 14966546583) (lf 14966546583)) (node (lf 11658900734476825231388) (lf 981902372551442486) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1843297) (lf 999913475881435148) (lf 1843297) (lf 1843297)) (node (lf 3277119) (lf 990883188224344096) (lf 3277119) (lf 3277119)))) (node (node (node (lf 335877) (lf 3506557) (lf 990895283255083046) (lf 335877)) (node (lf 11342766245) (lf 810742494550982700) (lf 11342766245) (lf 11342766245)) (node (lf 13490512069) (lf 8265123246295321624660) (lf 13490512069) (lf 13490512069)) (node (lf 8389500973) (lf 6789095454835348815892) (lf 8389500973) (lf 8389500973))) (node (node (lf 3288604689) (lf 1135002772535476270) (lf 7969930291925018607676) (lf 3288604689)) (node (lf 131403384938639) (lf 837765192095285294) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698569875) (lf 120958627897400) (lf 14698569875) (lf 14698569875)) (node (lf 7986798679) (lf 7969930269934786052116) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972959257) (lf 1135023663256404052) (lf 5972959257) (lf 5972959257)) (node (lf 65425170178103) (lf 98964100202548) (lf 65425170178103) (lf 65425170178103)) (node (lf 66526963769429) (lf 6789122472035066576908) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293463) (lf 990882088310046746) (lf 3293463) (lf 3293463))) (node (node (lf 53328528777233) (lf 837768490630152220) (lf 53328528777233) (lf 53328528777233)) (node (lf 69823216672815) (lf 138546787582006) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101304993) (lf 6125012664882062114830) (lf 15101304993) (lf 15101304993)) (node (lf 3408207) (lf 7969822190140798730272) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1253521) (lf 98965106622492) (lf 7305757426680649449520) (lf 1253521)) (node (lf 3959775243) (lf 1135001672419295276) (lf 3959775243) (lf 3959775243)) (node (lf 1663115) (lf 1008923972731666518) (lf 1663115) (lf 1663115)) (node (lf 1657385143260479568) (lf 990879888884105236) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 3422724115) (lf 119852807667717) (lf 999917877283455038) (lf 3422724115)) (node (lf 11879702673) (lf 837765196658720814) (lf 11879702673) (lf 11879702673)) (node (lf 119311307415701) (lf 5903597691702104670220) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056411) (lf 7010483406417541988374) (lf 2056411) (lf 2056411))) (node (node (lf 50031738707987) (lf 119855828107354) (lf 50031738707987) (lf 50031738707987)) (node (lf 11511308765289616048152) (lf 9298140896832749518900) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 8265118743802991411352) (lf 990883186882166796) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3227943) (lf 7969822186842263846938) (lf 3227943) (lf 3227943))) (node (node (lf 12013838499) (lf 138546787041308) (lf 12013838499) (lf 12013838499)) (node (lf 12416589985) (lf 9298113878533520130106) (lf 12416589985) (lf 12416589985)) (node (lf 16376168612) (lf 8560027918612425900046) (lf 16376168612) (lf 16376168612)) (node (lf 3359067) (lf 7674728328156437577760) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138823) (lf 3391851) (lf 999895885305741348) (lf 1138823)) (node (lf 56628003282983) (lf 1035944469373550620) (lf 56628003282983) (lf 56628003282983)) (node (lf 1646789) (lf 1135009369001230394) (lf 1646789) (lf 1646789)) (node (lf 7047274537) (lf 999902480899211278) (lf 7047274537) (lf 7047274537))) (node (node (lf 13624369291) (lf 138547525812252) (lf 7010609525898806263864) (lf 13624369291)) (node (lf 90673421238059478307651596) (lf 954857687056285740) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100949364581849158054887438) (lf 126452293894246) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2056439) (lf 7674638249566820237332) (lf 2056439) (lf 2056439))) (node (node (lf 83418980840614172431630340) (lf 102263507845178) (lf 122060556402776) (lf 83418980840614172431630340)) (node (lf 33538930286629) (lf 8486511175887282241582) (lf 33538930286629) (lf 33538930286629)) (node (lf 122610110882003) (lf 7231790286609372577804) (lf 122610110882003) (lf 122610110882003)) (node (lf 3260675) (lf 7010609507207108591638) (lf 3260675) (lf 3260675))) (node (node (lf 10478020865789331144716) (lf 8456699909) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1548349) (lf 117653516173366) (lf 1548349) (lf 1548349)) (node (lf 15101305051) (lf 7674701295563557027852) (lf 15101305051) (lf 15101305051)) (node (lf 3277113) (lf 6493992592248802672672) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1351813) (lf 3375481) (lf 7674638259462424887334) (lf 1351813)) (node (lf 1035923583015338118) (lf 123153758814236) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8486466154191170060422) (lf 123153356161102) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 811051) (lf 1044956069359321102) (lf 811051) (lf 811051))) (node (node (lf 9961593105863934074886) (lf 94566926499884) (lf 1044956072177893432) (lf 9961593105863934074886)) (node (lf 26941189349391) (lf 1135001672419835948) (lf 26941189349391) (lf 26941189349391)) (node (lf 5704933395) (lf 846764697520144416) (lf 5704933395) (lf 5704933395)) (node (lf 16980549813) (lf 990895282047123476) (lf 16980549813) (lf 16980549813))) (node (node (lf 14429659287) (lf 8456355847) (lf 14429659287) (lf 14429659287)) (node (lf 134702591025301) (lf 837768491972378676) (lf 134702591025301) (lf 134702591025301)) (node (lf 8191327264458147414166) (lf 5903651734897633214476) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3293455) (lf 122060555862038) (lf 3293455) (lf 3293455))) (node (node (lf 12819030159) (lf 1135001672419213340) (lf 12819030159) (lf 12819030159)) (node (lf 103916399665325) (lf 1135024762163740726) (lf 103916399665325) (lf 103916399665325)) (node (lf 193520556703776) (lf 5903624714399380570126) (lf 193520556703776) (lf 193520556703776)) (node (lf 3178821) (lf 6936768493214165762080) (lf 3178821) (lf 3178821)))) (node (node (node (lf 335897) (lf 3408255) (lf 990896382766727206) (lf 335897)) (node (lf 11879653541) (lf 8043591158634331406380) (lf 11879653541) (lf 11879653541)) (node (lf 14027399365) (lf 8486511196778003169364) (lf 14027399365) (lf 14027399365)) (node (lf 909391) (lf 990876590349172756) (lf 909391) (lf 909391))) (node (node (lf 10805715087) (lf 954862085975212084) (lf 999917877149237308) (lf 10805715087)) (node (lf 8781442908838841073806) (lf 981880382318624814) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 64327403610133) (lf 936852083230507068) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577773782) (lf 122060555845652) (lf 16577773782) (lf 16577773782))) (node (node (lf 12416393367) (lf 1035945568885194757) (lf 12416393367) (lf 12416393367)) (node (lf 93696104730989123407855654) (lf 8043735278220454035508) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526963769417) (lf 7674566187574735667212) (lf 66526963769417) (lf 66526963769417)) (node (lf 3440925) (lf 7010510430214329516058) (lf 3440925) (lf 3440925))) (node (node (lf 1297089471455658000) (lf 1008905279020367900) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 1564847) (lf 963872580610670650) (lf 1564847) (lf 1564847)) (node (lf 8302034753247350751392) (lf 7674539167076483022862) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3342673) (lf 7010609512704666730528) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1646745) (lf 9060139036) (lf 999902483180912688) (lf 1646745)) (node (lf 11611234443) (lf 8043618180232095678508) (lf 11611234443) (lf 11611234443)) (node (lf 14027415693) (lf 117656200872022) (lf 14027415693) (lf 14027415693)) (node (lf 1657384043480219696) (lf 6789140490831622602772) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 10403094675) (lf 126450682740741) (lf 7674737355146901635140) (lf 10403094675)) (node (lf 1466419) (lf 95665565319214) (lf 1466419) (lf 1466419)) (node (lf 134704470204565) (lf 6936615359831718608908) (lf 134704470204565) (lf 134704470204565)) (node (lf 14020088513050675347516) (lf 999887088273063958) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14698111123) (lf 1135026961925505114) (lf 14698111123) (lf 14698111123)) (node (lf 1531963) (lf 1008905281033994292) (lf 1531963) (lf 1531963)) (node (lf 1008925627771322520) (lf 7674638245168773726220) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3522861) (lf 7674692296060883664922) (lf 3522861) (lf 3522861))) (node (node (lf 801734203301724323) (lf 963872580610506780) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 855787295642878112) (lf 8486466146488078221370) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 108203214782563847118798886) (lf 7305658328797149446158) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490139) (lf 7969885240535582031904) (lf 3490139) (lf 3490139)))))))
set_option maxRecDepth 524288 in
private def p33722 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bfa3c8c7910efb20b43be513188da44c28e0cf451cce06446aa47018dda1c0289dc27322753d0e7a18d53032239927adcf5b1d1e062c7d54ff58982161a765c6ff0e23470438847d9905a1f626d2cecb1b4a065c7fa52639a8e35640c88f489a8f062c0cb8d46a4c30c5435552558de609cc1e88382a2e745cc34a40af80ca495405747f78fee217440285ba8cc7198c2fe472d907a1cb4032523f80ca48fc101525f82be020a167c2cf04714976291852b039d496e0f092490ac91fb63f6874f90921d3a419c85110661a5292cc1db248f491c3a952578fde1d164258744a4ab1cd439547f18fe220f4929c76503c549460798132a49f0c0c1828b3a8f2f21143cb4835908a20d434a478d90a21e32926c83d0fe1492e3b0873b90921cea924c7f1248f20f43b2473590961cd2922c0eb0105490e20784e0a4831f84272523f8ed61caa397c0650e5e1fca3b6c83d0ed91bf60b680828a1744c435a86310df9102e267840b0875140e281869b0a1548f620584050a0148ee189831123e148e63d687bd100148de37983d30e2548d62df9161a2c21fda3f5c8450fd54746076808290b71ef43d64815905a20523d1c6f307a64742388c85b0f461bbc388868d070548ce8b3884ca463214440347d5909a21743ea522f8da2198c38751ed885617f2405c80b23d948b634e83110a02105c018522b9d8e06647f9522988c6020a913c475099216842cc512b8df20f741cc51298df244a41cd912b06220c4c8fa522589821612911c76724431cbc03251298df2193c143828922511e7641e879ca43f098c31547a190061e8290cc4c10a3147ce2b392189043197438746439042190a8e9c6f90d520c4418991f30b351fe635a8b648e471c8c42747278de2216c42f87270e4621343fc91d30c621c0a90ec6f905060f6c1cc521b8842123a8e3c6f11016471c8f65219898e150290bc69d0d5214128e3c7f70e1e1c9c34091c6a42b21743fb51ed8de216242c3863923d91c563778714a42719a438a51558df24552389c6d50e25202e376885b10be1c9c391884d0ff2484a392c725101546e603291b906ed484e2c485870c621a1437e52118cba1b54387520f8d7a1412906c54b0a31480e1b282e707fd15e632b92030e1d15d62ba807f0af1482e26584cd0061151637c818523d514fe2a286a10a7d482633586ef0daa0f5c3885207844a417a902c6ef0da2198c38846018bc21802901d1d90e05480612e82570be147fe40f870e903b1c9c40e86428fff1c943ff51fd8dde47e437e91fb909a1c9c3fb885b229d47e623686690dde1a04342870f22be16128fbc8510ff147d623d91f388f200c28f8c47708e600c28afd15f0ff147be4098860a3db1a2c38751eb899e16cc2cd51e98da61c3a8f3c1810061479633c91e3909e214441351e1a25e20928efc65d23bb1bbc38851db85060b828ecd1c110b5204e4228812a3af09bc17482c8a3ab192432283bd0729474e37885850d0a1c028e8c30507050afe31986410cf60afc25051cf84e60c141c551cd8ca6472e37686fc8e1f1bbc38751c98be244e42fb51c7909a1bf28e2c6bb0be1470e3fb91c190ba21323c0c82d0f0146fe11b866f047546f602882370cde0fda8ddc37500ca46e63cf872f90461cba1a6c40508790d0e1a1869d069946de0288259059e08da8dac14f01ea046c0ee91b38e8a212c3b151b1899e16528d7c0d103b146b608181010d5546ae1858394a3530a1432850b38d461aa429e5063a166091c83151a58a3e14943554fffa34a3ffc2229004a34f469c7de82551f99469e12882531fb940468d3901108a640128d3c45508a2402a8d2c44708a23ff28d1c03d02ca020a8c5c60b08ba462a8d0c60d0ca1467e0f98219233b1b0c1a3519b88ae116424751998df209f4328519782da11a48ca518b80a2462a8cac05104b6020a8c9c0ff024946461288372a31f03fc0b28124a31b09e423a8650a31708ec017843ea31314d429786aaa30f116425a518580a611740415183856202d28c0c0ff067604928bfc2b3016945f61f483f91f8102d601d80b48ed7212c3b543f784ae45f21f7c3e707ee0fbc839517d80a207cc11d517b8022001c0008065085a1ca43e5c8490f9545e625880828e0b1bb43d187ab0e4e1c9442687ff0b0e162434286310e0945de2338082a2eb45d4382884d0e4e1e8c41883830c7e1a528bac62f0c661a541c19173906a21143d35171830a45be1ee915ca2db03f4095516b80ee15da8b4c17f030600c28b3c85d0f45459637783050daa0e2c89f8710a2c7452c2dd516190ba20128afc72310bd449e893859aa2bb1be413e83bb07311e9637787a50f561c8c392885f0ffe1c3c31c8588a2b70f2415b51598dde0f5433582730e2a44fc1c3515786160d2a8aac3970d3a1c328a9c753107a1cf28a8c6f708ea16628a7c6ef0cd211b4387868b0b09453637a84750e1a1a6c2cc514ba25e20128a4c4190061451e10b9145884217da8a1c6b70cae0ebc37f51418dde1c4c38a86810c5a1bfa89fc85f227b21443d2513b86060e0a89cc4630c550f9615983e5068944de37787f70ff21c9c391884d10be1bf4316870ea26b1bbc335826f0e22207e321885f10a2207a899c305071144c637884bb0b0944be42e885aa25b1af4386512b8b321aa41cd51298b32449e26a84d70061) (ReplayFast.packedGroup 6 0xc0441a450b8976142a997c3a510794cb61dd92d4a6571b2c41a532984f20ada993c27905c14c9613c8650a647106424853218976161a98fc21706954c76185926d23554c6e1c786aaa633457c2c4528b8d864a2a98bc6af262b472c8ec91dea6270ae424685f6a62313943f1885ea5d70eac0ba92eaa61f1b74355530d8d8617ba985c63d0b094c2632b91caa5f70f6c97d53078d5e472a951c6b725450f9610b83e5072914662a68518a60b15342705137a26e202a981c2170be14c068f78666a5ff0c2c1cb51338cda44ca97ec61b0c25451e3609146a5f70a0c96352f987624bde35b87008f5f1f9437447478f5e1d1c08d52f58e622132382c3ab0e0a1c04407884d0c8248542c45223a4460762979c72d0e794bc6040807d0afd146e211851aa41b12e490652ef8c9e0ada976c30507094bae3828384a5d3096c11e52e78c3617c2972c6c10a094b8e20b8500a5c30c2c1a352df842e17da96ec0770afd4b6e31891ca8a171b2428552d98da6152c8ef92d7a29616f296ac27d07294b4e18586aa86371f243f2883509ca0c6c37452d18d921abc95d52cf84fa4b1a966c09301694b2e10582b2a59312ec28551d788ea475a963c3b923554b061ed928ea57744dc2c286310c724aea285c6b50a1644dc2c2885f25814b168e5862d0e1d4b0e8978585258318e438752bf804e0c5295ec7ff0b0d4aee38792b990be1c8c8e552b788ea108494385c5091d4abe30886170cde48049578236a56b152437252b3a3b21bfa958c66f0c214abe0f985f0a55b101421d52ab8b4213249439251084211a42be81670a114aa62638500a54f097411b52a5a3ee1612951c3b10dfd4a8620987bb00c94a7e42486e5253b203441f529b883e17ba94cc72310814a5e016843ca52b09a431552938f121caa948c16502494a3e1418394a51b46b4092528b842e0d12944c6570dfd4a1e26485a1250b1084280450ba3ee1c8c2855283826a4a063a7871ea4ff1aec2f742f78b4e108426385670d82140217ac2f705ea020a93ec5a124f713242c9527986060e2a93bd1610b7949d63609251884217ba916d1c3239548969198386a3db155c2dd51d78b3e164a8ddc2512375473e2368584a36b0bec17c8082a33f1f243fd51818d62155c372517d899e164a8bac54f0dc945962f785f30d321b0c12f8651054a086289dc2670c5544ce1378642a24f15343724ff5862648b2057c033015d0afe33682be8af31bb42bc4d478dda45d2285c6ed0a1521760c591b490a31bdc893484b807e467a424c6d723d921161e99164908706646a3483d8de644ea41dc04724a1198e2f08662859f014416748398dde3fd241bc6f1244920b633091d690570f448e747138dde1c4a096c03b0259208e1fd917c903305948c043878de60e1a08dc035023517f62f085fc840b00dc1024207806e081a101c0370405104601c8410882700e420940ad806602b2054c033015102ae01980aa826b011c09a4133808e04ca09cc047027104de02381368263011c098411f806a047a05cc045017102f602280bc8177011405d40bf808a02fa114c049045108ae024822a844f0124113441580721052116c0490459047601a811c901f1bcc899442f809610ba218c04b086110b6025842c8867012c21945ff8bc217fa3f1c8510fc51cc642e8730901b21744074019904600623e2c8230f891de641187788edf208c3b7473990461ce23c3c8230f0d1f7641187dc8fa3208c3e847cf907a20623e1c83d0f851dde41e87768ea720f43a94747907a1d1a3dec83d0f9d1e4e3de87928eff1ef43bf47e7901a1f9a321c82d0c85206e416882a8fcb2114421478f908a1e3a3e4c8450fc91eee3dd87c88feb1eec3fa47df8f761f7a3e9c7bb0fa5200e401881a8f73200c3dc478990061e223bdc8030ef51dc640187708e3b212c38e47c190961f0238dc8490e351ece42487b28ee721243b9469590761a52418c8390d291cce41b86948e6320c434a40658e660192395c73100c91ca639580648e3f1ca403240198e3e0062390c72100311c7638e80188f5b1eb43de886723b9484e377921287071bcc1c1438b8de60e2a1c2c6f307090e2637983888e071bb438145898de216222c2c6f10b09161e37885868b171bc42c5526780a6499a205c053081546f612b91bca37f01448df512d8dea44b21a6c053069949ce33491e8a3d71bdc8f551b18dee46c28d5c6f92355463e01e918ea31709748c55193807a464a938c091230508de02882368473014411c423b80a208ea11fc051047d10fe029843e887b014c21e443b80a610ea11ec0510479165e37b85968b2b1bdc2ca439d8df20e722cdc6f70b35164e37b85928b331bdc2cc514d8b4a4532095c03d0255049e01e8126824b00f409240c5809a03128b6c03d22d9050e0278142825300f4094526f807a04b210cc03f04310e5637c8394872f1be41cb43998df20e621cdc6f90735450e37691428e1b1bd438652658dda4992913c6f7244d1c6e38d80188137026c328526d85120a1c355926b89a2134c0185269a07641ac1ac8f12a4cf102421e52658de21bbc649523180a614fa763cda11d8e065c7f950ed8316065c6a74e719dbe065c6dd4dbf9ce636fc24d8e708db33894879849b21d9199e2f086670db24992427d231109d499611285fe9d971bb476546ff8dda)) (q (ReplayFast.packedGroup 6 0xdcaa5fd221297b1d2408e54bba4421b8c3cf8376a973034404480a8a96f059c27a857ea96b056c07e8126a96701f4108926ea47f07c491f54b1811e0312a57c6430f520e22a56ca2118b205d45fa54ab82c649baa54c1330fda1582a53c0ff025551f60ad947ca94b1d3c09854a3829204caa50c7c50ea9527e0128124a93b0e24a4dc6410b1552668cf84e4a92f05d4a4ac4c10b0d21d643a8877010521c643888730105524e0b2926ea92301943dd8414a91f217ca46d13d0709522e0349192a91308ec16e54758e5a51d2a43d29305e1521627a934ca90711b42c4548188ce03b425a53038d864c0a397c72f0ac151fe223840309ba10c42b187d10fe54e460b09390a8fb03f4092547b82c214ac22d857aa8f31f143f9460f8c1e08eaa3bc5330a761aaaa3ac76503c151ce12d823aa8e303f40ad8142a8df07cc10c546d81ce02d2a34d469058a51ae163903aa8d351a41608e05037641faa34d059037637eaa33c311050e0e52a32c619254e18427aac5f704c617ba740cf551ad606447405463883217daa30c1672325517e6cd9031052241faa2ec55722971b248a585bca8b7013c02681d0a8af06148e99456a8b311d42cf8596a8af0614428839ca3a71aa48e948518c9e0a1c1448850a8ab05c4260858a8f5f1ebc43054538daa47729fed3fd107d514623a8592a89f1b7498e544d8dba4ccaa25c507091a1412999c4c72665512641f86e8a5771b4c26092baa88f162c3ff886524e55116959870ea88713048e148498bc221228e1d1cb2386473a8b0d16123d94a668e592990dc951060158236a53f197c2f0861d253d50fe406884ca87b215440d8676935726ac4e951d38b3611ec8e952538e5a494aa01d2b924e54ffe2a281850c9e0e724d5d3ff139e1974387885f0e46500c4e883bd135550ee2d4912ca87306141cb54378b4644b2a1ac8610fca1b92a19c84d225e48baa18c47523d5451636091448b5b16b48eb49cba25e505a4d5c9d31356272635d870c93571b2438b89cd13561c1c2d485a51392272c2ab84bb104221843e487e509c250be372942d881e186c2f7542b8f1a2102a14d1dd0c760e0aa13c78f0fca20d419484db0dd1509637387e51051508e36e86108e67190c3995421a6aa4772a0fc3010e6150768e787ff10ae1c0a4d5c9ab13a550661388382935750644d589c8a8331ac44e754138c360b9c33c49ab8d5a273c4d591449387186c93a49ab8d5a1abc35986b113a2270c4e482171356504c4e383c12831506e3ff8865282d504e13894130d5e274435889c90d0e1a0435691df10be44f41c1839f283316a438654178cba5056364870ea8270f4c4e243e58ca60f92a08c6a30689503e3298702a81b10842fb83410a11502e1a08502a8130c2c8ab834502ca049aa03c5eb0a0d501610b82b2a807194ca0183e5a8021c0c8e5839f07661ab4357940514a62bcc185827d07c94dce9b98860a80b1abc35b8ad0a807194c8e586af139d20be89791dc8eff1dfc417420b85760adc105827f006150061d58702a7ff1b544e253fda25e1c3a9fdc6b7074a1bfa8a5d14b0e1d4fe68f0870ea7ef108428453f595d64fce1e98adaa63b1be498e53f18d6a472a9f7c02b004a04f49ad53ed858e089a9f5c14327d3042408386aa8e831f4c3a053e7819e02ac39b87bd093610b29f2c23527c719bc16e53e189ba03cc08f53df8c8e12429eec4850ca14f6e188828707354f6608d83730f421d2a9ebc443080604749d8d3b108254f560b18126a7a7113419193b904061dc43e353d185ae4c929e7c6c1041a17c29e6c15f04b60df29e5c35d0bf608aa9e4c03301aa1c7a9e3c603087910fe3038529087d4f060688033008e03cc394874527814f163278492a78705a406f9228a783065c08e53bf81ea062c08e53bd8d8617da9ddc7d30eb14ee626e93b78806104a9dac0e90969004e0988013044d49f623a927ca767191c2494a97a766155c2a78a96a7672a7c2a58aa6a7631eec3a653af82d615f29d6c08100f212d28f2c65323c94eae224872ca7530de41ff53a78d7e1c329d2c47f0ca14e8e0a980f30a2604d29d0c10b01220e3c0c4539f861e0df29cec10b0d554e6e016843aa7330cdc09253978bd246b29cac257046d4e4e2e7857ea72314ac0a1538f81fe049a9c6c60b0c554e2e29b843aa7131dc43a5538786b207c41155385a67202aa9c1c06900e201f413c828504320c3c0185381810e02f29bfc4f5024d1d6e03b857c82f703ec0bd81330ea61d6a9bec6890d224dee8ee9379a27e0e0a8f2d1e523954dde0f88206a45301049144015a44201943aa87d3026a005421653758fc621029b9c7e50dcd4dc631691dca6df1bc43778c90a6db1cc441f468d8d1a0e0a9b5c0fb02614da606680cb1f894d9e04680baa6cb03640678de4a1171144225908aa6c700d401c80371d094d8626084b918b94d7e7e4909b0b7242529aed35d170e1ae4634535d8d621acc5b4535ba4d615029acc6d1240a47bc331535784f619429aac7e510c14d4e0f88202a6a30ecc9a7c6570e054d360b3926ea6974764381534986260e6a9a3d1d90e014d162a58119097213929a1c66b23b94d063c78328a67f0464194533d8d5e1c0299dc6b525114ce639c8748a66f1b248ef526da4da0e5299ac201081e17da98ac6c926294cce36286aaa663) (ReplayFast.packedGroup 6 0x3c4c02f85f90c1641dc02b907b2762144c1b7947e80af0044835824d2036095484093b70bd641d4123903b0c1641dc20186090bf217a474d81071e26016c02b8ccf29de15ec2ba816b0b6e3efca6a86ab021a2172a6ac01120d6041c789805b00ae042c42ecf65031653541b3885ca9df041c789806300be03c428684310fa61d64099540782d653729dbc021003a00ac012920b1d36004483582552102093480d8247207609042f485eb0a0e08eca7c801120d6093480d8255210217ac83a8021003a00ac012920b09b2091c81d8063199e17e4305860920ee1aac201810b08263d943df87bb0f961d3421880950a1a4ebc7df42218c0a18aa008c22124ea0042110c021003a00ac0128011241609040168ccf276e3a6c110907708ba548481d8243203653bc362833d087e501aa77d52b0bd2501a9dbc1212a650886010801d00560094008920b020e3c4c120811104420c5ca95907b0a264edc3608506a76f090400884d900c6017c02d952b20f60df40b48fbf249216e49cfd0790c1f121c83e42218222004426c81071e26017c12080f1023e1d0c3a7822120ea183ca6c907a8c1f05b42f3952b273e17ac1a5422181e2017c00884d9023e1d243e28063276d00460838f13199e183c83b8221062e0c3c00894ef1d3654641a585eb20ea4ec483d951d234a41fa9d8c40300c6017c9f084dd276154663618220a9df0044110830f048200ac6678103067e53bc3558483a076107e304823a87cf0f9c0d19326802300ac307952304824204124903b04761b742fc8221020e093c80d833b1d3641dc789806300be016c00890750806107c83d85750b6e10443e0876303c2546220fc05f0a26188ca3f4011883e00ac307952304824204124903b0476093c80d8221042e120c36e85f906763a6c18b9077020e3c4c031805f00b603c42bd907b07f63efc00894f19af64e16246907c8023144ca9681970862046c0089384890700ac30782412102092481d823b0bf20884083824f20360cec74d831720ee3c4c031805f00b603c403b816d02d241ec7df8513090635ec0cb811b0e861d243e5873929e210c2241c02501690886120802b199e54a41109081049e092480d903b043217bc11b91bf04f20adc24186508443183c83b81071e26018c120802b2a5641ec289952f047640ec121901b0bd641d420195331d36137420987bf0f961d3c2188221274554ce0b2837ca8f351e42b0552f820e3c4c83b82412a5641ec02f805b01e2189c1be807702d23efca9781e10ec254c63a794d8aa5f16dc2dc84b520f154b63e9875929b154ae0b6837caa53183c83b81071e26018c120802b0d2e548c1be816d02ca41ec74d85130bd2406c121903b047617e42f3907508061374a6dc43129b6104aa91c2412102092481d823b237e1842a90c60b04754e0e286843a8c1f548c3078e9b2706543a307c2410056333c0b291ad06fa53bc307903aa707548ca90907b04820094010801d005600b4667952924d654ac81d823b046e182c36e90810d56093c9cf830f203608642f79383056e120c8d0552baa4241eca94850d2a46018c02f805b0482333c12482432102406c2f5907509ba49242db85b920f241fc8c4918700ee4e7a924d24903c154a60838f1300be016c120802d2a4e07843b18745273601fc22b837d20ea0c5c9f055278b7241e422c843aaa47548408382410d361a74361837d00fe059408795232735549611b903aaa471a6c34b81070a8216c483e87070b1a16aaa90c16d08b615eca8fc52320fd54760b684692a3753e42be5519a0fe17247df5513832212346bd415f82da11a42bd41078482544c835815f020d545e010801d08be4912a8ac1ab20fd544e126901b04aa420466782410056091c81d823b0c12542aa88c18b1f7d041e083837ca9f753ec702550d81ca02d2083cccf020e1b0c9f44107862e03f474d81051eca041c0788697068e5434a87c3fb1f7d543602f805b0316046c3a2876303b1542e2f493e8aa1308ec81d55078dc6540aa82c0890155540e1fd906aa4b3052492c8132aa0309a404154ff89921662a7ec7a10ead53ee16a9072a9f3171c83f54f7820a050aa7ac263230953ce2648594a9e3004405554ef848e090c835833b203553b6048917ea9d703fc9bf53ab80964eaaa74c01d0042020aa73c1f70629006e00d801f010553968d68126867b0cf419786aa9023011c91146019066204430053bf88ca4a86291843a8663012c20192a0825304a4198833f0d5502560a793be8127024c04a86508aef11940b085270aed002601a81e30ec61d943a2872d00120472a71c2c7017151be12b946ea9c3126c05d54bf806a52faa6fc0dd0169537601d80e50105536e3e087cc87971abc37f42d387964e9a166c2cd05a619429dcc4410f7e4ee2a6cc5130265530607a8323023502b614880aca71b01f403f938c8547091ca604299853218cc1515249a4921582a6bc72b0f420dcaa6ac14901f6496409854d3849a0d541b954d1805203129bfc16726fd45ae03d916aa99f090c9bb54cd84d209842f840058fa24884002842ca8eb035ca3a409981320b3406251b383b646cc08e52ad88ae4ab28bbc0ed22ed532e01c844d2441343e04680b89087210c687818f1a35532627a94b4a98f0b0417854c58642054408d54c3828e03cc09854c186a6))) (q (q (ReplayFast.packedGroup 6 0x14ac83b840327cd02be74d8ccf015e051c0a981511e2641ec83594f927d102be6bd808b00ae3a6c0788021003a00b408e8107018e034406a80c91f7e41e4702846729de020c83d815d052e41dc057828c852f4e5c789428d80420074016843b035e4fba083cd7b0116015c74d805f203646cc0788011297e110408e874b0f421d2439c8021003a00b466780ab0112021c7b28e05020a04340858f130d56041c83d843f20ee111483c80e3010605b4835832329a606e4839410781e20044a5f8441023a00b49cb9077015f181c21e408ba366015c02f901b1d3600d400880f1004233346658ccf020e41ec0a984dd09be136c83a907d0bce121c83c80d508a24884394872d015e1d2439a87db052e0a3408d80ab06460c740448087011641ac7b28e05021a042c9e186ab1f7e1b1c2dc87330cbe12ba083c4d900ae017c80d8e9b20fa11a40838f1302c254a2083c14708d200d407895331f7e0344198811b064641ac0b681068663011c00887492442528483b8443088a5442083c57f0b8241fa02bc05f20363a6c08384d9022e046419895251af606447b2907d020a04340858f1300ae120c83d95338ba605ac2bf4483808e00d4008802b199e137483a848720f2179c06a84510d561ca43b594cf0905549601084f320f6501e26e938520e913ce23494068663045c26c8035002203c47df818b032e3d946bd907d020a4f5c7898047040641ec2469075091641e422592210ece1d54a51850d0aea16dc0f0420389ba123483a41079d3600d400880f1020e107c789814704063efc0cb8d7b20fa0cc483d84f320ee4f5ca928451089a5442a92c147008e00d400880f1005a48843b3875529461434a9381e0a7af0364245907889e7011c223851329b21d543ac92210fea075c2b043319f7e051c01a8011091a41d4a5090770886122c19880d920f1080e74d8107083e3c4c0a3805f203600d40088ccf04063d94086810b20fa4f5ca7480c701d641e4a92907b0ba615fc2be84f309e21aac83a8529089654be1989076aa4b03ac83c80c7028e011c01a801101e211449108749023e0c8ca8153d79d36017c083841f1e264f5c6bd907d028e011c80d8035002203c4015816b02d241ec8358323023e1d243b7952526a640ec9cb952120ed549600880a72442532c2289511a0ea542e2439078a7af051c80d801101e20094010802b29ba039405a816922fe0a2c83582790646047c3a4876f26a65492101c41f1e26051c0088025004206446bd907d29ba039405a848b2a2605ac0b4828b20f241d483d906b21160c8c9f087490ede1f1410180170825107e01081051eca062c0c88fbf1af60574a6e410788821174233846908c641dc83c907b20ea054c02b8f13020a041ca888f6480af11a483d815308ba41dc078953100ad041e01a8011034e54cc702405f9d3600d4008802100be3c4c0828f65083e041c7df815d2a1654bc9eb81911af641f4a6e81a70916544c22e8e0520f241d483b9533819e0cc2a97c15d09b217ac83a84dd20f641f423485d30afd4f5e74d805f1e26542c8d981071f7e057420f801101e200742f594bf20ea031c8c293d720ed542e667815302a241ec835950b29f314b4a8e51b3805653e2083c10700be3c4c010801d2a5e46cc83c8467027704ec04154f98096012483b9521207546ce02f8f13020a3d9474d80d9236641ec0b0846929f146ce06c818b029e03c426e85b9236554be74d805f1e2604147b2818b029e107c00880f1005a01ec03b80c729f241ec26e94bf009654b683b938b20fd53e674d805f1e2604147b2818b029e107c00880f12a5a1364a7c94bf0afa012c2959076aa5b017c78995298af6548e293907ea727137483d939320f9107e02f8f13005a110420f90770bd641d4226907b276f14ac21d405f805a017c83b85eb20ea4edc226844b20f641e49dfd3bf20fd5466043819700ba53ee39a80aaa9df05ac07594e8a76f017c83b93b729431174950c02d254241fa9dbc05f20ee17ac83a8e9b20f613749db94a120d6137422e814701e200b420a87bf0f821eec3a787ef0e9a4f8421d850d026a0da42b154a1805608640a38047006a0044a509490a9ab01dc1be54a188ba00740168ccf018e46140b48fbf01a203646bd907905524f1c9d253b79d3617ac83a84dd028e0c5c9f087490f8a105202fce9b083e017c83d93b7020d4ee606a9078a76f051c078840309ba104ca9887bea72f03c4a98874280bf107c02f8e9b08d217ac83a9397276304bc010801d0056031c041816d02d641ac9348fbf06aa08dc06594faa72f100c0a38047006a004403287bb0821107e221810680bf3a6c0a38047006a004402f907b08d217ac83a8403083e41fc9cb80650f76104c26c907d0b8215d29cbc021003a031c041816b1f7e034406c8d7b20f22176245907c883f100c078850d026a1d443e0841086cf4eec218405f80be041e2f5907480af118c9dc90748023018c0838f13002241ac12a908100ae1174234846320ee41ec83a841f1d364ec41b3805e883f004483582552102093480d8247207609040158ccf083d015e008906b04aa4204126901b048e40ec120802b199e015c20fc41f272d015e008906b048e40ec120802b00ae08ea02fc4dd08064e8ca50841280af0044835824d2036095484085eb20ea3a6c123903b020e) (ReplayFast.packedGroup 6 0x2621982d5020a3d9402b9081020e41ec22a808b1d3600447df818b021241e42dc80ab20ea137400440ab820a3d940c58455002203c405594bf009641dc83f8537255902ae2dc81051eca062c22a8035002202ac22b90770096494a055d07d020a3d940c58035002200b41018d7b011202ac39b93ab2a59042674d82d5020a3d947df818b0866015c840810720f611540458035002204ec6bd80890212117c09e94fb0e5104f6010801d005a012c02290771c0a038c21d813d0105042621982d50212015c840810720f611540458e9b002203c4010801d005a41d426e94bf0096011444490771c0a141c22c80e30d2e020c9c593ef087504ee74d82d5020a3d947df818b0866015c840810720f61154045801101e2008400e80e9091241d426e94bf009641dc22c813a8c03070483f44df8fb610c2219c2d520fe107e0e08e05019606ac7df4331834e381216ac0572102041c83d845501163a6c00880f1005a3c4c023833105aa41d426e94bf08661434289907f20ee0d6e21d84590e9641e216ac3311e26015c840810720f6022c74d80f106b60b547df841f0867047439c8742883f41f422a8047006a004410184871af641e406885b924a50d6e016850d0a2641dc22b843a85ab53c416a907708ae0cc4789804700ae4204083907b08aa022c74d803500220d6c835816929d2031c06f87291c0a1cd420f435b88aa00d400880f1199a332c371843309be136c9cf804701aa4f24395874f100604d4312835106b20d6c32d86008867047492b856285ab3c4c02380572102041c83d845501163a6c00882d527461d3c83e848d1af64f24a8542d59d36015c840808b020e41ec789804708aa00d4008802b0fb646cc6bd82d51c0a122483c849b019e10cc1f3c7d300c90b56789885d1d36015c840808b1e260cc43b78423004a00ac8df823b046e0b5430890730d461a841aa810f20d60f9c05a51b38056015c8408f13020e41ec0458e9b236608dc95080d5019241e4702951705aa05a4979d07306aa41aa950c04708aa00d400892698e721c7a8d9cf1310bb40ec934835d07dd1f6e2fc85fb2a111dbe01a8011018e039406f93ab1af6381439b841f810e02aa198cf13008e015c083907b01163a6c19890770a26107c7df87db0ede41d23edc10720f6144c02b908108aa022c74d84dd0806104c3e087ef2a0e158a3b7d39f00ae4204083907b01163a6c0238455002241f42468d7b27921ce63a7883a883f420483d8455083d0cc6789833108b2115c83c907520fe1ce43a5c0d9084a3efa39cc10720f63a6c26e804700ae420422a808b006a0044a484425819e06bc70243319e26011c02b9081020e41ec22a808b1d364e6c286841f06623efa20fc0350022065c3998d7b20fa41e49eb82030b721cba198d39b0a1a3c4c02380572102041c83d845501163a6c01a801101e2008400e81330eae1d543ac87a124421fd4063808302d241ac371856302320dda0f1c71f0e9e046e9c18132820f041c83b845b2541041e0838fbf0116015c8408e9b006a0044078804b0892107c83c84650e66046c789816129d2031c9d594bf0eca13640f1857720fd046e74d81071f7e107c83c873308ca022c02b9081002203c4010801d0056333c19880c701a24ec406580831af604c4702816d0eae1d44835877b0e8a046c18b83232036086415494b1057a4e9416b84248663041c7df841f20f23a6c1988733832e120e42e8d7a884b40ec2fd822c883f015c8408e9b006a022c00881071f7e03649d5873d005641fc198818b1eca06ec0de8e0520e6126c05f82bd046e51a2198c04b0022015c840844901163a6c01a810724463efa0f1c5b7020e3efc0458e9b083e078a083c08b00ae420474d8035002202bc83c810720ee02ee83f81a5035e3d9470280cf011a126c9d5873d0175041e83f845b02d6148c2e4857c80bf04147b280350022017c0d38e05019e4eac39e9366815f1194a77408b9d360544835814f2a1d017e24d907f0382381202bce9b0042022c02b814f02a63efc279907a80af022c8d9805700be406c74d8035002203c4010801d015e41ec23484f31f7e041c041951b018e0374074850d1c0a41e4198883b1e2604142958f6520ee023422292f329c10cc63a8874f0e8a1d8408e81db09b216dc2bf410788d246cc01a801101e200ac0b0816d1e2641ac191811b0e861d243a5873b0e9e1dbc3d094a129a641dc839810706624ec411b9221057a0b5470280bf084a20ea198c0f1063b046ca528742851b171c2ba4107a6ee40ea057c08b00ae3a6c0789407023a1d243e2938520ea113420a408b9d36015c8d98d7b011602bc083907b02a6120c078811d0d2e0044016831d06620a34a5f8447052f10ec83b428da9d241ec0a980d101923efc702815d051a0a5c83b4483802203c42208467277252fa198c50d1af6022c02b80f11d3602bc083907b02a604743a1874f063a53a409e81331e250c760788153023a1d248d98011018e532c2f39074820f46cc00880f10042007423485e720ea041c7898147063a020ca8d80c7297e110ca8f9076863b051c008816b29423efc83b84432781041e23491b3002203c4010801d02c2020c0638107297e110c83b852b2a35041e0828f6501120074234802102c2020c030814f02a23efc83594ef01be547483c8e050a1a)) (q (ReplayFast.packedGroup 6 0x546a00bc01700120204286807d003a546c83d408b821a4e7200ec0170a1a0024040802d0a260a5a00bc01d1f7e005c045906a802f037c83d814d01e204cc06f907b029a005c0818e9b01fe02ac7b241038eb21fd43a88745001203c4081811f0646406c131908108aa1b8c2b140ab8eae046c3d080df20f6053400e8fbf025e002403e8011015638140d6907306aa0dcc1ba83170dc64204131901b06463a6c8a2926e815705c405b80aa82371e843bd80df20f6053400e8fbf001200440d781b11c0a41cc1aa83750dc6420412e82632076406c0f893ec820713740f140df803a3efc00b85db275a0022055c3ed03a1022e1f7800904b640ec130901b03e209a48408081002200b41ae808b0eae1dec11593cb0bf210f483b408b81e204e200bc01d1f7e00240789079002e01840a3814b029a3a6c835907b04b640ec04583ef06ba04e2045c00904d2098480d825b20761d5c3a887710f82022c83a8415299e136418b94aa811713dca55833f0be1005e023801101e200b40458e9b0202040c055801702661d543a78057279253c483a40af8552194200bc02d01163a6c08081030156002403c801101e2009406a8d7b016a0a2c09987570ea21dc43e080af2076095c80d907d091a41d42088017040902be07880cf1c0a03546bd801d1f7e04cc3ab877b035a41cc1ae800900f2009405a8081002200b4a5882bd04f208b48bf85f904c610f406f408b803a3efc045804710761d5401a801124420024040802d08a6111484090770c5210f200ec047002200b40a4801d1eca043408580ff1d3600d4057907901b202ac93440af803a3d9407f8e9b029203c439994a30ea21d1408e81e309b2002403e8081272500760579079003a0344241410983e2089a06fd0770bf6420200ec0af20f2011c0a480f129461d5400e800924b216dc9d640af808e052407894a30eaa00743a887350022036483e805720ea123409d40578072112c910401d802200b40c5818d1d3635ec83e810102064e1483a848b007241e406c80ab2441002600880f1001203f4789804700ae3efc0a480af20f2042470280cb01be41ec00e80e91af600cc08d9077027a528c3aa92210886078e3079074827b143483f85c522d613d483e411b815e41e406f907b005a4efa06fc13d00ae3efc0848e05019602bc83c800901fa3c4c0a48047002203c401680df20ee41f4243907529961d5408d40df80ae3efc0848e050196002407e8f130292011c00880f129b21d54a6580df20e904f602b8fbf0212381406580af20f2002407e8f130292011c00880f108b2119422f907720f641d4a6c94cb0ea90426057907901c6120c00480af20f2007483d80df20ea03f478980571f7e052407f8f65008e0044078802d01a2063408481db29961d5409994d90a1a549c83b401d804200740b384650105042606f90750072002407e8f1300ae3efc0a4804700221d943b3872d2996110483d816729d1037e9cf80af81be00e483a8011001203fc7b280fd1e26015c7df802d0202040c05580af29e1037e01680090202040c05580571f7e036407e8f130292011c00880f10e3e48843a787670266143406f90770876116c83d85b903c1041e22d808281bf002407e8f1301e2015c7df814901fe3d943a781330a1a04c439d80d929b241ec83f8167017638140e2907306aa41ac1be8121051902ee04694e0815711042298445210202ac83b40af831a00cc06c8149102102ae667844b08a241d405d907a80af00240818101004200b4667816300ae41e405594e929ba35ec057845308961144222908120ea41ec83b80bb8bce10fc35540af81fe3d9407e8f1301be38140448033018e011c00880bb20ee538439e907d0e5a0534057907a817703f47898033008e0044078802d017641ec0a681e2817741f4057c5d3296d02ae00480fd1e2602ac0a59502815702ac83d845b20ee118483a803908d2420402b9079002202ea055c44100ae41e400480fd1e26011c07f8f65002200ac016814d015641dc22b9075007202bc286907f06b61c7c39d81af036238148398d0f057a08dc04694e3207502be01c80fd1e260534023801101e204cc3aa808b244102ae00480fd1e26053402b907901e254c4055907501fa3c4c0a68441008e00449e494f0815703f4789814d088203c4a98803901fa3c4c0a6804700221c7c045c42520fd015e004816301fa3c4c0788021003a00ac05780eb2a2e41ec0419075029a11042338459210241dc289840329b21d543e884de80130044010801d1d3600d402b90810116041c83d845505aa10cc004815d015641e40759517010641d422c84dd2a5d02ae16a800902ba041c83d8e9b0156137483a81090096011483b8e0508ae037ca7441099d360b540828f650012041c83d80ab09ba41d483e95130866015c8408455011600d400887290e6a0424072813baa0a35ea084ce9b05aa04147b28009020e41ec05584dd20ea41f40458057210211540088433006a1c7c39d815d00420074041848d08ae35ec83b808929c20cc2055c00908660b540828f6500ae4204083907b08aa022c74d8035002202ac0c88d7b20fa069c2468e0520ea0114a4840ab85aa00240ae843300ae4204083907b08aa022c74d801101e2008400e94bf023a012c022800b0e9241dc70287c501be020c22b841320e9) (q (ReplayFast.packedGroup 6 0x20b22ffc65b0c3a1b2c2ff554ba61a2d22aa4c035007213a2aa3c61d0d961b9aaa2c80d0cf1550e32f8678a5fb178497e554182ea3244a9fc1712a5154f68d6812a8e431dec3905261805a00bc930553b850a0a0401845978b5e165aa9cc11109c954de26e900caa6b1b2c2fe553180321d52a97c7e71061335e66b9426a6db4db4a06552d8cca2072a94c5af28b1549e01784192735449e3589126aa4b47dc89e95238b1619041c3540d8d625032982c4b926095486004818b032e3d946bd951f812206229bad3bd081e4dd2a4ed21522ce5272a8ec025024d546e207811109d14dd635885f10692186c0889374a24f1b348935517811606229bad37509cd54562d79459270245a23dcc7b90ead544e0c58f78aa2353e4a87c7a72a17162c31e8834aa133de4a538eaea5fb1b5c41a42c98f02206c164867904364bf2a83c7710e41540e30d9302a9f7153427254f98de61fec400883510b618fc1c554278d62509aa78c03f00760aea28cc6cd0a314c7e361931ea9df1a4432153318d9e4cc2a70cccf0399537e74e8f67032235f2a6ecebf1b32065c7f454d9833a3fa2a69c165271d53060c98f46873709f418583bf073552e6523861d148552c625d94af88da162a9d2c2252749529630e8678a9430a0c1cc485190a2474c1cd54918c3645263619148a8ff080419554799ef23f640c68d8e9a5306640cd8d28a8d31cec27f54258c8e123a8a4c5ef229217c2a08d4111f7d0f861f0938aa8333d140ca8d54a82335ec0c68f648fbf01943ef84aea81b1b342a686e8a80f186c9f7c2010be14fb67e48ea103163db29f4c053087200c29f3c0e9040520364068824a7c301ec06253d980f610f29ebc09f0122124a9e9c04f009a073a9e5c45d277d4dd69ba86e4a78f1aec9d8913b0c2247129e1c09705b54f0631585f0a77f3d549dcc62b0bdd0886a37822123894ec69cd808108c608642f853a58d96196c30e85ff253a1b9a9d1c6f1097620ca9cfd20123914e7630e936883c71ac40f15149841e45229cdc5f71eaa08629cbd1e909824a96952885ea72b1a5ca0852cb84f64b2a9c9c66f05ba504c309538b850646aa8fac6c90daa2ec22cdc6a9061e47d42cd53858b2a165c26b938388f600c29c0c4d508f2164a8bcc4b322f14df61d583a913694dce9b99336a6ef1bcca5745ad899e16b29b4d4250cf14d9e1eb935326aa4cda959d2b323b94cbe9fd9233265d4d9618183a128314d4e1b486cf0dcd4b7e12693d2800b011c002526d8df249b27fac6a91fe91f1632987c48edf194c3b752d38d3a4cb21bac5d506e90cfe226833e8253059409452b982a24f623e9c6d50fa51d6636187588ba711542e952b78d9204f2955c15328fd4a8603893eea53f1b0ca0652878c6a4df2934c5a7256d499e36092aa9097095c42547d1860a1f4209ac14d02690d6e027835a81571694055525982a2530205dc0cf017502b606980ac844309741105257829a4f82307c1610c1d17161e093a6827711dc09d45778b8a15da922c2692a5546f612e9520a367090c9a9517d831a52e28bbc45d278d21263328848a2d711649c5512b81924e0283bc0cf26d140ee06d93649c7b1b04943483b828e20ea331c6d10cc50b3e12c82ce90571bcc415412d82c604b240cc03d1031271e4d589c6999f023ca6f4ccd82c64e3a04cc0e10131222606e94b090bb1b0c96f481188b2499a3edc1f323790d3622b834c8fa70f4c3d687a28fa309c41e983828f8b4ae4a29441f861e107a3b7d2b328a51d6e0cb8ea48eb3085c96f848d05711d2e0ba85888e871d0c32a8a9a8e871d0c3298c628e8718c431686bb07921c346308c650d92169462b874317e209f4387885f23ee16240b8912a8e871aec1e4870d143a16943a18c568e9316248af91dc8e873194316863302ea21145d747398c5a18cc9bd473388d215fa37ec2650df9184612f82188c1f14b40a144ff88a2036c38f44ef89de13fc35541358a2603ec09a40158dba185a002c015000a000c3aa81348c03011c0a6872c8bcf4c3410c45db850a0b5c04d45d384aa0564396456381ce080a27ac091016a46640c444df8c920aca241c7870ecd10fe07180c48877099c8bb4433813e0274328442581da099c17e441f861a00c21f7c1f327290dd62d4871886b70574922433fa8f2104a198c6f925a50b8e03d875a85b70b8c32482da8597198416540ab88ea02ac34d870c85ab09e417982b6852f219c38a428d87460e12116c0e50407024405a41e38dae153494f41b18ca64fea09ec6af288904ee058813984fe028208dc1191d79040e139884481bf38f488b849b222102ae2cc81a50b25017e8979272802f16cc8be4011a4421fcc2b240098012004483b80171e2614dc83f4009805a00240408011052d007601693b68023005c789800900fa02046678011088e110c224907b20ea42042f3951b0a5a4fa2008c01d002e3c4c07e8e9b020a3d9400480ab207609748408011031606447df907d1af6122c02f9078802341fc00b8f1301fa3a6c01a80110096007400480ab2076095c80d825b20d604147b294c10e92107c91040ab8156381400b86011e2502ae00b8f130156032ca8a8fbe8157005c78981051eca0234025801d01fa3a6c01a80110e5a1cf4a719073038641fa00ec0171e2603f474d800900fa02040a9907b2a46) (ReplayFast.packedGroup 6 0x551a4b7c81527fd0d1e35f959b0d9e16944b78b17155a0f5c33586e10caa0ba443188610f02206c3f2882d0cf2086c112861b1906452430980ff0dba0d1c636552586d20c041d8933ea84f4d04aa88030a74b56e437041878626061c1cb5341a4864f04a93806b0061335e027804d038d33569a088528dc30f5c9a141dda84e2f44a138cd50e32077425d83050d9e1bcc3588a3f02ea1b841e38cd70c7a18d42c587fd100253e442d83d129de2c8c55c936d85e6577266bc4bb060a1bcca924cd5a84e321ca138cd718ee13642ba87190d76077418286f32b26153425c86cf0d620f1c1f88b7f06d233549b64cd78e32509c0ee85a519ad46c61b493a499af0c1436786f313920e7c1e483c707e22ae45bf827106d2335c3d3880f02e246c2a92c8350ff628fcaaa8c42a84f077437987190d92509cacb8bc313e245cc59a83c713924ef41ea8ae12a4a29cc13c8758aa4b565c0ee9427178627c437981750cba54943fe880110b653bc2368ba2aa4b44c45d153bd8de61b248b98b3502ea12ec358933710c2217c3e491f7227a5494aed83a705fe4ef45395597a84e1b240ee87190d620f4caf6839f078e4a1cacb55ed8e3207741e9933710be509c4e495f1227a47dc1e983050d9257d4af683d3060a2ab45188b1726f620ac1d1818f032a2dcc42e8217091a0aec1fe8d5aabeb0f4c18295f52bdb12ecaed95ecabeb2ab451882790eb22dccaf9c3a3250d57c689e91f72b3257be51895eda2622842adec4bb060a1bccaec54278e32509c32e95eb078e27c459a81190d761b24ae895bd09ce2ee2af5c84b0e314c3e267930ea84f077438c95eb250e0e7c425528786d20f4c18286c90de656249439426abd707741e987190d76573c99b885f13be44f4acc8a610792564aae7c7192b9b1aec1e39592ab330e9c3e8558387a60c142cc81712b9a477a998c65d0fa5417609f81e52b0d2f8e30e86cf10261f942ff83530dcd07765f181dd180e305c675d599282d07765c98c1703ba077c5fe85198972505c28c886083bb077460b484b8b4a27220eed33710be47dcac186ef266e21840ee81dfaba21c620eec7e517261b3c38c86b109b215d45fe84b90a9a5034ae7912719d60d941a782ff0c364cc482e86bf078e4c0c2f884e70222212a02cc1dd00b2077a28cc7eb0fca50341aa8518abd31b24af3c653239621348978820abcb551c1a985feaac30a04ab055e38cae51123d6c7ad071531063348c409a8f0eac6a355e1875e4acaaefc65d0f89573e35895ceabbb09e4a0255db82ea526ea4d838aabb348dcabc88610c6a20d2aebd1cb2617214c4268835242a4c2aaeac27107524cec9198382aba7529c0958313072d574623a85a5002d573e25c854d19d620d2ae6d13f07154ffe11285fea3a706142d991d327fd4dc63768833106a217c4299370ab9718742fe55c98cd6571e41c95c5a2be47a2ae1c6bf07824c72ae0c65d23d11b860ba8b7f07461b84a588c428dc305d425d86f102321b82ac8c433031155e6378870f10c2564442f43478d7e55e41a354ef874e09c432a94eeaadf12e4ab755bf86060cb2a17c7e50f921ac4a1784eaab7b2184387542d8d9a56f2273c54d09721ac43e487e5285a139a9bdc3d50cd609cc9bd542da85a449aadec6b1097215343989240ab770ba433c55b9a2be161aadbd42d09d14c4625d86b10a9a4c448f455b5906a56ce3fd8584ab6313948cf8584aaaf11b4aab517389760464358830302ea0e8c370858b0c8218f48b98388ab5f491c09b55ad8c920adaad5c657256d56a642987c909c94dc69b891caab4f4fa4ad2c4190819568e358855d06e21ba29c1d3812706164a912c6690e1d20c691287008dc30c0c35887fb10021ffc3e4878f10b6139419483890dc218fc41855a187561c0299dc3a926754f0610c93b12781567e38590a0a36316cc8d8559d83163af2acdc03f007a0d2aaccd15f2261565e5a38b73060a565625d8694ab2716943865591906a47dc98546958dde1a52ab9d5732605135626a8598ab1f44bc99b558d8cba194c959482f905e2132ac5d15f239d56263d395888d2b4a1c34a883510b656264309428a50f18fc9435587839e072c04b80c4ab0b11842bf552d8bc211b4a96553b8a8214fc35284d309a2014ca9d5331968e4cc45c9522da45a44c2ac1cc072b0344c45f144d589aa135ca9dd53b0ca155fe10086bb25cd0c7607981470639545e21995169a7f067469f557da7d2519293bd277264155ee21e853ea2c312a48b09130a83f1b3ca0f5531aa6204ca921c041007e17da375c6b10f921f9437586e90c361a2c92185eeaaf30d94a0654fb897253eaabbc4b90a3155d623a8492aae7186c89355718bc219942368642a6571784995556f8a9a449ca8dd42d09c14ef610b93bd2a364c7aab6c79310b1043e029926b28ee043a6a3c3050d6a351aab5c455002154a60c29528a9df53bc1c455698b3e54522cdc30d0b35559e20f86aaa5fb1ad437684b925f9351e25c8d46aacb12942ef55638cea43f22e6d5630b8617347f455639fd6175c8715561846a4e4aaafd13117d555760c88d62aab704644745559830a0e62aabc66d0c85351e36d8d46aaab05d4a58555383161392aa8c05100a61862aa7c64f05691de611387790ea9529632d94a4a84f1b3c180942686631b0c198554d844a))))) (q (q (q (ReplayFast.packedGroup 6 0x4cc046846f0e9e0b2c27f849e922b0f4c36786b109b24cdc430885f0fca44f448a897b12fe28dcacc8ab12606085c42e861b26e61b941b2854925164e541a186a9061a0c3ca5a85430a8210142e185cb23e2107c0588492a74b2dbcaf98a2ca73b07740c383d30d9e1ac432e933710c249b62d7926ca6e307240e583df111149b618286ef23ae516425b8171106a18fc4224ceb93c652e49a94ce587a656649b289e2922b0f4c9364519883e4a2a081c66b0205061e0c386b1122a1464607939d1845146636786b10cba146425d92c9180615348f488610fd61f9490c940d06a255e228ccc0d17f614649364915830e07749b893a5122a30346758be8922b1b3c96486b10d9e0f3c1eb86530cba2bbc2d881e91402472c42a885310361e3c5f18b1f18122d1436e9561240633942e88914a407194c8e588530fca1b9c90191e4922b19bc36e8915122e186c5b984370d8617bc240953b028204fc8f382f5050a030c1704ce58cde1b7432991cb10a61f9442a881b122a245c9a0861b16e610e49818a7f0766339408784772351043e3619149083e022c8d6810ea77b030c0e65371830e4dc49d2cc0f18461ac49cec6532396213490a955e860f17941838730a6e31ac499b885f23ee577c6069369a2622fa29a0c6e50cee1524ab251e7a4d647c4ad380308bcf47c48f38030830f179c0c381dca6230d94088919c8a8b09f415b41878a8a061a970c6c325c115161ee8544a4db1ac4aef4545830a15143278398830f0f740c285af03d24f4c0c39457039601c40a145e783ba1ac493693111846282c32991cb10a61f243c787e5163e2d3c35885ad180a12e42a68b17224e503427081110c360d94207834310ba085410785e6a62316b4988851918054c4635895e89397272c426505d80ee4172331c61d0cc549b635885ad24da308c5058c050ca6472c42987c90f1e1f9458f8b4f25a71b0c657526d8b5a1ac499b88610fca49b4893940d0c360da42d7945902fe060caef8923124245245a6526dabbe300a8f3c419091d07760ee83e311f627c447d8bd12bd62f0c0ee83cf277a0f745c94caf8d6255ba636c73925651e2e25d878a91fb213431d91670f4523ee47e86b103ba0f3c3678c6d11f6305c51f8c870de60c1425d8175190753e4a8795da98db1c6435d81dd07c6564a58fc6b12a492b8642991cc94a309bc174829c91f723ec47ec3dd03b923ee38c8ae111f61bbc36781dd079e1ac41f183eb07be4cdc42f913d163e57ccacc88fd0d7e1c345e58a51155a05d44154bcb842e217424682ba963f07741e7933710be47dcaf748fb95c21c640ee83e3163e0f7c47d866b04e621140b8914c96e719bca114b1f83ba0f8c38c86bf2b252b860ee83cf266e2b84603885f23ee5602570c1dd079e4cdc43087e50f1e280c38c86b115c22d1c1b4830126a60464abf832a95c307741e7933710c21f943e487190d621afcae8956f17f923f61828b73159e12ec0ba9511105523ee57889cd2be62b3a468c369281920be32391ea90330da408c83a306511e2e9b8862f0c6a20bc8e5476f8cba1dba1a3d3e90c3107761a381dd11a22f3c5e886c9077a1ac426c8b1f178612ec4f8865d10322cd408c931117721e2c99682ff2af11e2eae98b3513e2519c47e88fb14e60eb475f870715c20c4c3c5952723cd2b86a3388fd11f60e5c936818102fa1b749a0481997a2197436483bd11fa23ec35f92fb259e0c2c5708a73072e0ba432a8171069e571c10a8bb91032570c97086dd06ca4e745e54b1f868e23445e785a503ba0d1c4688bcf077a2722468c34717a21b2446892c917852346364834703ba1ac44688b3513e20ec4380884d225e48945d14b178d6253ea468c3b911a126469d9849508be12d2468c30b28711e2ea338399072e1924144869d11a10d1e0ee8347162e2dfc3c5915d25a605c451f8c43132245c4643499182320c0436786b109761b84a5888410ff64d4c3e495b68f170d1c58b8b7f06020da44c8898f03ba1c641de86b109b22ae451f95d302320eb46578329195a1e2ca0f84bb0972321c8e98c76962f0d1c4c8898f03ba1c641de86cf0d62136435f92fb259e0c2c8d58b2315720e5c144865505d219841a7821510324b841b2817d29224da240cc0ff199a206409383ff161f01dc17e434f86160d2c07f9408868f0d1c0ee8719077a0d3c996915d25a60bfc386817104fa564c9898201282e1b3c358886110be1e3c3708b7314620da408c832a869f077438c8347077a519c35d834f07320e5c324828911a31a8c18992432a4e509a1a7c719068e07740c0834e8dc347dc25d858b0c7a4e8a1a7c1dd077a1364ae9834f0d76490ca3395272b261b844688b0f1559234625d8b168dc31b3c37088d102fa00c258bc1712b712c3e5b98a31162e0eb408c83d71d690d3e1de946713921be4141921d25820c4c35d939b27621204328866f278e08849e19340868f077438c83bd28ce136435f92fb0b8a4b3c18591ab2b360e5c8ea864f051205c41a3834f07ae23440be803122921974a0484192b8e0854587926b263a103436e84350c550d3e38c81dd077a4bec2e292cf06161afc1cb91d523560a241a384bb02e21b3c35893a506160e5c0b8959b0dde1b3c468865d266e571c431886110be2c3c40a87e523ee4c742c586dd0c7a2c7c41a85ff069e) (ReplayFast.packedGroup 6 0x47dc998428d87a62a841db817b228e0a32237c1991c950ede0bd85830d9e0edc51b89bf0992167413884752b050ede1e9933710be44f42c1959904362ac2146c3d3266e217c89e858319ca0a3435983d3266e21843cb83050d9e0da41af83610fca1e3c9a986e90c36188c2a483b7146e13242ce86c10a0a17c4088947e876f21843f286e90f1e0e8c1938695065225e42888756851b160c5bb821b8d8225120bdc3d308de05ec55085830b2a086c14686b1076d0a362c1821b062e0a2c2ca828d076f288c0ba810316110a361e9933710be19742c186cf060a12ec64193a30d2a227444c83b70c7e178c2f287b1108a05e40bb801884370f4c36783050f161acc18283d3266e217c89e86cf0f160a34511836910c21f949a9861b0d7e086a146c1750519086e1e9933710c21e5c18286cf06be086c3f28c83281a33ac4e884ff27491e2e5b38c8313c51afe2c088610fca1e5c42f83d30d9e0c14081817529e605e40bb8a23113a22641b493a3281a178c35f417b88de0f4c2c1859506fe05ec3c58aa18d5e577a3c5c58318b6160c3c58b670b2a2a84584d36d16112a86a9f81028f170f4c99b88610cba1b3c359926c88df0f4c99b885f0cba160c2ca86cf060a0dfc55086b102f6320c3c593a3113a22644df863f0bc617940f4884502f205dc02cc71b0ec2016466083eb07be11bc65e4aa187a64cdc42f913d15421abc9be876e95432a84acc8a22943353341be4945a4d249f2445c08b06291d6632384948e931acc9a945838b2a50ec2c146bf8d9e0d7c1b086e904460534a9845838b2a0f4c36783050e2e1d6432e933710c6217c89e89452846221c4458a1d1432276c35f89c90e9214644da8583291e28321b6c36d06d6488a2c1c68f0b061bcc13886550c8528661e9933710be44f443087e50f2e218c3ec865d0d9e0c1437983690d664d4caa3835f0dd2186c50f821b0a9e286400a87492bb2283421185832a1f12a424e542387a61b3c5e5494587a64cdc42f913d0eb2543c2ca8a1b128a251cacc8a9928461afc28c82d2a847508c5af4bcb860a05d43d287488eb31c5ca8783d30d9e1ac40ee85572b7a4cdc43287250eb22b4c507475983ba155c35886cf07a64cdc43087e50dd20da4372861b10ca1c9442f913d2b7a56645698b5526062a3228cc759042e2f2c13f946307f21462641c1751905543e2ca884aa8470f4c367830506d21acc1d195890f1e1f94a11550b90ca1c9456954d58cd25172641c6f30d6212ec64154b988c21422a47d58b12f91d261c5863b0c821d22a0fc12301054e761b4832aa6632a4c558882f88da1d2a3e8c27905651656a6a839f07a60c1436785952b121f943cb878f29724cc441787d106d21acc9a98329064e0d841af86e90492153c4bc87578eae20ea4bcc1f1273920be32e882f073e0f4c36789789883153c2dd4979a3ba217c89e92ed02e2489a417d4d5073e0f4c18286cf0b2a56243f2879729724dec9988979161230b455083df0cd20f14179827923ba2d9c42f83690d6644f41af86e925da086c2a7817105ba20bc6294595a6620e7ca0f94b90b2a2df41cf83c5156e09c462087d28b2b0e7c36794b9283e4cc42ca94d50fa30e7c1e9948f0cd2477442f913d25da1f44a7954d5873e4f0aa47cb59078a2a4a2cad4d507a60c142ce84c9073e16bc2ca8171291d53ee42d88670f561ffc26091dd18db18e42c547d1873e1f441e28c6d137d53e636e834ca9e72ddc0ba89e28a0f131c2b3853f0a821a5c36e834d0a0d53569988979073e5354a5c865d0fa609c41e28aa0a9731b3ca5c54d5a66225e41cf86cf283e2d9ca5cc6af11f9507e359941ea923187442454278b5e53ca9cec77104094cc61cf897907920f1ca1386b3273a52e42649330a84f0f1c1e4839f07a60c1436795890fca1e3ca48942729730f4c18293c314be26b40ba948fa91e4cdaa48c39f0d9e0f4c1828695096e5244998c5a3073e0f4c36793310c76477442f913d25da05c48a85491873e0f1c1e48979273a0e7c1e983050d9e56243f2878f284f0da4a11d3532afe0c9aa0fc39f0d9e0f4c18286952b121f943cb878f12f20da49a983290dd20d84079814708aa1444a54539d96a24e7452e53c78d1e162a943c1752a1525e694389790e314e7613886690fa54a1e4bc88fb073e0f241e392870aae0f4c99b885f10ca44f439287d114b62b4e25485ba92f30e7c3588ad307a61b3c18289790e2e4e741e2959515624f0e1389330a73b1c5c4bc839f0d620f4c36783052b2a1ac4569928716ed31b61e992ed0fa205d45584ad38d9e23f24bec66923b920663588305103125ee1ef81ca92f31ac41cf83d30d9e0c1438b8695250e12e447e85ad16de19741e287d304e22aa247ec30507a61ce437f88fd18d924566c38fcf031a3dc2468c3a315a513fe36e866f0c25127e03c94d488df09c432e82e90fa60e9c4e842a58dba10dc29e4187854a19420bdc1dd0d62061c1e9939d02f64cdc23788610fca577c63888d116ed11be1e986b12bbe0f4c99b885f227a21843f28c71224e186c9818ab12b3228da0bdc91507a61ac4aef83d3266e217c89e88610fca1e5c43187d90f02197428683050d9e1ac44be897916ee0da494383a326a6568c1b095470dd20d7c30d86231916086c36e80150c2630ec211866f163609cc41580fb02f6)) (q (ReplayFast.packedGroup 6 0x4df248ec4672a010db61b693a7123a44bc60c9417183924761b68a8317fe20fc48e85a9051a30645a48c1d0d92153c35989c30dc924765418bff17e6152c25c836d183a3064369925512372184a0b436d9836194c60c86af239630645418bff0d9a1abc5028c110a9e214c3f286e50c36215c3928b95123a246c1b6927518122fca5f2c4a90ca616ec42791ca940b30745028be517e62a0c5ff8c191813153435a84b90ca6472c42987c90fca139427091270232103c30d954a97cb2f9410d8c0915062ffc9d2c46d0cd24e5a541ca8318224e9438b8c1aa74b2a0c60886fb27492a0e5418c1ca74744c408c84bb29312a0e5418c1b17ca4e8c60c86c90e1e217c8fb940b181244c45f984c70b5221843f291f90d89502e54195d1183547b61e494369507306460e8be527461b2438788650e4a2a0c8f68bf2950730749d186c90e1e217c39186af2396195c541914716924be4502483386021ae441953a5a74a306a9d3c7171821495635887c90fca138492a86e4a74b194c60d8c1d274a16b460453a5a3fa2f929d1c65d183948fe013802b03111d4e121923e80271d4c3bb8012a6eb021c05c42af855e158a2c7c6ab0116163c0c4536d82c6464a998c1931ec54c3e8988b5aa5bb1534420884723ee1f8c3929321162e062c2de52d38dba54f295ad27d11f6469471e52a180ee049294ec4c1239d499e2ce9426a4074514210940aa35318043c2518d821e1bfa660c0f3297d320e378952c96e71ad4ad04985832e53624c0c069254123ee10d926690530f149b648198da625f23e8c6f7261d1ea637a932486371acc18d47a185e61f42317d58701c2073a2cbc3a3074e299a28cce71202512f63fd8801106a216c31f8388891f0f1428c422382ea4c82052c4bd0972029402c848f11f6155c51793a316e2573c11144bd8d621b3c18286f3097a20d45708596897b029426c848f0aea23ec2ab871919de1c2c67087070c7a12f402c86cf0b4a49a492187fb106e261c51c93a3074e2de428c8ab28b2f123c47d85570d62016436783050de620cc42086e906d2165c5c486c30ab9165e24788fb0d9e1bcc18286bb0ab912f624788fb0aae029402c86cf060a28bc9d18b710e320a3425e85a518e515762ab86b11066330225ec6f32319123e25e848f096e156e2d791d6891f12f435886cf060a1bcc23a859f0ab615742a691cd10a61f2441a84e119de103c2ec848e8abb029435880590d9e0c143798a2f2b420eac429884d106a459c31f880f02e2165a2adc4bd0b3e029426c80590d9e156c2a6855d19de1c5c2e385d9134e26a452591d728b24e8c34d86a909ae2e249eb85e72292083c0af93748abb156c35880590d9e0c1437988330e6221043f0940d06d21c5c9698b888ab7029402c8717190112f625e86b100b202943178c7314721534ad093a310a62de425fc6c30f921f9465744bd80b21b3c18287171926292c64183d12661088e25d84b918e5029605282230e310a8e03d92dc814b5744052428d878e4e9a111c5ad0149043e9198cea814b029438c8059256a1b3c18280a5192616dc51c83ab0d625684426916719d62c74429878f10322de43f288551036194c4c089850de607a42d883df187a197c08791e50dca1b9c901867701b615242ad855d06d60f14a3a872b15661e84aea82a317c633147dc9017191a1cc4304860b096e14f2087c6c300b233ac58e89830c36187498185f1191a2acc1078b7304e2203c0b881cd0396030c0a093e8814b1c5c02c92b5147223ec2ab93a316f20f1c4c38983130a1b3c35d870d0a322acc052810f163902961d3865504e2155c9d186cf07a233ac17487a90f4e1df43c09269053e0a6c41684bf097a0294111828c821f1aec1e3870d2352043c94e8828a7471ac43678369103250ac37451a98d760f1c386936d156619549d1810f8d761bd44c389830c3618748e285ef191a083c20c84810dba19bc5b991a9021d4e8e61e937d8cbe12a433b52b58c5e4ad256ac3d115a94ad695a871911f61b3c02c83050de64df48c6c175097649a43fd858b0d7618f48c651ed895247b29bec4bb24d21fec9a9d131142d4ad695a83d10d9e0164182871714964cc659486f322e62e240ba84bb0d62312c32f846d2aaa1ff43fd8801106a216c31f94ef07122b0c1cf936ca56b0164367830519061c5c525529d8fca4602936c6cf0c3a4ffc94e9180a4d31aec2ab86b10f921f9465e5255881e186c93f462f8d621b3c25d86f3060a495431795d6a4ab12ec41a8ae0a31b155c25d86b127463302675c30524a93396370884099831cc442087e1197b546c8c04b0984e60e0a550cc570a9e31324bcd13d23ee526a4a2c4a90cf51ec637b866f2319160e2db871886db1b3c372836d0dd1016602c85b70b061c621b6c6e30b7a16ec06c845306d91e2e25285ba8eaf120c0ec46c58d8249d4210861b256a140235fc3d32bbd01662c180590e3116560a694a889ff12ac24e428d806e541ca67417ba606504ca02405987a62a8402c828d02f6160ca1184ff228e278a27fc3d3266e21843f2841d8d66270c9a943b78d8a1404282841d283d01661e98aa1051a0f4c99b88630cba160c37983b7137e09c432a884502f205dc0f480590c8611b450a40598b06226444e83d30bc6179402c43b787a64cdc42f913d0b06566499b885f0b02) (q (ReplayFast.packedGroup 6 0x120c0f054d181c61164a68843cac230b0c178549f80f201f4a4f80b4ac1f4d3436194e4a48f491c0ec44ed89da13e4355560b844a2872b04d499148d581e4fd9607140d0a9e15392ccac0f581c50586c313ae1ab4364938510c21f94b0486e8ac0f281cb0394bf2c1558361918ec2ac0f282c50396072c171b044fe56078d762824b0389ff0d924b242d68a00ac0f581c34d86bb141249548eb8a00ac130da44f356078d921aec50492c90b5e2802a67c717141144263a489e6a207442424d910286cf0d9c41d41f183e2017402d877b0ee2200c11594cf06d21892216c40308591de63bc8130ac0b1114910560388924882a82c18d2a09580600782268907120c17855ff93da01644ff459581f616528d1c269234557f64f095fb93aa01644eb55f99106225c02c887eabef03ac25a4cc1828e3302afac77b0e7d333627d8cccabe712e42745153a2a620eaaf8c0b509215476a8e80b4abdf119c25a55ed83ba1a52a5bc465296d57ae2b094bf0ac902a604480d301511ca602482490e511d5e06b875705e1578e1b48a84a3c719e48f18700abbb576c5c48b4f07562792aedd5db07620e8c61155db94960e9450555d9ab9e2702a92d52518d52b5656a8b4eabaf573c56189c12bab0eac54455cfab9e308c1d98a0aab9f0ea41d38a4a8473097411c55c386464ae2adec65b0cbe3112addc303074a0c9a817c321064640baadcc2a32b6f119425a559fab3e1a52aadd55b1145569e5248b87023231a2acdcb8914960464635531d8d86566c98e55a3948a187452455a181a2053c0cb81d8ab3f0774632558b8b6214faac1c65323f908960ee8224aadb16c40f49586a8931b2435894bf25865122ab3c4c7241d542e14480c5038d335666a86fea9f713049685451899e5142a7ac06d00d215f2a57d50b270b19a4a0a5169a70245a49c2542987621c02a05c3b125f255b419653db807e53d200ec45b003a4e425f9c30b17e54c7e17982b49933567c85b4c9786b208aa083c053020d321624f83fe972b0c2c5ca4c75877a564c34e839498c319ac64a4c3f8cae5782609c65707661bfa5e6c3af28892dee0cb8d9092f31304a7d89790716217c31d91dc956b1304a574a3b82323b7234acc99044b0894609940b179a325c61f8c85044a304c64c85a51476564c1cf869518c2489c0b8931f10be44f41c3838504e20c0c55a82d316f51a565e68c97187e32142d286950d7231d234acc3f190a2f3464b85a50d2a31d61468b7a8d2b30fc6428bcd192e28ecac9839f1932089460983030d2a574463a4a3b987e32145e68c970b4a326451d822518261a6c361915116f605c418183a3070a216c433931e88f71b0c37b847b2acd1a5625c86d30d294de69b2913f10314dde0ba9376987f08946098a3b02ea30fa765c84d0e0530fe61f87ff2b0532567658c950d0e4de264ad1dd0d023b2a5e6cc99179a1974329822518260f4c36a91dd10be1c8c51d82252802304a61fcc99044a304ca058c9910ca4c7a590c6d52851263634386fe9317106c405c6c127351b86329932e844b202cac5822506160f741cb422593160f745bd880b2b1648745908bcd192a08949ed823f187e1b8455a898d20a1565e36183ef046e096c1a2498d875a28ea4c5c80b2b164874370898d13160f741cb830b2b2b4f6c1cb83990d3a1a8c189864905124e6ca32840500610e7618882870739562e1de87189017202c0c28c849017326461f931f10be47dc0b8880b2642325c6309589877a50ea98fc713179931b68979215098231b48f452e7a5ce19e261fcc3f16f64bec5908bcd07ae326261fcc99263e30fc3348bcd0daa325c35b86e1156a0ebcaf1531f99324c7c59083d717994c7e1e783bd28ce26344c5938b251e487434e8313030200c4a9386e184fa0efc5bd931f192e1aec1e19589079e0e541cc8bcd05fe05c464c86d5187e1b8442f9224ab134c7c64b83c30d760efc5bd8bcd19320c0436a91df10be1b840b8916e8dc350ecac98c61190a1ae437053498256529c9a4531f94762f3464c86d5077e2dec1d886b7263e1c02ac1d5830b114c7e426912f244a30fa1dfc3bf25170e6c185931f2516451ca69558388da30faac0c20102220cb2ab2d5650dfd55fea5f8c990a9631faab7c1cb012e073aa27c6c30616566ca275565a4660e229ddc517243210bc1a893bb0261557e0528aee8ea701243a9554b8cc256ea8bac6cd22e954fe0528bc8aa7702945d455318b621a6c34b856f027e1502a96c0a51781549661180a517b52e865d0805917c1546e1eb92b2a40f0f5c903551197e201645d7550781b6035414f5501981a01645e34bd580b22f52961d215258553ce898915f24492eae02c8baaa9b32f7402c8b9ca99b2fa402c8ba6a97f155c0ee54a98cd219ac574549b874e29daa4cc05913ed51fe1d983a913f926ae97d89aaa87348dc4fa4715a3b21c52a15d131189123f61d488fca84f2b8c1e98af2a847273c90489f48d1b1c548ef863b0d19507e1399556a8271f8c403540b87a62f325f9c3b917e54e9e9048bbca4ab1b4c9644c1d8cba1c52165c2e90595306e36a88fc98330f5caef4c118ca64fc2388c66b04e60f541d5871116e530264208723239925be904896f10c52ffe01a803909d52fce1ee9438972b0ee41cb4b498cbe19845804a83940202944f74a059386) (ReplayFast.packedGroup 6 0xec89451f1807647c2905c03b2415465601d9194a32f00ec8cb518580764612018c03b0061020e01d8082a68b0914128904a9bf309141288df8a09309141289048a67f29ec54983ab13654c76a1383d707aa2e5a985c7150e01474601d846523a14c1e0a58130a60b16dca2452b5833254826d7c04b1b5d4a4e0669610a4bf059cb07525986164c724bcc6d312f11d4e01b8752a4870774a88522d8d824ad28f2c6f1283d475e35a922ca3371adcadd51738d624c124abc0f512ad10b6221842c8213090c08451578196343a5a4c65d169144160649374868b1b0c1a2434b8d860d2a881c6f329dd26463238990a1771bc49854fd38d664d9a27ac0e509e913fe32f84fe954352fc550434f8d860d3a7e0c6b9267d3cd637891729d3b1bc4aab4e298d924dca711c6c32811383612894749c030ab42b14daf81b258126d6c3b3075e2792418c3ab10613356391913d06064fec319838299831ae49a24c958dba55424d3c245252658424cec15702aa1ba24c7c51301bd260e79a849b1e75102e8eb84752336102a4accc1123b257024abc19329890d26361834892a7062c92c493d927a36cc2238dac927b11142288dae924b1254249845f01c612d2054c293032a02a248ec03b123913b60b384ed2c1d1c860248721045124862308405276d247e01980c90e3d1ee609887b907b1244637c830b2899242603d80790c55240e35786b518b11fe635786b70ff123ce068950491db112c229910491d300d40198d1091cf53f409b48df858a0b0c82f48db9c1a38041608e2291af0bcc99382db0fb6137a14cc65504de0ba414d40a7814e0bbc14c48d5805200b40c448cd829a052c85d48c984fe02c415a48c38d860c3c1a544eb829a04ca271c4eb0d0a138a45fcde71f560b0c7de486d9faa379c24d8fd28f8b00ec027925e80eb033c24d80be80e70d54a61406f8c920ae2020c6af23c900fe67d81971b8900f66e28e8d058e3a7201dc03b0d86490a01dc8c32c2600f40378075134e24f435b87c5131e12d42549613007a269c329886d11b6198401d803f0082473442a881b0cf60b9c1748073117d228e32784908f8b233442a881b118621348b387c52c2600f44d3865310da236c330803b008219dc45184a5092d228eb09803d134e1adc43688db0cc24794464892506060e9413983890b3e228c0ba8982919b00f4b0989a711861adca1488a2919300f443688db05ce0ba445f803b007e2562462c3231f3d230e01e88e8916b065c0c58d42915b04642ab8edc90e321c485483251d6522a63858fd890f7440c71440719d3a35f40cb8fc0807b584c038887b007a22a243dc07111ce01c44ce86b310f600fc02085f30c364d9c48147c58c361f12455c3250646361a454c903124201644ce488786064dea2c8c591031121ee43680712c26235a438c31f2c191f1601f80410be51afe1d2893880e7553c248407180e201cc43687c511921afc46247c580e21f12039c6ad248501c643d886d007a01cc43888c3075e01c2438c87b007a01cc4ab86530cba21c447988df0daa0f5c484487190f600f403982e90cba00fc02086b511d901ce4ab86530cba21b445488ad116a22ac36a83d70d6a247c959407192ae21b403888cd116a237c35b891080e321b4038806f00e601d435a870110a621343c7912f110e244446288c310e22c7c46a49118cba00fc02082e911db479430d85f2910f21b44a988a890f700ec01f827d07760ae23e2c9570f8a244447686b518311f1632983d512720eac4ab88870cba1ad43e2887a98c31ad4aef49a182322c5a49cc3d5127125661dd82ba92af586c37d871892a74824456493984e6318249ac3a91929242635b95e0807b00f401f86c30772455a47ed1d9239922c636a88fc8cf3197433c489b83760b6a449c047198121b6436889313962422436c89b10da195c983889290db224cb0c890910da22d4b0a891100b223ca436c89b112622c497d9615115621b497c88530f1e2c7c456491f876221b2458c03b007e247c4d088b0923f2424449803b007e01644d088ac9203197445cc6532889224e44d96191212254c35a8893117253c4b0a839f123e1c04426912f246e2402449c89b0cae240449a83b3112524d648486d5113658644a986b5288a19a449a489bac262674484889b10c224e244dd613133a5884473889b0602240a44dd6192c26255c4ce962111ce1f9466a889b073e1e3c3588959267d3356b09961912ae267466a89212c42239c01f804125821a7448187490c3617d266ac37f19a924e69c28938ac4f0b848df82daac4358844844593899216742d78592ac4b0da41808326ac47011c94156219206016497d8920ac3f19a4a22561d875e4ada484d6191211586e01e803b0082169c28185d9092d407e149901eac3300fc8a2561789825072b0ac3bb29e155767d083251f9d556e73b955d1ea154de7fd95371ced24264849614a63f346c735818d1cb13ac60aa8eac99ab240c0528920934309e498f49599206239c1b4899c921324244d0895925f623a41b4830100e601c41be83db0d620a0c01e88a32ab63ac466a803d007634641cc8ea5034a585a66ac39f077a0eec66a89a6ac2f066c7344cd5917e195c66a5615921225644d080a512491ede91087b6a9e30bcca7856138d76490a172c051009a193c32382e48907)))) (q (q (ReplayFast.packedGroup 6 0xe622aecec1064640c2274c32103323f521abd0a1218e0d4c829432b877a519c4e486bb0e2e0c5c66a935d2b3e574c1958c9126de31a452495a7097615741fc83fd17b20d5c13e82f3262632f415684e90f1a239462487e309520d4c75547e39cda066c68e478d9cca066c68a44e99d6a3a941a98e9086af0c0418b939b1582103c1d684e91d6a32b475287e106ae1cc22aeccd5077a0cac6488c6909760c5cad38a490d764dbc4d195d313924d74a33878d0aba2f623c6c3bd28ce1aec4e486f51b4d1576180831727362b04207848d075a13a475a8cad1d36346c3f087e90e620a443c98357064d0cae1de831726ba519c35d87170aba1e3425d94bf06564e6c20784e10fce211c3f189f919cb0da436786e88fc712eca5f831726ba4e6c20784e10fc2485489881190fc50cae38b878d297e0ef4195855d13920c5c9ae86bb04fa4574996915b02e20bfc24685ef0c3633946d489f899cb1b3c67287489b5304649d187e38fc62ea23c6c3bd28ce0cac4e486bb0dea256c512878d1b4f09f4996915b0d520c4c91d80b127ba123401885ef081a362e30193ca8f1b256ca3389c90d760c5c9cd9527154612041d6878d072a0e6418987d7830200c23c6c95b0c920a0c435878d1615157638b8cd50d7615723c6c2e900110cae38b8cd50d760cac2aecc5d14722f24a5f81190fc50cae1de83fd07f2272438b959f062e4d74a3386bb0aba2ed4512830106d21f5c3c6832b27362a8c24683ad1f9e0ca40cb8d86865709f49898201055a0cac1938199033a355a3ebcbb50d9e0da435d83170fae21043a495470dd2186c633854f238a315430886dd05e64abc5a48c2f084611b4a87455da97e362c25d86f106020da4367855d0dd618f4ad94d8b93f24e8c5d44cd5877a212a3f1c6b906020da436787e2997b480411b47e38dd221043f1878d09c64cd41954bffa972141256ac29122f92b1e56a83d307ae2b1a570c26504c20aea528c0f52b85267e1a2830d046d04d60238135088e4a023f6c14d0aca1fb4275499b874a335231ac6390c6a56d24cbd2bd12e91de61dc925880271ff4400885b2205003e12280130e7a02e4006800f0ef126561aa813693271a8c37b922c9313097c1a248338daa25d43ff86ef0976161431c863d23ba20cc42f497590ca30724b8c5230b690e2e18281750715257e6d1829520690e16349838492a326f44f09365140d253e0ac94d69267155c65e492f8c120fda47fc1e703ca020a472c0ed29024a6c25a48d388e6103245bc12500560862447c033007236ac6c586e31b4d21ae37c865123320a243c8d52700611d7e0198037007200d47448d13091a3a123aeccc10d721d72150c6b705411d7625c952e8c6701fc9df419f806600d40ba8bff0ebe067a1cdc84923de49ca196c39b12c20cb417b8950865b1c5c4cd86b50c661ad44b0832d0b5a25d21cdc05f0e2e266c01c80350736254435a8933133e49cc43087c92be518ce3e48ae0873724cc36b8665085649d430d85fd10262184917899e854300dc01a83a52b7d017e02f898910d61c5c4ca405f932e24bc02f875d225e4e144c9405f911e0a844b8886b132a00cc01a839b12be017c4a79227287605c41cf819e87370a844b8886b2ba2265202fc92f132e00e401a854b09c6017c3f042a1911e0a841cd836d073e265c4c9941710c621843be878f0c6622dc32a83ad14a2239497d88d28c67264c01b803511fe4a2c47286b306024e721cdc9971326016447f42a1806600d415086330c620e6c1b68175033e1d7490a91670b160f0e349838887370a841cd8655116d0e6e1cd83c28ebf1d7c25d87c92a910f0e13e886b132a0f0c0198039006a1e449a48eb71a36123475f479190d626541e1943a87370a84318862d006600d432a88b707364b3c0b883cf033e1d7490a912f0b161a2c8ee899685430a843c8894f0d62264a5ffc6870d0a00cc01a8175033e52743ae479185421ab44358995287616a40198039006a10848a28da91d9e0ac41a0939b004e00ac9509182854321ac4ca8033007200d4150819f0ebe1f24196894f287616a421091451b523b3c7c88341232601dc938432d89765522150c17102ea0db44358995006600dc01a83bd07ba0e5c5ca915d07320bfc47288b704da0cb43c882a090d721ac45b8657111e0ecc5ff86ff109a44bc47f9211132d2ffe357899290d7223c5ff836d10d600dc01a882911ca1adc181940a97ff21ac1798037006a0eec97d83db251e487447288d705fe068c35b83ff06ca0cac3c7885325f2223a435c99317fe19c44cb886b281225c437b84750b3e4d5c9b354098ca650225ffc9890d5e194c49791cd10aa214c40d87c926fa186c93a894f297e2ffaa04d1fd125d2946019803714a14fee0a58355260e53f48c85157858a455a9f4c23d047e0204017843c807700ecaca447b807611ea083c03b020d45a601d9168876f00ec1db51e78076479a9dbc03b2af90d1e01d83468bcf00ec2f353838076515a428c03b10a1123e01d848ea6f700ec9c151d38076474a26ac03b09a94dd601d9568a6e700ec9f45149807645229b3c03b2a2945e601d91788b3700ec2cd435b80760d6a20fc03b083d1bf601d86fc887700ec21d420b8076082a9adc03b26b549ae01d926a85eb00ec17a51b5807646d291dc03b24753fd601d8ff4a253) (ReplayFast.packedGroup 6 0x30264fc8a490a360294199869d0e1a16a45124be38d9216a42d289eb13de1b3e358866d897618d4abc451b861619b450189e7140e1b3c28d8a0901421a741e38a0b0e2621843e487e52b9a50ec50092a113f919b618594cf0a37146c18580a113ce282c36a866c93ff105c018466d905226c432b9317140d146e18580a113ce282c389885f0e46218c40d89c70ca630444fe89c32a96451c4d8433d8cae09bc376846d0cda0cf432187fd10aa473c3429308867b1a3c34191c281430c2c19e89e70142271c1eb8a0a81430c2c19e8a0701421abc3588a0913fa0bd61e3943a81430cf41858a07014227fc17a8a0314161c5c5048883061a0c3c354851b13fa2f8ca7d8ece97c716bc2ce937a8a370cf418580a113fe282c38b8a0911060c3492a937514010bd619e830b014227fc4f38a070d9e1a8c2a782f514120f1c50595c110c24e743f587e517c6186c374836d06aa146c95842f5867a0c2c05089ff2656281a050c30b067a279c50386cf1416028450486af2bcd028617a830b067a281c1e380a10e2e280a050c30b067a282c32e89e70d9e0c3418786a30d4e505c431939d0fb218741b6866f25624dcc21189fb01860a14049843309520284235849c85eb0c2c19e8a0b13ce281c367861b05ea4eac2a489e70d9e1abc60486e485eb186c185833d140e282c4f386cf05ea4eae50483c70e2e280c9ce93a3a70a27ea9cec8610fca4604a1d89fc85eb0c2c19e8a0b0cba281c44183cf061a1aa435186fb0ca61c640f485b10a8214f409f91bd08ba0bd416d80c101064ea41cf92b6a6df04fc9175367a3fa27ea3eac4a90cbe11b424e87d523994d9622e834d277d4cd68f88490867b4cd41e9833d06662924052914514490cf699a83d3067a29240528a25190750ec38c433da66a0f4c1e781e9190629240528a250e2e292c35786cf07a2274c329830b0d520bfc2d39365067a270413895cf2ac90cf635486a30d4e09e417982b3067a0ffa9b2c6af07021bfc42987e50d89320e99a83d3142e4cd41e983c5138209c41e889d30caa0f1c525839f03d2229c1e7830d061e0c2c35482ff0e06213490a9167071205c42ad8ecf253a320c5178a450b624ef48f3535da4e627a299ad33513ee27e44fa93578d5e57a29a4d1fd13d14cd699a871713e14cd64fa83c70b6e27e499a94bf287627aa99ad4af13d14cae2a78be513f526361d482710cae26341c1491da3e246620b4c16901d6247249ac27112692c868b3912f060a0f4c59053138cba4c3a3d4c66f0f514c3e13883a90fa54c0698092088fdb1b8c00842a9855207d60fa82188b2b03ec2288595297e1fb296ec69d0d52140295fc255006a05449d552bd82a6055c0ac8e68a54312ec499c6b112652c3e03e8b0ea4e329741748acaa2c71b6c4fc4f4b8a96458cae0497982ea25e272dc65d1b5120e60ba8389247220e26a4ce5b1e96065c6a4517d804e45f2318c63124e14a2e0fd823aa5070f444fc4f599ef639841918f58a5030c0c1828b3c97ff01fc0928bfea4e32934544525983220634736522f83ca05ba916c0e10105484606980d7019a357c0d78d04a3df55bc0c4518387aa4fca8bec025062943564f3901f86021b54abc4e8580a209740414e0d82aa38326b7d1631839257e04586ab257e06224adc19d033639e214acec9219a368c0ce895a851f517c4af828f052a36124afd01f1add256e76490cd206a257c74247e38fc6356c7ef819d1cd91f8e4ad81990fc540c61eb89c6a053366c76081971fd53e4686a8ec109ba437a767ca3914020f4c4f74e91808e03cc1aa92829d0b0c944d64dab958e2caa527c07b01020bf2526ca4f07ae29a2318c631149936a60ba95c686bf1b541af4da782ea265a6b8c6a9062a05042a1401b803653a40c4497b839225ec0624a5597360c045a74a4d94f20f4452a463187aa0f4c52643c3a27a47dc0ba874b0b0e19041e145858c621a142c24cd58d6e0e9460d4b7b8746221a35cc6b92745268e814909f06463ad24adcb7b1d69213e2ab84bb28ba4c8435895528f5f1acc1b487af270918560fe865088f719d4620438784e60f541c3447988f211ea287c5bf109e1c0a27ac6cd10261f9499585fd0a1e1b92212c3ad15110cae19584f5077a50ec5da432b89b20f7427a832b25f624341858cd5077a519c1ca932d23aa0e5c38b864f05120d3c31382152292109431585eb1b4d0cae27a832b167913d638b832b09ea2e1c27a83bd07ba189ca338cd525f60c2c8d58b95259e475432782891582268c593865505d250ec330834f042a4524212861b193e551433344f589ea1b3c1958b7f19aa0cac5bc83bd287618545b44627862605f41cb4615897649a43fd930e89eb1b3c1de83dd28ce335497d830b23562e54967959723aa193c144817d2876567c1a782151ae2567c2128053114e261c4ad8c950c2a1ac4a5f896d0c364b7437244258062479c8a484190c4e13d42128da9010607941bd83fe9b5301dc0f380e31b5113d62488ccf09ea080c03b8da9828616d40e74d719ae200c48a484190c56369e4848467040612426b8c95b11ba49b44cc4d3188ba18aa195c3dd0655211e13e915a86570ef4a1d832a8fd30c5c1b487e9108e36246ab835d033234c4a3e8d18908f06740cd8e691fa251f41ae8ef28fd335c40cd8faa8fcf00c4144878d8302)) (q (ReplayFast.packedGroup 6 0x487c8a24ee1a9e23b846cc818d1f053b860c794f69cf70fdc94583489b7b3b840cb8dbc9cab517c7e44d299a5239ea45ace55116a063468b4d099a12373aa2fcd83032e3a82916d45f1fd927fe8f889ff245954860cd8d82aa2b413c83e5041858e4102a88c1931ea1447620f919ca1db0fdc9458344a033406c1928321203140ae1ac800e9ec7059c9c74d7f9afe065c74f4ec3a0564472759c0871d65393e8768e5f031a34922fbc0af0bed34fe8cc95169a2339cc0ce8d5e9087210c7b18d111a7e393a72ac8b51ca936766a281971cad34a66948d9d032e3b0a690c19903363482a87c3a307622e626c2c1971b0954162768335293953f61339088a9ef066c6a754f19fd2358c0ca8f509c9734ec0cb8e4aa9df277c51e83a5140553a65238a07074a2782a6ed0151f9219d480348df91be236aa67ce9f03263da26d8c1971b6146e60aa91b8a98b357c0ca8f4ca7331b0427b85f702ce46b49cc84eca9773aec0c58f7ea97319d486d545f9f7e19d47f24985a8be261473b545fa9ba066c0cc8d24930b26146b14e7b9fda39ec0ce8d669c8b401ca2f8f94828f39140a3549d82ce4a32a2fc18b1db134260cb8d08a73f53dc0e74609a73e18240fd86aaa8af1974ade501ba03641ac1918e9aa89b2cb42548b34a5e74bcc78954499e2e427c1ae9046a87345f4355522d8062482c206502b889e112487f4eb381720b0c162905a9c0f012c0228e069cc73acc7318e69063e39aa743ce87245a3aec191902aa8530584a7b541fa83e39ca462ce67118a3ef2743d22d06420c7c74354278ca650f497b541f9faa0c8c7d2522da04a3aac19290a09bff012c02480451bfd487e234921e9cff49fc68fc4692459035601a80390066347a069c0d501a529467398fef1faa3e9477c8f4d04a22942720c251049639fa0a3c1471c82052c73453fb848208f412453f38092011c77740d581ae0352069c0d501b6034c6af4d13806a00dc0198d12a1f719d480450aba10a43ec33a90f0a13309841be48ed888a23b281bd0372131412e82590ab1e5a0d6482d504ba0963c641a98f0aa0970d541ae904aa09b0d541ae904c9f570d541ae8faaa65709441228faa9ba3011c6e8522d8c56098c2fb512b81b2114c9294cfb81ae33ea801d12b1ce5224e8018892a11b0d4c77748939126399a781cf0319f539160a78e44a0170524ad781d8a007400c7fe8ef91ce64fec8054a5186aa2942822c24b04a23e82801c67520053c0e06d8f029a0b42346825003a08a1114801508d8896114c8465021849a0954810512b9cce19d473d50bf9f7a19d47ee491f923e1cec8954dd1809201146e85099a04e093c85f5037849a095481b4fa380a209640414eb3aaba0c841918fa29d173a2c759824f1cfd3a2e12682551d15423e9958542a0e309548384eb1a57a3ac2691c5b91a45051e0a8814f028e3bca844c04d245937b60638cf7009a020a682d099089e422233fc25f04ca0d0a06ac0d501a203646bf40d59aaa03547e240c98cfe37940648d5499ef34146f680d5019e33da6f6cd5f019237b2682c0d101b2032c6825077a1324fcc84748939f8a3f347788453112539160aa81491c89382602680dd010533ee83b903b1c1119fe06880cb19f519f6234857c8c5b19fc316867ca3c7194c35791e29b8b3a341638dc481370a1404d82dea7973aac9e58e489e0703346f64eeb80a6115c0414d378dba0fda56acd371e062b54775540b829e0762890d11d0b7244821a5c0510695502606680d319ed4fee22488928697107c01881f306954fce0259602a79739748278ec4a0e31154a5d4dc385820b146e1504f81f64fea822ce7b11263c027a7cba118711d062db86f50e3110b614786308177126c05d8741085935866b081951e9d40e627b94b4866f1b0c19b86aa9bc701240228de2849341141248253048a413a124d045207209248385045848e09541289044a36f07cc8db53bd9fb6091c7dc502386420c9481153ab83b2492c05c539dac122822958c10708d24ac2995c1b70a794c7e12c8236859b0b3444450c1828e0d5403994fd06e541be35d93cb24fd362e8988a908faf41bc85c867521811e36195865d077a27242d292a10fae562435d871707ba1e34036806b009e0134029806700d215fc50c931f27820bf401d83ff02e2069429f8d8aa63f01b4034857f00a6013402783dd0cba457499681710d461aa42a18d8b9b164c7c11285b5039e074ca2e531f92ca571c4bb4d8b9286571c4a3478d87ba0ef431389c925421aec3c691f1123a457499681810d5200c4ad284191b1649fa3c6c6272a4e4e6c240886b006219243c6530589764c1298cc6710ca14c5e25d899690873d8c0cd8842908f1b742a147d7877a4b0418983db28ce528414189c90d761be4423952727361204328866f0fae4f02423c3bd25820c4c35483db28ce52844e486bb05e6235c423804d012e1234242803124fe1ea49b295a48faf01ac3eb4397a632505201dc397073200ec35186492aa100ee90e915d00754a861ee9466a4c70f74a274d11832606546884f63a4c64c7a007c2c3001d30266bc8e9903223d8a5f1c24504a23c123fbc54f0fee4a72199cc090666146c37982ff254227d45f189c8a5430ccc4e4851b18120164950885f23ee57342d48a35144244c450952a19812146c05093372871) (q (ReplayFast.packedGroup 6 0xb7e11a82dea62b549465152d78766296287ac3a91249275e1d483af13ad39865048e61148d43c687a90f10b723fca8fdc6af262944a636493fd0dcd274660f8b2502062f5a468c9d111a22bd286cc65d2b8a162a85cc1852251425e32e95c6a0d3504c2dd502baafe31542a7854b18d13fa691381bd24f92336aa288cd1df93e5e86e8fe90b72436276dcedb20253cee13d80309db7446c2dc911e9c5747e495d4c159c563052719ce331491368e7c58ec90322368a74bc51904063b7a661d2d72709192e32593df2a2d32a6661818d195136166c28ea29c97392c77e4e379c6e425c85c906920563cea684cd091be13a4e02c89ee9cf335dc74b81971f6d3986a4c8a4a9c5747ec64d4d519aa239e46b281911ea5280e51f89f193e201645014db79b6e3b6c0c88f969baf375c67cce2b05820b1467c4e2b9c5634026ebcdc30322372e6e582c1058a375a6e5cddd05863d7a6e1cdc31d260b0c6e54d519aa239840c68d269aa3065c0c58d509c6738cc512531b87ba072a719ca0b014a27e2713ce27089e110c719530b8cae09c4ab25037a06e51bc1244ec3991e54046494e6d9cca0b0473648ed91da3b0a8fdc059179d2d9e35986b116cd0a5e42d82968e0712ecad845858e061614380438d839e0e340e4514fa3f247ec38050eba25e453a873c4bb1b4d005e1f9801686cf11141b3464b8c961242106c491041a47c282dca17142627ec02c89e89c43416c71090e721d6110c4d352e98806110c21852e783163aaa949cccf0406074200bc01725031c2c38c527789e25612923c0fb2945487e1748a88a0cf1abc9594d5f9abe419c7e2488b8a4a222c8d252118cba4c2a186d2e906193fbe0be8fee9d63053c75850fb8de255c285fc0db242129569408a548b23027c2c8499582922652855c6552a95102e2cf840aa0430914949424384864e1a7d0c251204111ce23995a49e2b1a4c9dd42c98cc20b2276ac6bb25cd269e02489a699771b749db448f8d86123a26ac6f709a90d1e36e8346996732cc65d8cc29c7f3e841488d56802f0fc400b4e2f893e080a082c1cf27a6041401841fb8096011471740178e3207ec1fa801709f1294606b80d9212913e61f183c9199e224a0fdc01703f638fc38c83f50dea13e452895049c7f1c640fd83c72699294629290fa93ab1c0c35a95a8924b26f44d88059135d07ee71f83f503f511de23295f683f7005c4ea81fb07c6072c09f87330fae446c84e8675224907ee4ea8017038a1c64a7888df073e1bd41de83c9078e0a8c56a87d70a4e013446f850d124a4f149d98477234a031416e946f03f6179c0788a51095226cc50b89e9278627ea56ad60b147d294606988df212a051c52881d90ec21d8c3a7873529462b524eac01707c6224a4c8c6d513a9224e0e38527039915ae34a92432b3d14a630593e8802f005c4c881bb29e21c641de83c9078e51442b591930e321bd426c8097036606e40d181bb0312022c36e8529243e333c0a387d701a63b648558893248e3b523ebc0e32b6d005ea7889910366068c7b181b90376013415187190dea0ef41e483c70fae05fc267801726f6561c327864705ba08bca37823523911f5e04b81b30372068c0dd8171031256e43eb84690e6601f431586dd01151f5e66780d30a92143476c92771e2a1f5c85f8355201526461fa8990a4ef3c543eb90bf06aa27c44f5927713dd26464c885b328a126464c886c11322131c1f192bf1b9e1c6437a83c712bd26461f18991257f149429681ce932353c415187190dea0ef41e482031322545a71fc4c727ed385616280b89b9f1be498d40bf8ec21d9439d80bf1c2a373c71f92bf1c5d553e3b0940a9e1f0d541a98f0e9c570b0c6b94e279c56112471350198d3e406405a450980a600c490584050a114fde36093f69103228443c8059110141168228f9f049a3ef2aa4c8c521814c7698e954918420f445ec5549a63a2c9a76ac7d71dc601cc78a4db19b623b52a63c72d1b5e011471951e1abf2229a33cd1df23c219e287dc3c721e70f8ca3e81caa17f43ccab19086a02f405c87d8fca9d8b036406b8f68823b053c08e4cbb831632ea74ace9f1d8a531c74a4f41a17e3f5278acf151e7619d47a0551193de016450054b9a972544473b818f1cbd5446a5c81992a2152e675f8fe903163e0a771cea31dc619d476d50e5a0fe52e4872554582aa052478e4edf9f3a3b7c0c590129b7736ec7ce818d20250cce1a1833323390c361f7823f061a0d12a97d4e7062a07f41594e899d7e3abc18f8e88aa43053c75754f18e121c62449d1a711253b6672a8d9d0cea3b64a6e53f9a7f219eaa04c627172a04928e0c02703f245fa80dd15d259a0e626dec0ff031136766de90149ad3065c6b44d79832e35e2064d409019134666ce818d0316346273ece7d20353fbe0c083110061367e6cf8feea0330aac32848b5916a470273ed0191d320c7c73e540981ae5022820c19d1a953c0e0c881931b3133ee67d8f029c9f425472780cd1c693ce6066800e9c9f3ce484a4db5831a36d246fce4f2ab5236e46f88db20824212a4ec331293942de8038ed99db2065c6da4d9f9b3e065c7624d55a0fa54847e44d179aaa53c468b819b1d3535567df8d55033a399a833c2911f493ce679c90b720ce38d4a7bc14b205553c60cb81991af5517e45182e0a43f) (ReplayFast.packedGroup 6 0x15345e3886110be20d42d787c9227a18fc66295530711188608b8bdb17322e9c939885f23ee2ad410d8bc6822f2d846038c111736029e32983ab0d860c5c5ec890b120e2ed425c8b730a9a215442989d50efa1f243f2811722e65034893840f0c36188c310885d0bea535c0538a78982331dc608517b97ba49545f04c11971649cc42f872318222e3263bc3ab0da6194c32e9445256e1ad45d840a78402029a603cc07173631dc603cc07171649cc42f91f7253a086c5c8513fa2f649ca5b0cb6125a244fc5a78bf918420ec4951513f96c24b441d5865317b22cf489f8bb4a68f2d6c61792a318914b463fc92d1268e28f49dbc65328054d1e3fc9383268e49ca9c1cb3f17ba4a8c5f352d187561b4c3fc92d10cd222e2968cb9d165a2e94951c653227f12e485dc1190a9a27526b3c11928592d865b08b9b16c231de1d5821b14522f225b0cc0716c1310e26092bb25a21adc5a54b6194222d845cb4c078436396c1d58b6117892ea658c8b618ca6197495b4a61983633ac5854a3d87620eac59f4a3196aa30f45f083b1227d28a6329940f2c2e21345d4912f2b8128461d593b6939b5244a1f83ca8b1305d41c2c3852a45161e37f884d242a05d42c485870c821a4cab244c38bc6130c41a480d901a19da4ddd5ed16c1215e05784908cfb301c42b867d139a26ec2e249cd90ae1e3460349bb8b522b5242bc67d137628c442b8c07147e28a497d8f95139a05c4ae449bb980e2fcc42b438787aa0e1a42bc67d147a277c42b8c0714c245bc4dd8657147e28a435b86d32c3e284242bc67d1452215c0c28a31098205c451f8d671421215e33e8a3d0ca6215a603c67d288d215e33e8a3f145228f44ef94ef0d6e1b4ca7b467d8cfa301c195867d18863e5433e8c0718ee42ec6218bf302e2321c2608ab91936161c34a87ff0d5e215c6094c43980e326c85d8ab90cae31dc33e8b7f2706321c951884d242a4a746215383830a489cacf50bb980e19f485d83bf16fd42ee33e8c07193631dc35b9171190e13045e886db060242ec97c4c4f89964b8a405c4211015301e33e8719180e2fcc1e0865d07ba08945ca81712876313cae38c56a68b0f749a24c078cfa1e3438c4bfd830a516c9c14bb98d6e546a33ec56b0e3219f460b88fb0d2a2ff460384c10cba16a41468b470d66407c5c94839840245123d3c175107218ecae344bd86061acc25e467d91f61a5438c867d1772435c3d382f516fd1e9e1d183030d6650ec2d483c9157209c41c487a70f1e10848a295810a0512f637984bc977323ec34a80591786396c5dc4ab582ea2ad2896c3c92259555e30e839aaaa3194c35794f78cba5112a4ec3ab281d4bd637686b509724bd45b9513f8d6e306a68ccd19227d4fae2da8edea75f16d474b539faa560ffa501c5b512b519f62ba871928760ef434a867d14054d2ea1d83c9040545561ee83bd22a94d16967878c8cfb4d149a585b50e3219f49c6c5750b5250ec14683c907c6072c0e6947d199e49629a5c5750e32168c23a94fea68b4d142da87190aea0b8c33e934b28760a341e494611d2d4d2e38c85a90ae94d1617187190aea56dc2d191eda3da080caba4a61a2de0f745ca8a609f2b0f745ca4db59b6a3e5293dc6f92939496646f870b1085438e35193ea846708cc9f150a78ca6471a6adc85b10b2503a157c2af287515762ae90a69a93438ca75895a9a3b352492c8d5b0316347289fce691aae06447a350cf8a3240a6385895b92b640a21c3d343227e0e1a840d16924f6193c0ff495b92b635940cc8d26a0b34e7c0e650439b86065c67c4e1f9c3e429c794907f20b23e1e06694f69efb0b1416390428cfb05ac33e8f7c90e321c48674f7da75e1c64230927e845f08bc16d4d919efa3ad40c88d9090e321c47c35033a0d619d48504871a1524204795903310e2413a99ccd871d4a06447b8517b8ca64d2a86bcc8702ea305a812cc250aae30ca7c9c45d271a3a1276bcfd91cee0c8c7d34337866e0aea68dc0350066346a718cc2b0a9e30926e9c261043135ae73185b91d0d22ae68d88ab1ad536ce6d985570a962db26d9cb5d0a9e2d92054d09321ae36cc7c98ed7015242d24abc24b04a24d14a3790248153255c99c80a89abb011c0228dd2923f012c0228e30817b247c05e917b1ab9118e2318e84aa9741fc70f82c320b14c1e1608245290d1d063a093dc8bf700cc2fd805e9bd7012c0228dea96fb0d549834ab7a4164b8c0184a61956e29845be55458df20bcc97795ad2649166e2cd919ca497492c0f04dbd812236f2530cab707620ecc53054efa9de0eac1d88b46a88f280c34a4ae187fe2b841be4b7d93be0ebc4dd4ab7956e28f41d68b7c9df71adc1819564829b053477d4f1b937a153c4db4efb82b23bca705ce0b1f8e37bc7eb8efb29ee3ed271dc15502923c6a71ace351c7534fead68d3e9c6b38d42dc8df09acf11b4a2345fb9aa617ec6b355258d421402892d0bd224a1b8c88f43a19412278c1d089bea78b01fc9e2550593921c62a80d5ff145552664d883d3135d514636986d513d9504e3298655137d4ff65258dad13814f1603b84b4a777576c5a783ab17114edea878b2aa243119c9da5015a24240529d9cd8d1a720d646ba4e0ba766035c0658e0aa7673f1c0668dee8bf717ec6ae507182b241c29c3c14b1df54dee22f84590819)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x186c2078119261a2e0a1cdc81b133216bc933859d0b2605c48b4934108d6440c30d93cf15790c9e32994570dda311449f893b18921b5c357861d23c61bfc42a8853102a206c3f284f50bfe17f433b95470dca0c0c18282470852036c2a994d68307060c053832717d20db4aab8c1e864f029c0c1840b064e1074939839b10be18748fb8ab5191d10766458c9d28362ad2205c67d014e060c193841d085616bc2cf840b222510765ea8c9c8307029c33e841f28ae14441b6841d0305144632986d3075636a428892b7288a322448189c30735144636995511871107e053867d083e0db4288841d8736187420e45118da62f9c4879551147a1b7c2888593099211e2270c85f0e464cf220fc3ab227e0eac369955112162e920c1d1e910be1c8c97c917b17c22cfc39383b3228e4cfa053c67d014e107c0c18c81180a31cc32983ab18fe1abc2c34183897e194c0c18bfb23fa2f7a0c1c3ab0306453c08b8bb683070eac5cf8c3107a61b540ba8182898b194c57d91fd1619107e20f8c0518fe086ca968c54883f107c25fcc03177e016463e441f8ca6197425f8c0112261abc5c7821b17da31848e683cf07ae2154576881b083d12fe32983ab1272197410d838b0d6a2dcc60d885515ba23d440d83df083f156c9ba86a12ac10e2e5d58c50822f0f4c36a8116814f029c33e4327a99a311a0c1c6530cba477c959885f0d0e523208bc30507560a82053c117079e0f7c0c180a717b6312c6118b2904e64c547f48c93071648e455a40a78306045c1ef80a717d62bdc19386c30ca630843579443181e16bc93e8bf9097215348e6885510a61df43e487e509c2449c207861b0bea21741008a892b9e0a62193cb4f0762194c5cd8beb25ee585c4298c0f0f1e16bc610927d163e2fe2053c183022e029c1e78d4707560f7c193841f18d22c2c32986af23190c9e182832725d6324220fc3ab079e499c0b892ed10b62164a4e43278d5e0eac99e83050db60eac426872122ce08d66758b1c814f0f7c1e78ae70dc22cf41ef8ae704e60eac1e78a291792029c5ec92670d5e05c44184183822e0f7c1e78235097e131457a832717d2206443087e50fd6218c3c08af5183e060c5fb9577281a449c1ac861b105a4c0c54341839032217c8fb8183083d0c9e5a68be9103221843f28c1f06d23f4ca06861b064d1316182897900b2323c02c85af0ede274225fc3df079e12fca5486d3079e477442f8723239a1abc20e4235846a13145cc8ba715ca206442f91f7156a2f1c2d788610fca18241d38a7717ae086cab98bb28c131dbc8ac44c5897e194c8fd8b96897f1b4c1a8c3ab0ca6477c49c885f0e460f9211ac6d3046a2e645728b7b167508d63698a11046a2caca5486b7117108d636986530cba4acc49c86b71589045e08b8235097e0d4461193151896197c10d8c9302ea11b455a87fd1002216c4159103165220a456143518db61bbc2628be90cd21c3c430885f23ee0d4420fd29d18190d463f287eb183e1b6c2d7818317ee12e43589577281a0d441aa8ced1069060e2d786f712461b0c933859d0992060c9c09169083e083c2f886092101131602c830507a625e464785af0b3e43e225fc4c50c422fac61086530d5e510c60785af24fa12fc5fc4621898a188435780a507560c1436d86530e0221348b387210e72317453085af10522a8c13895650edf05c4a2c47398db60c1435783ab0e021c8442987e503d2086c61e865f0b4e270c8f186e50dce0b9c2a4836524060ffa390c84d242a214c37684c1250d18861d583050db6312432996171922086c63486b525ea18fcaa09564898b1b6c39c841d0d5e13149db85118d5e2f7425fd1cd097e214a262c6af2576086c9db8ba0883b2f9c329927310be47dc391929d1816086c9f88bf485432c843104235822e1b6c11a82a11896308c5c48ca3262a576c1b1821b19250a8636d82a117d22d3460f86690d660da4387912910c2186c3f2940d064f49d45fb42a18db6016418283d3188e2e144bc9379191e2afc3d88906846b045c11a8a5505422d3c5f58c2107621adc1b486530e02585c4298c0f0f1e1f941948fc119ca04445fc85490b3a132497242a1822e08d452a82a1064d0d8e2608175097a4a72150c6af014a0eac0f485f90ca61c0442987e50ede585c1508b6918ba1d242d7861b0ab6102c34d86a1255d0a861d586532c2e197c357870110a61f94150841d16f10a861d586af0e0221348b38ceb0db61bb442984c30fca1e5c3c788551036194c2d7859d0b26499c9e99169268211ac0b881ef0c36188cab291030c7e09dc39882a1279e299a150c4c50d5e1b6c1b482a119ca1c8428883628edf02945ad841d185d0c9e1d586db18922e1c32992f92c2e21346489167043631a497a863f2a82203a11ac90b046a49cc42f8723064e1abc8e64327a5f22d2a11ac90b188628c451e8b3f121e2f9c2d793830d6e0c041b492f90ca619742ce876f10aa214c8b483d710361e3c57483272ac208d410086a32101242e36d8739860a0eac59083d30c431ce47654117822e18845ed8b9903d22f5c5d3927310c2217c3f587e523ee2ad44828bc70b5e086c5d99577224e04bc30d81cb2ade05fc8a44621822e2f6c08b86211731241e5c28b7b1649188636986ef0c42045c0f48bd7174e2cec9278bb31e6a2d9c93983a30972) (ReplayFast.packedGroup 6 0x2ff211acc0f046a2f2228ec741056d145e26090d88a233f247b6818d1b0514267ec95131d5d13fe7578fd9032e363a27ad419031e066c6a144e18cfa1c5c01144bf9b0e1d6c7e744a3839651f492c449d8d6646c21b1c6d306c50a6e137846d0de20a6c345868f103e25f214dc46d0de2473ca4787fd0d1244ca143c18510a1008e053867d03d20f74011952909c24b1c1dc92fb1f2a0a24313817109ea0a1c14d84bf08da49945a4849d18fa2aa46408b130caa505c431885f09fe44ca24ec46d0982162c9cb87fd158626a428b8b2885370ecc14d865323fa1424555429b8766127454894fb15290a1e9638287051209b497d86c3094612fc236829b18fa2aa46408b130caa505c431885f1d3a13fe8fb93c6853711b4260858b0ffa1ffc3be88652b822b0c4d48b290caa0ba414d80310402518a25fc4ff1869128e97d92651692194ca07884d242a128c23693c71039128ea07884d225e21543be92fb16920ee428895c1094612fa288c653152a2c04174829b0402451471144f5a58e0a2497d851109ea1534558851d192515361d98aaf15662a9435793b68a234b1c143828925f60ee42888ab1192630ec28ecc7112fe2c6c93988630a2f206c8a4861b215514463618b490a2e153428e8aa512ba31bc2888b0c8a9b32444c38ab30a222c7228ec6530da649cc5d48863256e51143be8aaf12ee240c14f85a7156e028c2e38d488a2f30e44968a8d15fa144617491e30c364522270c67d014e54a401185110a2e14742a6846d0cbe156c9cb84e08ab72e241d68ac28a9b2d641d68a928a3b0ecc1d8865314ce47f452d45178cfa029c0f483dd004654a428885170a3a320461a8c7d16de2aa432e86c90d661954a0b886310c2217c40d87e523ee44c46299275228a202c2d3861b28de4a841ce90ab26820fcc44d8b128a3b19f405383dd281e214c3c7851d229e31fc5b8854d18aa2c7c5e0454da81e21545b88aab0cbe194c2d3854d162a0a0c93a91450842202c30d946f2542509c1f984a5284a0b722a6c26f05d23a7466883f319c51476a07884d225e30dca0b8c328a2f0f7428b851d1896328c236854d0ab61ff494e455b95861df440a94911942156c594828310164a841f993e48ab720e414c454d97121accacd8c6b0a9a1c0a28ed5c110c2217c8fb929d0fca1f245ac8c470a3a2684616451d988e2d6493a861b0e922e9a28bc653281e585c429884d0fca44bcae08b5b18924d1c93a861b0e9228a2288c5110a2e2ac41d68b768a2f0ecc1d88a5e8a2314445b58c7118de4bdc429878f0fca2edc3a48b1f0c3649d462645118a22324c6488b790ca64bdc42987e50a2e270c3a48bc88a2f324c62e936121751446288927310c2217c3c787e50e46145c6478b77178e0c041b487491f82186c93a8c5a8a2f197432992f9256e2dd2288c65d187630e4ad58a8c8a13510c3578ac089ff425c62544f598760ecc54644e196de0eb4554449d986a0ecc5454429a51e106c96e440f8cde0b82011c3dd03d209f496783bb22de4cb431394670d3a1314011954505e6235c1ff94ed009a09847f7891d06fa1064337863280470f7496783bb265a1a748b7818128ce189c20785c30b8e172c01184e1242d008e8b7818107ba0eeca33862722e24b3c01184290bce24ac4b388e1093a25b2214c95d0bcd008e1ee932d05fe45bc0c081710776189c8b89265259e008c7f78429169213d4ae389a889eb1fe432992bb28862502214c977128e238c08c842880470eeca3380230bcd1386a458ab6898b0bec64244bfa14e31f2251c653098a1abc8fe8c19173d103e1ee932d22de07a49e98fef0d3a0eeca338627259e128cae9891d23e212fcad6840f264512fe44480b320b2073c03f807d0f8a0ffc156946289470f74996916f03d24f4c7f786a90d461a740c083bb28ce189c2d392e313fe49ec284449d8762453a24ccb7b16050a7e32a82e904de0a7a215d53f192110a62a6942d19624d34677442798b201645d642df96d231a462e8c2f07460b7a009c65f192231fc560817508da004c55a40a78cfa1c5c053441f80b22cb21b1c6c90daa2ef216fc6cd06c50a0614082de883b0e8c1d38a64881f0fcc2ea898488171abc372439b8d6a1abc5fa432795ca0164592427789c24e1213ac6c92685089e1818d6683c73124a9d8c2e83072c0457f805915b1029e053818303c63204602896912d630dc63d9457075631fc2f086ed0ca61abc30e86cb0e02478c42a8853102a206c3f285ff0bfa19dcaa386e5048a109c255849902b21cac321872f0ef609cc13a80a5044d078e0c184bf0306029c0f1836d18021abca1991cc83c7078c1d59433281d078e63c80591775060e053867d03060c9c6508c4b134a308c13b8c931946086c0f18c6a84ef10ac33286d70bc213042368ab50ffa1fec3ec88150fd6128c24e84ff1092145c28e8673094e187c30091e521f61cf413b80b8864f060c053867d064e2fac1b6839b181e16bc61081e324fa2fe21cdc653253a1ff440a884923ae510c30d8bf90d5a4942193c3ab064e0e6c20586532c2e2734648440b8ca6585c646439b87360eac193821b081621544298815292231a497e830517b1102e1d58b730e021abc634439b8756194ca2b8c9f0d9a1abc37f885510a621343e487e522ce102c63381e90735102e8939173162e)) (q (ReplayFast.packedGroup 6 0xc846e246df89522ba22aac4a914f50e2e0098843035607940f381af0b6214341c58629217e1552314cf7f1d7606446ca455587164ce41288d1b0ff649dc2aa82bd05aa0b6ca378e8109ae1fe4191845105e246a47234555871609446c88d1b263a0da41b887f70dbe0d347758629240215546eb94bf15b51fee2b5838b2672364445193df056e0b84318931d06d21fe41f78dd709522b620fbc1f727351fe645582911d011fde72c8ee71f02044c22896228dbf346c36f8ebd1c8e04d475c46df8322046467f8d9309362e7216fcebb0dbe0b7a3d3ce731df23fdc41d90050f4e1d423a0c6ff0e811f160c98e668f4f1d1492b47a58f4a53140c7819b1a951e966ca8f7f031a0b7a3c5cf491bd23f8405d8fe28edf07cc8e0475d84c608623adcd6b09ad1d06a5d82de8b2b3aec72c8e471d7a39ac2dc85948e73235421e8459069a192a395cebd032e365a390cf8720a51c0e30186708dff1bfc0c781991cb91bfe7a681931ce51b8690e950b07311b7e0cb8d94893b12745c246db8d82257a36bcacf159a2b24568916115950b1e82b90cb058e387230acde91fbe0b1c7d6458f8866022c2c78cbb0b221852344d47d290a1502343cfd71d5a065c6c6462188a21cba30fcf711d4a062c7e74601a4de04ac9a689808b5f519c91f4559947a2d622aad0e10cea41ea26bcebd064640b2238d0332151107ea358e0487873e1476081911b350a9e07382a727b90e5e0c88ebe801f384478b800f208d0e2e74d8d7b03223d92171cedb0e163faa16fd0070e163f92111c8a91f9d05fe25485bf100e20148fb90ea82e70f0c42f401389c205cc0bf8223002630cc6378c5118fe0d8ca79422382fe05cc009822316a630948128c3718621acc08c84bb0c01088e0bf85b70b0605cc2da82230b0605cc2db817f278a49bc16f89c90e0e122c50181e7096a57bc94d42df8b6a0f2438583f527d64f9c28c42238952197c2db8575222e2a84815846d282e0e5c88d88650e161c9486d818f0b7d05fe2db858302e6004c0bf8c6f16da30cc236865f287616a42da839f07920ef467a8aa718021954138830326ed05fe2c185b702e650ec2d485b507920ef41fa83f105c63b6c9e293ad2026449423393b5228a22dc738417389c205cc009858318fe2db42d78c51023216dc2ba896112c6169426b82230d0e3b74a828e77180215542ac839f07920fc41f981d7152e3abc75093c3237505ce009858302fe05cc6d98b5d16a652bc195847082e716dc0bf85750026160c2d284d70d0e22b45f6838b18a9004e16f801302e6107c5ba929d0ffe2194ae08b86883f05cc27082df002616bc5b2841f170d17f65b1836d014a2cda25ecb5f168a029459942df89c2004c0b982df0952187c3fb8b7885bf1384009858302e616bc2548c410d9a2024402912f270a2da425c926884470fd4055417f8b6e05fc2c140138b0605cc2708013097a0b7c23d832b0446188223dc4a90da620847a5885f18b247dc94e42df8b6e16d42ba854f0d9a33cc2fe832b0c420c0c23d82de8bfb153c9c2886110be1f243f291f71982182494e8bac897b160c27085b7002605cc25e84a90bfa31a42d2868717ea0e8c3448a9f07925412344d3c3176112f62c184e10b6e004c2ba81730a9e12f42d284d7115a12a488a878b10121f943048bb48d0f06148aa401389c216dc2d785b50b0605cc34384a90d120cac61083a300260f24896837521b51a260b985830d0e197c2d786d30e1e217c8fb929d28760e7c1e483bd155e302c9e18bc48d0f13842d7854f09c216dc2da8583287616a41e483bd07ea447c171c5b505c64e34adb93af01fe4f5c0c4461f8a9e52ba2d7c58309c216dc0bfc5a309921af4913817f17fe16bc03b82e3024a483a2d7d2270b4612d48f644bd89c2153ca57817288f7152c678875c883f12a47a5422797ba0db4574926d171505ce2c1822702e62d6c3c68e5b167d05ce27082270b06107c359847b02e61b34260858117d6187c1d184bc88f71acc0b9832a883f31243c685af17cd089e2c1822709c216dc2d4943b07ea107c47d85b5223e404c171938d28c24d2c738441f8a92153c71e8c38844f1a1c27085b70aea1a2420f847b0b6a309c61c8be119e633c4113441f96b62d5c20f8b3e8d7349a4430447b89c2160c2d284d708f51ab676e900d032e36e223dc6890b6e15d451d847a89af529c09584d722a111ee6178bdd18561b4c1d186b32b824374430886507e61f94392909b08f61b92344c54b1c611a1e3c685828bfb152c2fe4673938645d2332c46d072d160e2c18022852f0f5414b8b088b5f0e8c2d7464387a62e9a310cbf9181e152c35c461f97d6525c61e45fda0d2330224ecb3915a217f45a543b187620e8c468950f183e12741b646098d6633922fec3ab1ab633aa2ddc6c90bf911c65a180a5166105ce369854f09824b0c41f86e5100a16ec22986e90c3a1b4c26092c3100a16f40ea865d2b82425c9cb957910c205cc23887eb1e29165e1d592d6884b165c21246018d924b0c92045fd875a09c418181750f4a0e222e3c31b10c10e1e5a5838702ea2dd2193c32715e912f60ba84bc893312645f74223992231a4111919f19810e1e5a58b8515a20eac1c345af86061e9a20ec59d083a2d322cec3ad07460ec4543459387e642122adc55b1b5a0ec4533454d87ba) (ReplayFast.packedGroup 6 0x47dc89782ad226205fc5b442ad96f2505c5ba419f87f6067a0c9c69516fe2cd402c8b468153003c00985b101520fac1fe83f3108651f40e380e10dc21b7ca1d89bb24de4f143d2944d09522d6c5ab8059167d02a600985b1250202a20c8d08d1de502a600780130b621b7ca1d89bb01520fb41ef83dd108649bc9e287a509522d545a884bb0eb502a636f943b0e42003c00985b113760ffc0e994ab035618a40548477032212a40c940a9802616c400786df28761c841ff81e7035606bc3c6943b13761c841ff81d30c5212a4a55872b0152121c0c9d4cf2796064c82040a9a8761c84156943b07fe074c31494ab1376228c9ef87b922b6517c25480a9299e4f2c26d92708e570644243872a8c5326ec5ad8b5716a21974a5f914a83234ce46c88629289a0d547238ee7032234ca3dcd43b07fe52ac4dd88a327be456ca2f86d70eb602a4a67927105d2155c531475ba89a12a45638b5b16aa369c59f472b855a36449ef862928be2b1ca26472187f6524c42146df802616c438c463381c6461a30fc3a3075a29a230ac60d06990b7e16f8d211a2117ee8508f2320f21c8470c44e98dba19c209ac3550269046633a8f2a801f004c2d89281002616c400787190232147c292878d0e321c1c37a895e89af4bc49cf4119801e004c2d887190e0e06f426b82a711ca046225fc03124d61032153c6f50122158c17982a70ce21b74045818925424cb49b986a9211d046600985b10e321e340d280130b621c64a1d94a7037a1f8c1fc81b7037648fc2b58119074612fc16a82f9263a13a411b87e909522e2a274c4e91a4239ca25fc6110aaa3a1a08cc7e307f20b7c25f80bb0eb63bd4735861106aa046416a8cbd0c2a2b6a26bc0130b621c643c6800f034a06f41ff80130b62135c2cad3c5275a0df226bc00f034a06f41ff80130b621c6438381bb09ae024424684850312127c05a88d70b2917de113856a8b2b1bd404586dd0ce217da26bc00f037606940de83ff06ca004c2d887192876529c38386f50fc605bc1d1856b09ae120421282d51a7e0aec98e86dd0bd60db430e8d28884b0eb41d1842514fa2a149828a7e89af0eb41d1849111464f7c97782e1149a10920b7c1a5002616c438c943b294e345c0de87e3037633ec0db850d0ad60b7c05d8d591bd23bd47358087058a454c05c40bb8b721caa007c0130b62003c1f683df07ba0f8c1f581c50176521438c86f50e0e50ec937807f00fa05bc246953d0dba4ee21c5d0a31e4a386c7c3905482df004c2d88719287649bc9e286f5025601f4a2081010056051403f856b0f4a54f48c486dd0c564f04145816f0746089e26b84a9044d05be67d8009071605bc2dc81f7831a365a0b7cde9202217ec4d38fac8177003c1f481c3038a0fac1f183dd07be0fb400985b10a1a210c246848b0e321bd4383943b0e8215ac0fb80b30abe187c0b78971234a4bc43c5952f288200242ca818b1d6e372405d8eb88b2b3b9c6ed8f871eb9157e1d184d70abe16541b48b8d172245845c545959cae063c734455f83320c84a60416f82de187c1c585950abe1d6c0c593db0f1507de42180130b6215540fb91a5054645f405a41f78c3e004c2d8850d071616543ad818b03ee46243c5455f871616540c5922c801f004c2d89281001e51f400985b106de071c38c86f50e0e50eca49926f02560ffc03e80770056009406282f32a7a1b749e0455587460eb42aa44d789522f9a238cccf05e622221c5cf490b723e021b7cc832955003e00985b1001e122c243884303ce1c64156d5ef24fd003e00985b107161234242800f0e321c1c3a0836f07460eb40cf83ff01ce406c2aa82ad1cc6063c0cc8e57063e39420cfc0130b621c6437a83f9033e333c444932509be1ea4130863306f90dbe00985b10e3250ec37a836f07fe187c073901b059a16c444981c7028214c429c856b0d56539c3ad436f802616c438c943b0dea14341fc819f0382333c444915d04f21ea415982610ad60df4a95807f0b2a4a5491685b903163e020cfc893038e04fc29b85310a72127c1be86ab203609846b8917d03fa45fa007c38b002616c40d781ab01ca0fec1fe901b0e3250ec2b5800f007a3a1ca67819f11ae1fea0cfc3a307de044c8258ad6807b0eb41d1855511ae1b7c0898e7d07de00f419093308227044c1f78dcb0326370a089c113058a04568118e83063e3a9a089c11306420c7c6e041139bb2064c6e3400f802616c40d5838b07f61c64a1d870707fa06bc0078f7f1d76431c70c8f23193241e4089811502320b141aa87b902ea2eb2007c0130b62039480d856b035606bc246850d0ff20a2c46b847107de003c8398e9b1c0a41d478992f320d64c7401a8113022a033c225836f2c45003e6e880db001e0dc498e819f0882157c225953321a50dc670b8f1f1f0e41420cfc251263a0dc41b4880911e223ac0cf88f688e30a2c2b593631cfa268c15980db263a09ec2388dd1001e09441b888090882157ca9984d69013521c98387fd858a37ea238c23725e2097423847f9891a009ea8680272735003e7529449022a003a238c87108e21b8c26b45558aaa2a021c5c0130b62210c0d781ab07f60ff438c870728761e342b5838b07461fdc74394cf0ff20b543fdd46f05b51fe61f7904b1bae2b5a3fbc3ad0746155416a82bb07de1b7c6eb94df1812))) (q (q (ReplayFast.packedGroup 6 0x1802004c14d05760fbc97795ad01a6143401694b30256215c07880092272092409c81e10ec21d3c09981191e4500b628684d909f605bc092802d004a4f8421e416f80fe05ba054c013001e009c38c85d10a7e014c01e956f039613141b7869f0152067e179958681531314ad692ef264a561a01ec7190ba216dc013800f002614341e6803d028251f4096819f03ee333ca8f81cd01760fac81d80a908a212342e681e10eca49347c88560815302a47f341f7804e0f3401e947d001e256a0f1c4c70db504b620e859d0b2d00f638c85d1004e003c009853f00a600f466781c904062354395807b02371b7421e403d807a1c642e88027001e046c38c85d1001e004c1e68027025a1b74300895a825b004c29f83cd025a529c4ad412d908649bc095807f252d046e009853f079a47cc36e811b037204b4421414d82ae05320b7c0d300fa0514315823d27f605ba0e8cfe703ee3e020b7c13903c21d94926856108a212f209ccd5927e63f3c7f6901100661fb2096c02f027225ec0148025025904e603d898b087900be017802b025b10f403f8124823714fc0e488d5022747cc36e8507087a01fc8c9403d8e32174400780130a7e014c013956f03960dbc46a923f0d2e1b749d8843c804f04e4245813907ea0fb40f3800f0026121401392a12036189c0d181a1012208b4996919911ae1a8c354867126e6151a013c1390bae004c00783ed07ea1c64383943b090a123409686f507fa0fec0e9850d03a2013c0a081a1034e15ac0b785f90dba009c058952f11ae51dc35584b724d6148413d82b30a3a0ab40f98659023600f41d194cf02262ba4577817f15ed046e1d681e30aae046a0f1c6b30932078caa5901f15b5078e0f183571769126662e86c909310eb698e8eb52192430c95590c482df013c37a8027016254bc46b94770ce2194413d816e83a3004c2eb87190dea04e400783ed03ce4a4c38381d107ea50ec058818901161b741fd83fd09a6068c46b83ad090a123409681d30ce2215c70f82ad1d0e0e8c2fb41d18bae004c00783ed0e321c1c09c81e7252602c4242848d03a2109473f847da0de14fa212c7a90189078e254813b83c62faa09cc5d70e321e3409c81a10bae1c641fa81e7001e004c09d943b07861194a9943c3a30e14fa09dc1390342175c38c83f507fa079c0f2800f002604ec8ad87b9114649dc29f413b8272068c2eb871907da0ff40f381e502760b6ca3787e308c6471209dc139247e175c38c870703ca04ec93b939a875b48fc11f86dd12bd04ee09c923f0342068c0b885d70e321c1c37a83f507fa0fec00780130a7e1ce42b583c31c3e1d0409d83ad074e2d045a29317169d0f0e11f86dd0c1a163a09cc5d70e321e3400985550e72175c2b581a728fa1c6438383f507da0ff4007862908fa121c09c873305b651bc1e1813b051e0eb652c8a5d14c6029452b413b875a187c1d195e3084904e6a2d81410dea456c09d827b2a5e04e4935947711a51cce2aa947d07da003c3998555001e51f41fa83c28c53155439c85d7034e51f41fa83ed07fa0fec0e9800f078636dc2b587f70c511f8e9ef945e8e671d046d145558bae1c643c6800f0bae07940f3873929561c6438383f507fa074c2aa95330e664a6a2aac0130ad614fc8c383c30f7236dc2aa8629895218a23a0c7410c611ee68ad82bb11461d6e1098eea8e830e9c1d68daa8e73175c38c83f5287506660cc90e48e5702441b747219fae05440aa8e7485bf341c16f8dee8dc3112c229910c8dbf1b7c02580451c591b7e06f87de8daf111c22690fe8d9f0fbc3ed91da8a3f147c2ca8e99048e3a322cac83b1a5e065c778451f84a22f8c122883b1d1d136e226845522150e2e1c5907a89af00d401c8ed083333b8c0cc9016897b1134868447781220624010836fa47e4d6c0a0818885c71ce429e42df832e3732113c1c90282148435594e70ab9075e17185b921bd04e60e88141027200c20cfc19f1cd6054c7f341d588a2112c869419f82ae053c75e40bba9763f92054d59d1f01003e054800f002616c436f870b0e0e50ec4dd82ad03aa075c05d878d090a123424580910dea06f40c4810b033e4694153419f81220624085923f2876529c2d886f5037606940de817107fe127c101828b11ae022c8c486d70d8e1b74a39867110ae4d8c113819f1c42420a0cfd31d158e12f459e8b2d29e62cba05dc6df0f1a02ea0b7c03124d6234a05dc0a90dbe1c2c009800f037a069438386f502de0ffc05d85250a3e257a05dd43b294e004c2d882ad034a26ec05d88e505bd02ee0cf80ba82df1b7c385943b015206940de80130b620fe426b83f9002616c42ca80130b62003c36f870b28760ab405494a7137606940b782df033f06640cd8d22815302a400780130b621234245819f079e0fb41ee83e3059a1c6437a8707287649bc095807f09a6040435586dd277d089e0c9944d06de040c113436f89522d6a166c719032650ec3a084a916b62d545a890e7167d067e05480130b62067ca3e82cd038e333c44482f325020ffc6419492859b0fd41b7419f81521214245848d001e004c2d887190dea1c2c383943b13760ab40e98741033e14c429c944d09521aac5ad8b5516ae2d4417f86ef0daa1b3a0cfc0130b621c64a1d82ad03a61bd40cf83ff059a071a156c9bb0c5212a42df8807100a) (ReplayFast.packedGroup 6 0x24054803d002604fc1be82690be500f60c0817d07ba4f4c00986f907fe0e441c7803f0a7e00f4202803100e207fa056c45308a2369410689950d0d01c6240822e807b14fc0cf8d1301a616dc28680ad03aa00f48d3816f075a400c7a0827b0cea01c4aa48ef084f736947488f00807b067c68980d303c21d843b2874f05be00f413d85951d1500f6069872d007a011c2ca8e4285bf0b546cf82b9132a20ec75542b9841a115479b403da49a1cb4023820d0cea3cdc724803d1e61083669e81971c9907567c9860b121102b60ff935b00621a5ca31403f802604fc0d980ef007e02b40ea8463202d00467de8de51f8e08340228010845f101422b91a1087907560ff8357020a101c32840ad80260754056422da6e608fa0eac1b30b6e14343f181d503de08b429485f2845b0eb4822819f01a637ac1358d5f05723f52056c1ff03a900fe00980ad036603bc09f85b7090219441ab8463007e3e84745827b1af100fe0d980ef027e118c0cf80d303c21d94689822d007e011439683d91afd08b60d980ef027e118c0698d1327a614341d8822d0882020c11782310ce107de16f81f70ba638e21ecc45308a2448a116c61504590ec620c8104845b067c0f087670eca08b433a94c686af4f4c16d81ff020a49ac20284e9211d02b6056801285c70b6c0ff8105055b4dcc2049318815b16dc0d9813f27a614343f181d503fe02b46c2827b849639041288d68815b067c06981e10eca03bc68980ad04f634143968045007d09ee7c98e850882381c39640ad833e07843b187350ec21cec689827b015a367c1168441010608c49f48e27127a021c70a422d833e51d402282df1c2608b492d40ad83c21d8c39a82d528ea011400386751bee02b4685427b9f263a142209475009601140038df5015a340a0ead3d3266902a6013800f01520022037c1e100de1d843d9819985820d4c1ec40a987ba02a40e5406f80de34540c68e5280df065c0c58d40807b13742b04009804e003c009803d00120504037951f03320fac17982e28333004c004814100de547ca3e813f009e00f438c85d1004e003c11e81d505620ffc1ef81bf07de0ac405d8cfb033e16dc009850d091a02cc0cc93db04c637fc041844104f607843b387dd095e21ec01c8057055a4ad475142ad9c1a09147ad427b9bfe02ec67d819f0f1609ec995826b84d600d401c8e6e84f71f147a240bb8dfe02ea135c6df0fbe18846df84dd10f50756037848d001e00f401387190ba200240278013028204fca3e806f2a3e08f415683e3037e0f7c1e7947d26c633ec26f87190ba2067c009813f0282013c2db85a7016202cc159827b24d600c465d823f0802234c21a842301060904135861b06ae07843b187650f820e1c0ea86ff297507560ea84a7076215621c3c72d082201240228dfc86af1c64731849d0b9a17f49ac93ba855b067c14585b7002614340e683ff01ba0aac24684850ebe0b8c15e82d70be611747c9918527c6090421e8401055a0d5c06b8ec501b20e1a1abc41d01b63f1c73383571f8510768028ff71ce60d5e26e833e855b067c1ab848303c21d8c3b287670e8a1f043c3841d21160ab474a8f6912a6407220ec72d0822012481e4357833e0eb41d18356875b0eb4802844d1fed0eb6228844b1ff10e8e17887850f86521c20880491f610e1e0c58e9e86af3ea47cf88c50ea50b5e155808f21660b5c0ff84be85af023c06e82d727a24064352853c85c722240e642d588a21b8215cd0051ffa3fdc7d292df1ce50ab67ba92e71fa908f61f483f1093e0df40e68261011e45fc0c3c279111101be0048013028200f438c85d1004e003c03783f307c602a40d9923f0312164418a823d05720fbc1568187069a124215cd3270fb60b6a156c3ef027219c4ac886990d3e1a94171423d813a0ad2116c2df0dc638e2106cfc70dc63f320fbccfd1b8e065c6f3419f9d624af439041878dba013c0c386130bd608320c3c64527be17b4a3b41398dba005430c85eb27bd02a6a3e8d5080df0024a3e8013027e013c01e87190ba2009c42181b5247e0b5457082f9236a08dc05486dd086e423c30c80150d3601bc2f5864a8153002401e8013027e009ca3e8843036a2b8417c8141098a0b542c8923f01523bac8c2867122c902a6013803d0026002409f947d108606d457081410312027416a85910e32174433882b9030e1a7c352908e801300f438c85d1004e003c009853f00a6002408c813901520f8c0e7956f039603741b788d5091a121434b901922ee17ba0b7d41f0f4d04e61f580e7033d046629f80530dba1cac9b840a9804e02a41ff83df079e0024009800f0e32174429f8053084604e491f872b037208fc36381191c3d04e60138009001e4dc2054c0090026003c01387190ba214fc02983e92ade072c246836f0d2e1b749b285ee8013004c00780270e32174429f8053007a00241f983e32ade072c1b788d5247e1b740548279069a10f49ef8081291102a60e5956f0a7e014c1b786dd11aa4f64ab640098e32174400780130a7e00f401380a907d60fa415d92ef001223540dc80ef0226529c248922f0eb5002605483e907d60f7c1e78013001e009c38c85d10a7e108c01e85b710860724016869f0d8e1b740048119a7760ec48ef838710c62054331836d07562e02004c843002600240e8402da3e6)) (q (ReplayFast.packedGroup 6 0xfac251870b00e2256ca3e80ff23dd01c600180270016003c02a83eb09464f4c385801325420604935902923261a249a286a3251e2c3a02ac00b00061c5c3858027001e01c405492590f4a521402a943b0ad501560eb80551ea606546b240a98016000c013800f0152463c86740a98016009c001800f0152521486740a9804e000c38583ff036a004c038800f0a7e2354005895b294e464c263807f02361a22038c00b00061c2c013800f07ba189c1ff9291219d002e00187070e16009c007801300160fac0388471001101c69e980e72542189c80d8091055e158c246803124d60bcc469862f28f60a9a005c0030e2e1c2c005807102da50ec978837c80e3002c01380030e161e3400783ff00e24dc4005801300061e3438386f52a3e123408584d30d561b7468f8003091a49fa038c3cf290a000c38b87070e161bd4013800f002605040da81bf0c1e02ec166943b0ad6157c113405583ae16e40c78f9a8017009c0078013001614fc001878d02320d34837403d9dfe3f2c7ed8fb91f0e37ca005c00300160fa41e780270e161e3438b800f28fa06d405d943b0ad60b342af81d68017004c01380030e161e3400783ff0012333c06e808f091a1214212847d199e04fc0d9823c8013073c0e681412a3d000e013800f00261c642e8800907ba4f4c001803f028204fc00583f301ce4a8480d820301224cb48da8031086a42ca005c7190ba200fc2db803d001500fe1ee93d3039e55bc66783bb265a4a84351935a807b0f7437c837f0a1a04fca3e803d07764cb41ff869d143100f6a378ccf19f607341018079093e123424282a9033e194401e8055007e00d401c8ea91d9a39bc0388ed2807f01541248cfb007e078480b40578dc655aa02ac2d509b644642279106807f1d8c3e080a90ec900f60cf8cfb1212180c26b803d00aa00fc0f093bc80ab255c81f824720d900fe3b387dd0ec61f0403184af10f610442019062807b37fc0cf8cfb007a3ffc0f087610ece1ecc01f86d7212643bc8328199216900fe02b8daf08a2440201ecdff19f61cb43b281e104d64022005c3dd00220ffc1dd8ccf0016073a008c3f1093e406c101827d29d9002e1ee86f907fe0eec66781cd01224e841c88203091a12149ee800b0be61814484400b839a05049e981ff020a49ac171840c80070024013800f07ba4f4c37c87190ba2004c01e800307e6097c950821922ba4cb413e82f31fde42cc20484392631000e01e800907ba0dfc38c85d10b6e009c00780130a1a034c00583ff077651bc001947d005a4c6c36e94a72326136427d807f00fa05143158249002200fc9f990110e3e1cbc3d98fd71f6a3fc40cc8fc6807f09240f087610ece1d3c3d980bd007e341482581371e323c2c0cc8f2c8023223c1964003801200f400587190ba2009c00780110005002e1f882612542151410c400387ba004c2db80d306fe14341ff819f245e0eeca37800b0492000c47493f320221c7c3a787b300aa02b447480d320063d042ca867504f502b66cf8fc503323f52001c19f03c21d843a78003017a02b48258137057102f60f08765017a1cb2001c0350066000c0998d0c817b01240238f051e223c34038c6e324b5002ea37819f002614fc06985b70a1a17ac9ed875d121207bc2fc800b00c6147c3a8874f0f821d840f0932b1cce3f0c7e384dd0829002e06a819f01a6002c9f983ad24421c7c3aa877300aa08a403885951ccd01c602a8e6d058220ec77b40559dde20ec732400b83c21d843b3874f0ee6002c01f904b026e08ac785403f80aa015c22890b11e662654874400b8ec61f043b2872d0092011c00584111e11004601e800907ba004c013813f00220ffc9508ae11ba5004600483dd002600f401387190b6e174401f81b30d9e0604069800f0df20dfc28683f107220eec1c7819f00e237fc09c824903ee23a480880110e5a488439e87b50fe6403c0b785650dc6379c45f886d017907de1248dff033e034c0f087610eca1d9c39d820d0e5a0f6449e90771d6607da106c0350066349a09cc0130272067c069850d0bd6098c3158441041a4ef40f087610e76361482190491bf201d44ab420d81aa37fc0cf80d30e5a1d943da81e104d6367c7e28fd503323eca038c19f05b603bc009813f0282034c9e9850d27b651dc124806f0bda03540388de32022019438f80110fea1ecc807856502de19d43718fd482df36947dd81991fb901c62f680d501de4f6c124819f01a6078407780710ec61f043b2844101531cb4005838680e30824041406f855a00c201fc0d307ba0dfc8b7839d116a34746e9946f04321d740cf8d19048201bc47490111e8601243db8198807b00241ee8719001e004c01e83f30c4e00fca3e802d024a1a8c03e8077251e4b5417e403f804e00f41f988430026003c00483dd27a64a840c0926b0e32174401f90b3211e4a3c96a86970dba293c89d85f0807f009c01e83f31086004c00483dd0c4e4a8400793d3030200c49b98405086a44ec2f9403d801e004c38c80a9007a51f4a539193005a13ec27e807f00fa1b7431585f4807b00240548181004e003c1ee93d300261c642e8803d07e2127c950803f039e4d6c351928f018900fe00780270e32174400480a9007a0fc41ee8013254206040be813f27a600c4935803f080a423c34b8a18807f003c01387190ba2) (q (ReplayFast.packedGroup 6 0x2d2005c009000a000c00985b10bb2002c77094b928fa00b40e581c90a7e1a7c36e8ccf1022534416c93248017004c2d8800921e6000c00985b10012237c00285d90b6e14341f983f107c64fb40cf936f0a12072c66b81cd0282333c047915d05560ac424484b122f211fc21f823305ae14ec299843d0802002c65992608017237c047843f057a12249b1847f199e0a2c128869927a2002c06b900d1ff654dc19f400b89060e8c806844d1ff50026002800923264f1400491930026529ca30947d000616c4a98853f247a044a004c00f000a000c009898527ce03a4005802f001206f48c393b52b6e423c03684d109a600aca8f40098026000c0078005130a002c01780e92b6e0022015cfef2659002623f93e7005600241ee8476805f1a5c008c70d0e3100260088008801711fc9f385b10bb2002c1ee80108017547c46a8141001500469e980912542189c01f932d233200c40d990b30872235c338400f800a004400793c52325003e0088719077a48fc38486f5002600140078003005e222c28c402f8026001400780110e320ef491f83c90e121bd401781b7275a015403781890042015a037c0110e320f24002801307e60fc4007802f036e06ec00184ff1caa1bd404f8433092a117c1108e4b1a123e1c73c4057843249ac42391c880ab14d4297895e805f433c38c402b81c606cc1e1401187c6001400180130b6217649e9801128fa00b4a5380ff2ade14fc34b86dd247a00bc018401187c6004c2d893d3000a17641f883f326de00441dd88d50b6212c48bc802b06de062436e81412af500ae10988c88023004c00180050bb2004400783f31caa0fc427f825126de067c1f185b127a61c5c1e686f907220e3c0c0802b0a7e06cc064805508ce06041c7839102fa12cc8bc8e8504c607fc3c84055802616c429f81b30b6e14346ce86ad03f61b8c22a805724b623a2015c0130b624f4c22c9477039e038c21f80830466549c21e40118026001400783f307e217649b783e30b624f4c34b869b0a82050400883bb0312027415a821322f1004638b83cd03020e441f98013000a003c2ec800307e24dbc1f1869b002616c434b85410366423c9e99179002208cc170834d0eb1004634d85b10d2e15040d98141211e1a7434c93d322f20044171822d04624fa2008c699041201ba007d3e707920eeca8f88d502821c64005c5b10bb212c429f811908790016002800b00065412002c3f30016000c0088005130a3b8438c943b294d0016008800b0026001400794f128c2059c38c812507c61bd408091a5094500567f9818d1b41003e002947d0022034c005800300261c641f883e30dea1c241e483bd001e131c2808015094651e428881c704a2015429a9479119a00ac8788075011616e46da408b9ea2358c8008efd006604d203acf9900e336e40c6900c80ab131ca3e84ef235a150c946917d062a0d3403b81fd27ca0312015c69503260da45398bc317a216ec5c94015a32648fc03e821903c61b748e4400f8dea004c095926f005601f410c91c524de01f403f92d30c55001600880d30016000c00988df216e0054a78871907e20f8c37a83c9077a001426385190a4a257a002ce5509fe094446f923f1d8e004c28682a325e2086474b81bb036e25c468481471c96003c6d88355088a126c00240158016000c00987192ace002c38c83c907c60fc400880031caa13fc128819f216e237c06980130a1a1ab402a8edb0b7206ec0db800f28de005202ac69503ba25244a586208023002c00195050022002c009805509f21c6202ac0110016000c00983f107c601c48aa83c9199e07340e385370a6251f490793ed033e14242b5825121e239140fd805480e3002c38c40559c6a0b1402a85b91dba062c7cc4055a00239dc8068075006a51a2008c00b00061c644e4800b0e321bd400993a107e20f8c1e483bd0e12333c101951f1b7a002403d8079234a000c009800b0e32134c907856b26be050491f86f501161b74315823b202a19d4727400b8016004c2d880030bbe159c9a685188017004c2d880030bbe159c9a6800b00220fcca5c40118b62177c2b6856f0ac60fac9e991b480171c5c00985b10006177c2b3934d1dbe004c2d880030bbe159c9a685b70a1a002c00883df07ba0fa40da81b92a3e051c67d80f100aa07843b0874f294611bc7934055a47e53749538014804f3e1c6f440159be23edc77e8fd91f0e3f22008c00b002616c400185df0ade15b41ff8e2f0022002406e8e0904c2061ca764011a1320042005c0130b62000c2ef856f0ada159c9a683f107c6002ca8f88d5079a00240a0828b05560ac406e8e09048216c42ef856d0b6e55b415e8233087a051c007875f14a207842418767212a36bc848400f9dfa3b5c7ec8e7721823fca005c0130b6205c42ef856d0ace4d342db83bb199e080c1c68cfb24ba4afc03c85211b9e003c315909d2026247c005802703c21d940fd903728de17b446d88ed017e1cb401c887a801f004c2d885df0ace49749a685b7002a17a4007402782aa053ca844015802616c42ef925d0ace4d342db80150d9e003e48f909d2026002e889875f223642f42228e0c8007000c2ea87190916003c013800b0baa004c92c947d290a0724319853e8017000c1ba80270006175438c848b001e529c86740038006009c005800f00aa) (ReplayFast.packedGroup 6 0x25341ee944f07861a521d6c30717e2287400183ad077e2a6a1d6c3a3160a2ebc1eb8a1d0cd61d0c1d643d99f2a000a1e1d3ff18bd0eb61d986950d92419a1d1c3b1060e4bec5f8430786fe15aa17ac3070e350aae2d883a307860aac17a83ac855701642d885b307b22f0c5d182ab282d0f662d8837f13e10f0e0ee8c6506fe490a1d8c00314390eb60018a3e87470e8c2d985b1075a28fc5e88c8719360dfc86b8704875b01642d88ba300b216cc2d8837f270a2f3c5e189f107561c9a1d1c5b106fe1abc60a86b30b6616c41d183ad05ea000c4ef43ad8d061a040ee86f318ca1d0c6148c570cd211b48ff43a384e609c435985b30b620e8c1d68b2310522dfa1d6c6410c761a0434280590e1e4a945e143a3951e2ae48fc8aac86af133c23c91ea80470d5c01143a18d5e1b24ac6439b811e177a1cbd35523010e461b489f881a7274c06989c6871f38f49cc93f681a7271402c89ce805f0e3c1c881951ece3ba46ee8f871ebd00b6028802d01a6231a016c02f07f600b216ac905124626a41c6830504190abe16a82ae872335f469a8d011f0e35ca1c7cd89032a3dca1c6c3ab074e22f21c3c3ef133d0e16afa910486fb197c40e4371a8a2458c517436f84023b521abc0030b8a029a1a6c27f1e750ad615a83a086971abc94c433f865a274c9418a0a865b0b644f383d513890c9e334829a862b51c48ce42e395be557c58c42df884e2fba047c717011d09261b489ea8463563c412408f8b3e023c1248a370b3e28e42d3823114690aa65128297852e2882124c08f0b4e09245258a23148e1b24a798a148493023c2d38249055a0aa412442ad85ae4b22154c6b5239a213490a93528493289432991fd141905f64e0914313c9045e16c89f48187470c4f4408f8b3e09a4061808f02fa3b0a047c0c3011e169c156811710be47dc154882f188e30b40528248822f045c364922523be190c5f44117988e045c5eb42ad84d2167c0be42a9a6d22fda124cba722622eca08bc6d52449030e04782690b3e169c061890311fa05f408b93851741030e2d3859f04d2023c0be80c3282e194c8fe82a9246e2e920bec00307ba3e5436183b9289e05f42d782e28187217c3918248811f023c2d38269262a030c0014141880610c2047c5a704d2167c0478c5d000610ac60780c38772498c18a408f8b4e170c13485b700060b7c8e6884d22ce485442a881b0efa0c9c196808f065a194c361813b0cbe52c4aaa817101862bdc24782ad067e2a22061c6dd07be55840e681cb0186050493593730a790cfe85594070531023e36e865310362fe461783ab02ea0e14236865f176a0f3c881858b14c2203c55184b704da0f14179932911ae150429e9393011e52d40a0843906950cb61dc9262864f0c54193913102750c9e32982df17f20eac2c343158d860ee49508f9507ba05f4171c181056249ac239936522910b7e35786b518d10b661e9903085af1b2436a89f4822f2f1408b8c0a85ab0eac1d98a84859b16dc2d8802285730ee497042b593ae26c41d289ac8563519c3f342af983e0e9c55f42ad87665752155d15f105d0aa661091fd17cd0a9e32e8715281d09ee365827a852f27ac02c89fc8503281c1e989f484f7196cae54249a81e09248e64231939608c2135c253290d09a62db802284930eac1cd423d84ba39ea11cc7230463473435a86af144108be8ee92050daa27ca116c3a51df50836335829680ff01fc106422b8b9e52da113c66f0501084e1099578820b04140e6422187ba502210cc0cb2755084e31b8634841b020495842098cae24d20ffc58d003503b607684650df9058e0b180e5287654720a0c141004507f6128894e83f703c40a1411f89ba047a0fbc5b70b62029a0f7c5b903364eca0f1c33b07fd077e0108069024d075ea5f8aea83a311a42a141b58d86438a0cfc53928e1066622886d682a3193c326859929fe05420c9c18d1aed061e47391908307000c1e3871882df0f14001416da41614120a8c6a129c90536353810b2b21051e27a941080ab015448a41399fa20d647d741378d3a17ba09ac14d1c764e1c7eb412b83a235840cd818f1a9900be017841e82371b24a1086e8823310ac60740d381a6512478f835920a1044e55782e91631040690f8af681ab060c57440d3a8920d541a98f06817f02fc0cd818f1a5502fe69681951dc902f63058238815f48ac86540ada09a3c3c78e40a987e20fec4c2409f813e0554a90409f9fb2054473b402b898e14fc015854129f21402045c327165101d68528f79032a363a037c3ed00af0f8c77040098d921b54004405580ae01546ab4057831e066c6a24055832a3d1a01fc6a90a8500be16087fc805b427c1b89072804f4a9c1f791c080273efc7d680271de9002e29f811b0a81000e005801303be000a005c0130b5a000a002c671015d000e001800500160fd4a82402b8d2e1a6c2a0400f9b320e5c7c1400b83d20012004c6d117a500160018013000a0024005800f00563b840168c83269900b601580e928fa461c9e2812509a600bc2a1402ba8fa00ac1f187d7038d00aea3e802b01c6461c9e284b5024a49bc22f84d30a861a5c280402ba8fa0f8c0e3400f80060024005800f11be52e466783c90e31003e00580050006002446f80e92972004c1f181cd038e14c429c87190dea0f241de87092872))))) (q (q (q (ReplayFast.packedGroup 6 0x2a0c51a411b8ace28942b38a210d9215241c6871714461abc08d89b504921b9437483650cba0e8430e839b04120e7ca3f8a1f13b6146c37c86dd09310926420883f227a1c8c8979143131a09d44ed89ab13f9046e2b38a210e2e288c1c685490d5e1974237811b0c364c0c12489da87371acc3648c3e871b159c51086c90a9227ac14b82d925f628343d789da8707170c2ea85d70ba20b921abd475225619ea1a6c30507050046008842483d700440f542fd80221de2172c01107350b560088356859b00441a6408f8022023a158c01105610aae008859a81db00440764169802205a20b6c01102d90a1e0088286854f004447f4293802242e2111c011156d082e008911c83ff004448e41f7802221aa0f7c01123a1066600891a283230044a27415180220eda09cc01123cd037e00885e6816b004424740838022474a037c01109a901b6008914880d700448bc406980221bf2033c01109e5014e008843a80a30044105404f802248a2026c01124d5010e00891b48063004491d402f80223fd2016c01123e1008e008920a80430044018401f8022020a00dc01b1f5604e200dc1911ded004623b801b003e000c24e801112560084011867d078e50ec06f401f8042007c4a0871700a6004436984770006008400d804f0cfa5704430802d078e24dc2a791111e7a1454934943b125100b600d94f4803f008438b801b00d201b433e857d003d008e38b80218036160c23b401f80221274029804d009e12a423e83c2802712a428740118026004423b800307da06945ca401380220f7400880230036335c0c285b4802311dc033801f002202d400183170036008c33e849d00d2014c0288021009e01ac036815105fa00b41f681bd07d20f8c0378ded028e0aac02a812726fe13ec128812b0332010c00981f7017e1e941ac847f03de0a4c6a94013805a11dc033801107c60fa41f683cf00d6054417e8023054e004c16a88d8805b11dc01181830046006c2da801100d6019c0a882fd08ee007c05a801b004619f40348051009a013c036822303fe071c0e983fb005a07dc01785a307a24c74318847919860e9c4934223802201ac033815105fa088c4e481f6844701340278223005a0ffa111c01b004619f424e806900da0fec2be8f9682a3019c00f8011016a12740348051009a01ac03683df05ca0b6c1fe8cd703fe124a009c49d00a2013c02685fb003619f4034806d0afa0e2c2dc80130445004623b8003078a00440de83eb07d211dc00186c30046006c034885d280a085c15d8343091a05442da42a7859a0a9c49342cd88ee194c15388dd08ae2432008c2cd08ee000c1e286c3004601a4033806b00da335c0ff8010859b11dc00183c500460b340558718859b008c00d85b483ef11dc1c688b30766248a0efc003007f0b340fb85c30b89008e2db801b08ee170c011401b807e07a4026803f0b62013c0e493d308ee0e8c0ef8053000601a4033806b00da0f7400d84cf0a8e1a8c1f483e323390aae23b804d009e071c1f18842807f1c64251803f08ee0f841e783dd0922120415589410762243a248d437092112062408986855700fc251871907c20f7424e847700d2008400f804d009e16040c481c9055612a405d943b024d0aae155869487c311dc0018021003e335c9e981710b6606241f0832b061647545a48c9500121c3c431885f102a47dc25a948311de24dc46593ff126112d647c897312ee25bc46744a3830611da01fc47700061c641e383fb287601a423b80030e320f1c036803e893b127438b84a2895f129424143cba87a0f2a251c49d094611dc16681e927a5128e033806d096a16dc25184770042007c1ee81890b5a029a251c3ed08ee019c1ee804d009e01b40e481f709691276033806d096900fe0ef857f007e467224cc4ed233908961128306892301a4029804f00da16cc2bf853e88ff230423f88ae890719749fc448191f225dc02c891688ff22cc02c88ba87a323bc46583d1121d0aae1558918807f014c02786a3007d0e5ea0b86c9072d010e0218869129d11f64c7910e81bf014c027806900da15fc29f804d01be11e623c89550a9e250a23cd4bf0a96259223bd1e108fa0614446817108ee227c44b832b08f2221223ec477113e3e543c644798cd2199223bc8a70cba194c23c817108ee220c0c291c7111911de23b847902e2229c32e804d10fe3354987810310ee21bc43983c511ad11de23c817108ee229a23cc8a70cba194c034806700d601b443f86d523c23e548b7887510de1adc5e6447787ba0f7c44180d3020621fa1d1c567074511c632f894488df1b24a1a933688bb47bc0e54425884a2172087c10f0e01115e1d5810f280110e66d08d83058235da21ac00313c1109e2e892770bdd109620d834c88472b54a1d83bd288d101e07e84070285107e34b9524883b0d640a4936a882b000c0694409862e000a203c52d0a4204a2201c4671d09100649289c08787260c6ea42c984de0ba416443c18cc2187440693fe876305d46d389750d161a4c3ff874b0c8218e43d643ad87a61b545e541eb83da07ac04142b58e761dccb0080b8826303ec1ae813084330b1410c412d825a0ad21c3c259070d077634a81dd060d0e8e0279230860f31941d8867d075a318c1d18b05175e0f5c33586d523ba218c40a830717e20f045d783a3160a) (ReplayFast.packedGroup 6 0x338400c8ccb0002337c06d8061196e339c0d581c1038632fc6558cd90b72492c8ab4007809632dc0ad803506fa32fc23081610032332c0008cdf01b601840c58049000e02340448cab194e38241209223088a248466e404986fa32fc024818b0032332c030821919ce070c66c40018032332c22f800119c2025465f835b0342090465b81a9034e336465582c5019a023405c873d0f7a1db43bb839b1992096c12b825d19a6331c6748323028a51c46564095812a16dc0008ce102c249dc67140958002338404a815ba07232b204ac0191996035c0008ce104ce025426c857719cd025603081db0ec61d1404a8cb7009706dc673400188be07640008035006632b4653815b01d2007a000c00119d2115400c8ccb04a6057465f804b07c100060ae8cbf0032332c65283e7000233240fc8cdd080a012c12581fa8097012c06b80610bc61784910871f0ece1f2c218850d28e232b4203c2672815101601b81fa83f310148bb81f88003091400041f9a37a182c0fc88110ca10e6e2f285e10735076600c8ccb02ba32fc03c807d048207646748403199200041f3c44707c33374202916b19cd0e6e11482c1058633640df8caa83b3090406b80610bca11540008cc904b6095c6698cc70722205c3e7876b0eca081c20481d88003035c030800100930e6c6554001809217942f082c304521dcc3bb871f0e7a000405c43d1811a1c6a0aec45f06b603ac0d08cb70482057400c8ccb0bca17840d481a719b232ac06682c51a1e1cf43bb87cf0452332412d846319a60e44674401980320f0e2438ce28747023c6714267832e329c12cc48b19c5006666f837d197e036400c8ce108a216e412c850d04ce0e8c6568197077b329c1dbc48d19c50e8e03094b509b24922133ccbf19be33842dc845101b2338465f806119c6023c3f895ea84b30e6c655804528e232b401a837d197e337c00c8ce10b72114406c83f919a6018412c876503b6000c97080a684b301842e9872d19d209340fdc5eb198d013e9568cdc80330df465f83f919a6337c03085e50bc6058423081fb19d2099ca7e804f1956039c0228ca70066021c12c9429028651c40788cad1086006426c857a84b3149c67341fb82c2036403085e50bc6095422983a3198e097c00f908901ce32ac653804500664f24043825903f61c6a1d1c255006e0964a149471196e32b4191938912a50e6e0e08ce686471794191820687231784371825508aa189212cc52b19ba012c030814508920f9a0a7c0d901ae337c665825903dd05162f185e10a1a14ac66e8449086101861c88cbf029232d40a78cad01fa0554669815719c201840a28ca50bc61784a3884072722143426c84f719ba536c66d439187f6334c0a58cb506fb06ac673436d88461c621a5c66909410c7614c877f21550c6e93a8296857333544f4422da4a6055c0a4921881ef1abc07b86730d5e21048fb8723045a28e496d8836845b03dc28688fa81ef194c07b8171144a12e4357854f0d9a472c429884d0f921fac90a84e5292a28e40c28a0b014a08b418e920c845b1abc8e588530dda0c6c31f822c81ef289425c85b70a1a15d435786ed0a9e1b348e5834b10a621343e487e509ca1ba4088836504aa0db44f282b91416029495c80f701ea32e4398436d8a9e1abc8e588530d9a1f941c886e88563189c1584363aa0228ba14dc6f108da0df200cc019297908e61de958906c60cac3c6934506da08e497d865d160e2a7c5d8865507ae0a6c615436d847247d4410885f23ee218c40d83a307360f5c1b643a3a5f63e540b8948315f10db611c882110c6206c40a92a107364ffc1ee862705623e54016841902e20db44cb861b096e42ac198840d0c0e2a721cdca6d07ba189c7ca90ab0c360db21b1d58906560ef41ee8627056200a438b82250f1a4d1497d8f9502e201b430d83630cba0e5c387886310be206c8fb9321155e42ac58c43638d8e0bf41b1436d830201b20ebc4150d86075c5768af30d9a0e6c57a83c715ee208443087c90fca32bca1d8aea83af2bdc1db8af303ae0db430e839b15ea2bc41cb8aeb098e1af41d141d795d22bcc1cd8af50dba0edc57883c315de0f442d181d7295d0f461cd8af513920f1c20a43c387362bd45798af10d761bd48b08aeb098e16a4a1d84210d56005c96e43b787361c5c57a43a38b5250ec00b92848737194c57986af23962134897941715ed0e3623d8c01105e31ba028c0b100a10bae01b907085bf12a491a882e84f70b7c53e421f8da20f549a188631036205432986bf0d5e187402c827b0bfe52942378e29043e0bac223894e85bf29b402c8a9e855b08e4156427585be08e650d823918b20e345818275175a31741eb933710c6206c38b8307153219541748471184d09d662e838d16062eb41eb8c5918b6240c13a823910be2a643918c12871b286c97d8002855b0b7c62e4239877e000c50d411b82361c5c11c8a4b0ca616b451c91d7142d08e61c6952907361c5c15686c902361ac41c686f90ace152411c86e90dca0d9430e8a330dba497c15c89dd0c1227ba11cca37047221021cdc39b02360ab436486b10e2e0e3437c85670a92285491288610fca1ba437283650c3a290c36e925f0572278c30489f68737046c28582ad8e2e0e3408d8a472a520ab451a438d8e2e159c719811b1cc20b5c2d692c90493)) (q (ReplayFast.packedGroup 6 0xc5c01a800700660b441c3403587f63b82003c00707f6000c00381a700960c5c1fe803380ea00d401981952a2a432a01fc03f20bd012e1fa8006807f02b479783592159001e001800f1dc2013c19c9479000e0d4c00a4007809e003c0018ee10682012c19c9479049a0cd46548317007e0124a5a805b000e01c40ac83730f321e6c3b9876b021246cc1f98511052210e202dd471001d00fe09781cb007e060a027c1931f6d012e7d3818d1ad9012669d818d1df900d601a8d3a808f427482790bc806b0654793400f91be00d41fa800f1e06065469240359cbe353c08880a3033a003c1fa88de806734ec6c18d4f1b42413c6c74019861e0d12006c17d1495001e29693328003000400383c319b500060038cdb194a17840068ce108c2000401a805f195a059c27b925f0dba15ea000cce7001a338400085c119c5000600c800d19c2001c66d8ce309e253ac6568575001a338466f8001196a1434291803319b9006665b80190112329c00383b719b5006600c8cbf000232d407d800719b6011c03085e50bc61c743b183bd031a46ba00cc00d19c2001c66d801909e2338a019c5e30bc20d9a00cc00719b60034670816b08c2339c2e4857e801b003465f800719b6000465a804700c217942f18019195a338c66684fb091a4f5465b8ca701e200cc044871d0ea201240994019800e336c0008cb50032339c0008cb501e600d40038cdb008e17942f1883b0ea21c74671848d194e021c0448cab037632da006ccdf08a203642dc800d195a001c66d83bd03a6065c02780490096338a027c0610ed2076a025c54900c21fd404795ea8093001c66d8001196a00662868513009d003666f800d0a92074c1d1400d8b72003400c8306801b001c66d84fb19c5001e2f18007001a33842268410803352fc34a400d800e178c208804919be11940258cbf02d603ac00f8241001a32b42278443003233a466e877502d24f6c3b58cd30646331a025c04919be012c2e78ce28097338c2f180070096329c208844319ba012466f800d195a56843b195190c6632aa025c0490916337a024c5e3000e112c208400d800e178c0068ce9089e1042006c5e3000e104423481670bca018c02e844b0886337c66e80531996003465f801901d61dd400f93db0ed6331c1038205062e0a2c148949f194d00362348061001a32ac071804b0ee61d840f085b72bdd00360b38053199611a40008cb5001a06647428cd31f0e3322006c5e50bc203a465381d519920b0c1c28228800f1f1c3df87c10ef61cec3b18007197e0034220806300ba1134225844f0886338466f8ce919ba01246658407195a012c07180e91956329c88282bd058614a4664404b800232d42f285e102ce06647428cd3192e3322024c00d089e33a42258cdf089a338467185cf290100360038cbf0f7e1d3c3e38771000232d40068ce1009632b40b38049018e035c06c814f00b6332c66f8cc9196e03b420e8cd28093012c65680390f7600346708001196a011c03080650092332c128824504a6092c6698cc919d2331c8cb833b093d01260008cb5008e01843dd803900ca09040068ce1009632b40b387c103de337c0248cab211211a46748729049e332466382d107dd01260068ce1009632b40b38007197e1f0c39b87bf0f9600e40348cdd0092039c65388f3196e53ac67140698bc6178405e404b80721eec0038cbf001a33843e087630f7e1d3c3e58001196a011c03085e50bc61784079871b010a20ec286809500ca02340258cab1996021c65380e700e6334c076806919be116c66e80bd893610ba039c001196a09341238073198e33248db8cd8812b001c65f80d101b2329c12c8cde811b000465a883b0a1a011c03080650096332c0468cd9037232dc0c5940a811b03840008cb5298603cc5be835d19a63324168919707de33a41278cc680973294128824504a6092c6698cc919d2331c92281f30bd2057c497832f00461aaa006c007197e1eec3a68001196a01840068cad01e6047c26e8409023900362f08001196a1efc3e5809519ba00e43dd8007197e012c65b874f0e761f1c4018771008e0184046807702ca334c1c88ce900b60194126824704a2331c6648ccb03e6182c05e82cf057a0b4466c8cab16fa003405c40958a264ba202dc5e500b6035c0688ccb194e080c700828b040a331a046c0390f7e1eec0038cbf0096023467180070a92023c03084d90f821fbc04a8007197e16e41ba8cde812b1584286867c811b4e3c65b404b8e9e000465a804700c217942f1924701f61434289871b19ce3374042808d011232ac65380dd018a071466c813119920b448c58ccb19d2035c129806480931eec3e38001196a011c03085e108b6041c1208065019e036c6558ccb29fa3e8c034825f19d2332466981f1198d00660008cb50bc21134225844f0886338466f8ce919ba05ac075840302d24f6c6648cd30486331a003c0390f7e339c0008cb5008e17942f181a5035e32dc65580fb07a1000667381ab0002336c01c85e50bc632fc0038cad19ce07040db8cab196e0114065808d01ea062c38d954e800f32fc0008cdb194a178c2f080fd28e2143467385270382070c0db819f0a6214dc6708cab19b232dc66e844d019602340a087cd0f7a1f0439e84131a1e455ca7184d9057a332c664916d02520e1a000c04b000e) (q (ReplayFast.packedGroup 6 0x95c46b804d014203b2026c0d128fa52842ae91c50259009e0d481a711ae0ff40d094a1000a06ac0f481e503ce02041fd802700060344a3e804d28de3d642ae828f070204b43b792cd2c0e1bd438691bf27b90136a4c89c0804f020401b87190dea43b433782270dba10dc04d8057009a14f2002c3fb004e000c1fa81e5000a00da01ac0cd056a0e9c3c19020800b069c0d483fd006a068401381ab000a3e2c0018f9505aa0b6c03181d702ea2b7c58e8059163100160d481ab21f20fd401380030d464674a5a853b006a06a40d08f95034e06ac1fe800500b641cc7b381951af9016e16d837500b61b6406a405b80b6372c1618cf9032a385a02dcf5f20a206546b9400587ea009c00186a30dba4e5434f848507ea009c001919d006a069c0d483fd05b607a438c800502c500d6013800307ea00d402d8d372729016e01a802700060fd40d580b1296a46741a186a900b502c601a83f5004e000c0d581e9098e016c07e80b129920d0a058c0b1000503f60f281e7035600d41fa80270006131c02d834501fa3a141fe81a703520c5c7129087215e40d487e90f7008a033417540fd898e02042b482a52515016e12b83ef07ee0a9c02b82a4804f009c1fd803587ea06a40d581e5215e433401a80d1006f016c18a4035862e0c84a3e8ec8804f03f41fd83f50352069c0d583fd03ce389484390af219a0114066803511ae0fbc81a82bb09be00dc18f876f004e034411f90fd272a41c4a32852b21ed00d60f381e507fa06ac0d081a703520fd407e8107219a0fec01a8109296a021c03a90f882130ccc8ce80330a3500d6068947d28de00d2083cf9522de0884367901b052903f60d481a703560ff416d806301a503ee1bd8379003d03d607f88c304c24672079cf7d1c060b0470740ed84b6095c1a240eb84ca2622073c5671ec5038625d92c3107e1f8435894bf014a4c148c0804f09ca09541818309257103764298861258903663f087c9225e214c96240d1800601a204dc2850136176c17040cba0f609448514067a05e409c19290a4806309f406880670a8a039413e94ed006208449b681e907ba556496a805d0d3a1aa4065944b0b5500c62a2809107da519c96a869d0d520c4c01891990042106423985ef0c0634c2033c54501ca09f403394ed01a1019e13e806701a30fb41cc40678a8a019c0b583ed25aa1a7421380ca80cf098c03340cb86160c4418980e504fa0e4c0d194ed03fe235c3ed88db0829031e09a8e0b0716066c9d98d811a72341c79c8d74818b07a438c40bd87061c62059c119055902c61468718815b1d1c1da4095a4ea108490d9121092901ce4e0808700e626fca09808880e700344de80730d660a340344073937a505c43087e50d9249d430d800d0d8a1b942638f1b00e502268fe89b2810f021c00684c90dee264c1c74087947228d44dc800d0112289c04a8a370d5e19743648655288a021c1d48a00812b0a3438b806906da1accae093550ce5022651a8089146e08e4a8840898df60bdc38c40878d5e197436486550e1e511443183af103601a493a92fb0c3642ac069400d8b4200344dc85a9146e169c1b68a350d5e4c2442a881b0cae2814507400d80e201d400680871382169c1b68a490d5e4c2442a881525f6034c4fc80f7145e244452289c30ccd003603880690b52003452488530fca49d430d874913f1021e2d4808680eb16a403a808780e2292a03ac0710b5201d4aeb89c11492285c32b8271267a5074426868f053501d6505807180ea168403889af13de195c9a4407180ea01c49ab89bc80e31b5403a85a10cae01c406982d92412217c39193090d061abc89a8a3508da284a038c0750cae01c42d08087011228d435792fb239601a442983af011b1e3c41c805e811301d432b91fd14264d5c03a4087a6ce280203ac5a9148e16a4a09941710c6206c2d3836d0b5249d430d937d142901c62d4837f273a0dfc2d4807100ea01fc1d4933e80ff0f4c18286d5054101d64f480718b4216a403889ef06fe01248a740718cd20dfc987892480471b0c62786c32596008c13f82cd024205b2011d2cb05660adc10880b10166008c0a8406580ca01c2034c06900cb01944ee89d913ca01d4ac189e280eb019411c40738e2e0db2032c43500ca278c3c68071abf62792034d5fd13c9019603289db099216849138e3d28c24fda032c9e50d6a2644af34063a0c2421c1618e248093011c02440618ab64ff201dd2ff0075017e359962480bb31d411c405b8d4e06d202bc07b00fd013e378866c809700b40fb404993ce27dc1d489ae808f011c1d5949a808f29a41d98b98807f02b401f4035822a268a019ce6121ea5762007c5a70842486c7aa806a800f001c667816f001e001c01990f9000e003c01980351f3900ce0d78032806b001c0078003006a0c5c01981af1e7e0ff41fd80468067000c0198cce806b333c0d38033a972222400ac2f303c61e82007c007035a07140df9370800f001c00a8f51001e000c77083391ef205541a08f57049a353c068831700660dcc3ce876503c216dc0c14033802a3b840018007001e0ce47bc803307c63e22019c3551dda07047ce4015835e0052015c567005500567ce8007800e015c1f68007800e0fd400a81c11b75005600383f1000e0fd4024801507e61444a3c8409209d001e77081a70006) (ReplayFast.packedGroup 6 0x218200bc3170f1a005c004804501a600143648717006a221c1cf943b00120014364836d004a038454140358e2e005c004804501a619ac0028a0100ae50ec4fe94bf0069015e0048005282e218c40d877d008a034c335839f079226c4174865506de0a6200bc04501a6001400486c90b02169438b836d00ae581cac983c907ea0fcc4d8808705d2195400b84af26bd005e00b857480af002433580050d920f54139888723ba0e7c42f914d227a05c493c40358d661b2437784bb282a00d42e34045808a0a0c1ed805c80ab01cc4da4045800a011403286b300121c5c1b686c900aa0a5c2d4941710c21f9402b854f06c6131c36240578d661b24372861b06350156004865d00ae0f24492839f000a0114032871706da52fc02a8a830b4a11d4a0b839710c2217c30e87e5227a18244f389f3060609c4337838902e201ba02bc00928760a5c002804500ca1c5c32e805510962a0a02ac6b306da1b2407084bb21a9011600280090e2e0db436483c725f65734a1d82971506505c01ec4bb0d7100e600280090d9252fc375942f06ca044419940358d1e1a441094025852e002200ac027014d002600485a9287644b438b83e307e60a341cf8003138249d48a289c304c60804a3781f5012a0c7432382dd01a5002638b802500120f2419589c9016a000c719400980120cac00a8a25154605d41d38271176a203c3d587ff105e04ea00ac00503ba0cac00a4009801216a4896828d0006021a004c32b1c6600d4004842a806b002415640258656282c0128009181d00961958717182e001401283c728762fe48b08bea804b0cac0018a0a802b458409d4009ab9a000a002c005149200140048015137a0f244254015802a57440044015800a0a2c0048a2b2b82217c89e95cd0f1a015a004c015001208e40028280802b00145244009800a292411c8005146a001400483c9287628844fa8833086a02d41694009801225d43ff9131000a284a004cc1d10be44f40028a2112a201d41464005881210d414695cd047216a404987170d2a002400a81d3000a4c7401283b117ea4b64600402584ea4b6463740158012102421a95cd04720a342d48093002a4c740128171006a016c5e28103163100d61d8931717e9009638b8695081210d4ae68239078e0a340498055015500562048435051a16a438b86f5296a00f400a85750546497c9bf8525004a25ea00ac00900fa22242048435051a01f4246803d002a16a4a5a81112b9a08e404983c70e2e1a540e383cf07d20fac60e8cfb10c221943e48725006a35746b785bd095a01147bb8f6b1f1e094401c4045a95a063c27190a3019600e601c91b8806b024c60e885f23ee218c40d87d9081210d4146848d0012573411c85a90cba1c5c34a809b0b7200d402294ad031e44c4171805b178a0afc3e940459bbe3dd47b48f8d008a094401c844d2371026e60e88650e4a01542df407d807a005420484352b9a08e404983c70e2e1a543d28055895200d201ec015081210d414685a9296a0024ae68239078e1c5c34a86f5247e03fc7b194d3271e36f40c49591026a01f404b8cf7016a2c3c1ff81bd237e031c01e85b91c6d00562048435051a16a438b8015278a4e3a00ac409086a0a34115848b090e16a400495cd0472024c1e38717006a04aca5a869508f64f149d68127004a03c4a20843f1ba2071c1f483eb026a01540a380c904a20ddc3cc879f0e9e532c27580bf1e4100262048435051a573411c85a901260f1c36187170d2a0f7c004809b006a12a405594b5002a071c66780c10f4a121caf785ee8157210c24580ba8137102421a828d2b9a08e42d480930e2e1a540e98005006a11ec0bf8c6e80130f7c20484352b9a08e446a86f502e2002421983c72b2203fc10583f90d86545c363814d01ea48fc14685a90126197438b8695006a208442f91f729060e3402d8bc50dba211411d826d05b9002620484352b9a08e414680930cde0024410885f23ee44f401a948300b62f14acc80b5155d024e20484352b9a0cac6108c9102ea0a342d48c6917b202d456083a704e2203c3d587ff285500561ef801480b708e4605405785022542013c1e90e320fd41f680050006009c055943b20b638cc14b82d729e60922013c0830471001606295cd03a6009c0f480c5009a00140ee945700ae016ca2e82ad052e05fc5ce83ad17b9016e719813b0166458416f8bf880af015c524813b18420b7c64840578012208443287250b7e12a450980359e9e2f9c1d68ba4800b031401386f50d860fec1fa800503ca079c36e94e506864674354805707de00d436e843703a2185a02bc6dd000a0854153843700ae150a026cbf3047100d610a801e804f0fd4a1d80c480330d540a58186800b069c0d483fd003200140d081ab03d20fd41fd80f305b6034c0018f9501e6075c0698003004e00d438c402781e6009c1e98b1d02ea3d841a98f7a804f2b7c0ba80271bc100d615594372969009e7b08f6f1f0a091401a401987ea009c1f78005035206840d581e907fa07940f3804d047e08dc12d809b067e000c07683430d4e1aa402d803700324e5419b84df012632ea02dc3ef068618c402d828e81370e643138649051232ec0a1404d87de1dbc1ce82bb0859009e00281a9034e06840d581e503ce009c00f8e85232a013400186c32401016e0b18718809b)))) (q (q (ReplayFast.packedGroup 6 0x1040654073814a026c0398087274a02aa039c09b014a01cc02286d30cba0ea42bc40a581fa026c02280a5136a197498789ea814b1004022809b0d6a4cec458884d225e4d7204dc0451382041c04d80a50c3649d471940a581262924357928910a61f9442a881b0efa14341b882710cae2294450912708161b9c51285530aa227e41b580a50e3e0bbca83862c814b024c52486af251221348b388530a1a0dc413888a511421bcc182880f098605c49338a39098205dc0bc82f48137026c4de80450066011404d8a49278627d204dc04501fa10040198657013602f41b6409b8d5e1b3402c961f13d101561738022808b282c4fd8a07013602d402a804506d9026e50580b5140e1abc04d870080ab282c50386c9016a27ec334870f10be1c8c0528a0123f24c2402a89b0814b02942c08055010d029650380b513fa1ad44fd938510be015439193091361015650380a52746451c03488610fca0152052c0b513fa0a2cb0389fb0b6e52fc36486af270a09dca6a886101b21f94375942f1266267407c83210159026e426912f2745015693a861b2211009601289fb1416011603e80690a361b0c1cf9583140216b41b1927310c21f9410d89fd281a4c4427340258752015482d8025008a38cc28582a8808b01f48a38068804b011410d8024808b220403e80691c660aa402c803d150621f4a8187b1067e011202ac047014a0152022c6c90d5e194c0228e290cf211bc25584a703f901f607e80d50d6657a2020c0b10c3a01f432e80bb008201a41b4912880fb02c430e86b300d2010605d80fd260226aa01ec65d00b221e443e89f30c3a246c02086af0fca551c1b286c90c3a102c0ac865d102654d422385ff048e194c10f805905ce01f4a4380db008a00f41e7839f07fe01fe0f4801680fb0bb417786af0d92197432a88130fca54d42059547088e58744a740759336217c1d2868d24664502038c0e9096203ea037c5b7002d00de00b801b137a031c3298a53158200dc07a8939150900de00d8ac10b6e00dc54f89bd14a6000c27085a707ba0ee40c8804715760c3490340378036031c4de8a53000600dc0898bf3150a1c445604037818e194c9f8884d242a362a00dc06f00360ba4069401b806e01bc00d83e907f200148428117149100de0378071073e01bc32a83b91492034c4fa80cb05ae10d432e8bb8803701bc14580170b6e07a403a83dd28ce54a41ff8b0f263e034c0658a3500fa218c430885f0f02206c3f58723228610d4524826f112a22444fa86550cba0b5c1eb8679059620b4aa6867b019e08745208453032201fc01b822d003501f6a118a4880eb01bc038ca4913ea032c9898a0680df01bc174807080df01d40378071964e01c457183e50daa2134897922515fd01d600183b9263a0f8c00b83830b2501be145810900de005c1c1807507d641f203ac075263a432a03ac00306164a84acb907d058e293c58780eb211101be001828b076603d403a806f07ba15347ca83d724124b1c04d817110c619243c080c52a9a01f436e909700fd04260ef8016818b19543c082c92a9a01f203fc07f1455004e329801280ff031463f810918020eac03f8bbc8213000c062810910be1c8c9a883bf154d042663f93a725f62c4207bd1f70e46161205ec09301ee2922002c0050179041e00295d882070014aeb4033800a00ca024c005009103f60028e6081eb00141574061800a0182079c0052bb903c6002826881db00149ce408b800a022a070c0052825037600294e881ab0014aed40cd800a2262065c005148d031e0028abe818b001463e40c1800a28da05fc005137d02ee00289f6816f001451640b5800a2822059c005144502c60028a428157001450a40a7800a227204dc005191d024e0028a4a80fb001464e4075800a2f5a038c005164901be0028ca280cf00145944065800a2b0a031c005079901760028a8680b7019c74440438ae615c4021404780b60014023804880b7001453c8a6b14ee09dc53a4047800a011c537805d14e229e453b85b301060a1c53583cf073e484c8ec805a80bb001453c8a77008e29bc02e8a6d098e29d435786c901ba44dc3f2817114d6453c362807107b2012202ec00514f229dc96486c914e9011e0028a7914ee011c5388e2b14d5011e28689af000a29e453b8a6f14d649cc42f872325f2016c52b8bf3008d016e9a7933d14e9015e8e6885510361f6432984a923860afc3478e9c800b1c5c002404f930a0f8c763404d82ae111c13540458cba08c433b403d8ca60f2a01cc0f300c500d6234846705c900967498a38802f001438c4009800a00342d54005800a000c00b4005809a0f1ca1d95cd000a002411283c7002e009401a82ad282e218c42f87d923ee0a34a6c817f290612a4236834b03a605c405b80ab07be52d40e34035800a002411283c7297e00d435886c9009e12ec98282ff25860d948ce87e12a7100d6a578ba0804b00241e38017139202d4012827b055a195401a83b103ae0c9c5ee4035a3064fd41eb8b8c804b001400482250d9252fc0128631006a19ac1ea83d7172200f4387403583ae0b8c1d38173282d0096004802503ae0ec41714025800a0024364866b2686218442f88650f9247dc392884f15a62e8200bc00500121b2402280d30cd6005c03286c3078e573438b943b04720cb414b91dd0072) (ReplayFast.packedGroup 6 0x28e201ec069007600dc97b884d242a004401e83db002e54a451c8a1708da00448988a2505ee202c5179455073900f632e803b006e038495b803700d200ec97b884d225e0b5c9128a12806f024c0658017017e038401b80d300ca00f406980690d66024c36485b70cba0334053803b10c621843be881b0fca0a64855867b049e0144008809300d20f740f480bb06d20b644118fd0806f01a406586b30022005c2db8093008202fc32e80cd014e038401d828307b600dc1fa83f307e202ec20793e306020da4667946f282e218c430881b0f1e1f9402f83290c121d24127811102a611541ab8e3f118900f690480ba8077010c0248061007a00ec00b4049801e0042021c017002201a401d85ad001e0ebc32989b90112018201ec069075e0e7c008800f000a26f44db94fb052626e201dc011001e0184020803b007a02da01dc39f00220f74a33803b0c4e060409c403d8022003c1cf8061008200dc03280cb01c20f741c1839f00d2004401d8171007a00c4060403d8d661b2437784c118da145cae08483107e11ac31e8861094a486c41a80b30632503201bc01107b64b0490e866f28ce1a74085804a806316b40184035806a18aa018c07d2a520092016c383000d003e1df8003003e005c1df827d07ba00c48b7802f265a131415881810d3a1aa4016854522fe010c2398419001e19bc9b28136801f003c1f78889007100b600f83dd070645bc0c094670c4e172c06f401f878a0eec008401380ce016a008c00301a200940228011073e018c145801f0b6616c41b6802d002603f402286b70ca624049088cd50d16030c7674013873e228445280930136285c51c86b701ee197c25480130faa2f9441386770cf6035c026402d860608340498a1700ae28e200fc003004a004405080d1073e018c022802d01a609e417983df01fa416c97b865f109a44bc00b85ad02360b9425884a50966002ca13813f003e08ccad1822f007a0a02016c045057a0cfc41e885b10b2219c97b80930e2602ea005c1cb08ba2354086800a802300b40018009002100b600180d1008a0e9407e4011800603f40168011000600b401b927d1c6500460688037000601141818cd5041a01d406983cf20fe000c008802501420ffc7f580d720163ca49e682db036650c2016c003008a00b406840378006011406880250b6600b60168a17057202aa016c0a1008a0c0c01b809300920ffc1b2820d01760f4c36a802d06c20d7c9e18fdf20e60524122875680930f7c05d80d30daa221a01bc6b7006e01241ef89f9021e034a024c03714720ffc1b2807325ee1e4c42692152262289441c919a806f453c66a89ee802b0f741ef83cf00de00540008103002e01f402480370202016c3578701109a48548b38589046901261f583e3000a41f200ac6c307ba0f7c1f583cf002a005c00283e30092020c04580ed1aaa028c043804700ba016406340878caa006c13793370d92218c33c877d0c364fbc14e40838cba020c104801b008a0ecc1d04083808e249436a807d06a229fcac18a7a809300dc03386af0742577c0244067806e022c174804700b20172032c0d305d202fa02dc06505d2019a007c41507ba4b3c18586c307724b1c5ca94670562189c324864f013a565c02d8347001d016e069806f09c1010ea3392d5062607fa016c3d30059005600a80a080630eec018402d8f2a1e5c89e88610f4618eca29400f80da10649df890908ce57c2006d145041e49d41318421001a4fdc28184cd08d200b490d849501d2007c2b993c4801b451410786c10242048c016800f012900260438009002e0bdc0124009805e0fac158802928da021c004800d082e125c2ec80168013021c1f582b10996016c313802f00120e0c0218b0f0836107c28183310249010e017805b00120e0c04383eb08520ac2004c0092a0900be04380170086001417980d305f60be40178025008a0cfc07e84c70ca64cbc0a88068805f021c00b8043000a0fac158932d005200ba02dc3eb0106016a043c3f9007d016e1f5862707fa016a01fc005007d016e8b89559030a026414181c7161e050a01fc3eb010e0094313829300b602b401283eb28ce050c98f803f0161016e0438025014a4b8403483eb28ce0bcc308805a815b021c01283eb0562189c05640b193d627b405d89ef24aa27e2056c3eb004a519c587932d0d521a740ff8473255a1c0c2f740a587d6189cae9812727160efc587408787d60ff4037836d0b6216b405294b5010e073cab794a701fe02648d58188814b01bc1b6811b0b620ff4172936f00d6097c33f805b00d100ce1bf803280af1adc02b40a1804e009204dc6530caa01941e28003012500c61fe8030811b0ea498540878b62072a03ec5b70b5a1382039c80110b21612028c99d2255009600883628003292404986530d8600441b180450d5e01444e0810704e24a2442a8853109a20543f2916713f238cc1a684c72bca028452287d1142e28e414d800d253e0002008c01100e60094028d1471c6500960088a490126011403480f30362214c4fc808d1c6500869658051004100463698045004a034c1ea866b23ba218c40d807300fa0f1407e89590ca60aa410b80110242230a008c01102f501f60228069110e01f406e402581fa01cc022802500ea20a40344025802e1b4c32e80fd0502194c012813c8083)) (q (ReplayFast.packedGroup 5 0x42002c01703d2005c1c180052972007446f4005801a005c1c181df01e200140d981b90a1a000c18b8031003623540078e4b130a3b1c05483f309fe006472a400f812e333c00f820b00e203ec2b682e4800b005c01881df0006006c002800d001e024410188d5247e041400f8014801f001400b81df00060e0c00794b8800b005c1c18985000a005c018838311be48fc46a81711a12261407881df00060fcc027801f07c60fc472a80c9058a041427f8085013a094405c873d0e7e1e743c482f100260b6cb13840f047a020412b843d1db20d242ec90b2802709440018317002e0e0c98e801303ae1abc0468305013e0dca00dc0170706006c2ee85cb01d2146200dc01703da006c00b838311be261400180f1062e14341f9804f07e2395407784ff03660064725401b802e0e0c072801b2972007600b800303be003a00dc07b00f201dc70480e5002e024400181df0062003446a923f020a0f8c00ac3e90415003600b8383000a0f7400680ae802300541f5801f0041003e00f801529c1003600281e9001e00442db83cf28ce0ac431380290002000c2708b95259e003400d801d069e085401a806c803b000c36185b709c2159c2d3923d2b15006e014800100061b0c0f4860f027e0b9404793e7130a088c093400f8b6e0f3c007800100060644270400f87e2003c002c3b90009003e0f483cf07fe006c007830b0009003e0078009161e0e0c1e79467002216dc1ca801d0dba1384000401d8c92519430980530bbe0074317401b879e00241ff9467263d00460ef800080134bec002c0030003005c000802500223e540c083b907ba189c9508009070607a41ff93a906f601ac06f4001800a194c0088017070616b42d880010cba006c022802702360b9416b84a500460a0476792c9256e120c154839f00aa00ca011c0170236000400882d70036011432e8383000a194c10491dd0802217c00f802f0e46008c9f882a88037005c008830b0b62009c08d82e525f60ee41ee800d01a6002495091ab05621a841ff95970c9e4dec07d80e30071000600b85b1000a194c0088001001e292400a89f9004e046c17292fb07721294069819107822912006c3dd05f9001607e80110126003c1dc801b00ca038406680a70d8602ac0028017019616dc36494170906218c430881b0fca550c006861b0c4602cc2f8929b0d6202ec10a81eb00a20b644118015007e0ffa00dd2fb00230044007803b00d200dc97b884d225e00f406980412412011c020803d01a6198401d803701c24adc00d4041807a034c3308069007600dc97b8855103603844e082e90cf612943be829f0146001450b9575067a) (q (ReplayFast.packedGroup 2 0x24003800307c601fc004801703be0732001c01703d2005c0ef8017070600247708005000603c4361800b039252d42b392a909120b92005c009005a005a004c0170b6e13840028009296a0bdc00b4009802e07a42d8800501ce0b9429f84590b5a03fc1c180030056049c006905d0012002a006c3dd11aa) (ReplayFast.packedGroup 0 0x80170706)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33722 : (runProg 6 (evenMask 217) (s33722,get4 s33722 0) p33722).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 29] [60] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h46 h47 h56 h64 h78 h79 h91 h96 h102 h103 h114 h124 h127 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u117 (R u114 (R u102 Z2785 102) 114) 117)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s33722 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3741,(R Z7470 u46 46),(R u1 Z4 1)⟩,⟨Z864,(R Z4818 u78 78),Z864,Z864⟩,⟨Z1659,(R Z5556 u124 124),Z1659,Z1659⟩,⟨Z2639,(R Z6967 u46 46),Z2639,Z2639⟩⟩,⟨⟨(R u68 Z173 68),(R Z3993 u78 78),Z7650,(R u68 Z173 68)⟩,⟨(R u117 Z1062 117),Z5108,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u102 Z1955 102),(R Z5816 u127 127),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u57 Z2914 57),Z7085,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4358 u91 91) u124 124),Z7798,(R u65 Z421 65)⟩,⟨(R u57 Z1239 57),(R (R Z5267 u103 103) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2183,Z6722,Z2183,Z2183⟩,⟨(R (R Z3181 u46 46) u64 64),Z7200,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z639 79),(R Z4645 u127 127),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1450,Z5410,Z1450,Z1450⟩,⟨Z2295,Z6824,Z2295,Z2295⟩,⟨Z3540,Z7357,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3806,Z7510,(R u65 Z25 65)⟩,⟨Z926,(R (R Z4865 u78 78) u124 124),Z926,Z926⟩,⟨(R u114 (R u102 Z1755 102) 114),(R (R Z5585 u124 124) u127 127),(R u114 (R u102 Z1755 102) 114),(R u114 (R u102 Z1755 102) 114)⟩,⟨(R u56 Z2683 56),Z7003,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨Z225,(R (R Z4045 u78 78) u127 127),Z7691,Z225⟩,⟨Z1101,Z5155,Z1101,Z1101⟩,⟨(R Z2001 u47 47),(R Z5868 u127 127),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u121 Z2937 121),(R Z7114 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z476,Z4414,(R Z7844 u46 46),Z476⟩,⟨Z1300,(R Z5295 u124 124),Z1300,Z1300⟩,⟨Z2219,Z6742,Z2219,Z2219⟩,⟨Z3325,Z7249,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z732 79),(R (R Z4726 u124 124) u127 127),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1505,(R (R Z5456 u91 91) u103 103),Z1505,Z1505⟩,⟨(R u102 Z2379 102),(R Z6852 u46 46),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3586,Z7400,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3859,(R Z7574 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨Z970,(R (R Z4895 u78 78) u124 124),Z970,Z970⟩,⟨Z1818,(R Z5736 u103 103),Z1818,Z1818⟩,⟨(R u53 Z2735 53),Z7038,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u79 Z315 79),(R Z4188 u127 127),(R Z7730 u47 47),(R u79 Z315 79)⟩,⟨Z1134,(R (R Z5191 u124 124) u127 127),Z1134,Z1134⟩,⟨(R u57 Z2095 57),Z6313,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 (R u114 Z2980 114) 121),(R Z7134 u47 47),(R u121 (R u114 Z2980 114) 121),(R u121 (R u114 Z2980 114) 121)⟩⟩,⟨⟨(R u79 Z532 79),(R (R Z4552 u103 103) u127 127),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1331,Z5330,Z1331,Z1331⟩,⟨Z2238,Z6766,Z2238,Z2238⟩,⟨Z3390,(R Z7290 u47 47),Z3390,Z3390⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4767 u78 78) u127 127),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1533,(R (R Z5480 u91 91) u127 127),Z1533,Z1533⟩,⟨Z2481,Z6887,Z2481,Z2481⟩,⟨Z3633,Z7425,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3883,(R Z7602 u47 47),(R u4 Z156 4)⟩,⟨(R u68 Z1010 68),Z5081,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1859 68),(R Z5771 u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u56 (R u53 Z2810 53) 56),(R Z7065 u47 47),(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩⟩,⟨⟨(R u68 Z366 68),Z4280,Z7761,(R u68 Z366 68)⟩,⟨Z1179,(R Z5215 u91 91),Z1179,Z1179⟩,⟨(R Z2157 u46 46),Z6549,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3062,(R Z7168 u46 46),Z3062,Z3062⟩⟩,⟨⟨(R u68 Z581 68),(R Z4609 u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1364,Z5375,Z1364,Z1364⟩,⟨Z2264,Z6788,Z2264,Z2264⟩,⟨Z3469,(R Z7329 u47 47),Z3469,Z3469⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4796 u78 78) u124 124),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u79 Z1593 79),(R Z5534 u103 103),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6929 u47 47),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3707,Z7445,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3760,(R Z7476 u47 47),(R u1 Z9 1)⟩,⟨(R u114 Z894 114),(R Z4824 u78 78),(R u114 Z894 114),(R u114 Z894 114)⟩,⟨(R u65 Z1698 65),Z5561,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2648,Z6976,Z2648,Z2648⟩⟩,⟨⟨(R u1 Z180 1),(R Z4011 u78 78),Z7661,(R u1 Z180 1)⟩,⟨(R u117 Z1069 117),(R Z5114 u127 127),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u102 Z1963 102),(R Z5829 u124 124),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u57 Z2920 57),(R Z7091 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4366 u91 91) u127 127),(R Z7805 u47 47),(R u65 Z428 65)⟩,⟨(R u57 Z1254 57),Z5275,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2187,(R Z6727 u46 46),Z2187,Z2187⟩,⟨(R u128 Z3197 128),Z7219,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R Z650 u78 78),Z4653,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1472,(R Z5417 u127 127),Z1472,Z1472⟩,⟨(R (R Z2319 u46 46) u47 47),Z6830,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3550,(R Z7366 u46 46),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3828,Z7522,(R u65 Z30 65)⟩,⟨Z940,(R Z4869 u78 78),Z940,Z940⟩,⟨Z1773,(R Z5710 u103 103),Z1773,Z1773⟩,⟨(R u114 Z2696 114),(R Z7013 u47 47),(R u114 Z2696 114),(R u114 Z2696 114)⟩⟩,⟨⟨Z249,Z4122,Z7695,Z249⟩,⟨Z1108,Z5163,Z1108,Z1108⟩,⟨(R u56 Z2038 56),(R Z6016 u46 46),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u121 Z2944 121),Z7120,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z490,(R Z4516 u103 103),Z490,Z490⟩,⟨Z1311,(R Z5312 u127 127),Z1311,Z1311⟩,⟨Z2223,Z6746,Z2223,Z2223⟩,⟨Z3351,(R Z7254 u47 47),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z737 79),(R Z4732 u127 127),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1509,(R (R (R Z5463 u91 91) u103 103) u127 127),Z1509,Z1509⟩,⟨(R u102 Z2391 102),(R Z6859 u46 46),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3594,Z7411,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3866,Z7581,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z980 4),(R (R (R Z4902 u78 78) u124 124) u127 127),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1828 4),(R (R (R Z5751 u103 103) u124 124) u127 127),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2745 117),Z7047,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4198,Z7736,(R u4 Z335 4)⟩,⟨Z1151,(R Z5197 u103 103),Z1151,Z1151⟩,⟨(R u121 Z2115 121),Z6409,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3000 57),(R Z7142 u47 47),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4561,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1338,Z5335,Z1338,Z1338⟩,⟨Z2242,Z6770,Z2242,Z2242⟩,⟨Z3417,Z7297,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z753 79),(R Z4774 u78 78),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u96 Z1541 96),(R (R Z5487 u91 91) u127 127),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2487,Z6891,Z2487,Z2487⟩,⟨Z3641,(R Z7430 u46 46),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z3914 u91 91),(R Z7620 u47 47),(R u68 Z161 68)⟩,⟨(R u68 Z1016 68),(R Z5088 u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1864 68),(R (R Z5787 u124 124) u127 127),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2820 53),Z7071,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4310 u127 127),Z7771,(R u68 Z373 68)⟩,⟨(R u56 Z1186 56),(R Z5224 u103 103),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R Z2161 u46 46),Z6561,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3075 u64 64),Z7179,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4617 u127 127),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1398,(R Z5381 u127 127),Z1398,Z1398⟩,⟨Z2270,Z6795,Z2270,Z2270⟩,⟨Z3475,Z7337,Z3475,Z3475⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R (R (R Z4802 u78 78) u91 91) u103 103),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5540 u103 103),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u114 Z2601 114),Z6936,(R u114 Z2601 114),(R u114 Z2601 114)⟩,⟨Z3715,(R Z7449 u46 46),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3786,Z7481,(R u1 Z14 1)⟩,⟨Z901,(R (R Z4852 u78 78) u103 103),Z901,Z901⟩,⟨(R (R Z1735 u38 38) u50 50),Z5567,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨(R Z2660 u113 113),Z6982,(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4037 u78 78) u124 124),(R Z7669 u46 46),(R u65 Z206 65)⟩,⟨Z1088,(R (R Z5145 u103 103) u124 124),Z1088,Z1088⟩,⟨(R (R u102 Z1973 102) u118 118),(R (R Z5836 u124 124) u127 127),(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R u57 Z2927 57),Z7097,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z440,Z4382,(R Z7824 u47 47),Z440⟩,⟨(R u121 Z1279 121),(R Z5282 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2193,Z6733,Z2193,Z2193⟩,⟨(R Z3233 u64 64),Z7225,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z657,(R Z4672 u127 127),Z657,Z657⟩,⟨Z1481,(R Z5423 u91 91),Z1481,Z1481⟩,⟨Z2330,Z6839,Z2330,Z2330⟩,⟨Z3568,(R Z7373 u46 46),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3833,(R Z7528 u47 47),(R u65 Z34 65)⟩,⟨Z947,(R Z4876 u78 78),Z947,Z947⟩,⟨Z1789,(R Z5717 u103 103),Z1789,Z1789⟩,⟨(R u53 Z2724 53),(R Z7019 u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u102 Z264 102),Z4134,Z7707,(R u102 Z264 102)⟩,⟨Z1119,Z5170,Z1119,Z1119⟩,⟨(R u102 Z2067 102),(R Z6153 u46 46),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u57 Z2949 57),(R Z7125 u47 47),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4536 u103 103),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1317,(R Z5318 u91 91),Z1317,Z1317⟩,⟨Z2228,Z6753,Z2228,Z2228⟩,⟨Z3357,Z7266,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z741 79),(R Z4754 u78 78),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨Z1519,(R (R Z5470 u91 91) u124 124),Z1519,Z1519⟩,⟨(R u79 Z2434 79),(R Z6865 u46 46),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3602,Z7415,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3875,Z7588,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z987 4),Z5066,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1836 4),(R Z5758 u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u118 118),Z7054,(R (R u117 (R Z2752 u113 113) 117) u118 118),(R (R u117 (R Z2752 u113 113) 117) u118 118)⟩⟩,⟨⟨(R u4 Z345 4),Z4228,Z7742,(R u4 Z345 4)⟩,⟨Z1161,(R Z5205 u124 124),Z1161,Z1161⟩,⟨(R u121 Z2123 121),(R Z6477 u46 46),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3010 57),(R Z7149 u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4577 u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1344,(R Z5363 u103 103),Z1344,Z1344⟩,⟨Z2250,(R Z6776 u47 47),Z2250,Z2250⟩,⟨Z3424,(R Z7303 u46 46),Z3424,Z3424⟩⟩,⟨⟨(R u79 Z757 79),(R Z4782 u78 78),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1564,(R (R Z5493 u91 91) u127 127),Z1564,Z1564⟩,⟨(R u128 Z2492 128),Z6904,(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3647,Z7435,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z3982 u78 78),Z7641,(R u68 Z165 68)⟩,⟨(R u53 Z1032 53),(R Z5094 u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1888 53),Z5794,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R (R (R Z2857 u103 103) u120 120) u127 127),Z7075,(R (R (R Z2857 u103 103) u120 120) u127 127),(R (R (R Z2857 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z387,(R Z4329 u91 91),(R Z7783 u46 46),Z387⟩,⟨(R Z1203 u32 32),Z5228,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2173,(R Z6677 u47 47),Z2173,Z2173⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7190,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z599,Z4629,Z599,Z599⟩,⟨Z1410,(R Z5389 u127 127),Z1410,Z1410⟩,⟨Z2279,Z6807,Z2279,Z2279⟩,⟨Z3495,Z7343,Z3495,Z3495⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4806 u78 78) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z5544,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R (R u114 (R Z2608 u113 113) 114) u118 118),(R Z6942 u46 46),(R (R u114 (R Z2608 u113 113) 114) u118 118),(R (R u114 (R Z2608 u113 113) 114) u118 118)⟩,⟨Z3727,Z7456,Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3795,Z7501,(R u1 Z18 1)⟩,⟨Z911,(R Z4859 u78 78),Z911,Z911⟩,⟨(R u114 (R u102 Z1744 102) 114),(R Z5578 u124 124),(R u114 (R u102 Z1744 102) 114),(R u114 (R u102 Z1744 102) 114)⟩,⟨(R Z2665 u113 113),Z6995,(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4041 u78 78),Z7676,(R u65 Z213 65)⟩,⟨Z1097,Z5149,Z1097,Z1097⟩,⟨Z1978,(R (R Z5851 u124 124) u127 127),Z1978,Z1978⟩,⟨(R u121 Z2931 121),Z7107,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z459,Z4396,Z7835,Z459⟩,⟨Z1289,(R Z5289 u124 124),Z1289,Z1289⟩,⟨(R Z2212 u47 47),Z6737,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u128 (R (R (R Z3311 u120 120) u124 124) u127 127) 128),Z7242,(R u128 (R (R (R Z3311 u120 120) u124 124) u127 127) 128),(R u128 (R (R (R Z3311 u120 120) u124 124) u127 127) 128)⟩⟩,⟨⟨Z664,(R Z4708 u127 127),Z664,Z664⟩,⟨Z1497,(R Z5429 u91 91),Z1497,Z1497⟩,⟨Z2346,(R Z6844 u46 46),Z2346,Z2346⟩,⟨Z3581,(R Z7388 u46 46),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3840,Z7567,(R u4 (R u1 Z39 1) 4)⟩,⟨Z966,(R (R Z4882 u78 78) u127 127),Z966,Z966⟩,⟨Z1805,(R (R Z5729 u103 103) u124 124),Z1805,Z1805⟩,⟨(R u53 Z2728 53),Z7025,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4178 u124 124),(R Z7720 u47 47),(R Z302 u15 15)⟩,⟨(R Z1127 u118 118),(R Z5177 u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u57 Z2086 57),Z6273,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2956 57),Z7130,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z519 u15 15),(R Z4546 u103 103),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1326,(R (R Z5324 u91 91) u124 124),Z1326,Z1326⟩,⟨Z2234,Z6759,Z2234,Z2234⟩,⟨Z3376,(R Z7279 u46 46),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z745 79),(R Z4760 u78 78),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u96 Z1527 96),(R Z5474 u91 91),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2472,(R Z6874 u46 46),Z2472,Z2472⟩,⟨Z3611,(R Z7420 u47 47),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3879,(R Z7594 u47 47),(R u4 Z152 4)⟩,⟨(R u68 Z1002 68),Z5074,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1851 68),(R Z5765 u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2806,Z7058,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z352 4),Z4248,(R Z7755 u46 46),(R u4 Z352 4)⟩,⟨Z1175,(R (R Z5211 u91 91) u103 103),Z1175,Z1175⟩,⟨Z2136,Z6533,Z2136,Z2136⟩,⟨(R u57 Z3014 57),(R Z7159 u46 46),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4586 u127 127),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1349,(R Z5371 u103 103),Z1349,Z1349⟩,⟨Z2255,Z6783,Z2255,Z2255⟩,⟨Z3430,(R Z7317 u47 47),Z3430,Z3430⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z4788 u78 78) u103 103),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R (R Z5507 u91 91) u124 124) u127 127),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u128 Z2497 128),Z6921,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3684,(R Z7440 u46 46),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z3989 u78 78) u91 91),Z7646,(R u68 Z169 68)⟩,⟨(R u117 Z1053 117),(R (R Z5101 u91 91) u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1914 117),(R Z5808 u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R u56 Z2881 56) u64 64),(R Z7079 u47 47),(R (R u56 Z2881 56) u64 64),(R (R u56 Z2881 56) u64 64)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4340 u91 91),(R (R Z7791 u46 46) u47 47),(R u1 Z396 1)⟩,⟨(R u96 Z1219 96),(R Z5258 u103 103),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2178,Z6718,Z2178,Z2178⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7196,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z619,Z4641,Z619,Z619⟩,⟨(R u96 Z1431 96),(R Z5396 u127 127),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2291 u124 124),Z6818,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3503,(R Z7349 u46 46),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4812 u78 78) u91 91) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5550 u127 127),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2613,Z6960,Z2613,Z2613⟩,⟨Z3735,Z7463,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,Z7472,(R u1 Z5 1)⟩,⟨Z885,(R Z4819 u78 78),Z885,Z885⟩,⟨(R u1 Z1663 1),Z5557,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2645,(R Z6968 u47 47),Z2645,Z2645⟩⟩,⟨⟨(R u68 Z174 68),(R Z3996 u78 78),Z7654,(R u68 Z174 68)⟩,⟨(R u117 Z1064 117),Z5110,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u102 Z1957 102),Z5818,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u57 Z2916 57),Z7086,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4362 u91 91),(R Z7800 u47 47),(R u65 Z422 65)⟩,⟨(R u57 Z1242 57),Z5269,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2184,Z6724,Z2184,Z2184⟩,⟨(R (R Z3182 u46 46) u64 64),Z7209,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z640 79),(R Z4646 u127 127),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1469,(R Z5411 u127 127),Z1469,Z1469⟩,⟨Z2313,(R Z6825 u46 46),Z2313,Z2313⟩,⟨Z3545,(R Z7358 u46 46),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3823,Z7513,(R u65 Z27 65)⟩,⟨Z928,(R Z4866 u78 78),Z928,Z928⟩,⟨Z1765,(R Z5586 u127 127),Z1765,Z1765⟩,⟨(R u56 Z2684 56),(R Z7005 u46 46),(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨Z228,(R (R Z4046 u78 78) u127 127),Z7692,Z228⟩,⟨Z1102,(R Z5156 u127 127),Z1102,Z1102⟩,⟨(R Z2003 u47 47),(R (R Z5872 u124 124) u127 127),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 Z2938 121),(R Z7115 u47 47),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z482,Z4416,(R Z7846 u47 47),Z482⟩,⟨Z1302,(R Z5297 u127 127),Z1302,Z1302⟩,⟨Z2220,Z6743,Z2220,Z2220⟩,⟨Z3331,Z7251,Z3331,Z3331⟩⟩,⟨⟨(R u79 Z733 79),(R (R Z4728 u124 124) u127 127),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1506,(R (R Z5457 u91 91) u103 103),Z1506,Z1506⟩,⟨Z2380,(R Z6853 u47 47),Z2380,Z2380⟩,⟨Z3589,Z7401,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z88,Z3860,(R Z7575 u47 47),Z88⟩,⟨(R u4 Z973 4),(R Z4896 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1822 4),(R (R Z5737 u103 103) u127 127),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2736 53),Z7041,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u79 Z321 79),Z4190,Z7733,(R u79 Z321 79)⟩,⟨Z1135,(R Z5192 u127 127),Z1135,Z1135⟩,⟨(R u57 Z2097 57),(R Z6336 u46 46),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 (R u114 Z2981 114) 121),Z7135,(R u121 (R u114 Z2981 114) 121),(R u121 (R u114 Z2981 114) 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4556,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1335,Z5331,Z1335,Z1335⟩,⟨Z2239,Z6767,Z2239,Z2239⟩,⟨Z3412,Z7294,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z750 79),(R Z4768 u78 78),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1535,(R Z5481 u91 91),Z1535,Z1535⟩,⟨(R u128 Z2483 128),Z6888,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3635,Z7426,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3884,(R Z7615 u47 47),(R u4 Z157 4)⟩,⟨(R u68 Z1012 68),(R Z5085 u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1860 68),Z5772,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2817 53),Z7068,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4284,(R (R Z7763 u46 46) u47 47),(R u68 Z367 68)⟩,⟨Z1180,(R (R Z5219 u91 91) u124 124),Z1180,Z1180⟩,⟨(R Z2158 u46 46),(R Z6553 u46 46),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z3072,(R Z7170 u47 47),Z3072,Z3072⟩⟩,⟨⟨(R u68 Z583 68),(R Z4611 u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1365,Z5377,Z1365,Z1365⟩,⟨Z2266,(R Z6789 u46 46),Z2266,Z2266⟩,⟨Z3470,Z7332,Z3470,Z3470⟩⟩,⟨⟨(R Z784 u32 32),(R Z4797 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u128 (R u96 Z1636 96) 128),(R Z5535 u103 103),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6933,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3708,Z7446,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3762,Z7477,(R u1 Z11 1)⟩,⟨Z895,(R (R Z4825 u78 78) u127 127),Z895,Z895⟩,⟨(R u65 Z1700 65),(R Z5563 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,Z6977,Z2649,Z2649⟩⟩,⟨⟨(R u1 Z182 1),(R Z4012 u78 78),Z7662,(R u1 Z182 1)⟩,⟨Z1076,(R Z5139 u103 103),Z1076,Z1076⟩,⟨(R u102 Z1965 102),Z5830,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u57 Z2921 57),Z7093,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4367 u91 91) u127 127),Z7806,(R u65 Z430 65)⟩,⟨(R u121 Z1268 121),(R Z5276 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2188,Z6729,Z2188,Z2188⟩,⟨(R u128 Z3200 128),Z7221,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨Z653,(R Z4662 u124 124),Z653,Z653⟩,⟨Z1473,(R (R Z5420 u91 91) u103 103),Z1473,Z1473⟩,⟨(R Z2320 u46 46),Z6831,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3563,(R Z7367 u47 47),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3829,Z7525,(R u65 Z31 65)⟩,⟨Z941,(R (R Z4873 u78 78) u124 124),Z941,Z941⟩,⟨Z1782,(R (R Z5714 u103 103) u124 124),Z1782,Z1782⟩,⟨(R (R Z2717 u120 120) u124 124),Z7014,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨(R Z250 u38 38),Z4126,Z7699,(R Z250 u38 38)⟩,⟨Z1110,(R Z5164 u127 127),Z1110,Z1110⟩,⟨(R u56 Z2040 56),Z6061,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u121 (R Z2945 u113 113) 121),Z7122,(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4520 u103 103),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1312,(R Z5313 u91 91),Z1312,Z1312⟩,⟨Z2224,Z6748,Z2224,Z2224⟩,⟨Z3352,Z7255,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z738 79),(R Z4751 u78 78),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1510,(R Z5464 u91 91),Z1510,Z1510⟩,⟨(R Z2397 u78 78),Z6861,(R Z2397 u78 78),(R Z2397 u78 78)⟩,⟨Z3595,Z7412,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3868,Z7582,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z982 4),(R (R Z4903 u78 78) u127 127),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1831 4),(R (R Z5752 u103 103) u127 127),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2749 117),(R Z7049 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4212 u103 103),(R Z7737 u46 46),(R u4 Z339 4)⟩,⟨Z1153,Z5198,Z1153,Z1153⟩,⟨(R u121 Z2117 121),Z6453,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3001 57),Z7143,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4563,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1339,(R Z5337 u124 124),Z1339,Z1339⟩,⟨Z2243,Z6773,Z2243,Z2243⟩,⟨Z3418,Z7298,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z754 79),(R Z4776 u78 78),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1544,(R Z5489 u91 91),Z1544,Z1544⟩,⟨(R u128 Z2488 128),Z6892,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3642,(R Z7431 u47 47),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3954,Z7633,(R u68 Z162 68)⟩,⟨Z1018,(R (R Z5091 u91 91) u103 103),Z1018,Z1018⟩,⟨Z1871,(R Z5788 u127 127),Z1871,Z1871⟩,⟨(R u53 Z2821 53),Z7072,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4313 u91 91),Z7776,(R u68 Z378 68)⟩,⟨(R u56 Z1192 56),Z5225,(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨(R Z2162 u46 46),Z6581,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R Z3078 u64 64),Z7182,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4619 u127 127),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1403,Z5382,Z1403,Z1403⟩,⟨Z2272,Z6796,Z2272,Z2272⟩,⟨Z3489,Z7338,Z3489,Z3489⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z4803 u78 78) u91 91),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R Z5541 u103 103) u127 127),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u114 Z2602 114),Z6939,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3719,(R Z7450 u47 47),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3787,(R (R Z7483 u46 46) u47 47),(R u1 Z15 1)⟩,⟨(R u114 Z903 114),(R (R (R Z4856 u78 78) u103 103) u124 124),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R Z1736 u50 50),(R Z5569 u124 124),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R Z2661 u113 113),Z6986,(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4038 u78 78) u124 124),Z7673,(R u65 Z207 65)⟩,⟨Z1090,(R Z5146 u103 103),Z1090,Z1090⟩,⟨(R (R u102 Z1974 102) u118 118),(R Z5837 u127 127),(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u57 Z2928 57),Z7098,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z446,Z4388,(R (R Z7827 u46 46) u47 47),Z446⟩,⟨(R u121 Z1280 121),Z5283,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2198,Z6734,Z2198,Z2198⟩,⟨(R (R Z3234 u47 47) u64 64),Z7228,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z658,(R Z4697 u124 124),Z658,Z658⟩,⟨Z1485,(R Z5424 u91 91),Z1485,Z1485⟩,⟨Z2342,Z6841,Z2342,Z2342⟩,⟨Z3570,Z7383,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3835,Z7529,(R u4 (R u1 Z36 1) 4)⟩,⟨Z950,(R Z4878 u78 78),Z950,Z950⟩,⟨Z1790,(R (R Z5722 u103 103) u124 124),Z1790,Z1790⟩,⟨(R u53 Z2725 53),Z7020,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u102 Z270 102),Z4136,(R Z7715 u47 47),(R u102 Z270 102)⟩,⟨(R Z1124 u118 118),(R Z5171 u127 127),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u102 Z2071 102),(R Z6156 u46 46),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u57 Z2950 57),Z7126,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4541 u103 103) u124 124),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1319,(R Z5319 u91 91),Z1319,Z1319⟩,⟨Z2230,Z6754,Z2230,Z2230⟩,⟨Z3359,Z7267,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4757 u78 78) u103 103),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1520,(R Z5471 u91 91),Z1520,Z1520⟩,⟨(R u79 Z2440 79),Z6869,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3606,Z7417,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3876,Z7591,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z989 4),(R Z5070 u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1837 4),Z5759,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u56 (R u53 Z2755 53) 56),Z7055,(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩⟩,⟨⟨(R u4 Z346 4),Z4233,Z7743,(R u4 Z346 4)⟩,⟨Z1165,Z5206,Z1165,Z1165⟩,⟨(R u121 Z2125 121),Z6493,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3011 57),Z7150,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4578 u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1346,(R Z5364 u103 103),Z1346,Z1346⟩,⟨Z2252,Z6780,Z2252,Z2252⟩,⟨Z3425,(R Z7304 u47 47),Z3425,Z3425⟩⟩,⟨⟨Z758,(R (R Z4783 u78 78) u127 127),Z758,Z758⟩,⟨Z1566,(R (R Z5500 u91 91) u124 124),Z1566,Z1566⟩,⟨Z2493,Z6912,Z2493,Z2493⟩,⟨Z3651,Z7437,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z3984 u78 78),Z7643,(R u68 Z166 68)⟩,⟨(R u53 Z1038 53),(R Z5095 u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 (R u102 Z1903 102) 117),(R Z5795 u127 127),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u56 Z2871 56),Z7076,(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4330 u91 91),(R Z7784 u47 47),(R u1 Z389 1)⟩,⟨(R u96 Z1210 96),(R Z5232 u124 124),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2174,(R Z6679 u47 47),Z2174,Z2174⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7191,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z606,Z4632,Z606,Z606⟩,⟨(R Z1415 u32 32),Z5390,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2281,Z6809,Z2281,Z2281⟩,⟨Z3498,Z7344,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4808 u78 78) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u128 (R u96 Z1647 96) 128),Z5546,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R (R u114 (R Z2609 u113 113) 114) u118 118),(R Z6943 u47 47),(R (R u114 (R Z2609 u113 113) 114) u118 118),(R (R u114 (R Z2609 u113 113) 114) u118 118)⟩,⟨Z3729,(R Z7457 u46 46),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3799,Z7502,(R u65 Z20 65)⟩,⟨Z917,(R Z4860 u78 78),Z917,Z917⟩,⟨(R u114 Z1746 114),Z5579,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2666,Z6996,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z214 65),(R Z4042 u78 78),(R Z7678 u46 46),(R u65 Z214 65)⟩,⟨Z1098,Z5150,Z1098,Z1098⟩,⟨Z1984,(R Z5852 u127 127),Z1984,Z1984⟩,⟨(R u121 Z2933 121),Z7108,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z461,Z4401,(R (R Z7837 u46 46) u47 47),Z461⟩,⟨Z1291,Z5290,Z1291,Z1291⟩,⟨(R Z2214 u47 47),Z6738,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3317,Z7243,Z3317,Z3317⟩⟩,⟨⟨Z666,(R Z4721 u124 124),Z666,Z666⟩,⟨Z1498,(R (R Z5430 u91 91) u127 127),Z1498,Z1498⟩,⟨Z2347,(R Z6845 u47 47),Z2347,Z2347⟩,⟨Z3582,(R Z7389 u47 47),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3841,Z7568,(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z967 u91 91),(R (R Z4886 u78 78) u124 124),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z1813 u103 103),(R Z5730 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2729 53),(R Z7027 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4180 u124 124),(R Z7723 u46 46),(R Z303 u15 15)⟩,⟨(R Z1128 u118 118),(R Z5184 u124 124),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u57 Z2089 57),(R Z6280 u46 46),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 (R u114 Z2977 114) 121),Z7131,(R u121 (R u114 Z2977 114) 121),(R u121 (R u114 Z2977 114) 121)⟩⟩,⟨⟨(R u79 Z520 79),(R (R Z4549 u103 103) u127 127),(R u79 Z520 79),(R u79 Z520 79)⟩,⟨Z1328,(R Z5325 u91 91),Z1328,Z1328⟩,⟨Z2235,(R Z6760 u46 46),Z2235,Z2235⟩,⟨Z3382,(R Z7280 u47 47),Z3382,Z3382⟩⟩,⟨⟨(R u79 Z746 79),(R Z4761 u78 78),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u96 Z1528 96),(R Z5476 u91 91),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z6878 u46 46) u47 47),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3613,Z7421,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3880,Z7599,(R u4 Z153 4)⟩,⟨(R u68 Z1004 68),(R Z5077 u103 103),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1853 68),Z5766,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u56 (R u53 Z2807 53) 56),Z7059,(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4250 u127 127),(R Z7756 u47 47),(R u4 Z353 4)⟩,⟨Z1176,(R Z5212 u91 91),Z1176,Z1176⟩,⟨Z2140,Z6537,Z2140,Z2140⟩,⟨(R u57 Z3015 57),(R Z7160 u47 47),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4588 u127 127),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1351,(R (R Z5372 u103 103) u127 127),Z1351,Z1351⟩,⟨Z2256,Z6784,Z2256,Z2256⟩,⟨Z3445,Z7321,Z3445,Z3445⟩⟩,⟨⟨(R Z780 u15 15),(R Z4789 u78 78),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u96 Z1581 96),(R (R Z5508 u91 91) u127 127),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2498,Z6922,Z2498,Z2498⟩,⟨Z3691,(R Z7441 u47 47),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z3990 u78 78) u91 91),Z7647,(R u68 Z170 68)⟩,⟨(R u117 Z1056 117),(R Z5104 u103 103),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1917 117),(R Z5810 u127 127),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R (R u56 Z2883 56) u64 64),Z7080,(R (R u56 Z2883 56) u64 64),(R (R u56 Z2883 56) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4342 u91 91),(R Z7792 u46 46),(R u1 Z398 1)⟩,⟨(R u96 Z1222 96),(R Z5259 u103 103),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2180,Z6719,Z2180,Z2180⟩,⟨Z3158,Z7197,Z3158,Z3158⟩⟩,⟨⟨(R Z621 u15 15),Z4642,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u96 Z1432 96),(R Z5400 u124 124),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R Z2292 u124 124),Z6819,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3505,(R Z7350 u47 47),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4815 u78 78) u103 103),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5551,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2623,Z6961,Z2623,Z2623⟩,⟨Z3737,(R Z7464 u46 46),Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3758,Z7474,(R u1 Z7 1)⟩,⟨(R Z887 u50 50),(R Z4821 u78 78),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u65 Z1689 65),(R Z5558 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2646,Z6972,Z2646,Z2646⟩⟩,⟨⟨Z175,(R (R Z4008 u78 78) u103 103),(R Z7656 u46 46),Z175⟩,⟨(R u117 Z1065 117),(R Z5112 u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u102 Z1959 102),(R Z5820 u124 124),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u57 Z2917 57),Z7087,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4364 u91 91),Z7801,(R u65 Z424 65)⟩,⟨(R u57 Z1248 57),Z5270,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2185,Z6725,Z2185,Z2185⟩,⟨(R Z3183 u46 46),Z7216,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u79 Z641 79),(R Z4647 u127 127),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1470,(R Z5415 u124 124),Z1470,Z1470⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z6826 u47 47),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3547,(R Z7359 u47 47),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3826,Z7516,(R u65 Z28 65)⟩,⟨Z935,(R (R Z4867 u78 78) u127 127),Z935,Z935⟩,⟨Z1770,(R Z5708 u103 103),Z1770,Z1770⟩,⟨(R Z2690 u50 50),(R Z7006 u47 47),(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨Z236,(R (R Z4047 u78 78) u127 127),(R Z7693 u46 46),Z236⟩,⟨Z1103,Z5157,Z1103,Z1103⟩,⟨Z2030,Z5914,Z2030,Z2030⟩,⟨(R u121 Z2940 121),Z7118,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4418 u127 127),(R (R Z7849 u46 46) u47 47),(R Z487 u78 78)⟩,⟨Z1305,(R Z5310 u124 124),Z1305,Z1305⟩,⟨Z2221,(R Z6744 u46 46),Z2221,Z2221⟩,⟨Z3337,Z7252,Z3337,Z3337⟩⟩,⟨⟨(R u79 Z735 79),(R Z4729 u127 127),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1507,(R (R (R Z5461 u91 91) u103 103) u124 124),Z1507,Z1507⟩,⟨(R u102 Z2382 102),Z6854,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3591,Z7405,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3861,Z7576,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z976 4),(R (R Z4897 u78 78) u127 127),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1825 4),(R (R Z5746 u103 103) u127 127),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2743 117),Z7042,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z330 u103 103),(R Z4194 u91 91),Z7734,(R Z330 u103 103)⟩,⟨Z1137,(R Z5193 u91 91),Z1137,Z1137⟩,⟨(R u57 Z2099 57),(R Z6337 u47 47),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2982 121),Z7139,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z546,Z4558,Z546,Z546⟩,⟨Z1336,Z5332,Z1336,Z1336⟩,⟨Z2240,Z6768,Z2240,Z2240⟩,⟨Z3413,Z7295,Z3413,Z3413⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4769 u78 78) u91 91),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u96 Z1537 96),(R (R Z5485 u91 91) u124 124),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2485,Z6889,Z2485,Z2485⟩,⟨Z3637,Z7428,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3885,Z7618,(R u4 Z158 4)⟩,⟨(R u68 Z1013 68),Z5086,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1862 68),(R Z5773 u127 127),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2818 53),Z7069,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4293,(R Z7766 u47 47),(R u68 Z371 68)⟩,⟨Z1181,(R Z5220 u91 91),Z1181,Z1181⟩,⟨(R Z2159 u46 46),(R Z6556 u46 46),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z3073 u64 64),Z7173,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4612 u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1394,(R Z5379 u124 124),Z1394,Z1394⟩,⟨Z2267,(R Z6790 u47 47),Z2267,Z2267⟩,⟨Z3471,Z7333,Z3471,Z3471⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R (R Z4798 u78 78) u127 127),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u96 Z1637 96),(R Z5537 u103 103),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6934,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3710,Z7447,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3763,(R Z7479 u46 46),(R u1 Z12 1)⟩,⟨(R u114 Z897 114),(R (R Z4849 u78 78) u103 103),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R Z1706 u113 113),Z5564,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2658,(R Z6978 u46 46),Z2658,Z2658⟩⟩,⟨⟨(R u1 Z186 1),(R Z4020 u78 78),Z7665,(R u1 Z186 1)⟩,⟨Z1082,(R Z5140 u103 103),Z1082,Z1082⟩,⟨(R u102 Z1968 102),(R Z5831 u127 127),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u57 Z2922 57),Z7095,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4368 u91 91) u127 127),Z7810,(R u65 Z431 65)⟩,⟨(R u121 Z1270 121),Z5277,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2189,Z6731,Z2189,Z2189⟩,⟨(R Z3209 u118 118),Z7222,(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨Z654,(R Z4664 u124 124),Z654,Z654⟩,⟨Z1476,(R Z5421 u91 91),Z1476,Z1476⟩,⟨Z2325,Z6834,Z2325,Z2325⟩,⟨Z3564,Z7371,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,Z7526,(R u65 Z32 65)⟩,⟨Z942,(R Z4874 u78 78),Z942,Z942⟩,⟨Z1787,(R Z5715 u103 103),Z1787,Z1787⟩,⟨(R u53 Z2721 53),Z7017,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z251 u38 38),(R Z4130 u91 91),(R Z7701 u46 46),(R Z251 u38 38)⟩,⟨Z1114,Z5165,Z1114,Z1114⟩,⟨(R u56 Z2047 56),Z6129,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2946,Z7123,Z2946,Z2946⟩⟩,⟨⟨(R Z492 u78 78),(R Z4524 u103 103),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1313,(R (R Z5316 u91 91) u103 103),Z1313,Z1313⟩,⟨Z2225,Z6749,Z2225,Z2225⟩,⟨Z3353,Z7259,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z739 79),(R Z4752 u78 78),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1517,(R Z5465 u91 91),Z1517,Z1517⟩,⟨Z2428,Z6863,Z2428,Z2428⟩,⟨Z3596,Z7413,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3873,(R Z7584 u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z984 4),(R Z5058 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1833 4),Z5753,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2750 117),Z7051,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4214,(R Z7738 u47 47),(R u4 Z340 4)⟩,⟨Z1158,Z5200,Z1158,Z1158⟩,⟨(R u121 Z2119 121),Z6455,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3002 57),Z7147,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4564,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1340,Z5338,Z1340,Z1340⟩,⟨Z2245,Z6774,Z2245,Z2245⟩,⟨Z3420,Z7301,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z755 79),(R Z4777 u78 78),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1551 u78 78),(R (R Z5491 u91 91) u124 124),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u128 Z2490 128),Z6896,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3644,Z7432,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z3978 u78 78),Z7637,(R u68 Z163 68)⟩,⟨Z1023,(R Z5092 u91 91),Z1023,Z1023⟩,⟨(R u53 Z1885 53),Z5789,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2822 53),Z7073,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4314 u91 91),(R Z7779 u47 47),(R u68 Z379 68)⟩,⟨(R u56 Z1195 56),Z5226,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2166,(R Z6589 u47 47),Z2166,Z2166⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7184 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4620 u127 127),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1404,(R Z5387 u124 124),Z1404,Z1404⟩,⟨Z2273,(R Z6802 u46 46),Z2273,Z2273⟩,⟨Z3491,(R Z7339 u46 46),Z3491,Z3491⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4804 u78 78) u91 91),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z5542,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u114 Z2606 114),Z6940,(R u114 Z2606 114),(R u114 Z2606 114)⟩,⟨Z3725,Z7451,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3789,(R Z7484 u46 46),(R u1 Z16 1)⟩,⟨(R u114 Z905 114),(R (R Z4857 u78 78) u103 103),(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R (R Z1738 u38 38) u50 50),Z5570,(R (R Z1738 u38 38) u50 50),(R (R Z1738 u38 38) u50 50)⟩,⟨(R Z2662 u113 113),(R Z6988 u46 46),(R Z2662 u113 113),(R Z2662 u113 113)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4039 u78 78) u124 124),(R Z7674 u46 46),(R u65 Z208 65)⟩,⟨Z1093,(R (R Z5147 u103 103) u127 127),Z1093,Z1093⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z5844 u124 124),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u57 Z2929 57),Z7101,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z452,Z4390,(R Z7833 u46 46),Z452⟩,⟨(R Z1282 u91 91),(R Z5284 u127 127),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2204,Z6735,Z2204,Z2204⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7235 u47 47),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z660,Z4701,Z660,Z660⟩,⟨Z1495,(R Z5426 u91 91),Z1495,Z1495⟩,⟨Z2344,Z6842,Z2344,Z2344⟩,⟨Z3574,(R Z7384 u46 46),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3837,(R Z7536 u47 47),(R u4 (R u1 Z37 1) 4)⟩,⟨Z956,(R (R Z4880 u78 78) u124 124),Z956,Z956⟩,⟨Z1793,(R Z5723 u103 103),Z1793,Z1793⟩,⟨(R u53 Z2726 53),(R Z7023 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z275 u78 78),Z4150,Z7718,(R Z275 u78 78)⟩,⟨(R Z1125 u118 118),(R Z5175 u124 124),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z2081 u103 103) u120 120),Z6193,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u57 Z2952 57),Z7128,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z517,(R (R Z4542 u103 103) u124 124),Z517,Z517⟩,⟨Z1320,(R Z5320 u91 91),Z1320,Z1320⟩,⟨Z2232,Z6755,Z2232,Z2232⟩,⟨Z3373,(R Z7275 u47 47),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z743 79),(R Z4758 u78 78),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1521 u32 32),(R (R Z5472 u91 91) u127 127),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R (R Z2448 u103 103) u127 127),(R Z6870 u46 46),(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3609,Z7418,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3877,Z7592,(R u4 Z147 4)⟩,⟨(R u4 Z990 4),(R Z5072 u127 127),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1838 4),(R Z5760 u127 127),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u56 (R u53 Z2757 53) 56),Z7056,(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4242 u124 124),(R Z7745 u47 47),(R u4 Z347 4)⟩,⟨Z1172,(R Z5207 u127 127),Z1172,Z1172⟩,⟨(R u121 Z2126 121),Z6513,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3012 57),(R Z7154 u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4580 u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1347,(R Z5365 u103 103),Z1347,Z1347⟩,⟨Z2253,Z6781,Z2253,Z2253⟩,⟨Z3427,Z7310,Z3427,Z3427⟩⟩,⟨⟨Z771,(R (R Z4784 u78 78) u91 91),Z771,Z771⟩,⟨Z1568,(R Z5501 u91 91),Z1568,Z1568⟩,⟨(R u128 Z2494 128),(R Z6914 u47 47),(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3680,Z7438,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z3986 u78 78),Z7644,(R u68 Z167 68)⟩,⟨(R u53 Z1041 53),(R (R Z5099 u91 91) u124 124),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 (R u102 Z1905 102) 117),(R Z5799 u124 124),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u56 Z2878 56),Z7077,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4336 u91 91),(R Z7787 u46 46),(R u1 Z392 1)⟩,⟨(R u96 Z1213 96),Z5233,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2175,(R (R Z6689 u46 46) u47 47),Z2175,Z2175⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7192,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z609,(R Z4637 u124 124),Z609,Z609⟩,⟨(R Z1419 u32 32),(R Z5394 u124 124),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2289 u124 124),Z6813,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3500,Z7347,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4810 u78 78) u91 91) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z5548 u124 124),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R u114 (R Z2610 u113 113) 114),Z6952,(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩,⟨Z3732,Z7459,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3801,Z7506,(R u65 Z21 65)⟩,⟨Z922,(R Z4861 u78 78),Z922,Z922⟩,⟨(R u102 Z1749 102),(R Z5580 u127 127),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u56 Z2671 56),(R Z6997 u46 46),(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4043 u78 78),(R (R Z7682 u46 46) u47 47),(R u65 Z218 65)⟩,⟨Z1099,Z5152,Z1099,Z1099⟩,⟨(R Z1998 u47 47),(R Z5866 u124 124),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u121 Z2934 121),Z7109,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z462,Z4403,(R Z7838 u46 46),Z462⟩,⟨Z1296,(R Z5291 u127 127),Z1296,Z1296⟩,⟨(R Z2215 u47 47),Z6739,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3319,(R Z7244 u46 46),Z3319,Z3319⟩⟩,⟨⟨Z669,(R Z4722 u124 124),Z669,Z669⟩,⟨Z1499,(R (R Z5454 u91 91) u103 103),Z1499,Z1499⟩,⟨Z2375,Z6846,Z2375,Z2375⟩,⟨Z3583,(R (R Z7392 u46 46) u47 47),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3854,Z7570,(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z968 u91 91),(R Z4887 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z1814 u103 103),(R (R Z5731 u103 103) u127 127),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2731 53),(R Z7028 u47 47),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z304,Z4184,(R (R Z7727 u46 46) u47 47),Z304⟩,⟨Z1129,(R Z5186 u127 127),Z1129,Z1129⟩,⟨(R u57 Z2091 57),Z6301,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2978 121),Z7132,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z523,(R (R Z4550 u103 103) u127 127),Z523,Z523⟩,⟨Z1329,(R (R Z5326 u91 91) u127 127),Z1329,Z1329⟩,⟨Z2236,Z6762,Z2236,Z2236⟩,⟨Z3385,(R Z7284 u47 47),Z3385,Z3385⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4765 u78 78) u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u96 Z1530 96),(R (R Z5478 u91 91) u124 124),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6879 u46 46),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3620,Z7423,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3881,Z7600,(R u4 Z154 4)⟩,⟨(R u68 Z1006 68),Z5078,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1854 68),(R Z5767 u127 127),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u56 (R u53 Z2808 53) 56),Z7062,(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4252 u127 127),(R Z7759 u46 46),(R u68 Z361 68)⟩,⟨Z1177,(R Z5213 u91 91),Z1177,Z1177⟩,⟨Z2151,Z6541,Z2151,Z2151⟩,⟨(R u121 Z3039 121),(R Z7163 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4592,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1358,Z5373,Z1358,Z1358⟩,⟨Z2258,Z6786,Z2258,Z2258⟩,⟨Z3451,Z7322,Z3451,Z3451⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z4791 u78 78),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R u96 (R u79 Z1582 79) 96),(R Z5532 u103 103),(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨(R u128 Z2500 128),Z6923,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3692,Z7442,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z3991 u78 78) u91 91),(R Z7648 u46 46),(R u68 Z171 68)⟩,⟨(R u117 Z1058 117),Z5105,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u102 Z1952 102),(R Z5814 u124 124),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R (R u56 Z2884 56) u64 64),Z7083,(R (R u56 Z2884 56) u64 64),(R (R u56 Z2884 56) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4344 u91 91),(R Z7794 u47 47),(R u65 Z415 65)⟩,⟨(R Z1231 u120 120),(R Z5260 u103 103),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2181,Z6720,Z2181,Z2181⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7198 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z637 79),Z4643,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R (R Z1444 u91 91) u124 124),Z5401,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R Z2293 u124 124),Z6820,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3531,Z7353,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z854 65),(R Z4816 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5552,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2634,Z6963,Z2634,Z2634⟩,⟨Z3738,Z7468,Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3759,(R Z7475 u46 46),(R u1 Z8 1)⟩,⟨(R Z888 u50 50),(R (R Z4823 u78 78) u124 124),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u65 Z1692 65),Z5559,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2647,Z6975,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z176 1),(R Z4010 u78 78),(R Z7657 u47 47),(R u1 Z176 1)⟩,⟨(R u117 Z1067 117),Z5113,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u102 Z1961 102),(R Z5822 u127 127),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u57 Z2918 57),Z7089,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4365 u91 91) u127 127),Z7803,(R u65 Z427 65)⟩,⟨(R u57 Z1250 57),(R Z5274 u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2186,Z6726,Z2186,Z2186⟩,⟨(R u128 Z3196 128),Z7217,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z644,(R Z4648 u127 127),Z644,Z644⟩,⟨Z1471,(R (R Z5416 u124 124) u127 127),Z1471,Z1471⟩,⟨(R (R Z2318 u46 46) u47 47),Z6829,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3548,Z7360,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3827,(R Z7518 u46 46),(R u65 Z29 65)⟩,⟨Z938,(R Z4868 u78 78),Z938,Z938⟩,⟨Z1771,(R Z5709 u103 103),Z1771,Z1771⟩,⟨(R u114 Z2695 114),Z7009,(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨Z242,(R (R Z4048 u78 78) u127 127),(R Z7694 u47 47),Z242⟩,⟨Z1105,(R Z5162 u124 124),Z1105,Z1105⟩,⟨(R u56 Z2036 56),Z5989,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u121 Z2941 121),Z7119,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4420 u127 127),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1310,(R (R Z5311 u124 124) u127 127),Z1310,Z1310⟩,⟨Z2222,(R Z6745 u47 47),Z2222,Z2222⟩,⟨Z3341,(R Z7253 u46 46),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z736 79),(R Z4730 u127 127),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1508,(R (R Z5462 u91 91) u103 103),Z1508,Z1508⟩,⟨(R u102 Z2385 102),Z6858,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨Z3593,(R Z7407 u46 46),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3863,Z7578,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z978 4),(R (R Z4901 u78 78) u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1827 4),(R (R Z5750 u103 103) u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2744 117),Z7043,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z334,(R Z4196 u91 91),Z7735,Z334⟩,⟨Z1146,Z5194,Z1146,Z1146⟩,⟨(R u121 Z2112 121),Z6361,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2999,(R Z7141 u46 46),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z548 4),Z4560,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1337,Z5333,Z1337,Z1337⟩,⟨Z2241,Z6769,Z2241,Z2241⟩,⟨Z3415,Z7296,Z3415,Z3415⟩⟩,⟨⟨(R u79 Z752 79),(R Z4770 u78 78),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u96 Z1539 96),(R Z5486 u91 91),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u128 Z2486 128),Z6890,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3639,Z7429,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3886,(R Z7619 u46 46),(R u68 Z160 68)⟩,⟨(R u68 Z1015 68),(R Z5087 u127 127),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1863 68),(R Z5782 u127 127),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2819 53),Z7070,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4306,Z7770,(R u68 Z372 68)⟩,⟨Z1182,(R (R Z5221 u91 91) u127 127),Z1182,Z1182⟩,⟨Z2160,(R Z6557 u47 47),Z2160,Z2160⟩,⟨(R Z3074 u64 64),Z7178,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),Z4616,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1396,Z5380,Z1396,Z1396⟩,⟨Z2269,Z6791,Z2269,Z2269⟩,⟨Z3472,Z7334,Z3472,Z3472⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R (R Z4799 u78 78) u91 91),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u96 Z1638 96),(R (R Z5539 u103 103) u124 124),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u114 Z2600 114),Z6935,(R u114 Z2600 114),(R u114 Z2600 114)⟩,⟨Z3713,Z7448,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3784,(R Z7480 u47 47),(R u1 Z13 1)⟩,⟨(R u114 Z899 114),(R (R Z4851 u78 78) u103 103),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1712,(R Z5565 u127 127),Z1712,Z1712⟩,⟨Z2659,(R Z6979 u47 47),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z202 65),(R Z4029 u78 78),Z7667,(R u65 Z202 65)⟩,⟨Z1087,(R Z5141 u103 103),Z1087,Z1087⟩,⟨(R (R u102 Z1971 102) u118 118),(R Z5835 u124 124),(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u57 Z2926 57),Z7096,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z436,(R Z4380 u103 103),(R Z7820 u47 47),Z436⟩,⟨(R u121 Z1271 121),Z5278,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2191,Z6732,Z2191,Z2191⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7223 u46 46),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z655,(R Z4670 u127 127),Z655,Z655⟩,⟨Z1479,(R Z5422 u91 91),Z1479,Z1479⟩,⟨Z2328,(R Z6835 u46 46),Z2328,Z2328⟩,⟨Z3566,Z7372,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3832,(R Z7527 u46 46),(R u65 Z33 65)⟩,⟨Z944,(R (R Z4875 u78 78) u127 127),Z944,Z944⟩,⟨Z1788,(R (R Z5716 u103 103) u127 127),Z1788,Z1788⟩,⟨(R u53 Z2722 53),(R Z7018 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z254 u38 38),(R Z4132 u91 91),(R Z7702 u47 47),(R Z254 u38 38)⟩,⟨Z1116,(R Z5169 u124 124),Z1116,Z1116⟩,⟨(R Z2052 u38 38),Z6131,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 Z2947 57),(R Z7124 u46 46),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z493,(R Z4533 u103 103),Z493,Z493⟩,⟨Z1316,(R Z5317 u91 91),Z1316,Z1316⟩,⟨Z2226,Z6752,Z2226,Z2226⟩,⟨Z3355,(R Z7261 u46 46),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z740 79),(R (R Z4753 u78 78) u91 91),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1518,(R Z5466 u91 91),Z1518,Z1518⟩,⟨(R u79 Z2431 79),Z6864,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3601,Z7414,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3874,Z7586,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z986 4),Z5059,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1834 4),Z5754,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2751 117),Z7053,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4224,Z7739,(R u4 Z341 4)⟩,⟨Z1160,Z5201,Z1160,Z1160⟩,⟨(R u121 Z2121 121),Z6456,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3003 57),(R Z7148 u46 46),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4569,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1343,(R Z5339 u127 127),Z1343,Z1343⟩,⟨Z2248,(R Z6775 u46 46),Z2248,Z2248⟩,⟨Z3422,Z7302,Z3422,Z3422⟩⟩,⟨⟨(R u79 Z756 79),(R (R Z4781 u78 78) u124 124),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨Z1553,(R Z5492 u91 91),Z1553,Z1553⟩,⟨Z2491,(R Z6897 u46 46),Z2491,Z2491⟩,⟨Z3645,Z7434,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z3980 u78 78),(R Z7640 u47 47),(R u68 Z164 68)⟩,⟨(R u53 Z1027 53),(R Z5093 u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1887 53),(R Z5793 u124 124),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2845 117),Z7074,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z384,(R (R Z4328 u91 91) u103 103),Z7782,Z384⟩,⟨(R u56 Z1198 56),Z5227,(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z2171,(R Z6673 u46 46),Z2171,Z2171⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7189,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z595,Z4624,Z595,Z595⟩,⟨Z1409,Z5388,Z1409,Z1409⟩,⟨Z2275,(R Z6803 u47 47),Z2275,Z2275⟩,⟨Z3493,(R Z7340 u47 47),Z3493,Z3493⟩⟩,⟨⟨Z811,(R (R Z4805 u78 78) u91 91),Z811,Z811⟩,⟨(R u96 Z1644 96),Z5543,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R u114 (R Z2607 u113 113) 114) u118 118),Z6941,(R (R u114 (R Z2607 u113 113) 114) u118 118),(R (R u114 (R Z2607 u113 113) 114) u118 118)⟩,⟨Z3726,Z7455,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3794,(R Z7486 u47 47),(R u1 Z17 1)⟩,⟨(R u114 Z908 114),(R (R (R Z4858 u78 78) u103 103) u127 127),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u102 Z1743 102),(R Z5571 u127 127),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R Z2663 u113 113),Z6992,(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4040 u78 78) u124 124),(R Z7675 u47 47),(R u65 Z212 65)⟩,⟨Z1095,Z5148,Z1095,Z1095⟩,⟨(R (R u102 Z1976 102) u118 118),(R Z5850 u124 124),(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R u121 Z2930 121),(R Z7103 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z453,Z4392,(R Z7834 u47 47),Z453⟩,⟨Z1288,Z5285,Z1288,Z1288⟩,⟨(R Z2210 u47 47),Z6736,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u128 (R u96 Z3306 96) 128),Z7238,(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨Z663,(R Z4705 u127 127),Z663,Z663⟩,⟨Z1496,(R (R Z5428 u91 91) u124 124),Z1496,Z1496⟩,⟨Z2345,Z6843,Z2345,Z2345⟩,⟨Z3575,(R Z7385 u47 47),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3839,(R Z7562 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z964 u91 91),(R Z4881 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1799,(R (R Z5724 u103 103) u127 127),Z1799,Z1799⟩,⟨(R u53 Z2727 53),(R Z7024 u47 47),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z281,Z4169,(R Z7719 u46 46),Z281⟩,⟨(R Z1126 u118 118),Z5176,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2083,Z6253,Z2083,Z2083⟩,⟨(R u57 Z2953 57),Z7129,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4544 u103 103) u124 124),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1322,(R Z5322 u91 91),Z1322,Z1322⟩,⟨Z2233,Z6758,Z2233,Z2233⟩,⟨Z3375,Z7278,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z744 79),(R Z4759 u78 78),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1526 u32 32),(R Z5473 u91 91),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨Z2454,(R Z6871 u47 47),Z2454,Z2454⟩,⟨Z3610,(R Z7419 u46 46),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3878,(R Z7593 u46 46),(R u4 Z150 4)⟩,⟨(R u68 Z999 68),(R Z5073 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1848 68),Z5761,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2762 53),Z7057,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4246,Z7754,(R u4 Z351 4)⟩,⟨Z1174,(R Z5208 u91 91),Z1174,Z1174⟩,⟨(R u121 Z2128 121),(R Z6517 u46 46),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3013 57),Z7158,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4582,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1348,(R (R Z5370 u103 103) u124 124),Z1348,Z1348⟩,⟨Z2254,Z6782,Z2254,Z2254⟩,⟨Z3428,(R Z7316 u46 46),Z3428,Z3428⟩⟩,⟨⟨Z773,(R Z4785 u78 78),Z773,Z773⟩,⟨Z1571,(R (R Z5506 u91 91) u124 124),Z1571,Z1571⟩,⟨(R u128 Z2496 128),Z6919,(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3682,Z7439,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z3988 u78 78),Z7645,(R u68 Z168 68)⟩,⟨(R u53 Z1043 53),(R Z5100 u91 91),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 (R u102 Z1907 102) 117),(R Z5801 u127 127),(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R (R u56 Z2880 56) u64 64),(R Z7078 u46 46),(R (R u56 Z2880 56) u64 64),(R (R u56 Z2880 56) u64 64)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4337 u91 91),(R Z7788 u47 47),(R u1 Z395 1)⟩,⟨(R u96 Z1216 96),(R Z5234 u127 127),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2177,Z6716,Z2177,Z2177⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7193,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z618,(R Z4640 u124 124),Z618,Z618⟩,⟨(R Z1420 u32 32),Z5395,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2290,(R Z6814 u46 46),Z2290,Z2290⟩,⟨Z3501,Z7348,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4811 u78 78) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 Z1649 96),Z5549,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R u114 (R Z2611 u113 113) 114) u118 118),Z6957,(R (R u114 (R Z2611 u113 113) 114) u118 118),(R (R u114 (R Z2611 u113 113) 114) u118 118)⟩,⟨Z3733,Z7462,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3803,(R Z7509 u47 47),(R u65 Z24 65)⟩,⟨Z924,(R Z4863 u78 78),Z924,Z924⟩,⟨(R u114 (R u102 Z1750 102) 114),(R Z5584 u124 124),(R u114 (R u102 Z1750 102) 114),(R u114 (R u102 Z1750 102) 114)⟩,⟨(R u56 Z2673 56),(R Z6998 u47 47),(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4044 u78 78),Z7688,(R u65 Z219 65)⟩,⟨Z1100,(R Z5154 u124 124),Z1100,Z1100⟩,⟨Z2000,(R (R Z5867 u124 124) u127 127),Z2000,Z2000⟩,⟨(R u121 Z2935 121),Z7112,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z464,(R Z4410 u124 124),(R (R Z7843 u46 46) u47 47),Z464⟩,⟨Z1299,Z5293,Z1299,Z1299⟩,⟨Z2216,Z6740,Z2216,Z2216⟩,⟨Z3323,Z7248,Z3323,Z3323⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4725 u124 124) u127 127),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1500,(R (R Z5455 u91 91) u103 103),Z1500,Z1500⟩,⟨(R u102 Z2376 102),Z6850,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3585,Z7399,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3858,Z7572,(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z969 u91 91),(R (R Z4888 u78 78) u127 127),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1815,(R (R Z5735 u103 103) u124 124),Z1815,Z1815⟩,⟨(R u53 Z2732 53),(R Z7032 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4186 u127 127),(R Z7728 u46 46),(R Z306 u15 15)⟩,⟨Z1132,(R Z5190 u124 124),Z1132,Z1132⟩,⟨(R u57 Z2093 57),Z6309,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2979 121),(R Z7133 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u79 Z526 79),(R (R Z4551 u103 103) u127 127),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1330,(R Z5329 u103 103),Z1330,Z1330⟩,⟨Z2237,Z6764,Z2237,Z2237⟩,⟨Z3388,(R (R Z7287 u46 46) u47 47),Z3388,Z3388⟩⟩,⟨⟨(R u79 Z748 79),(R Z4766 u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1531,(R Z5479 u91 91),Z1531,Z1531⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6886,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3632,Z7424,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3882,(R Z7601 u46 46),(R u4 Z155 4)⟩,⟨(R u68 Z1008 68),Z5080,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1857 68),Z5769,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u56 (R u53 Z2809 53) 56),(R Z7064 u46 46),(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩⟩,⟨⟨(R u68 Z365 68),Z4274,(R Z7760 u47 47),(R u68 Z365 68)⟩,⟨Z1178,(R Z5214 u91 91),Z1178,Z1178⟩,⟨Z2152,Z6545,Z2152,Z2152⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R Z7167 u46 46) u47 47),(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R u68 Z580 68),Z4601,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1363,Z5374,Z1363,Z1363⟩,⟨Z2259,Z6787,Z2259,Z2259⟩,⟨Z3454,Z7323,Z3454,Z3454⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z4792 u78 78),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R u96 (R u79 Z1587 79) 96),(R Z5533 u103 103),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨Z2502,Z6926,Z2502,Z2502⟩,⟨Z3696,Z7444,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z3992 u78 78) u91 91),(R Z7649 u47 47),(R u68 Z172 68)⟩,⟨(R u117 Z1059 117),Z5107,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u102 Z1954 102),(R (R Z5815 u124 124) u127 127),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R (R u56 Z2885 56) u64 64),Z7084,(R (R u56 Z2885 56) u64 64),(R (R u56 Z2885 56) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4349 u91 91),Z7797,(R u65 Z418 65)⟩,⟨Z1235,(R (R Z5265 u103 103) u124 124),Z1235,Z1235⟩,⟨Z2182,Z6721,Z2182,Z2182⟩,⟨(R Z3180 u64 64),(R Z7199 u47 47),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u79 Z638 79),Z4644,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1447,(R Z5402 u127 127),Z1447,Z1447⟩,⟨(R Z2294 u124 124),Z6823,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3534,Z7356,Z3534,Z3534⟩⟩,⟨⟨(R Z859 u113 113),(R Z4817 u78 78),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u96 Z1653 96),Z5554,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2635,Z6964,Z2635,Z2635⟩,⟨Z3739,Z7469,Z3739,Z3739⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33722 ok33722)

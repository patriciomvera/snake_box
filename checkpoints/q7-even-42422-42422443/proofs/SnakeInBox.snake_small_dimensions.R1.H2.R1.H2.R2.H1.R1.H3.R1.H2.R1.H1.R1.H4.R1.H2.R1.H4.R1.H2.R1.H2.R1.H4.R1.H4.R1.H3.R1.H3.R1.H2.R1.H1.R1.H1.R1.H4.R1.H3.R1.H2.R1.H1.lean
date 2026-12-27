import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s35496 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260711) (lf 1153049059767681072) (lf 90117)) (node (lf 8486285992611741450374) (lf 1135026961791287386) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11953940565910847266820) (lf 1080980466318344270) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 16175145129) (lf 8191147080333092323342) (lf 16175145129) (lf 16175145129))) (node (node (lf 11476885643) (lf 3514795) (lf 11476885643) (lf 11476885643)) (node (lf 130304007577741) (lf 9298140892434703007788) (lf 130304007577741) (lf 130304007577741)) (node (lf 12396644407632502259728) (lf 15234973722) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1974385) (lf 118758396592166) (lf 1974385) (lf 1974385))) (node (node (lf 14429905047) (lf 810743599364210734) (lf 14429905047) (lf 14429905047)) (node (lf 12282405043) (lf 8412535051706494795828) (lf 12282405043) (lf 12282405043)) (node (lf 53332287348821) (lf 1022435873809694758) (lf 53332287348821) (lf 53332287348821)) (node (lf 7852433461) (lf 1153012774138593302) (lf 7852433461) (lf 7852433461))) (node (node (lf 14966841487) (lf 14630469637) (lf 14966841487) (lf 14966841487)) (node (lf 34638710399003) (lf 9298239977124063477814) (lf 34638710399003) (lf 34638710399003)) (node (lf 12986944728738332016672) (lf 7231844329804901122060) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 1153060609606910140) (lf 8560226086891635212320) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 1204363) (lf 3473717) (lf 1153030369009254462) (lf 1204363)) (node (lf 11879653543) (lf 1080990363332509798) (lf 11879653543) (lf 11879653543)) (node (lf 1035945575395639430) (lf 1144046255204073550) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2056429) (lf 8191327224318187470862) (lf 2056429) (lf 2056429))) (node (node (lf 9961448974183116652550) (lf 3285391) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 34637770711055) (lf 9297969756748374245422) (lf 34637770711055) (lf 34637770711055)) (node (lf 14295916739) (lf 16846143582) (lf 14295916739) (lf 14295916739)) (node (lf 132507057856721) (lf 114361557975096) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1269787) (lf 12080021509) (lf 1269787) (lf 1269787)) (node (lf 103915996995749) (lf 954862082686828596) (lf 103915996995749) (lf 103915996995749)) (node (lf 104576584825607806998102042) (lf 140752723607612) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 7986798647) (lf 8191246163922941165590) (lf 7986798647) (lf 7986798647))) (node (node (lf 1843361) (lf 16912449541) (lf 1843361) (lf 1843361)) (node (lf 9224218816401005428890) (lf 9298140900131284402234) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1859683) (lf 7010609501709550452748) (lf 1859683) (lf 1859683)) (node (lf 9408965512754617893054) (lf 1153018272636338212) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 319495) (lf 3162431) (lf 8560226107782356140102) (lf 319495)) (node (lf 11745468587) (lf 100067101294636) (lf 11745468587) (lf 11745468587)) (node (lf 1794251) (lf 8855446079352376918102) (lf 1794251) (lf 1794251)) (node (lf 7584194605) (lf 127553416003606) (lf 7584194605) (lf 7584194605))) (node (node (lf 5436088337) (lf 3219847) (lf 5436088337) (lf 5436088337)) (node (lf 131404458745999) (lf 126455514972206) (lf 131404458745999) (lf 131404458745999)) (node (lf 1098997070630109380) (lf 1022439171539320858) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 958547) (lf 17181425726) (lf 958547) (lf 958547))) (node (node (lf 12550627467) (lf 12214919222) (lf 12550627467) (lf 12550627467)) (node (lf 101717107957927) (lf 8855464075059188760628) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332690034775) (lf 140752723771472) (lf 53332690034775) (lf 53332690034775)) (node (lf 16577798329) (lf 8560027928508030550048) (lf 16577798329) (lf 16577798329))) (node (node (lf 55528894341157) (lf 126452763508814) (lf 55528894341157) (lf 55528894341157)) (node (lf 16980091053) (lf 126458065109076) (lf 16980091053) (lf 16980091053)) (node (lf 130307497435301) (lf 107761669537806) (lf 130307497435301) (lf 130307497435301)) (node (lf 3178761) (lf 1153018272770555942) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1384581) (lf 3424599) (lf 1384581) (lf 1384581)) (node (lf 33538124849165) (lf 981879282807193644) (lf 33538124849165) (lf 33538124849165)) (node (lf 129756332327052) (lf 9298194964217533874272) (lf 129756332327052) (lf 129756332327052)) (node (lf 8523751535) (lf 118757993938976) (lf 8523751535) (lf 8523751535))) (node (node (lf 10403111059) (lf 810742499852582956) (lf 10403111059) (lf 10403111059)) (node (lf 97318524526737) (lf 9298122879135705120814) (lf 97318524526737) (lf 97318524526737)) (node (lf 119311441748119) (lf 1022413883442593828) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023651) (lf 127558247841886) (lf 2023651) (lf 2023651))) (node (node (lf 14966595739) (lf 981886982408585274) (lf 14966595739) (lf 14966595739)) (node (lf 31339772813353) (lf 139650191573046) (lf 31339772813353) (lf 31339772813353)) (node (lf 17114603743) (lf 101164465455116) (lf 17114603743) (lf 17114603743)) (node (lf 1153055660596461752) (lf 8560118000500578123808) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 8412526040113757855876) (lf 1135023663390621780) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 17114325175) (lf 139652607492186) (lf 17114325175) (lf 17114325175)) (node (lf 9076870067985174806694) (lf 7969714093854136991758) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227927) (lf 1153022671488221232) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 286731) (lf 3440941) (lf 8191291218610912624696) (lf 286731)) (node (lf 1384489) (lf 1026943869269082208) (lf 1384489) (lf 1384489)) (node (lf 15369674949) (lf 1080981565829988430) (lf 15369674949) (lf 15369674949)) (node (lf 1007725) (lf 1153022669206519822) (lf 1007725) (lf 1007725))) (node (node (lf 9887652990688889487364) (lf 3457381) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 130304812884109) (lf 9371954890327439704108) (lf 130304812884109) (lf 130304812884109)) (node (lf 15101206673) (lf 15235072038) (lf 15101206673) (lf 15101206673)) (node (lf 13577312605488510992464) (lf 103365904662576) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3825410071) (lf 11678048302) (lf 3825410071) (lf 3825410071)) (node (lf 12550856883) (lf 102266661453876) (lf 12550856883) (lf 12550856883)) (node (lf 123709622509781) (lf 1022425978875985968) (lf 123709622509781) (lf 123709622509781)) (node (lf 2007221) (lf 1153018271696814102) (lf 2007221) (lf 2007221))) (node (node (lf 999903581619568782) (lf 15033475168) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 94905178124558541550665770) (lf 117660227125306) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123710025113761) (lf 8191075021639542636556) (lf 123710025113761) (lf 123710025113761)) (node (lf 14093884496544902529086) (lf 1153040262600785952) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1597587) (lf 3473719) (lf 8191327250706466537534) (lf 1597587)) (node (lf 12416524453) (lf 1135039056553410672) (lf 12416524453) (lf 12416524453)) (node (lf 5436416071) (lf 8486484175180238897236) (lf 5436416071) (lf 5436416071)) (node (lf 2056431) (lf 1153049057485979662) (lf 2056431) (lf 2056431))) (node (node (lf 11745239183) (lf 3457393) (lf 11745239183) (lf 11745239183)) (node (lf 97318524510375) (lf 9297978763947629002798) (lf 97318524510375) (lf 97318524510375)) (node (lf 14430134419) (lf 2097403) (lf 14430134419) (lf 14430134419)) (node (lf 141303419314385) (lf 17181376568) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1270064574753816586) (lf 954862085975212084) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1098981675520925874) (lf 8412670159695316156468) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 120410684874907) (lf 1022425980218163268) (lf 120410684874907) (lf 120410684874907)) (node (lf 2023639) (lf 1153035863883120662) (lf 2023639) (lf 2023639))) (node (node (lf 15100813457) (lf 17046683653) (lf 15100813457) (lf 15100813457)) (node (lf 68723570860085) (lf 14362001486) (lf 68723570860085) (lf 68723570860085)) (node (lf 811043) (lf 8191237151226128269324) (lf 811043) (lf 811043)) (node (lf 141304358904033) (lf 8191201135623248773156) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1368199) (lf 3227973) (lf 1153040265150922822) (lf 1368199)) (node (lf 11745452195) (lf 9297996777246626889772) (lf 11745452195) (lf 11745452195)) (node (lf 14027415749) (lf 9372026971011221946454) (lf 14027415749) (lf 14027415749)) (node (lf 16175177957) (lf 104463939911706) (lf 16175177957) (lf 16175177957))) (node (node (lf 11879456911) (lf 3441021) (lf 11879456911) (lf 11879456911)) (node (lf 8781505959783715651726) (lf 981880382318821422) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 48934106587207) (lf 1022418281220735008) (lf 48934106587207) (lf 48934106587207)) (node (lf 974931) (lf 17181474884) (lf 974931) (lf 974931))) (node (node (lf 12684894363) (lf 981884783251111990) (lf 12684894363) (lf 12684894363)) (node (lf 101717107859607) (lf 102266795671606) (lf 101717107859607) (lf 101717107859607)) (node (lf 69825498701911) (lf 140752723886174) (lf 69825498701911) (lf 69825498701911)) (node (lf 17248985273) (lf 8560036935707285307424) (lf 17248985273) (lf 17248985273))) (node (node (lf 125905424130211) (lf 139647037456462) (lf 125905424130211) (lf 125905424130211)) (node (lf 69823216705591) (lf 119861129461846) (lf 69823216705591) (lf 69823216705591)) (node (lf 8707908163813707907236) (lf 127552879132686) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3293449) (lf 7231979452087373643814) (lf 3293449) (lf 3293449)))) (node (node (node (lf 756688309946728580) (lf 3227993) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 90673421238057828838834188) (lf 8265096202707324796972) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 52232238784527) (lf 124805576613924) (lf 52232238784527) (lf 52232238784527)) (node (lf 7449927759) (lf 96768029491236) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161240211) (lf 11543085063) (lf 14161240211) (lf 14161240211)) (node (lf 132503030833321) (lf 8412724199592309817390) (lf 132503030833321) (lf 132503030833321)) (node (lf 135804250415303) (lf 1022424878559035428) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056403) (lf 6493974572352735019030) (lf 2056403) (lf 2056403))) (node (node (lf 12819112079) (lf 1080966174076698682) (lf 12819112079) (lf 12819112079)) (node (lf 11511025036863824265240) (lf 8855392018564662329398) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 17114587351) (lf 114358605185036) (lf 17114587351) (lf 17114587351)) (node (lf 1007675) (lf 7969849211738563002400) (lf 1007675) (lf 1007675))) (node (node (lf 88859811084653856798556166) (lf 1008923973335646294) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4765294659) (lf 138553498501216) (lf 4765294659) (lf 4765294659)) (node (lf 57731273498665) (lf 7231862345302922264590) (lf 57731273498665) (lf 57731273498665)) (node (lf 3162395) (lf 7305766433879904206896) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1138821) (lf 3440943) (lf 7674701321951836094524) (lf 1138821)) (node (lf 7046766631) (lf 1135030260326170720) (lf 7046766631) (lf 7046766631)) (node (lf 56630151028807) (lf 1135026961187029070) (lf 56630151028807) (lf 56630151028807)) (node (lf 909387) (lf 8560172033800502018062) (lf 909387) (lf 909387))) (node (node (lf 11610988683) (lf 3424615) (lf 11610988683) (lf 11610988683)) (node (lf 8707709976289488486540) (lf 98967723868206) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5839167571) (lf 15235252284) (lf 5839167571) (lf 5839167571)) (node (lf 13577312605488242360368) (lf 114361021104176) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 5973155865) (lf 981880385204600878) (lf 5973155865) (lf 5973155865)) (node (lf 12550824083) (lf 117659824472116) (lf 12550824083) (lf 12550824083)) (node (lf 15101272277) (lf 1022420481854636088) (lf 15101272277) (lf 15101272277)) (node (lf 16443547861) (lf 8560117995003019984918) (lf 16443547861) (lf 16443547861))) (node (node (lf 158331889188880) (lf 15301910628) (lf 158331889188880) (lf 158331889188880)) (node (lf 94905178124557991190806554) (lf 126456320278586) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 141302345441441) (lf 8191093036038052151308) (lf 141302345441441) (lf 141302345441441)) (node (lf 141304358953183) (lf 7010510435711887654948) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 303109) (lf 3277113) (lf 7674737355146901635140) (lf 303109)) (node (lf 15637881001) (lf 95669054717996) (lf 15637881001) (lf 15637881001)) (node (lf 5973286981) (lf 9298167936022699835476) (lf 5973286981) (lf 5973286981)) (node (lf 1859755) (lf 96767089967126) (lf 1859755) (lf 1859755))) (node (node (lf 1140973581) (lf 3359091) (lf 1140973581) (lf 1140973581)) (node (lf 97318524477583) (lf 8412553062806469427246) (lf 97318524477583) (lf 97318524477583)) (node (lf 1744981) (lf 1022408384944848918) (lf 1744981) (lf 1744981)) (node (lf 9445818464107210014928) (lf 118759872987196) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1794203) (lf 1008905281503756340) (lf 1794203) (lf 1794203)) (node (lf 1499191) (lf 8265105214304626065460) (lf 1499191) (lf 1499191)) (node (lf 1126020317460381850) (lf 1022435875957178438) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 17114783927) (lf 7010609509406131847194) (lf 17114783927) (lf 17114783927))) (node (node (lf 11476967587) (lf 116557292929102) (lf 11476967587) (lf 11476967587)) (node (lf 12685107381) (lf 15435874382) (lf 12685107381) (lf 12685107381)) (node (lf 1859747) (lf 8191291194421656813580) (lf 1859747) (lf 1859747)) (node (lf 1157564759124345056) (lf 1153030367264423972) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 598041) (lf 3408207) (lf 8191327260602071187536) (lf 598041)) (node (lf 12550758539) (lf 119858310889516) (lf 12550758539) (lf 12550758539)) (node (lf 14027366541) (lf 9298167939321234718810) (lf 14027366541) (lf 14027366541)) (node (lf 16980484325) (lf 91270202834976) (lf 16980484325) (lf 16980484325))) (node (node (lf 14026940557) (lf 3383707) (lf 14026940557) (lf 14026940557)) (node (lf 62125695688749) (lf 1135002771931119662) (lf 62125695688749) (lf 62125695688749)) (node (lf 48934106488855) (lf 1022425977802244128) (lf 48934106488855) (lf 48934106488855)) (node (lf 679987) (lf 127556637229126) (lf 679987) (lf 679987))) (node (node (lf 10738679948) (lf 1135007170581987382) (lf 10738679948) (lf 10738679948)) (node (lf 135802505322647) (lf 116560447045686) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825364451407) (lf 5903597691702104670220) (lf 69825364451407) (lf 69825364451407)) (node (lf 17248886969) (lf 7305703374689027883040) (lf 17248886969) (lf 17248886969))) (node (node (lf 99517413531813) (lf 1008922873689800788) (lf 99517413531813) (lf 99517413531813)) (node (lf 105015911309487) (lf 131955757547606) (lf 105015911309487) (lf 105015911309487)) (node (lf 108203214782563847118798918) (lf 7305586271203111387150) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244301) (lf 7969930279830390702118) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1812062219) (lf 3391835) (lf 1812062219) (lf 1812062219)) (node (lf 97318390292621) (lf 9371900847131911159852) (lf 97318390292621) (lf 97318390292621)) (node (lf 100949364644900102929465358) (lf 1022425976460066828) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449731119) (lf 114360215797796) (lf 7449731119) (lf 7449731119))) (node (node (lf 10256632912558071889926) (lf 963864887183458348) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1080961229026328720) (lf 9298185929530488422446) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 135804653068487) (lf 1044959919126413348) (lf 135804653068487) (lf 135804653068487)) (node (lf 1728691) (lf 7969714098252183502870) (lf 1728691) (lf 1728691))) (node (node (lf 12819062935) (lf 1089614) (lf 12819062935) (lf 12819062935)) (node (lf 101717107974297) (lf 8855419040162426601526) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510338129) (lf 17181016076) (lf 6510338129) (lf 6510338129)) (node (lf 2056379) (lf 7674728328156437577760) (lf 2056379) (lf 2056379))) (node (node (lf 100617059377319) (lf 1135024762768031830) (lf 100617059377319) (lf 100617059377319)) (node (lf 14161584323) (lf 138553766936676) (lf 14161584323) (lf 14161584323)) (node (lf 13282160193960348811304) (lf 7305658328797149446158) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3211553) (lf 8191246178216592326704) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1138823) (lf 3260721) (lf 8191246184813662093372) (lf 1138823)) (node (lf 3825606697) (lf 1080989263820882020) (lf 3825606697) (lf 3825606697)) (node (lf 98531217821732469624815622) (lf 1135032458745249870) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 614443) (lf 7969930266636251168782) (lf 614443) (lf 614443))) (node (node (lf 1187981) (lf 3391851) (lf 1187981) (lf 1187981)) (node (lf 26941189349391) (lf 8264952088618760306734) (lf 26941189349391) (lf 26941189349391)) (node (lf 6107586627) (lf 15235416144) (lf 6107586627) (lf 6107586627)) (node (lf 141303419363537) (lf 17181311024) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12416458905) (lf 1080959577006932014) (lf 12416458905) (lf 12416458905)) (node (lf 93091568025198314593337380) (lf 126455917625396) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1008925627905638552) (lf 1044959920468590648) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 8523800679) (lf 7674701301061115166742) (lf 8523800679) (lf 8523800679))) (node (node (lf 1297089471455625232) (lf 15436144742) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 103916399648923) (lf 1080966172667134010) (lf 103916399648923) (lf 103916399648923)) (node (lf 1153045214564909216) (lf 1153018271025725452) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 141304358756543) (lf 6789194542823244169252) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1613957) (lf 3440955) (lf 1153035866970128452) (lf 1613957)) (node (lf 3959791659) (lf 8855220876281263800364) (lf 3959791659) (lf 3959791659)) (node (lf 7047159881) (lf 8855419057754612645974) (lf 7047159881) (lf 7047159881)) (node (lf 9224444023323630321834) (lf 108861718052886) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 2214731789) (lf 3539315) (lf 2214731789) (lf 2214731789)) (node (lf 96218744414351) (lf 117659421818926) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704738771141) (lf 1022435872735952918) (lf 134704738771141) (lf 134704738771141)) (node (lf 9445818464106941382832) (lf 108864402407486) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14698111115) (lf 1144013270325116980) (lf 14698111115) (lf 14698111115)) (node (lf 34638307581975) (lf 9371927873127721943092) (lf 34638307581975) (lf 34638307581975)) (node (lf 8389353557) (lf 1022439175163199568) (lf 8389353557) (lf 8389353557)) (node (lf 17249001705) (lf 1153035864151556122) (lf 17249001705) (lf 17249001705))) (node (node (lf 12013887651) (lf 119855827861582) (lf 12013887651) (lf 12013887651)) (node (lf 16980091067) (lf 117661971955796) (lf 16980091067) (lf 16980091067)) (node (lf 107598678076773038304280612) (lf 87970459942926) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3416479) (lf 1153043561404153892) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1253511) (lf 3178833) (lf 1153043564356943952) (lf 1253511)) (node (lf 33538124898341) (lf 131952938975276) (lf 33538124898341) (lf 33538124898341)) (node (lf 114362766885004) (lf 9371981937213971415130) (lf 114362766885004) (lf 114362766885004)) (node (lf 16980484269) (lf 104464342564896) (lf 16980484269) (lf 16980484269))) (node (node (lf 7674638256168252850316) (lf 3506559) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11215841098488869093392) (lf 8412670156396781273134) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 103367511432038939215151126) (lf 1130525562998865952) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007267) (lf 127557308317776) (lf 2007267) (lf 2007267))) (node (node (lf 12617777292) (lf 12483354682) (lf 12617777292) (lf 12617777292)) (node (lf 9076626847213796245654) (lf 125356540198966) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 140202833862875) (lf 82472767504396) (lf 140202833862875) (lf 140202833862875)) (node (lf 1153056760913526968) (lf 8560081971703559094304) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 6641602578041397330052) (lf 1035944471588290644) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 140200551866543) (lf 125358956118106) (lf 140200551866543) (lf 140200551866543)) (node (lf 131407143297191) (lf 6125039686479826386958) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260687) (lf 1153043561538371622) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13624254603) (lf 3277151) (lf 13624254603) (lf 13624254603)) (node (lf 103915728511141) (lf 9298122878036193493036) (lf 103915728511141) (lf 103915728511141)) (node (lf 62128917192783) (lf 1022408384407977998) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114718439) (lf 96768163708966) (lf 17114718439) (lf 17114718439))) (node (node (lf 14429659287) (lf 1035922481221517356) (lf 14429659287) (lf 14429659287)) (node (lf 3691421747) (lf 819754093462863924) (lf 3691421747) (lf 3691421747)) (node (lf 9076770979996205891734) (lf 1022420480646676518) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389566549) (lf 7010501420816051503126) (lf 8389566549) (lf 8389566549))) (node (node (lf 14966841499) (lf 14228185172) (lf 14966841499) (lf 14966841499)) (node (lf 12416622761) (lf 9298167919530025418806) (lf 12416622761) (lf 12416622761)) (node (lf 6510288977) (lf 1153003977374351372) (lf 6510288977) (lf 6510288977)) (node (lf 141304224653501) (lf 8560181050895361425440) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 127005338427555) (lf 1008926172224684122) (lf 127005338427555) (lf 127005338427555)) (node (lf 8338874188302428700867) (lf 139653412798566) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 132506789404841) (lf 6936768483318561112078) (lf 132506789404841) (lf 132506789404841)) (node (lf 3195173) (lf 8191291214212866113584) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 90119) (lf 3309863) (lf 7674701319752812838968) (lf 90119)) (node (lf 8486322021408760414342) (lf 1135026961925505114) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14295802051) (lf 1135023662652096590) (lf 14295802051) (lf 14295802051)) (node (lf 1080992019110461608) (lf 8560081961807954444302) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 13624369291) (lf 3375461) (lf 13624369291) (lf 13624369291)) (node (lf 103915460010125) (lf 9371927868729675431980) (lf 103915460010125) (lf 103915460010125)) (node (lf 12396716465226540187664) (lf 15235022880) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 62129722695761) (lf 127554489745446) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7896026202252887867526) (lf 819750798618968110) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12550840499) (lf 8486322028001467220020) (lf 12550840499) (lf 12550840499)) (node (lf 103971162662587912732344344) (lf 1044959919260631078) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2072821) (lf 7010555464011580047382) (lf 2072821) (lf 2072821))) (node (node (lf 855771900466610318) (lf 14630821978) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 34638576115739) (lf 9372080996614564446262) (lf 34638576115739) (lf 34638576115739)) (node (lf 123710025179345) (lf 7305631306099873546252) (lf 123710025179345) (lf 123710025179345)) (node (lf 1139548161054703804) (lf 1153035864554209312) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1335435) (lf 3522869) (lf 7969930293024530235454) (lf 1335435)) (node (lf 12416524455) (lf 1135033558995271782) (lf 12416524455) (lf 12416524455)) (node (lf 126458200121478) (lf 8412679184486756958292) (lf 126458200121478) (lf 126458200121478)) (node (lf 1941707) (lf 1153040261392826382) (lf 1941707) (lf 1941707))) (node (node (lf 9961593089371192508422) (lf 3375473) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 91277957943850287122169894) (lf 100067235512366) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14295916691) (lf 15571116136) (lf 14295916691) (lf 14295916691)) (node (lf 141303419347153) (lf 118759604551736) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 50031738707987) (lf 12080685108) (lf 50031738707987) (lf 50031738707987)) (node (lf 103916265447589) (lf 981883680853704756) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610245066955) (lf 1022439173955239998) (lf 122610245066955) (lf 122610245066955)) (node (lf 7986667575) (lf 1153030366324899862) (lf 7986667575) (lf 7986667575))) (node (node (lf 15100813465) (lf 16912523388) (lf 15100813465) (lf 15100813465)) (node (lf 9224227823600260169882) (lf 9371954898024021098554) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 827491) (lf 8191201122429109239820) (lf 827491) (lf 827491)) (node (lf 17249067261) (lf 8560118002699601379364) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 581639) (lf 3350935) (lf 1153035867104346182) (lf 581639)) (node (lf 11611234467) (lf 8264961094718503436332) (lf 11611234467) (lf 11611234467)) (node (lf 1663115) (lf 9371954913417183887446) (lf 1663115) (lf 1663115)) (node (lf 8389501029) (lf 17181098006) (lf 8389501029) (lf 8389501029))) (node (node (lf 5436219409) (lf 3375485) (lf 5436219409) (lf 5436219409)) (node (lf 7010555477762724118670) (lf 131953073193006) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 134154714497220) (lf 1022407286104293408) (lf 134154714497220) (lf 134154714497220)) (node (lf 958515) (lf 108864805060676) (lf 958515) (lf 958515))) (node (node (lf 14698111115) (lf 100064484245558) (lf 14698111115) (lf 14698111115)) (node (lf 105015777091751) (lf 9298185932829023305780) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332690034767) (lf 1022439175700070488) (lf 53332690034767) (lf 53332690034767)) (node (lf 16577667257) (lf 7231871362397781671968) (lf 16577667257) (lf 16577667257))) (node (node (lf 88253503491431971867082756) (lf 131950321729614) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1135011022429913260) (lf 131955623329876) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 134705543946405) (lf 114358739402766) (lf 134705543946405) (lf 134705543946405)) (node (lf 3211529) (lf 7674674288259443916838) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1253521) (lf 3473751) (lf 1253521) (lf 1253521)) (node (lf 90671650296583557193433100) (lf 1008900880974069804) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535523139599) (lf 9371981940512506298464) (lf 44535523139599) (lf 44535523139599)) (node (lf 7584211023) (lf 122056528871456) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013723795) (lf 837764097616855084) (lf 12013723795) (lf 12013723795)) (node (lf 132503030849709) (lf 8265123225404600696878) (lf 132503030849709) (lf 132503030849709)) (node (lf 122610110881991) (lf 1022418281489170468) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023635) (lf 17181687902) (lf 2023635) (lf 2023635))) (node (node (lf 10805764239) (lf 1008908580038639674) (lf 10805764239) (lf 10805764239)) (node (lf 31339772813337) (lf 954863182198456374) (lf 31339772813337) (lf 31339772813337)) (node (lf 140202699612375) (lf 104463000387596) (lf 140202699612375) (lf 140202699612375)) (node (lf 1024123) (lf 7010609512704666730528) (lf 1024123) (lf 1024123))) (node (node (lf 1368103) (lf 981902375437156438) (lf 1368103) (lf 1368103)) (node (lf 17114325167) (lf 125359358771296) (lf 17114325167) (lf 17114325167)) (node (lf 1908841) (lf 8560009904213916385294) (lf 1908841) (lf 1908841)) (node (lf 3277079) (lf 7010609521500759752752) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 548875) (lf 3457325) (lf 8560226100085774745656) (lf 548875)) (node (lf 2751782949) (lf 1026943869403299936) (lf 2751782949) (lf 2751782949)) (node (lf 1026937276495052932) (lf 1144031961552699470) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 893003) (lf 7010609502809062080526) (lf 893003) (lf 893003))) (node (node (lf 1206973497100812292) (lf 3539301) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 6936768500368374268044) (lf 8855464070661142249516) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16174948497) (lf 15235153968) (lf 16174948497) (lf 16174948497)) (node (lf 13577312605488510992432) (lf 104465416306736) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5972893719) (lf 95666437734446) (lf 5972893719) (lf 5972893719)) (node (lf 12282388643) (lf 9297996781644673400884) (lf 12282388643) (lf 12282388643)) (node (lf 14564384981) (lf 1044959919931719728) (lf 14564384981) (lf 14564384981)) (node (lf 16980549861) (lf 7305739397988488773654) (lf 16980549861) (lf 16980549861))) (node (node (lf 999903581619536014) (lf 15033171975) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 94905178124558541550665754) (lf 119859250413626) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 141302345490593) (lf 8560009903114404757516) (lf 141302345490593) (lf 141302345490593)) (node (lf 14093884496544902398014) (lf 8560289137286418513952) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1597603) (lf 3178809) (lf 1153040264614051902) (lf 1597603)) (node (lf 15637749925) (lf 1144046255673950320) (lf 15637749925) (lf 15637749925)) (node (lf 5973286983) (lf 8855419056655101018196) (lf 5973286983) (lf 5973286983)) (node (lf 1958091) (lf 87970996813846) (lf 1958091) (lf 1958091))) (node (node (lf 11745222795) (lf 3482023) (lf 11745222795) (lf 11745222795)) (node (lf 105015240155307) (lf 102266258800686) (lf 105015240155307) (lf 105015240155307)) (node (lf 14698569923) (lf 1022401787874983958) (lf 14698569923) (lf 14698569923)) (node (lf 141303419314353) (lf 104466221613116) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1269907) (lf 963869285229969460) (lf 1269907) (lf 1269907)) (node (lf 1098979476296319140) (lf 8486457135990288580660) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1126021967331868874) (lf 1022431477776384068) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2023607) (lf 1153040261929697302) (lf 2023607) (lf 2023607))) (node (node (lf 1335331) (lf 17046741118) (lf 1335331) (lf 1335331)) (node (lf 68723570860077) (lf 14630469710) (lf 68723570860077) (lf 68723570860077)) (node (lf 1876195) (lf 8560172032700990390284) (lf 1876195) (lf 1876195)) (node (lf 17249050865) (lf 8560136017098110894116) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1630343) (lf 3342661) (lf 8560289158177139441734) (lf 1630343)) (node (lf 12550791339) (lf 11543363628) (lf 12550791339) (lf 12550791339)) (node (lf 14027415693) (lf 8412724223781565628506) (lf 14027415693) (lf 14027415693)) (node (lf 16980517101) (lf 114359544709146) (lf 16980517101) (lf 16980517101))) (node (node (lf 14026940559) (lf 3473789) (lf 14026940559) (lf 14026940559)) (node (lf 8781505959783715618958) (lf 1008901980485697582) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 48934106587159) (lf 1022420480244023328) (lf 48934106587159) (lf 48934106587159)) (node (lf 974899) (lf 114362497499206) (lf 974899) (lf 974899))) (node (node (lf 12684845197) (lf 981884783385329718) (lf 12684845197) (lf 12684845197)) (node (lf 105015642841255) (lf 8264979114614571089974) (lf 105015642841255) (lf 105015642841255)) (node (lf 69825498701903) (lf 140754334498910) (lf 69825498701903) (lf 69825498701903)) (node (lf 16443580633) (lf 1153012774809681952) (lf 16443580633) (lf 16443580633))) (node (node (lf 99517413499043) (lf 963886877550231636) (lf 99517413499043) (lf 99517413499043)) (node (lf 69823216705583) (lf 123159664394326) (lf 69823216705583) (lf 69823216705583)) (node (lf 9003056068993060733092) (lf 17181032462) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3326217) (lf 7674701309857208188966) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1138699) (lf 3277145) (lf 1138699) (lf 1138699)) (node (lf 90673421238059478307602444) (lf 8486457131592242069548) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 43435743043599) (lf 124805710831654) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449927727) (lf 101166076067876) (lf 7449927727) (lf 7449927727))) (node (node (lf 945853788618670227) (lf 11543830572) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 132503030833297) (lf 8486511175887282241582) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311441649815) (lf 1022425978070679588) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056371) (lf 6789122477532624715798) (lf 2056371) (lf 2056371))) (node (node (lf 14966595727) (lf 1135009369605242938) (lf 14966595727) (lf 14966595727)) (node (lf 1405154423445192728) (lf 9298113876334496874550) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1144037465621479638) (lf 118756651761676) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 2072827) (lf 8191210140623480274976) (lf 2072827) (lf 2072827))) (node (node (lf 88859811120682653817520134) (lf 1026938371710943318) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5570601027) (lf 139653010145376) (lf 5570601027) (lf 5570601027)) (node (lf 62129454243913) (lf 8191093037137563779086) (lf 62129454243913) (lf 62129454243913)) (node (lf 3244315) (lf 7674701315354766327856) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1204357) (lf 3457327) (lf 7969849227131725791292) (lf 1204357)) (node (lf 3288670245) (lf 1135030260460388448) (lf 3288670245) (lf 3288670245)) (node (lf 56630687899719) (lf 1144034160575987790) (lf 56630687899719) (lf 56630687899719)) (node (lf 909355) (lf 7674737325460087685134) (lf 909355) (lf 909355))) (node (node (lf 1155211) (lf 3457383) (lf 1155211) (lf 1155211)) (node (lf 8707709974640019669132) (lf 810743595673223214) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107603027) (lf 15235268670) (lf 6107603027) (lf 6107603027)) (node (lf 13577312604388730732592) (lf 118759067680816) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10805780631) (lf 1008901982968873006) (lf 10805780631) (lf 10805780631)) (node (lf 6863008549520194945170) (lf 119858847760436) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 123709622493337) (lf 1022421581366280248) (lf 123709622493337) (lf 123709622493337)) (node (lf 16443547829) (lf 1153022669743390742) (lf 16443547829) (lf 16443547829))) (node (node (lf 1297089471455625232) (lf 15301927012) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 105016045559987) (lf 131953878499386) (lf 105016045559987) (lf 105016045559987)) (node (lf 141302345375905) (lf 7010555458514021908492) (lf 141302345375905) (lf 141302345375905)) (node (lf 141304358953151) (lf 7674593222366639472676) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 565253) (lf 3309881) (lf 8560181070686570725444) (lf 565253)) (node (lf 8560118009301034123428) (lf 7822203208151649861676) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7047028805) (lf 9298194957620464107604) (lf 7047028805) (lf 7047028805)) (node (lf 2056395) (lf 101165136543766) (lf 2056395) (lf 2056395))) (node (node (lf 2214731791) (lf 3391859) (lf 2214731791) (lf 2214731791)) (node (lf 105015240155279) (lf 9297996778346138517550) (lf 105015240155279) (lf 105015240155279)) (node (lf 5973385299) (lf 1022418280549646358) (lf 5973385299) (lf 5973385299)) (node (lf 9445818464107210014896) (lf 122058407919676) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12550627475) (lf 1008905281637974068) (lf 12550627475) (lf 12550627475)) (node (lf 34638441930791) (lf 9298122882434240004148) (lf 34638441930791) (lf 34638441930791)) (node (lf 9224371956382669815962) (lf 1022439174492110918) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16577781975) (lf 7674737332057157451802) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013838499) (lf 117656670355534) (lf 12013838499) (lf 12013838499)) (node (lf 139100906021045) (lf 16107044942) (lf 139100906021045) (lf 139100906021045)) (node (lf 1876069) (lf 1153040261258608652) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 8191291207615796346916) (lf 3162371) (lf 3162371)))) (node (node (node (lf 79791760605869320014184452) (lf 3440975) (lf 8560262142076933308496) (lf 79791760605869320014184452)) (node (lf 6862972516324592599178) (lf 123156845821996) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15906513037) (lf 9371954915616207143002) (lf 15906513037) (lf 15906513037)) (node (lf 1941733) (lf 96767761055776) (lf 1941733) (lf 1941733))) (node (node (lf 11879587985) (lf 3408255) (lf 11879587985) (lf 11879587985)) (node (lf 62125695688745) (lf 1144009971320078382) (lf 62125695688745) (lf 62125695688745)) (node (lf 47834326425623) (lf 1130517866417356832) (lf 47834326425623) (lf 47834326425623)) (node (lf 111830139851395718072385586) (lf 17181491270) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12617777306) (lf 1144014369970962486) (lf 12617777306) (lf 12617777306)) (node (lf 7010591510958326464662) (lf 117659958689846) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825364418639) (lf 6493893502061884063756) (lf 69825364418639) (lf 69825364418639)) (node (lf 17248755897) (lf 7674638256163890004000) (lf 17248755897) (lf 17248755897))) (node (node (lf 125905692598437) (lf 1008922873824018516) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819325111) (lf 138552827412566) (lf 12819325111) (lf 12819325111)) (node (lf 108203214782563847118798886) (lf 8191029986742780477454) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162383) (lf 8191291208715307974694) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9597722763) (lf 3473755) (lf 9597722763) (lf 9597722763)) (node (lf 103915460059301) (lf 8043744281021662281772) (lf 103915460059301) (lf 103915460059301)) (node (lf 100949364644899552838074382) (lf 1022439170599796748) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175194343) (lf 118758262374436) (lf 16175194343) (lf 16175194343))) (node (node (lf 10256777027746147745798) (lf 981879285692973100) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1080961229026295952) (lf 9298194936729743179822) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 9076798002144061571270) (lf 140752723410980) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9224480056518695862450) (lf 8560009908611962896406) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14966546583) (lf 1105998) (lf 14966546583) (lf 14966546583)) (node (lf 12416639157) (lf 9298140897932261146678) (lf 12416639157) (lf 12416639157)) (node (lf 6510338081) (lf 5903633720499123699724) (lf 6510338081) (lf 6510338081)) (node (lf 2072701) (lf 8191237162221244547104) (lf 2072701) (lf 2072701))) (node (node (lf 127005338443943) (lf 1135024762902249558) (lf 127005338443943) (lf 127005338443943)) (node (lf 13624729795) (lf 139653278580836) (lf 13624729795) (lf 13624729795)) (node (lf 132506789404901) (lf 8191102044336818536462) (lf 132506789404901) (lf 132506789404901)) (node (lf 3244321) (lf 8560181059691454447664) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1204359) (lf 3309873) (lf 1153035866433257532) (lf 1204359)) (node (lf 7046832169) (lf 1135032459483644004) (lf 7046832169) (lf 7046832169)) (node (lf 127008023044291) (lf 1135033558256894030) (lf 127008023044291) (lf 127008023044291)) (node (lf 109412288176133264657432618) (lf 8191291195521168441358) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11611021453) (lf 3441003) (lf 11611021453) (lf 11611021453)) (node (lf 34637904994343) (lf 8412526041208705155118) (lf 34637904994343) (lf 34637904994343)) (node (lf 6107586579) (lf 16846028880) (lf 6107586579) (lf 6107586579)) (node (lf 141303419363505) (lf 103366441533496) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14563942553) (lf 1144009971790233646) (lf 14563942553) (lf 14563942553)) (node (lf 11363716799950966136882) (lf 131953475846196) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1794139) (lf 1022421581634715708) (lf 1794139) (lf 1794139)) (node (lf 8523800663) (lf 8560145016600784257046) (lf 8523800663) (lf 8523800663))) (node (node (lf 1297089471455625232) (lf 16107044869) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 9224227824150620029098) (lf 1135009369000886330) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1153045214564843680) (lf 7305739392490930634764) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 9445881521099734106334) (lf 7010555471708161441828) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1105927) (lf 3473723) (lf 1153043563551637572) (lf 1105927)) (node (lf 3959808043) (lf 9297942734051098345516) (lf 3959808043) (lf 3959808043)) (node (lf 1663051) (lf 9298140915524447191126) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 114359276273686) (lf 1941613) (lf 1941613))) (node (node (lf 3288473613) (lf 3252619) (lf 3288473613) (lf 3288473613)) (node (lf 105015105904783) (lf 119858445107246) (lf 105015105904783) (lf 105015105904783)) (node (lf 1098997070630109380) (lf 1022439171270885398) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9445818463007429755056) (lf 114361960628286) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14698373275) (lf 1144013270459334708) (lf 14698373275) (lf 14698373275)) (node (lf 93696104730989123407855654) (lf 8412724202890844700724) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8389402709) (lf 1130525566220091472) (lf 8389402709) (lf 8389402709)) (node (lf 17249001689) (lf 6125057710773940551712) (lf 17249001689) (lf 17249001689))) (node (node (lf 8338730055520019054755) (lf 123154228576334) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12685058221) (lf 119860995244116) (lf 12685058221) (lf 12685058221)) (node (lf 107598382910851810972958756) (lf 90169483231246) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3482023) (lf 6789194543922755797030) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1384583) (lf 3244369) (lf 1153049061915164752) (lf 1384583)) (node (lf 33538393350181) (lf 138550008840236) (lf 33538393350181) (lf 33538393350181)) (node (lf 1062963874826322060) (lf 9298239996915272777818) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 1941677) (lf 107762877497376) (lf 1941677) (lf 1941677))) (node (node (lf 1204243) (lf 3539327) (lf 1204243) (lf 1204243)) (node (lf 11216124826914795126824) (lf 8486457132691753697326) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 103367511432038389123694614) (lf 1044959918857977888) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007251) (lf 17181573200) (lf 2007251) (lf 2007251))) (node (node (lf 10805797015) (lf 102263641718842) (lf 10805797015) (lf 10805797015)) (node (lf 9076653869361651826838) (lf 126456051843126) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101321435) (lf 87970325725196) (lf 15101321435) (lf 15101321435)) (node (lf 1153056760913395896) (lf 1153018272367902752) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 8412490009117514285188) (lf 1080980467727859796) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325179) (lf 126458467762266) (lf 17114325179) (lf 17114325179)) (node (lf 9076870068535266394310) (lf 6493974567954688507918) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3326223) (lf 1153049059096592422) (lf 3326223) (lf 3326223)))) (node (node (node (lf 10403045515) (lf 3318163) (lf 10403045515) (lf 10403045515)) (node (lf 97318390243469) (lf 9371909854331165917228) (lf 97318390243469) (lf 97318390243469)) (node (lf 62127843434513) (lf 1022420479036063758) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040911023) (lf 103365233573926) (lf 16040911023) (lf 16040911023))) (node (node (lf 12282159251) (lf 1080958477495304236) (lf 12282159251) (lf 12282159251)) (node (lf 3959857203) (lf 7822239241346715402292) (lf 3959857203) (lf 3959857203)) (node (lf 9076798002144061472918) (lf 1022421580158320678) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389566517) (lf 7010510428015306260502) (lf 8389566517) (lf 8389566517))) (node (node (lf 12819030159) (lf 14362001413) (lf 12819030159) (lf 12819030159)) (node (lf 12416622745) (lf 9371954895824997842998) (lf 12416622745) (lf 12416622745)) (node (lf 6510288929) (lf 6125039685380314759180) (lf 6510288929) (lf 6510288929)) (node (lf 1153060609606975724) (lf 1153030366995988512) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 127005875298467) (lf 1008926172358901850) (lf 127005875298467) (lf 127005875298467)) (node (lf 1613893) (lf 138554572243056) (lf 1613893) (lf 1613893)) (node (lf 15638257833) (lf 7010555459613533536270) (lf 15638257833) (lf 15638257833)) (node (lf 3162407) (lf 8560226095687728234544) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 548871) (lf 3375405) (lf 1153025970560024632) (lf 548871)) (node (lf 8486322024707362447494) (lf 1144034161046044762) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 15369543875) (lf 981902372551442510) (lf 15369543875) (lf 15369543875)) (node (lf 909421) (lf 1153018271159943182) (lf 909421) (lf 909421))) (node (node (lf 7453250302387237781643) (lf 3391845) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304812884133) (lf 8486511174787770613804) (lf 130304812884133) (lf 130304812884133)) (node (lf 12396716473473078722576) (lf 16845635616) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 62129722499121) (lf 17181229094) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1253401) (lf 837765197128482862) (lf 1253401) (lf 1253401)) (node (lf 12148170915) (lf 9297978767246163886132) (lf 12148170915) (lf 12148170915)) (node (lf 12691792317210438467608) (lf 140752723427366) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2007269) (lf 7674638250666331865110) (lf 2007269) (lf 2007269))) (node (node (lf 999887088542466190) (lf 14630838362) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 34638576050203) (lf 12482887738) (lf 34638576050203) (lf 34638576050203)) (node (lf 141302345490649) (lf 7674566187574735667212) (lf 141302345490649) (lf 141302345490649)) (node (lf 2089087) (lf 8191327234213792120864) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597579) (lf 3408183) (lf 8560226103384309628990) (lf 1597579)) (node (lf 15637749927) (lf 1144040758115811430) (lf 15637749927) (lf 15637749927)) (node (lf 1035945575395639430) (lf 8855401042256591503444) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1941675) (lf 8560289127390813863950) (lf 1941675) (lf 1941675))) (node (node (lf 9961593105863934074886) (lf 3408241) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 91277957943850287122169870) (lf 7822239238048180518958) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14698602707) (lf 16846225512) (lf 14698602707) (lf 14698602707)) (node (lf 141303419347121) (lf 122058139484216) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 50031738707979) (lf 12080701492) (lf 50031738707979) (lf 50031738707979)) (node (lf 846777897163571364) (lf 1135006070466002996) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 122610245066907) (lf 1130525565012131902) (lf 122610245066907) (lf 122610245066907)) (node (lf 2089207) (lf 8191291199919214952470) (lf 2089207) (lf 2089207))) (node (node (lf 15100813457) (lf 16912449543) (lf 15100813457) (lf 15100813457)) (node (lf 1548349) (lf 9372080998813587701818) (lf 1548349) (lf 1548349)) (node (lf 843875) (lf 1153025967607234572) (lf 843875) (lf 843875)) (node (lf 17249067249) (lf 1153022670682914852) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1171591) (lf 3547567) (lf 8191327255104513048646) (lf 1171591)) (node (lf 12550774955) (lf 102266124582956) (lf 12550774955) (lf 12550774955)) (node (lf 14698504387) (lf 9371972927815693402198) (lf 14698504387) (lf 14698504387)) (node (lf 7315693613) (lf 87971265249306) (lf 7315693613) (lf 7315693613))) (node (node (lf 9731956877) (lf 3391869) (lf 9731956877) (lf 9731956877)) (node (lf 8781505959783715651750) (lf 138550143057966) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 134154915848388) (lf 1022408385615937568) (lf 134154915848388) (lf 134154915848388)) (node (lf 1007735) (lf 114362363281476) (lf 1007735) (lf 1007735))) (node (node (lf 14698373275) (lf 100064618463286) (lf 14698373275) (lf 14698373275)) (node (lf 105015777091735) (lf 9298194940028278063156) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825498701915) (lf 1044959922616074328) (lf 69825498701915) (lf 69825498701915)) (node (lf 17248985321) (lf 7674593220167616217120) (lf 17248985321) (lf 17248985321))) (node (node (lf 95119098552483) (lf 138547525812302) (lf 95119098552483) (lf 95119098552483)) (node (lf 1564735) (lf 138552693194836) (lf 1564735) (lf 1564735)) (node (lf 9003074085041039229124) (lf 118756785979406) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3227913) (lf 8560118003799113007142) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1384593) (lf 3490135) (lf 1384593) (lf 1384593)) (node (lf 90673421238059478307651620) (lf 1135001672419491884) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 52232238784583) (lf 9298194966416557129828) (lf 52232238784583) (lf 52232238784583)) (node (lf 7584210991) (lf 127554087092256) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161207443) (lf 11543085061) (lf 14161207443) (lf 14161207443)) (node (lf 132503030849705) (lf 8486484154289517969454) (lf 132503030849705) (lf 132503030849705)) (node (lf 135804653084887) (lf 1022420480512458788) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023603) (lf 17181769832) (lf 2023603) (lf 2023603))) (node (node (lf 12819112087) (lf 1008908580172857402) (lf 12819112087) (lf 12819112087)) (node (lf 11511025036863824265240) (lf 1080963973643878454) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14967070935) (lf 107761535320076) (lf 14967070935) (lf 14967070935)) (node (lf 1040507) (lf 1153024869437767712) (lf 1040507) (lf 1040507))) (node (node (lf 56628540203047) (lf 981902375571374166) (lf 56628540203047) (lf 56628540203047)) (node (lf 1144019321196298414) (lf 126458870415456) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 62129454243941) (lf 1153009475066789902) (lf 62129454243941) (lf 62129454243941)) (node (lf 3293463) (lf 8191201142220318539824) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 286739) (lf 3522861) (lf 7231979464182001549372) (lf 286739)) (node (lf 3288670247) (lf 1035951068658057312) (lf 3288670247) (lf 3288670247)) (node (lf 1630279) (lf 1026940568519524430) (lf 1630279) (lf 1630279)) (node (lf 892971) (lf 8560136005003482988558) (lf 892971) (lf 892971))) (node (node (lf 1206988890464952324) (lf 3359079) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 8707709976289488486564) (lf 9298194935630231552044) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131956429430928) (lf 15235219512) (lf 131956429430928) (lf 131956429430928)) (node (lf 111225344864161882050265136) (lf 107763951239216) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 3825475609) (lf 954858787440328750) (lf 3825475609) (lf 3825475609)) (node (lf 12282388627) (lf 12080234548) (lf 12282388627) (lf 12282388627)) (node (lf 15101272279) (lf 140752723509296) (lf 15101272279) (lf 15101272279)) (node (lf 16980549845) (lf 7674674279463350894614) (lf 16980549845) (lf 16980549845))) (node (node (lf 999903581216882830) (lf 15033491552) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 94905178124558541550600218) (lf 123157785346106) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 141302345441489) (lf 1153009474932572172) (lf 141302345441489) (lf 141302345441489)) (node (lf 14093884496544365527102) (lf 1153043561135718432) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 7158066364012550996100) (lf 3211577) (lf 1153043563148984382) (lf 7158066364012550996100)) (node (lf 12416589993) (lf 1144052852743716988) (lf 12416589993) (lf 12416589993)) (node (lf 7047028807) (lf 9298140914424935563348) (lf 7047028807) (lf 7047028807)) (node (lf 1958059) (lf 90170020102166) (lf 1958059) (lf 1958059))) (node (node (lf 783705509597364358) (lf 3506545) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 97318524510351) (lf 7822257252446690033710) (lf 97318524510351) (lf 97318524510351)) (node (lf 14698569875) (lf 1022405086409916438) (lf 14698569875) (lf 14698569875)) (node (lf 132506789224625) (lf 107764756545596) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1269899) (lf 981883683739484212) (lf 1269899) (lf 1269899)) (node (lf 1098981675319574692) (lf 8855392017465150701620) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1126021967331868826) (lf 1044959921273897028) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 17114783975) (lf 1153043560464629782) (lf 17114783975) (lf 17114783975))) (node (node (lf 2617548835) (lf 17046683655) (lf 2617548835) (lf 2617548835)) (node (lf 68723570810925) (lf 15033172046) (lf 68723570810925) (lf 68723570810925)) (node (lf 1892579) (lf 1153030365653811212) (lf 1892579) (lf 1892579)) (node (lf 17249050849) (lf 1153024869706203172) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 139271) (lf 3211591) (lf 1153043563685855302) (lf 139271)) (node (lf 11745452171) (lf 116559775957036) (lf 11745452171) (lf 11745452171)) (node (lf 13624713357) (lf 8486511200076538052698) (lf 13624713357) (lf 13624713357)) (node (lf 1974509) (lf 127553684439066) (lf 1974509) (lf 1974509))) (node (node (lf 10805715085) (lf 3539325) (lf 10805715085) (lf 10805715085)) (node (lf 8781505959233624260750) (lf 1035923578652573742) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 52232775721031) (lf 855771896774901792) (lf 52232775721031) (lf 52232775721031)) (node (lf 811091) (lf 118760544075846) (lf 811091) (lf 811091))) (node (node (lf 12684894349) (lf 1008906381015384118) (lf 12684894349) (lf 12684894349)) (node (lf 105015642841239) (lf 9297996782744185028662) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232909938767) (lf 140753059471464) (lf 52232909938767) (lf 52232909938767)) (node (lf 16443449529) (lf 6789194540624220913696) (lf 16443449529) (lf 16443449529))) (node (node (lf 125905692565667) (lf 981901275925528660) (lf 125905692565667) (lf 125905692565667)) (node (lf 69823216672815) (lf 125358687682646) (lf 69823216672815) (lf 69823216672815)) (node (lf 9003074083391570215076) (lf 5903633721598635327502) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178765) (lf 1153025969352065062) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1006739467) (lf 3293529) (lf 1006739467) (lf 1006739467)) (node (lf 97318390292645) (lf 8855392013067104190508) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232104501263) (lf 15234859020) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523735119) (lf 104464611000356) (lf 8523735119) (lf 8523735119))) (node (node (lf 1237015) (lf 94567060324396) (lf 1237015) (lf 1237015)) (node (lf 797232803100295312) (lf 9298167915131978907694) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 135804250415255) (lf 1022431475628900388) (lf 135804250415255) (lf 135804250415255)) (node (lf 1859795) (lf 7231844335302459260950) (lf 1859795) (lf 1859795))) (node (node (lf 14966841505) (lf 1144016568860000314) (lf 14966841505) (lf 14966841505)) (node (lf 1405154423310975000) (lf 9371900852629469298742) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1843297) (lf 122055186694156) (lf 1843297) (lf 1843297)) (node (lf 2089211) (lf 1153025968949411872) (lf 2089211) (lf 2089211))) (node (node (lf 96218610196643) (lf 1035945570965700694) (lf 96218610196643) (lf 96218610196643)) (node (lf 13356277955) (lf 126459138850916) (lf 13356277955) (lf 13356277955)) (node (lf 62129454227529) (lf 8560027918612425900046) (lf 62129454227529) (lf 62129454227529)) (node (lf 3277083) (lf 1153025970023153712) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1335429) (lf 3211569) (lf 8191210156016643063868) (lf 1335429)) (node (lf 3825541157) (lf 1144037459580928096) (lf 3825541157) (lf 3825541157)) (node (lf 56630687948871) (lf 1080987063388209230) (lf 56630687948871) (lf 56630687948871)) (node (lf 811051) (lf 8560181040999756775438) (lf 811051) (lf 811051))) (node (node (lf 11610988683) (lf 3309929) (lf 11610988683) (lf 11610988683)) (node (lf 8707709976289488437388) (lf 7822230230848925761582) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107619411) (lf 15235317828) (lf 6107619411) (lf 6107619411)) (node (lf 141303419363561) (lf 122057602613296) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12416393367) (lf 1026916381478387758) (lf 12416393367) (lf 12416393367)) (node (lf 1482805) (lf 123157382692916) (lf 1482805) (lf 1482805)) (node (lf 14564368537) (lf 1022424879901212728) (lf 14564368537) (lf 14564368537)) (node (lf 16443416757) (lf 7010609507207108591638) (lf 16443416757) (lf 16443416757))) (node (node (lf 158336117121048) (lf 15435874309) (lf 158336117121048) (lf 158336117121048)) (node (lf 105016045559979) (lf 138550948364346) (lf 105016045559979) (lf 105016045559979)) (node (lf 1153045214564909264) (lf 7674638245168773726220) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 141304358887647) (lf 8560036937906308562980) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1155205) (lf 3359035) (lf 1153030369411907652) (lf 1155205)) (node (lf 1400875) (lf 8264925065921484406828) (lf 1400875) (lf 1400875)) (node (lf 5973352521) (lf 9298239993616737894484) (lf 5973352521) (lf 5973352521)) (node (lf 2056363) (lf 103364159832086) (lf 2056363) (lf 2056363))) (node (node (lf 3288473615) (lf 3424627) (lf 3288473615) (lf 3288473615)) (node (lf 131404458762415) (lf 11677581358) (lf 131404458762415) (lf 131404458762415)) (node (lf 5973385285) (lf 1022420479572934678) (lf 5973385285) (lf 5973385285)) (node (lf 8892402629997261095088) (lf 127555966140476) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14698111123) (lf 1026919680013271092) (lf 14698111123) (lf 14698111123)) (node (lf 34638441930775) (lf 9371909858729212428340) (lf 34638441930775) (lf 34638441930775)) (node (lf 6510305365) (lf 1044959921408114758) (lf 6510305365) (lf 6510305365)) (node (lf 16577781943) (lf 8191291202118238208026) (lf 16577781943) (lf 16577781943))) (node (node (lf 11476983971) (lf 117656804573262) (lf 11476983971) (lf 11476983971)) (node (lf 12685107373) (lf 16912449614) (lf 12685107373) (lf 12685107373)) (node (lf 57731139018789) (lf 1153043559793541132) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195139) (lf 1153035864822644772) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1106053) (lf 3457359) (lf 1153040265822011472) (lf 1106053)) (node (lf 1417261) (lf 125355869110316) (lf 1417261) (lf 1417261)) (node (lf 15906414733) (lf 8486529214475047567450) (lf 15906414733) (lf 15906414733)) (node (lf 15906676909) (lf 101165807632416) (lf 15906676909) (lf 15906676909))) (node (node (lf 14027071633) (lf 3441023) (lf 14027071633) (lf 14027071633)) (node (lf 62125695672361) (lf 8043735274921919152174) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232641372183) (lf 1022435873407041568) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023669) (lf 118761215164496) (lf 2023669) (lf 2023669))) (node (node (lf 103364831690892) (lf 12482723845) (lf 103364831690892) (lf 103364831690892)) (node (lf 9076653869361651925158) (lf 119858981978166) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12913288357932669026382) (lf 7674485122781442850828) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 15638143161) (lf 7969786161343779700768) (lf 15638143161) (lf 15638143161))) (node (node (lf 125906229469349) (lf 1026937272199315540) (lf 125906229469349) (lf 125906229469349)) (node (lf 140200551866551) (lf 139652339056726) (lf 140200551866551) (lf 140200551866551)) (node (lf 108203214782563297027211302) (lf 1153003977508569102) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211535) (lf 1153035864956862502) (lf 3211535) (lf 3211535)))) (node (node (node (lf 10403029131) (lf 3490139) (lf 10403029131) (lf 10403029131)) (node (lf 95119232770189) (lf 8265105209906579554348) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 140752723214348) (lf 1712209) (lf 1712209)) (node (lf 17114734831) (lf 127554355527716) (lf 17114734831) (lf 17114734831))) (node (node (lf 10256777044238889312262) (lf 1008900883457245228) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1080961228892078224) (lf 9372080992216517935150) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 8191327264458147414166) (lf 1022413883576811558) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007157) (lf 1153009475603660822) (lf 2007157) (lf 2007157))) (node (node (lf 12819062927) (lf 14227767301) (lf 12819062927) (lf 12819062927)) (node (lf 12416639145) (lf 9371927874227233570870) (lf 12416639145) (lf 12416639145)) (node (lf 53332690018337) (lf 6789077436038792790028) (lf 53332690018337) (lf 53332690018337)) (node (lf 14020088513050675347516) (lf 8560172043696106668064) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 127005875314855) (lf 1144031962022789206) (lf 127005875314855) (lf 127005875314855)) (node (lf 14161600707) (lf 131956831289446) (lf 14161600707) (lf 14161600707)) (node (lf 15638257893) (lf 1153012773601722382) (lf 15638257893) (lf 15638257893)) (node (lf 3277089) (lf 1153030368069730352) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1335431) (lf 3375413) (lf 1153040264479834172) (lf 1335431)) (node (lf 7046897705) (lf 1144039658604183652) (lf 7046897705) (lf 7046897705)) (node (lf 117661100425350) (lf 1144040757645852750) (lf 117661100425350) (lf 117661100425350)) (node (lf 1958125) (lf 8560226076996030562318) (lf 1958125) (lf 1958125))) (node (node (lf 1417357) (lf 3457387) (lf 1417357) (lf 1417357)) (node (lf 26941189316623) (lf 8486313017503677579310) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430150867) (lf 15235481688) (lf 14430150867) (lf 14430150867)) (node (lf 132507191877809) (lf 104465953177656) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14564139161) (lf 1144009971924451374) (lf 14564139161) (lf 14564139161)) (node (lf 11363716799950764785700) (lf 138550545711156) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 6376087579) (lf 1130525564877914172) (lf 6376087579) (lf 6376087579)) (node (lf 8523800631) (lf 1153025968278323222) (lf 8523800631) (lf 8523800631))) (node (node (lf 1319065) (lf 16107217008) (lf 1319065) (lf 1319065)) (node (lf 9224227824150620029082) (lf 9298113878533520130106) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9445746397715736690848) (lf 8560117989505461846028) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 9445881521099734106302) (lf 8191147092427720228900) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 122887) (lf 3506491) (lf 7969930297422576746566) (lf 122887)) (node (lf 3959775267) (lf 98967589650476) (lf 3959775267) (lf 3959775267)) (node (lf 6107553867) (lf 9371927891819419615318) (lf 6107553867) (lf 6107553867)) (node (lf 7584194661) (lf 118757322850326) (lf 7584194661) (lf 7584194661))) (node (node (lf 5435957261) (lf 3449251) (lf 5435957261) (lf 5435957261)) (node (lf 105015105872015) (lf 123156980039726) (lf 105015105872015) (lf 105015105872015)) (node (lf 118761551708356) (lf 1044959918186889238) (lf 118761551708356) (lf 118761551708356)) (node (lf 974965) (lf 122058542137406) (lf 974965) (lf 974965))) (node (node (lf 12550627475) (lf 837769595174993974) (lf 12550627475) (lf 12550627475)) (node (lf 93696104730988573316399126) (lf 9298167918430513791028) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 191323345518676) (lf 1044959922079203408) (lf 191323345518676) (lf 191323345518676)) (node (lf 17249001657) (lf 7231862355198526914592) (lf 17249001657) (lf 17249001657))) (node (node (lf 1351717) (lf 123154362794062) (lf 1351717) (lf 1351717)) (node (lf 139100905971885) (lf 123159530176596) (lf 139100905971885) (lf 139100905971885)) (node (lf 107598678076771388835266596) (lf 96766553096206) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3514795) (lf 6936768496512700645414) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1187973) (lf 3342673) (lf 1153043564893814872) (lf 1187973)) (node (lf 26941055082509) (lf 139649520484396) (lf 26941055082509) (lf 26941055082509)) (node (lf 129756332376204) (lf 9372081016405773746266) (lf 129756332376204) (lf 129756332376204)) (node (lf 1957999) (lf 108862389141536) (lf 1957999) (lf 1957999))) (node (node (lf 1812127763) (lf 1105925) (lf 1812127763) (lf 1812127763)) (node (lf 11216124826914660876304) (lf 9298113871936450363438) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 122610110882003) (lf 140752723378208) (lf 122610110882003) (lf 122610110882003)) (node (lf 2007219) (lf 127557845188696) (lf 2007219) (lf 2007219))) (node (node (lf 10805797007) (lf 954865384510095418) (lf 10805797007) (lf 10805797007)) (node (lf 9076653868811560468630) (lf 131953610063926) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 140202833862871) (lf 90169349013516) (lf 140202833862871) (lf 140202833862871)) (node (lf 1108019664322756792) (lf 7674674284960909033504) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 8412526037914533249156) (lf 1080980467862077524) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819292335) (lf 131956025983066) (lf 12819292335) (lf 12819292335)) (node (lf 9076870068535266394278) (lf 6789122473134578204686) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162391) (lf 7674674293757002055728) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11476787339) (lf 3375457) (lf 11476787339) (lf 11476787339)) (node (lf 103915728511117) (lf 8265123224305089069100) (lf 103915728511117) (lf 103915728511117)) (node (lf 62128917192777) (lf 140752723230734) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114718383) (lf 104464745218086) (lf 17114718383) (lf 17114718383))) (node (node (lf 14429642899) (lf 1135001673158066220) (lf 14429642899) (lf 14429642899)) (node (lf 3557187619) (lf 7896026217641687826484) (lf 3557187619) (lf 3557187619)) (node (lf 9076798001593970114710) (lf 1022424878693253158) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852564565) (lf 7305658333195195957270) (lf 7852564565) (lf 7852564565))) (node (node (lf 14966513807) (lf 14362386518) (lf 14966513807) (lf 14966513807)) (node (lf 833265998702641304) (lf 9298185933928534933558) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6510223393) (lf 6493974566855176880140) (lf 6510223393) (lf 6510223393)) (node (lf 9445872513900345131196) (lf 7969930276531855818784) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 127005875364007) (lf 1035947770123173978) (lf 127005875364007) (lf 127005875364007)) (node (lf 55531042054213) (lf 139654083887216) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175145189) (lf 7231916388498450808846) (lf 16175145189) (lf 16175145189)) (node (lf 3211559) (lf 1153035865627951152) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 155659) (lf 3391789) (lf 8191246182614638837816) (lf 155659)) (node (lf 8486322024707295297670) (lf 1144034161180262490) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125908377182403) (lf 1026938369496236110) (lf 125908377182403) (lf 125908377182403)) (node (lf 893027) (lf 8560117990604973473806) (lf 893027) (lf 893027))) (node (node (lf 1155085) (lf 3424613) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 9298167914032467279916) (lf 130303739076749) (lf 130303739076749)) (node (lf 16175079633) (lf 15235055652) (lf 16175079633) (lf 16175079633)) (node (lf 62129454063665) (lf 101166881374256) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2214797335) (lf 11678031918) (lf 2214797335) (lf 2214797335)) (node (lf 12148170899) (lf 9371765743541136310324) (lf 12148170899) (lf 12148170899)) (node (lf 12691792317210304249880) (lf 1022424879364341808) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2007253) (lf 8560081966206000955414) (lf 2007253) (lf 2007253))) (node (node (lf 999903581619568790) (lf 15033171973) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 32439015923739) (lf 116560715481146) (lf 32439015923739) (lf 32439015923739)) (node (lf 141302345490641) (lf 7969714092754625363980) (lf 141302345490641) (lf 141302345490641)) (node (lf 14093884496544902529118) (lf 8560262115688654241824) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1335443) (lf 3424567) (lf 1153035866567475262) (lf 1335443)) (node (lf 11879653541) (lf 1144040758250029158) (lf 11879653541) (lf 11879653541)) (node (lf 4899528773) (lf 9298122900026426048596) (lf 4899528773) (lf 4899528773)) (node (lf 1958115) (lf 1153043559927758862) (lf 1958115) (lf 1958115))) (node (node (lf 96216999387275) (lf 3441009) (lf 96216999387275) (lf 96216999387275)) (node (lf 91277957943849737030778894) (lf 8264961095818015064110) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14430134467) (lf 2097379) (lf 14430134467) (lf 14430134467)) (node (lf 132507057660081) (lf 127555697705016) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1270046982567772170) (lf 98965106835508) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 9002857885867424759972) (lf 7896161325630509187124) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610245001371) (lf 140750239850558) (lf 122610245001371) (lf 122610245001371)) (node (lf 2023655) (lf 8560226081394077073430) (lf 2023655) (lf 2023655))) (node (node (lf 15100813465) (lf 16912539772) (lf 15100813465) (lf 15100813465)) (node (lf 33539064504365) (lf 14227767374) (lf 33539064504365) (lf 33539064504365)) (node (lf 811075) (lf 7305793435686459179020) (lf 811075) (lf 811075)) (node (lf 17249067233) (lf 7010609514903689986084) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1237127) (lf 3195205) (lf 8560262136579375169606) (lf 1237127)) (node (lf 11611234443) (lf 8855274919476792344620) (lf 11611234443) (lf 11611234443)) (node (lf 14698504331) (lf 9298194958719975735382) (lf 14698504331) (lf 14698504331)) (node (lf 8389500973) (lf 96767358402586) (lf 8389500973) (lf 8389500973))) (node (node (lf 10805715087) (lf 3416479) (lf 10805715087) (lf 10805715087)) (node (lf 8781442908838841073806) (lf 139649654702126) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1761367) (lf 1022413883174158368) (lf 1761367) (lf 1761367)) (node (lf 974947) (lf 127556503011396) (lf 974947) (lf 974947))) (node (node (lf 10805797005) (lf 963870384741597238) (lf 10805797005) (lf 10805797005)) (node (lf 135802505339063) (lf 9372080995515052818484) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332690001999) (lf 140752723837016) (lf 53332690001999) (lf 53332690001999)) (node (lf 17248985305) (lf 7969741125347505913888) (lf 17248985305) (lf 17248985305))) (node (node (lf 99517145063587) (lf 139646903238734) (lf 99517145063587) (lf 99517145063587)) (node (lf 34638576148527) (lf 139652204838996) (lf 34638576148527) (lf 34638576148527)) (node (lf 9003074085041039229092) (lf 122055320911886) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260681) (lf 7010609516003201613862) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1384601) (lf 3178841) (lf 1384601) (lf 1384601)) (node (lf 90673421238059478307651596) (lf 8043735273822407524396) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535523106831) (lf 9372081023002843512934) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735143) (lf 17181179936) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013756563) (lf 11543814188) (lf 12013756563) (lf 12013756563)) (node (lf 132503030849681) (lf 9298140893534214635566) (lf 132503030849681) (lf 132503030849681)) (node (lf 122610110881943) (lf 1022421580024102948) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056419) (lf 6051252714582900473878) (lf 2056419) (lf 2056419))) (node (node (lf 14966595735) (lf 1026922978548154426) (lf 14966595735) (lf 14966595735)) (node (lf 1405154423445291048) (lf 1135007169977630774) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 17114587355) (lf 108861046964236) (lf 17114587355) (lf 17114587355)) (node (lf 1007707) (lf 7674701306558673305632) (lf 1007707) (lf 1007707))) (node (node (lf 88858040197222780681601030) (lf 1008923973201428566) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1597507) (lf 131956428636256) (lf 1597507) (lf 1597507)) (node (lf 57731273498697) (lf 6493992582353198022670) (lf 57731273498697) (lf 57731273498697)) (node (lf 3326231) (lf 8560136023695180660784) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408175) (lf 7305766440476973973564) (lf 77978150488493595035746308)) (node (lf 3825541159) (lf 1080987064931844192) (lf 3825541159) (lf 3825541159)) (node (lf 47834058006599) (lf 1080983764853276750) (lf 47834058006599) (lf 47834058006599)) (node (lf 909411) (lf 1153025967741452302) (lf 909411) (lf 909411))) (node (node (lf 9731940491) (lf 3408231) (lf 9731940491) (lf 9731940491)) (node (lf 8707655931444491223180) (lf 9372080991117006307372) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728595) (lf 12617277500) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510795824) (lf 108863462883376) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5972959257) (lf 963865986829303854) (lf 5972959257) (lf 5972959257)) (node (lf 12550824099) (lf 116560312827956) (lf 12550824099) (lf 12550824099)) (node (lf 14564384921) (lf 140754334122032) (lf 14564384921) (lf 14564384921)) (node (lf 16980549813) (lf 7969822184643240591382) (lf 16980549813) (lf 16980549813))) (node (node (lf 1318945) (lf 15301640197) (lf 1318945) (lf 1318945)) (node (lf 94905178115550791936065562) (lf 125356808634426) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123709622460577) (lf 7231862344203410636812) (lf 123709622460577) (lf 123709622460577)) (node (lf 115457101795695841518534718) (lf 6494001601647080685604) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 106501) (lf 3227961) (lf 1153049060707205182) (lf 106501)) (node (lf 15637815465) (lf 1144052852877934716) (lf 15637815465) (lf 15637815465)) (node (lf 5436416069) (lf 8486511196778003169364) (lf 5436416069) (lf 5436416069)) (node (lf 1859787) (lf 91269531746326) (lf 1859787) (lf 1859787))) (node (node (lf 1187857) (lf 3539313) (lf 1187857) (lf 1187857)) (node (lf 105015240155303) (lf 8264979110216524578862) (lf 105015240155303) (lf 105015240155303)) (node (lf 8043744303020015894674) (lf 1022407285433204758) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 141303419117745) (lf 114361826410556) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1532059) (lf 981883683873701940) (lf 1532059) (lf 1532059)) (node (lf 1098981675520925860) (lf 8043744285419708792884) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1126021967331803290) (lf 1022431477910601798) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 17114783959) (lf 7010555466210603302938) (lf 17114783959) (lf 17114783959))) (node (node (lf 11208532131) (lf 17046757502) (lf 11208532131) (lf 11208532131)) (node (lf 103916399665325) (lf 15301640270) (lf 103916399665325) (lf 103916399665325)) (node (lf 1859779) (lf 7969930265536739541004) (lf 1859779) (lf 1859779)) (node (lf 17248952545) (lf 1153025969217847332) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 204817) (lf 3342663) (lf 1153049061244076102) (lf 204817)) (node (lf 12550758563) (lf 117659287601196) (lf 12550758563) (lf 12550758563)) (node (lf 15906513093) (lf 8855446081551400173658) (lf 15906513093) (lf 15906513093)) (node (lf 16175177901) (lf 90170691190816) (lf 16175177901) (lf 16175177901))) (node (node (lf 11879456909) (lf 3359103) (lf 11879456909) (lf 11879456909)) (node (lf 1450033) (lf 1080959575597367342) (lf 1450033) (lf 1450033)) (node (lf 52232775720983) (lf 1022424878290599968) (lf 52232775720983) (lf 52232775720983)) (node (lf 811059) (lf 122059079008326) (lf 811059) (lf 811059))) (node (node (lf 103364831690892) (lf 1008906381149601846) (lf 103364831690892) (lf 103364831690892)) (node (lf 100617327796375) (lf 12214452278) (lf 100617327796375) (lf 100617327796375)) (node (lf 69825364451415) (lf 78074720927756) (lf 69825364451415) (lf 69825364451415)) (node (lf 17248887001) (lf 7231916398394055458848) (lf 17248887001) (lf 17248887001))) (node (node (lf 125906229436579) (lf 981901276059746388) (lf 125906229436579) (lf 125906229436579)) (node (lf 1432213954964701230) (lf 126458199326806) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 57731273252903) (lf 6493929531958414721038) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195149) (lf 1153030367398641702) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1812045835) (lf 3359067) (lf 1812045835) (lf 1812045835)) (node (lf 103915728511147) (lf 9298113870836938735660) (lf 103915728511147) (lf 103915728511147)) (node (lf 100949364644900102929465414) (lf 1022405085738827788) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523735087) (lf 107763145932836) (lf 8523735087) (lf 8523735087))) (node (node (lf 47832447000599) (lf 954857687928700972) (lf 47832447000599) (lf 47832447000599)) (node (lf 1080961229026328744) (lf 9371954891426951331886) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 122609976631495) (lf 1022435873675477028) (lf 122609976631495) (lf 122609976631495)) (node (lf 1859763) (lf 7305631311597431685142) (lf 1859763) (lf 1859763))) (node (node (lf 10403111055) (lf 638981) (lf 10403111055) (lf 10403111055)) (node (lf 101717107974313) (lf 8486466144289054965814) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510338137) (lf 127552744914956) (lf 6510338137) (lf 6510338137)) (node (lf 2056411) (lf 7305793446681575456800) (lf 2056411) (lf 2056411))) (node (node (lf 100616656707747) (lf 1080981567373705302) (lf 100616656707747) (lf 100616656707747)) (node (lf 13624713411) (lf 131956697071716) (lf 13624713411) (lf 13624713411)) (node (lf 62129454227497) (lf 6936723447322287325198) (lf 62129454227497) (lf 62129454227497)) (node (lf 3178785) (lf 7674737344151785357360) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1597573) (lf 3244337) (lf 8560145037491505184828) (lf 1597573)) (node (lf 7046766629) (lf 1144037459715145824) (lf 7046766629) (lf 7046766629)) (node (lf 98530627489893313900199942) (lf 1144037459110920270) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1007659) (lf 1153030365788028942) (lf 1007659) (lf 1007659))) (node (node (lf 11611021453) (lf 3359083) (lf 11611021453) (lf 11611021453)) (node (lf 1433647) (lf 8043591159733843034158) (lf 1433647) (lf 1433647)) (node (lf 5839151123) (lf 15235334214) (lf 5839151123) (lf 5839151123)) (node (lf 132507192074449) (lf 127555160834096) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14563877015) (lf 1035923580867362862) (lf 14563877015) (lf 14563877015)) (node (lf 33538930286629) (lf 125356405981236) (lf 33538930286629) (lf 33538930286629)) (node (lf 15101272217) (lf 1022425979412856888) (lf 15101272217) (lf 15101272217)) (node (lf 2023543) (lf 7305766419586253045782) (lf 2023543) (lf 2023543))) (node (node (lf 158336117121040) (lf 15436128358) (lf 158336117121040) (lf 158336117121040)) (node (lf 105016045559963) (lf 139650460008506) (lf 105016045559963) (lf 105016045559963)) (node (lf 1013431976446263456) (lf 8191147079233580695564) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 141304358887615) (lf 1153012775078117412) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1351813) (lf 3391803) (lf 8560226106682844512324) (lf 1351813)) (node (lf 3154485291) (lf 8486285994806401679404) (lf 3154485291) (lf 3154485291)) (node (lf 7047094345) (lf 8412697199984778100822) (lf 7047094345) (lf 7047094345)) (node (lf 1663147) (lf 107762206408726) (lf 1663147) (lf 1663147))) (node (node (lf 5435957263) (lf 3473779) (lf 5435957263) (lf 5435957263)) (node (lf 131403519221903) (lf 116559910174766) (lf 131403519221903) (lf 131403519221903)) (node (lf 119311307530437) (lf 1022425977131155478) (lf 119311307530437) (lf 119311307530437)) (node (lf 9445818464107209818288) (lf 17181409340) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12550627467) (lf 1080962875541815348) (lf 12550627467) (lf 12550627467)) (node (lf 31339772698647) (lf 8265123228703135580212) (lf 31339772698647) (lf 31339772698647)) (node (lf 8389402715) (lf 140752723689542) (lf 8389402715) (lf 8389402715)) (node (lf 16577650871) (lf 8560226083593100328986) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013854883) (lf 119855693643854) (lf 12013854883) (lf 12013854883)) (node (lf 139100906021037) (lf 17046683726) (lf 139100906021037) (lf 139100906021037)) (node (lf 107598678076773038304280644) (lf 82472901722126) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260675) (lf 1153040262869221412) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1187975) (lf 3490127) (lf 8560289163674697580624) (lf 1187975)) (node (lf 33538393350187) (lf 126455380754476) (lf 33538393350187) (lf 33538393350187)) (node (lf 129756332376260) (lf 9371972930014716657754) (lf 129756332376260) (lf 129756332376260)) (node (lf 2072813) (lf 103364830920736) (lf 2072813) (lf 2072813))) (node (node (lf 14027202705) (lf 3473791) (lf 14027202705) (lf 14027202705)) (node (lf 62125695672337) (lf 8265096203806836424750) (lf 62125695672337) (lf 62125695672337)) (node (lf 103367511432038939215151174) (lf 1022439171941974048) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056437) (lf 122059750096976) (lf 2056437) (lf 2056437))) (node (node (lf 12617728140) (lf 12483338298) (lf 12617728140) (lf 12617728140)) (node (lf 9076653869361651925142) (lf 123157516910646) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123710025195735) (lf 1152999579327774732) (lf 123710025195735) (lf 123710025195735)) (node (lf 1153056760913527000) (lf 8191147090228696973344) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 125906229502117) (lf 1035944471454072916) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819325103) (lf 123159932829786) (lf 12819325103) (lf 12819325103)) (node (lf 128108608413863) (lf 6493947546356924235790) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244303) (lf 1153040263003439142) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11476770955) (lf 3244381) (lf 11476770955) (lf 11476770955)) (node (lf 103915460059277) (lf 8486466138791496826924) (lf 103915460059277) (lf 103915460059277)) (node (lf 62127843434569) (lf 15234875406) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175194287) (lf 17181212708) (lf 16175194287) (lf 16175194287))) (node (node (lf 12282175639) (lf 1026915281966759980) (lf 12282175639) (lf 12282175639)) (node (lf 1466419) (lf 100067638165556) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571222) (lf 1022418281623388198) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389566565) (lf 6789140491931134230550) (lf 8389566565) (lf 8389566565))) (node (node (lf 14966546575) (lf 14228168788) (lf 14966546575) (lf 14966546575)) (node (lf 12416639129) (lf 8412724203990356328502) (lf 12416639129) (lf 12416639129)) (node (lf 53332689952801) (lf 7010438364923710062604) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304224719037) (lf 7674737335355692335136) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 100617059360931) (lf 1144031962157006934) (lf 100617059360931) (lf 100617059360931)) (node (lf 14161633475) (lf 138553901154406) (lf 14161633475) (lf 14161633475)) (node (lf 16175145191) (lf 6789194530728616263694) (lf 16175145191) (lf 16175145191)) (node (lf 3326241) (lf 7969930285327948841008) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 1597575) (lf 3424565) (lf 1153043563014766652) (lf 1597575)) (node (lf 11342766245) (lf 1144039658738401380) (lf 11342766245) (lf 11342766245)) (node (lf 126457193447558) (lf 1135039055815114830) (lf 126457193447558) (lf 126457193447558)) (node (lf 1941731) (lf 1153035863346249742) (lf 1941731) (lf 1941731))) (node (node (lf 1171471) (lf 3539307) (lf 1171471) (lf 1171471)) (node (lf 34637904994319) (lf 8855247898978539700270) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698586323) (lf 15235530846) (lf 14698586323) (lf 14698586323)) (node (lf 141303419347177) (lf 107764488110136) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 972878685320454294) (lf 837768495663366196) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 103916265447603) (lf 139650057355316) (lf 103916265447603) (lf 103916265447603)) (node (lf 6107521051) (lf 1044959920737026108) (lf 6107521051) (lf 6107521051)) (node (lf 7986798679) (lf 7674737329858134196246) (lf 7986798679) (lf 7986798679))) (node (node (lf 1319057) (lf 16107233392) (lf 1319057) (lf 1319057)) (node (lf 9224227824150619963546) (lf 9298122885732774887482) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1153045214162190496) (lf 1153022669072302092) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 9445881521099733975230) (lf 8560081973902582349860) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 188423) (lf 3522875) (lf 8191291226307494019142) (lf 188423)) (node (lf 3959775243) (lf 8855247897879028072492) (lf 3959775243) (lf 3959775243)) (node (lf 1663171) (lf 8412724221582542372950) (lf 1663171) (lf 1663171)) (node (lf 8389533805) (lf 122055857782806) (lf 8389533805) (lf 8389533805))) (node (node (lf 3288604689) (lf 3187075) (lf 3288604689) (lf 3288604689)) (node (lf 131403384938639) (lf 125356003328046) (lf 131403384938639) (lf 131403384938639)) (node (lf 134154915848402) (lf 1022420479841370138) (lf 134154915848402) (lf 134154915848402)) (node (lf 958563) (lf 127556100358206) (lf 958563) (lf 958563))) (node (node (lf 14698111123) (lf 12214902838) (lf 14698111123) (lf 14698111123)) (node (lf 105015777091763) (lf 9371954894725486215220) (lf 105015777091763) (lf 105015777091763)) (node (lf 1826911) (lf 140751447810128) (lf 1826911) (lf 1826911)) (node (lf 16577798361) (lf 8191093047033168429088) (lf 16577798361) (lf 16577798361))) (node (node (lf 55528894275619) (lf 125353251864654) (lf 55528894275619) (lf 55528894275619)) (node (lf 16980091061) (lf 125358553464916) (lf 16980091061) (lf 16980091061)) (node (lf 128108474179749) (lf 101164599672846) (lf 128108474179749) (lf 128108474179749)) (node (lf 3383707) (lf 8560081975002093977638) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1253509) (lf 3408215) (lf 1153049062854688862) (lf 1253509)) (node (lf 33538393350157) (lf 954857684640317484) (lf 33538393350157) (lf 33538393350157)) (node (lf 129755929673868) (lf 9371972933313251541088) (lf 129755929673868) (lf 129755929673868)) (node (lf 7584211047) (lf 114359947362336) (lf 7584211047) (lf 7584211047))) (node (node (lf 5570256915) (lf 783720902088310828) (lf 5570256915) (lf 5570256915)) (node (lf 97318524526761) (lf 9371900848231422787630) (lf 97318524526761) (lf 97318524526761)) (node (lf 119311441748167) (lf 1022408385884373028) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056439) (lf 17181638744) (lf 2056439) (lf 2056439))) (node (node (lf 12819112091) (lf 981886982274367546) (lf 12819112091) (lf 12819112091)) (node (lf 1515577) (lf 138550679928886) (lf 1515577) (lf 1515577)) (node (lf 15101321431) (lf 96766418878476) (lf 15101321431) (lf 15101321431)) (node (lf 1153056760108089528) (lf 7969822190140798730272) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 8412526040113556504708) (lf 1135023663256404052) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 140200551833775) (lf 138553095848026) (lf 140200551833775) (lf 140200551833775)) (node (lf 9076843046387410583718) (lf 7674566188674247294990) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3211543) (lf 8560118009296671146032) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13624270987) (lf 3490145) (lf 13624270987) (lf 13624270987)) (node (lf 130304812916909) (lf 8486484153190006341676) (lf 130304812916909) (lf 130304812916909)) (node (lf 62128917192721) (lf 15234940950) (lf 62128917192721) (lf 62128917192721)) (node (lf 1144046262788341934) (lf 114360350015526) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 118209782145171) (lf 1144008872278605868) (lf 118209782145171) (lf 118209782145171)) (node (lf 3959873587) (lf 8043600170231632674868) (lf 3959873587) (lf 3959873587)) (node (lf 1777753) (lf 1022425978204897318) (lf 1777753) (lf 1777753)) (node (lf 7852564533) (lf 7674593214670058078230) (lf 7852564533) (lf 7852564533))) (node (node (lf 14966841495) (lf 14362402902) (lf 14966841495) (lf 14966841495)) (node (lf 1531963) (lf 9298194941127789690934) (lf 1531963) (lf 1531963)) (node (lf 53332287299617) (lf 6789122472035066576908) (lf 53332287299617) (lf 53332287299617)) (node (lf 1153060609606975676) (lf 8191291205416773091360) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 6715398561535624495238) (lf 1080983766396960858) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 11953868501719538221060) (lf 139654889193596) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15638241449) (lf 7674638246268285353998) (lf 15638241449) (lf 15638241449)) (node (lf 3227943) (lf 1153043562209460272) (lf 3227943) (lf 3227943)))))))
set_option maxRecDepth 524288 in
private def p35496 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x477460b854d1885304e61e8547182530162a4854b180947865f591df97ae47762a78bcaa3b72f5c872c5391779205e41788168f9f43943e74413882643b28eccbff07962b128ebd1cb17fd2e0e38c87211705209e45e8826a3ab122c35b51d38dfe474645e88b5916a1b4a434c8bb10d1473e3f787d3917e1f4a8e6c8bb0fe5472e5ca83c916bd440e38f84d7220617428e4c8c10f9d471e08d91c581a601a28e1c53513c123861d583a911c130de06a8068980f151461b4a0b8a9e15446034a099412282c03447f98ff21f0a8e0c5070f8f014c3e3886aa37f18cc22e485b90d222ec42d51bd85d601a28ddc039006a116a8dcc03900d1287e02282cc943b287450f8068a36f032c03451b5823a01a28d9c23907560e328d8c2e3235f19dc164506f8ed641ba262c4a507ea107225ec4bd0db613128d6d18b0a6218e425684ab048e46ae121802ca35304bc83bc3b520ed469e188830f226145063b6867d228146963b6872d0cf21e728d1c769079221fa430c8bd10c1468624f852aa33f220442b503ba07616d47dc519d8cc2153c38d9074a3370474116919981ae01a241fc845107d465e41491959156224a87ec769079243f2467c8cf106a1e263b287890d960e228c9d09f1185464634582cf058944162d29104a31f09846c9518d8e32199c3c3518b8c5e1bb42985189882a17428c3c6dd061e12ec8c2c4030059460e220849f0a6144d63b89069074241ac187831122691fa645f87e8a3031fd48bfc7c700a541a63b88637049e0944834517d8fe620be45d882e90db21b4419c87b1065136624a84d8a2f703dc03451798c9a1ac28bbc6610f0d45d644e861aa2e719d43cd51718cee0b128b7c72f0f3544ce3b886f1061e0c448998532918b1dc4462852ca2db1dc409d852f0a5a18dc462c6f107451ee63dc88c4a2d70c2488747bf8f7e230c3ba5169849618e28b3d1310c7145962048456a2c704bc8a951618dba1bc425f515d8cb645728afc245076a457604e829090df2344437478d8eca1e328adc70d0efd4566336878ca11b1dc4846487f8e3a1e2a3dec7bd10fd455e330871d0f0d455628084d8a2a71dc418483d30739454625084a30059453e3b883db0f410bc611782ec85df0bc403282eea29b1dc40a29128a2971cdc080835c89f7228c34744f589f61b8c27a51498cde1d9438e83cd0f11451e40791458eca1c6433387888bab16942ea51438a12165a8a0c3d90f3944fe1ef879ca27b089410f85c6a27716b42d88200a0eb41d43c348978f7e225c30d459d8abe167289cc61b1186234444b48758f7a21d288ec771223944de4638870a26b111c899c445005944c6221843f005944be3c3909ba13621c21dbc3b70cb20a32896d10911a944ae2d785b1005944a625285650a65449e38d85530f0d44963bc8638a247231446388a4a24341c4451511f8cb6431288ec3b90f05446e33091198eca1e2288bc5ab0e1619442e351158ee243d2889c1b70612081a888c5ab0caa4312887c73702020d5a885c09d051d203e87988ce8f77169441b883b0f721eec407888f113a0a9c88585d4a21b1bc427e510b88d6186a408c811221322f44485107876a0e6a44cc8990c35441620a85d4a207224c4558862a203033c17950ff813a0a4a87ec2ff07110a6630686190d1e0a6423850fb84760bfc1c850f98922135a87bc4a50e6e159408084fc8f0f1d943c350f5825e0e8a879c8d11185204e4558812a1e307fc33d8202a1df01240ff867b215543b61b5805310621f1e45087c6a1d70c3437980e506ad43a61f6841ea1cf00dc10f81af03b90cbe1a2837c864b0c9436e832ea1cb23043f850e3894a14b2870c0b90321437e181839aa1bb0c041ab50658e6a419286dc6e50de213ca86cc4dd09ca1bca86bd0d71e9a08747ac50d78432086c7b050d581d212dc29284aea1a7434c7c384371ef9434e21c84351f0117662d685d90c7143460d781daa19f1c2419450c980964322866c221043e0a327b8cf711eea10bc7c050cb8ca619343014f6f9ede3de42138f749edf10b42198f6ea1930fcc20e50c7836a094a7b8c43708663dc2862c771048a18e2861c11d218301241118068a17f08641b24e578296395a85ec2410cb613c6220863889df13c427786f2a177012c03450b984fa0bd285bc5ad0eda1cb437950b58e120cb2859c149065942c6191837ca15f196c14650ad829a0cb23fcc8c10ff142a602490a8a157087c02481af040542a6101801500d1429e0248221040942960d085610b31181e303860d0da60e24851c8b5117a20e2850c0630a31050e248850109ad04fe09f81430059427e4688834a13b1d9417f871d072241fc3c4509b8f72234a84cc1010319419e8338532a12f1d941e5866f04761e3483f838ca0f3168c37f864520f1425608084f6a1270c0c1965091830e0acc0c2508f8b561712846c39d073e1b743128782a1171cdc37950898ede1104298487da0e221f2843c405005942162d584090b99420e37d8647075a1dd2840c7650f161e3435e86050ee941fe469907d918e20da83dc2fb071141e60e085bca0ef09141cf50758c36234c44cc8c7113141ce1f687050e0e102a838c8d1119d41be3868782a0db1ef446c506b8a621bc41d050698a62419e25584ad005941962d6867b03fa1782831c7310f414186031806705e9) (ReplayFast.packedGroup 6 0x1db43cd47a18eda1e82831c76d20c50816024820483b700dc0ed452f8ede14ba296c76f0a590e8e3b883a28a671dbc299452b8ede14aa298c76f0a6146863b791a08eff1dac3bf41bb8b6206ea1fcc5af07f102b602280ac8bc316b42f04103808e040a2e3c5ab0b8d172e2d585ca8bbf16b42ef45dd8b5a17722edc5ad0bb5076601b81d883c300dc0f041dd806e07720efc03703bd102e01c840a87371dc41cd439d8ee20e721cfc771073d0e863b883a0a1071d8c84145c98b5617222e6c5ab0b991e0e3b587828f031dac3c0477d8ed61df23bdc76b0ef5496e3b1925a98bb1d8c62e51838ede460a91ec0372479171632485c4a437193c90d518b8ede462a89dc049227541ce01c90728f671ecc007527180fe18e2937cbfb158a0b4452d4421884216bc1fa86f2a4db1bcc0759266a4d718c4128824f0de649a625384a90059499e318862f010a44aa932c35502fe0d62836c6670ba5215e8368856a4c7090406580d1058e4986855828e87e70fcc20f525f8db21b843ab525d808a012416352358b5a07f491a525b8ece1da45d052598e0a16ac2e387590452491a92bc7050bfa1d5a92ac64503820992929c30907a6452a62ec7670eca3172928c04b09e9493e2d8863103ba0a3a632c5a30b4a3192926c7070a2a1d6a623c7190e36311a925c55f2129383e707829d1f99490e1bb92428ec31ca4383850b0eb51d7e3af86d50ec1492608b81150eb5491e3ab8759023a0df2922c707093e1bca921c37500d149065fb841517a548fe395860106ea1d6291ec05b003a077291dc04700920d7291cc72b06ee03dc1ab47bf8ec61efa916d071110543d62d2866b0e4243d290ec6430dee450611d90a9879642a287ac1e50ba542a633788cf8ec6233a7e4c03911193e9636d84e10eb5204640882a291ff1bdc32187758ec61dd241ac5ad246901564d18763007217146548055243623fc4c8892311ce190c37b9213127e48dc4ab8239075620d47cb89ab0f7e43f27cbc725241120d617f921b11ce0eac11c80390b8a264437b86430ec60f1441a48ff80aa486c4d180390b8a00dc18a899111ce0eb40e088ff24393e46392914091ff01541258ca91f2223fc37290f491ff3e4402f831500c232a44d18055007217144c8921b11ce070447f837d127e092c02e80371f5e3e941998f9721ea42a436e85f70eb13e461eb805491ff092c18483d1074604ec4c18537106e2622449c821101722ac405488d8a2212f241bc0350072121c230405580aa18bc414c0350072117a3ddc1c111fd01564d180390b8a015400a803700c232a43dd922d0f0a22344c8890712ae248c2d1866f04760f2c90981ff127e0f9491a871d05fe265c0f28fc91f2216d42e9888f1126231c4558837105243f419d83a506be0c9291bc3b1212700dc3849092a45b26ac39291730ac2159c4c485371305223601b89230e1248823ddc0390b8a015400a8061111a07fc91a87bb245a1e140308055002a07fc1f2890712ae24fc4cb83cb03ca39f2916c991127e241c4cb81e500aa018400a81ff006e47fc47381c11f2d1eee65487bb13561c948b9816d24111eee02a8061002a22340ff9235134600e42e28ca9245a26ac3b1872524120f144c8890712ae24fc4cb89710c860ea411d907b0cd61c840f287baa0f708ec83d522d995226ac3929209006a48b41cb8150a46b17dc3939206a20f09bc31c488d807217144468990913b48cc0f182cf0545223639589a3062a01740308ca9113a0bb4919888d078600dc47383ad03823eb2446c05d00c20bb432185a30df60c2488389ab11ce0eb40e08907132e19bc11b8719246a0f1487a862d0d66178c2dc8883110e234445e888d1012174c14d8264a46b00dc1e98faea46717dc915c6730d65441e1ea9208913b268c32185a30e561d8c01a8039195248ac90489ab120e19bc8838957075208ec17d83cb071220ec455889d0c3643ce21d845e919f1dd487988cea46348c480b485591562152918c5b52019441e1848245220d48be2a78786a45b00d40ac522b93460f1432186fb0ec6241c8ff8957075208ec17d883587121efe3df8834a28f1d8c8a38774a453137c37952278c6e117a912c3130de5484e3849212a4471da411d83c7071147fe01a803723fd488618183b10659487e18c8889911222ac410521d87863eb290dc035006e0b8c120828ea433099444388bd1011485e31686b6a42b204c41d48b5917a123c45a50a3a1461b4a909c03706020dcc195521183823392907c20b1a0530f661e8052a41b0ab415983a2a417014c61e808ca3ff09148ff52098cea1e72903c6730bb948162b49172a4072804900c49f098517162d585c49123224445e88528b8b1c142fe85c4a3ff0ed414951fd8c66117a8fdc50b09e547e64558888a3ef2d8455183cb169147d633385d08f8b22ec3e280528ff321740c988430fed070e02987f9038547ce37b86430b460cac19481bd074a16e43ba91f1910e22f446451ef822a01a28f6c2af040147ae27184eb031547a68e391c50eb5219e43387dd917e1f728f3c51700d1471608c91c49167231c45986d28daf1b5c37484bea3cb479452283a9147947961d583ad1611478e0c991cda39a1f82487c29d09a2243a8eec4310a0d310e0298089187b47243e14c178fe6066a605cc170a82150c2a28c0a982f)) (q (ReplayFast.packedGroup 6 0x131c28c48798fb221e29acc00701154d5e19b81ad03d54d4e03693528fab47243ea535587da13f29a9c0a326a21f523f5c0dd025203cc3f087eaa6a34724045534f80de022409487e90f994d3637786e106b11e263b4934b112a20ec46b8788a6971b1c3679349a2324d1e83f8388a68b089c0ee53438e2a0ca4196822903b54d063958354a67f1dc43b58c4da3ca2c74617ca5b074e2e52614cbf7189a30bc29b8c28989b14ec29c8c4ca67b129427b4c2d892a12446164c4b8a92153c62551f1a3e216da365c6cb07114cee05a80b31ea539be06080b71bb5351601980311cdd34066988d010b9e351299cc6470df21dd2622c0eb005930fe13d81da980f31146038c3ea66f0acc06482eca6530c2499453358cde1e3a999c81f06354cc617c92e4a65f0c241ab52fb84964bea990c21722fd4c7e18483d5263e4c82996c39d073e1b94316879ca657018c179532987a24c9e12583a2a61b1cac986532583fa0d72991c37326214c8639883d50f394c7e31683a2a63b0c24379530d8e124c3298dc23507414c660e086ff0b714c5e30c8390a62b0ea445f53138cde1e32988c301219d231e398867d118d4c3e1858200a61b0dcc3ad530b86020dcc193530984820a42983c24105914c161208638a607070418c4a8b8c86191c54553018e4a4bfe2888756a5fb075c19652fb8762437a971c3b125c54be6181926b21bd4bde11382f288e710f43388472a5eb194c979c713211d4a7e382929ea5e31c943cf52ef80e600b2976c7270bc14bae17c86fb25c94ba60eb8324a5cf44b487a5197a32e0cea972c5a50e424742971c3030739461e3389186a5c31c5426052df84a20e7a96ec5e30bb94b6e3e588c2a30346040c851558922455296cc63705214b5e17f838aa5ab088c10252d38bc6171a968c715097d4b3e24e84bea59b1c5419452cb880612ea964c09d02b10b7640b82dca58f0c0c194527f876a49fa962c1d7258719542e652c18ca6102a95fc13b22694af622092a4a57704ec84452b984720bec1c752b78cb24ad61e08782a567196c04e8460a11b0ee484652b1813a117a957c24f255b09448a852ab823201a2954c4410a554a7e393929ea3e717d48f952a78e5a19e43cd52a58cb6027422e52a38e024742950c5e30ead4a7e2fa92958bb6177c30e867b227a4a540ff529d901e1dd294dc67b0bb54a660d981d8a52f032c1645295835e171a949c3ed08394616182918509854a463ba919307154a3e24e84baa51b093405382c8a5173dec2338de4a51308940ff484387fe210c02952878ca21c2c3bd52859166234a922c65124894a0e38191eca50308c4301527f848a0e8293ec3b1074149ee116837ca4f30b2416582490405206e40d87c2a4ef092c1cd51f38ca647ca93acf1d09a240aa931c49f249f102425d524b8e22423a922c70b211d4836204849d0a121c4425d51658ca64592905c67d240b1c943cd51f58ca61c448f9c409211d47b632b877aa38b089c0f051b38e061d628d6c22f0c0546763e1881b05b9214e429918990c2135a8c3c237112945d61f684248f6f043487647b38f661eda89fc311230d440e017920aa1ff1d8c8f950fb8ede46b286ac76523390a663388298a1730b8493150b18b56493a833c5a5220518263b790668c0f1824303509d8e3e4622835c77120d541ee1e4909ca0db16948364fa58e6e492a72bc6e31f4923463b79244918f1db489f48c18ee2483245fc76920f522f62d291f491771db490248b9809247b245bc22d238922c63b491b2865f045419748ab8cb643fa454c3c721f521fe3b2887e9143051c72b489f89ba4352442c2292161220606790b8871b1da41c645b78b4616da2e8c5a50ba10ffe01983fe811300bc044408b805e022a046c02f011903ce01f80f281eb00fc07a40f1807e03c2050c03d0141028e01e80a2814b00f405241e9808207a20f5c04103d5079e02081e6880300cc20044198086106220bc043082d1e2e3b2878a8ba716942e94807918e201a424c8c711091f2e46887ca801f228400748019142200240cc8a110311f6645087d8908b22ec42447ff91761ffa3f0c8bb0fc1208e4228822901b211440648659102219244ac8ab22e9221e45588a8903f22f440f484b917a221a421c84310952176421885c909f210c427487b90f6225240dc87b1035200e43d88028f6b23043da48479182211a3d9c8bf0f65210645f88408ff722fc3fd46d391721b4a44dc8b70da51f2e45886d28c37227c30d47c99136186a029c7cb00a51f0e3e480528f831f0c02947b78f82014a007c7b7001d1ed63da800ea4e706f42de487191a6231c4388520a2b31d948ac43898ed20e221c8c76907210e2e3b4838a871f1da41c7478f8eca1e3a290c7670a4116e62d185b88b77168c2dd45bd8b4616f21f9c04b07e53e5e3b68f96a4131db490452078b5a481a8afc65b22bd20de3268836898b012c26250778ee241da8d4c771235146c612091b0a2e71db48b9516f8eda45ba889c049222543be10f90eea1e30124878515b8ed6456a89ec5ab227943a602590e8876f09141db51278cda449a894c76f2251438e3b790e2a1bf1dc486f50d1843e43420ffc04903fd080602482008407012410142078092081a212c04b0849107e025841e883b012c20e44238096108a3cfc76d0f3d1e763b6879c8f37) (q (ReplayFast.packedGroup 6 0x21ac2824c238c92171a074c5b51845039e07480e68a3b01b428e50858ca64212a5ac6530b8d52ce13a8638a96301c4a3954af820e51f2a56c7f5032552ae2199180a94f00a4a5354a98e8e1cec9c942958afa064a145c28b0c4a0a52a53c4eb0839004e08d8012a94b046ca375389860e433a43cc5bf098515560ec940503b9006e9c481908027006c0098c368a3b02c404540a3816e11a42b8851d014621e42aa54a380de022a8f1c10723c603caa50c23100d1527e24f8530a93b042410e80f106d6526e41987e4a9330d24a4bc22306f95256058949388d24d4aa48c5fd0c921acaa47c19122fa0daa7cbc56b068f1e947cb433f868e0cfc379548d87ae50caa45c22b217552168e4884729095226398879ea90f127c296548587fe002c045548380864dcaa40c013003601a200cc1b306250046008801900d151fe0318065067e0c7c1be547d807e4602a3dc8b3111e1752a3cc04307d2210a03cc07700f218e2a3bc11709ce1462436c50710da0db29fdc21f27f551d63f98190a8e7119c05154238c9e508aa38c49d09f951be01a80cd00d151b615682b70c7150de26880f284d7083ca1b426384c618341355369a6d21f0aa35c041085a173c3e1880303d551a6032840b00560772a33c031021600fc21c9320a8cb127428587070981518e24694618c9a117a03ec07d055a02b2a2fc2b10402008c056545d80e20282a2dcc890b9e325aa2cc849111d515e5f185e517c9515603d912aa8a70dcc6a15451808e01249a6544f808a015c16682f2a89b2e34a25c3c916ad512602380e1288f04b48955439a8763232866d0cd04054ad632c86d9256950de19983649a7b50dc696842f1a79483ea1c920f19e151160878c9ca88700dc01a8292a88301bc044543f8b5616c49a2543d82d60b32a1dcc91062e321aa1cc2170422337a674c033006233a2a1bc437086634aaa1ac1ad038531e6020803d18f150ce03980aca86350c4685820d1a0550c610d821119e950be64b84d118fd50b608584cf10cf03cc43385028f9f02e403780890f9e064a9c4d3890fdd350e2d585b11a85333e2da8ccea857041c0795429808600fc65b519d817e4672a13c6e10dda16b42d7841f09f150962d585b104560772a11c2eb0d6d50862d585af23da102a858c05d00ca034406b90b0a83f507c662487b90f61f0aa0fc5cf19a150768e48088a8370ba411886b2a8331b8437785ad0b620d5c1ac83dd0401505e37086ef07c20d5a68ad3b10b6d338e67185b51a29505637086ef0b5a16c4033811d04020d626a1c22903b932ee6998d4309a232eaa09c17d059950462d585ad00ce180aa07c6ad26e150361e0940b8e161e0a3e3c7c70a05502630e86250591501e87393fb280b19548475403822e13ac081540187da102a3afc2250ebd4ffe1fa841c982f20bc60b53fd8446080a9fdc1af03b147b638691ec9f7b0a847de4a9b8df61bdc54d53f983ba439c11585dca7ef0c3c127839aa513178494485daa7eb1734115908e9fcb194c20285cc9f53196c1494da39b463ea412e8fe4a7e7033c06b845aa7e31cf43a486f28d4f1a9c34e8638a7df011c022818ca7db11042974609828a18241d151338de244ca304c637049e094430453eb892a14829f4c71d22314f9e11481e0a7cb19cc2fb86b08fdb1f643f646bba53a1e1a35cc6bb0c3a1ae284ec5a521391496378852520d20e8a9f1c8cb110e1a22899c533088e44ca917c71b245d4f863e28c16a7bf1cac98e53dd8bc61a229edd14d028a18dc1d153d988f210f4237531d8ee24c729ebc83f11b64462842c71121094f5611382ec902b02ec16c8089239220529e9d1190c260e229e8c7330bb50e1e30a83871165226e44a889aa79f15643cd53cd845607829e5c5f50eb94f2620a91270aa6235c42a846ea78f105483353c58eda1cc49e1c3010de54f0611c8388a77f15148c653bd8bc60b3c34553bb881217129dcc1af03fd4ab6378938f255a0e829dbc3fb08bd4ed620183f8a7671b9419353b190922292457c80d115d4ebe1838328a75b194c22b845f211e03442ff8068a7570a5414881cb048e00b29d4c49f25a14e9e2f285b6a74b1b8c3ae53a38e560dcc86e53a18df60ea43ba539fa2421e1a939c3fb24e54e7609d9182a7371024261539982764be6252908895031dc497c4a6fa2421a22534c3e10205299e5348a8114ce14dc5374a818a6a14ec5404a878c0201540344a6994d229f429c8a86a72f1d2c39f86f2a72b040c9c9c0e501c61bca976c61d0c56116a230d2ed0c051166230862308b11fe606087f909014e46182830b06f94e3e187824f074107a62e781e8a71b030460b538b8006022a9c4c7dd01e14e1e312863708b91a8608c80c723711a5e35086970c714e1638985cc8fcf213c3f353838cf21e829c0cff508da38129bfc0d109194cae033932aa6fb03c400681e6a6f70bcc116822f0ebd468622091a0a6f31b5437184bea6ef1874315845ca60b196c982534f8a3a4d3a9bac06509194dce21687c4a6e3035c246536f86024d02886c737020244348a5536d8e6a19ec0fe85dca6d71c3c3c144538896114c31c435b842a00c401f810922fd0d4e1ad86e506a54da64198368a6cf146438387270de54d9625b84b90de54d8e2df840a81cf039c3795361836607729afc82f06d94d7638285c6a6b7) (ReplayFast.packedGroup 6 0x10f444a40ff81fe12a407554cb8dc20c241e9952b028248eca6555cf8e6e49aaae6c12f25c5572e205845eab93427c36755c78c5e1bcaae2c7290e120c0c935927cab870f748c855c18776548aadfd4d30de556f637c87632b771244ab846cf8c2a1b3c1c4533d8a1a1ca499e55b981da078c1ae53bd83f24ef2adbc72b0e120dcc3ae55b5806a0542ad9c43727c156c628b850d020556be38293f4a74b1b6c9d2527d860649f2ad6c4370f8956ae0a2952aab530f5c1cf55a7860654a2ad2c09d05dd568e3388894ab43012402585e0ab3f18dc147559d83ce20043f1559b876a4afaaccc1af0401565e12481baab2b0ec495f5559827655628e7d1cf0325564e329908eab23194c2e4558f8cc61a2aab8c5a52ae1547e185951ea44b00a40159224ab1b0934124802cab1707dc9b7530b8e124c2a992c3dd264956261ee910eab0f02a406c5585877602749c3915ca2f706240c380a922f514b6098855b0a59560e25286f2ab0319a444b557f8abe04040c3557d805610149fa557b861a00b2abcc7350bbd4dae32b936aaaef22bc13153b1a7621a22abac55b2ae704c49f655718e3e474296ec83b1026221c151868b03c64b72ab5c09d2ada55aaab7c6790e5a17729c6c7c5271955b61dd81a7259155ae32d862d26ee3ea4a2181d12a1155a631186370525559e1fd8458aacb09240fc81baaac700dc01a828aaac319f41ef9062a5fb1c4c97e52fb87ae4bea278c64d09e1557e11682ecaabb072c149555b87b2092c1cf55598a5a14bc37886370741421e3899086aaaf0e8c31686370f421b8c2995555889a115431c532787b24c9aaa9c72909ed55463e58882aa9f18743158456aa9b0fec22b554b8bea552639385dca10f194c84790870b8d49de1e89276a1bf0f5c86f554780a6217424054b58e0a17d4a5a55458096106c01655438c5614caaa0d0d1058a0b34a9fc2272a6554f623a8458a64b1cd499253cd8cf607e40dd93cd0bb912be06b82f487ef0fdc25748c5918a18dc2974c498a9a3122a9dd13d040154e6097839eaa6f116422e8039226154d63b38493116554ce06482f4aa6304bca955087839e421a9fac5cd27ea0762a97c12f265154b68ca85d4aa570c241e983a2aa53092c1eb83a2a7671b549d95527a3f2221c2dc825b0d154ef633d82c5277a1772a92c5e30d15437e12590deaa4702740d08154aa4306f4a8d551f849207dc0dd551da0ca13148648530aa37190c37b85b8aa33156ca8bd517027e14b429784ad088e00b2a8bc4ab088a14aaa8ac441013a196c22f511f8882447aa89c12f060649fa939c487013a4e1c22c9273115554262448068902307944089508aa2308dc92a51918cf64db40fe85e32321227644e8834aa1f09043278638aa1b107483253458cb63ea49a28290919b0eb411b82d121064954406c80d11994a7694e9118a32f1c840f291972a11542e9d09193262954262f290f4aa0f0bec1d393c0a8f71694a3d486d822221b29d6c70527594d9e2d69366a27f1bc489f54fb8c7e53eaa3cc42728f151ae108946aa89f016ca27526b8ee249aa210c04b08414f5e38e93d683af0eec0eb54938172524a8f1c0dd23c5028e03880a2a90b02e4a4253c9820e064a30bc66d27910e1e30b8386a6971c4c9cd460f8c1e4d2aa7fc2ff29fd4a2633c9288a7d319849f44c37808e30daa58c0b7296151ce05b9472a86f042ca1b545f8192517aa0dc64f28354d4e05893528d4308c435041e9842207a2980c7a7260153d639694f4a9e7033ca7954ef822e53baa6fc22b29bd4dae1df936aa08b110c822548d818a5232a3bc58328ed42c630f90b0a81b1944a065415822e50529b7c37326dd4276334909c987f089c61f533b816e4cea737c0c31cdd47ce38291f2951718fc54552638e22498a836c71920d922f638c88bc91771cbc45d48b9844222e2454c7691151227e1f8889e910308b444055058f5a4a0a9dcc21f277101f6064807caa0700f46e55433818a50ca9c1c72d27054b1638992c4aa03195c83750ef835e43ba868c03721a14f5e1e493d721f953fe11c83c907114a263969288a9a70c1ca6954fda262469c09983a0a9f74a749f451ab813a16ac22090fb08be18e409a8139080a46aa984c2e326111e061e08780a9a31c94a684fe5833e067403441d78e26075c4558fe5048e090c0168307065953e6302860d269153de39a85e0a9eb15a49c151b5845a46d2a79c22704f60bd2a78c22703b153be2768102a9db52d420554eb8e22172aa74c6570f05539e39985dea9cb00fc08587c4a5e7076497981daa4e30324056807d24e1538e39385daa9c3143427a54df8b7e0772a6ec64f0d69536e01988450f8a001600283fea9b31874316828c903320643fa54d78e5213f2a6ac0cb0159466611791988107020c0408638a9a70c140164c37822630daa68c7a522e5533e33e83e30f39431693f90c5299b04dca65c13322551b1636d86e30eb50b2e2d785ad0dda1b8420f84f285870b2c31682c28c371b1c362861aa9930f4c97154c78bea4db2a05c6512815531646d878ca9871bec35d52c1a582117293bc30924ed53062d785ab08154e9e31e93a6a97f45dc43e85808c131bc42928608a97b18fc9d05045812a091c0424e219c4241442339044a97710542f29066a97314c40b0852aa96f159c3cf4505a2fe)))) (q (q (ReplayFast.packedGroup 6 0x5c6e1d288feae3315445c25717a0e24522b8ac551174d5c4e3229186a2fb04340cd917d06c95c46407878cacb30eacb2c570f87961e32adcc23711311b2e3c6878b0c261b2a26dd5b909b55c362b395d6ae1708ecad15173890e167a3d4c7a90ac245cab84c64f29b21ada918d2311f4d5c1e2a89158ae0b191444a486381da078c43184daa1471d9417f90a321f95c0e330878cae03179484e56b38e3a59629e7c67709e1072e32d956b0395156636d86d50ab25acc9e751698c9a45a2b7fc66d0aa21e1a3cfc3db0ac21e7a569c6630cca2b4ab7ec51129231c1c3ad487b8e0a21ea8cdc5fd0d7121ee33a8725233517c643d85f0a4af1ca43ae4a6f8cc229bc8bb519b8c9217f4a4892570d62466c3ac56fb81a60bd2b7cc4671e515bde2b394d0adeb192cb79c7ab2dbd5bc62a496ef8e3645dab76c13121115bae0989182a9130f84a4456e98a22167ab73c49f0a595b962f1931890af1c7423788570f0d5b8e24e850b09ed0aa611081b5055207faa1ac7250f414df610594348fc31f843ff937cadc301b405056df8e061deab6ec039008a03248da56db8e9a138437956d9835a51aab6bc0cf05e95b560979528ada71104af756d183ca2fe2ad4c24b025e56a28d3c64d2a521bbc8d39168ad9f04bc0a956cd825e49fa38ac3b10e2a4b1ab65c40909794f7644393dcad93221c41d56c7824205428adc3bf22b541be1df864b20dd5b1688b93fb0bb95b0e52e81c1163d5b061df940aad7f0ea458f541b85d2506aac0c7672b0145a63b89168a17b1dbc85e557d8ca655f2278c76f09e159b638d966cabdf20dcaf755fb8e5e57ea99ec5572679532e31894caa633191498c46a1808a1a82980c70726015aae1dc813b07421b74b55906aa30b1b748c256bd8342157cb3f521f874e191498c81c1243d5aee32686b2ad730f0432c906ead6f17cc8fa56b58ac2482ab59c62b0a551e0632c8780abc31cb4af056b18bc65aa2b57cbe10a724dac5ff470f877e1c3ab56c6512bb946aeab1876f23555aae3118782ad53198c23c86888fd701c43f556a796362a441688a3ca4470bfc91156a582620612b51c23b07115a865de854517755a7e311906ead3b0b8ca6e569b826214c2b4cc24303fd4c5e83e9137262d5a5e3889404a87b05b4a1e569588f21a3ab49c6610d11206640c8190ad23489c8ae48678216219a98bd3170a415a3e315845e8e1f1c3c3bf568d8ed208e43208894ad17152c8ac568982420612b43c3fb098528ee51d83bb15415a0eb418b1cad0b090433b82e3058921d624e850925a1184641f88db107a21d424a854f0f1e184429056838776296ab40c677058d59fe2848598acfb19b43308bb2acf72eb4b3cc545175559de2a98bc8ace308e4b3856758cda15443c7566d8cda154c3c7565b8cde59b2b2cc2ff079253e43ba96592cb559ce12082c6ace319849eb566f8c4618ac35947338e6619ec2ee566d8cda2b42b35c4870d7159a6243859a86770d7c19d5667881a11bab32c12d01560622b31c093025a0552389c6530e26423c20285c7039e421c93494d3025603f407556618126110c22e565f8ca644c4016840508ad597612282ecacb753e494e56599186184c84f90fca7a319ec9e8565788761f2219dc1e3067546aeb1491aaacab1984a7d54df8486537aaf7c64d2bdd594e17f9644aca312349bb564f8cc219b460a564d808e01140c15333a6662322a96c23927ad506e11494d92835065e46a878e832b01940549278801f003c3fa804f832a013c0cb4863aa5a218a9dec2492779592e08a8102ac93235425991d0ac8f4724046564584720eac99c919307114f6e1128204a26705142b2913327b5590e2b28bd6a137426c9174a818e1e0ecc54056418cc248bab1fc2fb06394d261e5866f04764d22b1ec7650b4a199c44d563b8cda2eb2b1cd09f110558de38783bf0ef958d633b876f0c9a57c2ad1c43d2b4558ce8e680f4a313462446a56318c5a0a42b17c47508e158b6327828eac5707dc1aa56298c5a4572854c3ab0472191c85456178e26585c195533987564ce296dc2fb25b64e82b13c63d1129517e110945eac4b1cdc25281010aca13daabdc30b2af5588e09892f8ac431cbc379561f86421bcab0ed07d0d9e2262b0dc3f309f90cb601b832cac3319bc94e561783aa073c100509987ba426230ac7650c2958561dc9162ac2719bc88c56118e6a481ab07c13b27d95836330863f253943761ee90dcac171dbc33b90bc8da71b7417b8783074a0e2230ac60f0da6474441f88d527a5183e30a860eac13062c0c3807b0159581e0a5845ca2d319dc8b454c9825e5322b02c06d01620222a87c6772a1d580e27b84f5094e107ab00c22105d956062d2843d2b0157fe3b6867d22d157f63b6867d217957ee2b4879eabf30f84398879cabef1cc41f09208aaaf159c1ed81452aad57d61dd95eaabe7159cab955f188825636844918b095612b4ac68638abdf00e401a805d28c646eaaf6c6af08b557ae171824122b9072e1dd8303048a431445581cb29f9418e1f090629fef15f47fb55e983061e640c255e7810e4edaaf2c3b924ed578eab4845eabc319e42ed55d58e5e19f4aea55df8ad21e82aeac5692ba9577601c80370b99576e1ed95ccabb30f6c8d455d78cfa57561f187a0aba7025c0ac55d180ae00b2254c5a50cd2) (ReplayFast.packedGroup 6 0x304a354cfd99be16d467e578ba99a0e8a908d4510dc21bbc17182e904fa44ecbca835491270eb4908431b8bc6187c361862706361ad436189af1356122c921431b935e26ac2d58bf317fe0dcc449864306e60d7c58f978b172e5afc9d088c9103e1bdc17d831a91270b3c1af97a9163e29741d6889329962e5abdcd4cd07415ede313861f0d62035c92148b98dc21bbc2d685b106ae22e49a64ccf999e330abdac16506b15e5637086310dde187c14797a505c60ba41ac979501f65e6abd2c6310c3e0a3c17182e92275174e38f85d2aea318bc30f975098b3318c29b8c58af4716c42d797a2adfb02fc8be4c1d8cbe198c60e4d0d8c3e1b643bd46c38d860dcc5fe96fd0d861bb467992b517fe34343a887531f4a5e7c2d697a51a6a45d4bd757a597aa16b45fc8415176d33ce58f8d432f3e16ac5f98a5d038233c43a88cf2adfb1b0c5fe85ab1a1a1ec495a837328a61d445f9979f14ba5bf458f57898c3e1b640a68782adfb07046784d0d8d862ff4bcf8d0d1a995abe0e08a5c9a1b16ac2d692808d871b8437796af0d865e241aa83592dfa0594bd28bea98eb33cc686825d18e95e9630f86d90ef62ffc66e85730a6e35245f0817323155bf630f96df0b5e16ac37096fd08165e94bd9c62f0c3e115abd2c6e10db21d6cb7e862f0dda160c2958bff2f4a2f1abd8c225227549b637086ed0dde1b9c36c816502be49b29e0c5ab0b5a2a2e03286028d875abc2d58a8b0b5a178c5fe862f0c3e2fcc5fc863d0cbe1b0c9e0884b114e1a2423a8456a7834ad452e85ab17e6187c36c878326324ac61df8b1e8d872ff42d58bf30c7a16b4b578a8b0f5a2fac95a8a5d0c3e1b643c183a50bc61b8437783fb0c0608941aa83c52562229c452884b20fa4c642db8b1f0d860ecc9e08b96a56316ac5f9863d2d522eda545c5ab2d5e1d3c2f186ef0b621b643d892b12e7e2ffc5458bf314ba1bdcbd783fb0b6e212c464908311fe2c7c1d28326af5f18bc376861f0db212ec5e384570b0e14acbd2c53917c14ac65ff8bfd2d5e5e942d5862f0c3e18fc5f992b10dee178c31885ab0c3e16b41fd85b70c06212c11588c92e360a32bd6c5ad0b5e107abd2c5ad0b5646b4b5757a3827e462abcfc5ab0b5a5e8c5f94d2d958e0b4452e43fd8b562fcc5e390ed07fa530469644139a16010c68c85ad021a02fc5fc841317a95abe37786d92f525e94b578cf12f3e29740e097ab86562c7abd4c5ab17e55e9e2a08c56af4b2ff42d697a38bca2fe2bd0c6871a195e76370862f0c3e1b643ac875d0f621634bce579f8dc218bc30f86d9256a1d643ae87b10b1a1444bced4c108ad5abe37086ef0b565abc873835901f616c42d596af03be00dca28912b012200dca2885ab2d5e1b8437790e706b20d54bcb979b82f6499abccc7590eba14343d857978dde1b84bae56af8dde1b64b578328af2b1b8437785ad0b620804bae57938dc21b64288875cad5f1b8436c96af0eb15e462d585b104f25e3e11381daaf1b189c31883dd2832058c16456af877e1b8436c875d0c5e1bb43d885850a2214acb578bc6af17189c31786ef0c3e4312449c2fb0dfe08e40e0925511260c62a2ac0e128a95e262d585ad044a180abc3c6250c5a1acaae7c251028254aa929cec11d320a7c6e54fb99f723ffc12e8db4a44f2aec1688a50a2d7489c1e9916b02020c2492982230e6e48ec097973d07465e1cae782510db61d3427c80ff2a895e1ea94973d040107ee01581fb083d5e163a690d8a44f04bc91357838afa15ec82a5227806a00e41e983090746189491357818a161d5a845d57b21155dfe3008068aefb387c2369042aef7416482684671c4d5de639784a52aad5dde1a98312aeeb19e439695a0aee717dca7155b98c8e56e2b17c09f2c5d529e5af83c71589522e01b948aa807529ca015557808e012c27e5543828a555c37286f12a855dc639588d0aedf13342688f2c92ef25dc4bc8068905318dc3128828aedb235440f82fb074e1bfcbb5c1c1063955c624a9570aed304349f042a38cd60a8abb3c6c711295d961d582392ec70f2cbb0c66f119d184638d8610aebf101c1fc575d86aa05c41ac43918a9e125430893170722234c309878ea20b1c7c88255bf8e121dbc31784472b7d571e3b795c70a655d6e248871b0c295d6638c878eaeaf541cbaad07f2cd94a8e24992a2ac4f168cb13575381920bcaba8c09308bd57263b487751196230cae4970aa273168c321913911fd5d3e30d9674ae9b16f442588c911fd4d1e8fc9318919f233cba686c3268d5d3688c86bd119d5d2e1d594feae930f249f45747877e0c9aba2c63f0ee94f4e38e93d2ae871b0c1c75215a1921782151c3c72446079490a82a2ae831c249dc81ff04460c9ab9fc22b03b55cf6187824f07453be612e8ef8ae77101422f5739880e130a882c66922094b4e3bc92d30d155cde38c86baae6b1c6c35d558380ea00b23dfc76f2b051b4636886c10c2618143df8388ae671c2401b832aae6304bc93e4c139816304aa9dc1af2a7542be12283af215d4df6020937ca2f319d48bc54f597a653d45fb572f8c9a115ab96c43d174d550eaa187a0ae575aa45d357298cb6442a458c3ab11625c9e8c988feae27168cb8953098c9e4c22b92c1b104a55c8e32684870882115ab90c63708ad5c7e06482b12c015c761e583cd1691)) (q (ReplayFast.packedGroup 6 0x151c20a853719fe34cc503891d230605e41664ce199c23532674c753198f00444a9c6ed0db212fca6040118022254c1918d4292a716ac5f9895301fe338c67e85ad2f5a331c2e78bf899c716b42d893fc998f34a42da8cea80230b6c37086d900221d5c4a985ab198e2fcc64a85b5190d331e663862f0b56187c2d88ce30d5e30fc22d4ce38b6216ac11481db0c624572008c11d12a6331c16d80ff0c4e187c2d685b10b5e1b643a986b10d661df411680d7040652040088055005a42ec5138ce19a0a173c69b4ccfa99a54a24a9c2db194524764a98a2703ca2472663c2db19465e7c5fe4c75845a12ba637cccf19b5318e6798bfc986f1b0c5634a878c621bbcbdc46c3ada22d821e8cb97078e2d821b3c6ed0db212fa16dc751194d03fe07f86c30dc2189c30f87ab135e26ac16d86b32f6e46ca16dc0ff256a29744d589af0b5616c436186d90f5648fc0ed86270c3e0b6c35b83672486034463a43678c4e187c36180ff0f560b6c35b89ab135e1b64370875b06ce045c245977e86cf1b0c30f80ff0db21eac37085e3256a29742d58bf30efa1bbc1ab934d078a5ec41e88b9725624c64b1c950685b71b0c2f185ab17e603fc95a8a5d0c8a26ac4d786d90f56187c3be83a50dc20b6c58f8a872efe490c1b34a2d8b5616c4bc748938c5e187c22e42db8c3e58da07fc893074a2ffc2d58bf30c8626ac4d78a2d05b603fc36186270c3e0dcc1bb977f0ea22c7c8ea8a87859e0bac1738a5d158e070498c82372431224e4d58bff135e16ac5f98a2d05b61b0ca29837306ee5dfc58f8a8705d6224a543c2db145a1d444d589af0d860ddcbbf86270c3e4752516c0ff194525b65ff96bf172d246e1bb8751150d205e6378cc704ba330a209c5b10b5e0174ae842db85b61bbc36c832b08251eee11282008bd31bb431886ef0c3e16c42d7828f0122052c622441385b6104c318861f22162c7c5ff85ab17e603fc52e85e7a632212c464908288270b6c37786d908260c9ca1c8b1e8a572c7c4d586270c5e1bbc30f96bf075a2e5c8628a5c8827104c1da86ef0dc21b0c20982db04fa5e941aa83c505c622e431786ed0b5a4844b998a2d1272289448d896d24ca04043b186fb262a0bec29589f5107255c4502441385b61bbc36c84130bce18c4a9594510dc21bbc1cb94cd06aa0174b0045e7a8a21b0c31793292bde5332209c32b07850ff61d183c285b71b8436c82db0eba16ac2d8973f284a1bbc1dd832885b70b6ca2886c30c4e187c1fe86b51172045c69e43fd806e514437086270b56187c2d886d90c025cfc3a794230d6e01a41b3d24911710b6e361831b0bce0b6a18dc6e10db21d74354875a85b71b0c07f82db06621b8437786e70b5a1b6418d8d190eb204343578d0b135a26a410c80bf07fa142c20984211a690c6e0de85ab284a2fcc5ff951b10962324b8d82dd8dde1b6419442db806e514434083310b5616c466d8cc9284a1ab4300973f062a331c12a821905b60b7414b913b269903fe36186e10db2178c5ff831b0eba1d64bd48c630d5e1eec07f83668bcf00dca2886e10dde035408d8069043e5ed41aa43678d861a0437086ef0b5616b45fc85e906ce43442f34367806e5144198825519c20c540e882dd28310b6e6648cc706ce205c16d42dd822e30dc0348cc9198e02bc16e836699c31b8437785ab21ce179e1aa83592f2a0594a0f40ff8dc2178c36c875d0d861d6435786810dde16ac2d685b101fe07740ef90e7041209541ac979517f226b44d485e719c204348ce8ce281ff06f437085e30db21d7436187590dee190c3d786ef06520e9447f88cb23f2202c2de83fb01fd338e68485cf19e9338667b85cf1a2d03fe37786d906520e940de86e10b560eec8688a5d01fe0d540438269047208dc5cb83d1158d03fe01b94510dc21bb437785ab0b621b640ed90d100ce0d541ac97972f3603fc26185188f770c6c36c86ef06561b0c37086d90bc60c6c3ac8c630d5e33b4683978d0bc60c6c36186e10db21d6463186af19da341c3ae97a928a21a0437786e70b5a1eec12a921b216201a4082850f0a2a045c21094c1285233a46718ccf19c208748ce85e717f1341e0f882328f772ffcbd486e10db2178c18d87590d86318c3578d07074a23fc46591f919da1bdc321945107864ca40a594cd23761eec49c4d078c62187c1468d06a37718bc30f93b70b79341e58f889391262972676cced0dc2178c18d86d90eba505436186e10db2178c18d875918c60354357945113562c7c03494cb287208cc1e1814d2f49338667085b51a0d33b658f86e10bc60c6c36c875d282a50e437085e306361b6463186c30eb21abc318861f22161b8436c85e306361d643ae8c630d861ebca2886ed0dde0f0c67684c30a3234ac01a814b01fe024c8954d2b8c5e187c22f4ced80721144a66815098c75ea436186e10db2178c18d87590f5e1d74a2886270c5e1bbc30f86b51172045cbca8d3d1a5600e4195845d019e01a4174822106aa0594b6185ad19da33ac66f8cc30b9e15f46314d3d8b5616c401b8227237a076a695c6270c3e178c36186b528a21a0431785ad0b6234ac110820105ce46ec0344d2b99c6178c69e88b906621b84377835502ca34aabcac5ad0b5e13ac2124d2b843a33a4667810d19fa01046958ced19d603042e785f09a5716d40d68d2b1a52) (q (ReplayFast.packedGroup 6 0x16ac30f85b10db2120c6068c11256a4dac3c18a611646077c0e08cc3029a224a241ccb50dda18bc0908475085202dc37785ab0c3e16b42d886d90a6a2164241845d254a32f460c8c1b180629942f284bf197e053465d9343164a077ca1d82fb0dfe487a65fccdd0e9e336a65ed789190532ee31886ef029a5e241d08b9a996b10a405b848110b321643e994b098f7190c37b914698d716b48744c699a9a5e846a0486789a2219a622c0110dc21bb42d690e909fa302c602cc0523bd30de69c84671a65133665d8c37099a133c65b4c379a62135465c4721808e03843904a2d88d211b469747ed8faa0222094c7ed0251287e2339352935b011c02584f892770114977401b820e037400d493987022e3248ec29f15552006084833703ce0dac4008830903315cc9e447b38b5a16bc21247218b6216bc01a95828da30884158913a8bd301bc05d80888b6f0a3c1e1452b81625b82259c58d09190d8637786d92f220ca4a1f42dd84fa0bba16dc7d32dc1079e107833703cd05065ec81c114a103fe05f881905b1037e4c8931911cd0046259836101be0f1407f86270c622b1c0a08011037f011402482cc8283189c31885ad215650fc162401185ba0d84295814101be03fc31885ab0c3e16b42d88011066606fc6728cf9219a24720dfc3610b6e2e5c2598ac705ba18c430f83c322160b745ff85ab17e6190c1b082db163d004616e8bff0b562fcc32183610a562c7c2db8b9709662b1c0088d11078606fc16dc2cf05c62ff4a5e912305b516de06f83c50c621bbc88a44b38282037c1e286310dde0f1c5cb89af13565e2a1b0c14101be0f1400886310dde5ccc1b083c7172e26bcbc54361958e0b7406f83c501fe189c31885ad096642ac16282cd145a0b8c16f82e1008a16dc1b0874f0f6250448dc97af17fd168634591232e8912ce00886ef0db20caa16ec0110dc21bbc2d585b10db24ad425982dd0eb25cfc19544b3896616841dc8b968b43037c1e286310dde0e6c5cb44b385ba037c0a083c7256a0f1400886270c621bbc2d586d9158e1eacaa0974685bb12cc0a0c0ff16c1037e07f8b6102822b1c06f89ab06c50b6e2d68bf92f3e0b6a06fc5ad17f21c842d58bf312762ffc37b86430ec6037c16782dd074a16845cb82ff11fe232c46488c3110e474484f86d1071208e452e82e317fa5e7c34545b780221b842d585ad0db246b43ac43eb8b5a16c4110820286c70d8c02486270c620f5c50f836286c31ec4008836086c71bbc66740df8dde004406f83eb186e0d8c58f43ebae6624e21b1c01101fe1bbc36c832b0c62189c92e86ed0dde16b42d885af21560b1c16280ab02f605d462240df986e037c318862724ba1bbc4d58ccf172d0d86bc9979c81bf0dfc18a86310c4e30dc92e893b05ba03fc2d683c301be31ac5fc89ab06c217a46518c930d8605ec16343618c4e18c42d685af2156509416382c51a060cdc20f817b054d037e1bf831512760b741e180df186e0e9407f86270c5e16ac30f85ad0bc62ffc5f9979f0df6190c5fe86b511fe42e446591f9037e06f414185bd07f6518a0dfc6310c3e442a06fc0df0bc6004437086d92f3e1d643d78bfc81bf0dfc18a893b05ba0f0c3b482f9186e0e942d085ab0b5a31a43d78c6b06c20d8c5ff89a917f22fcc4d68bfd0df61c8432188ff0cbe4a4446588c9118647e48ca888723a2427c2dc85b70ba21a2434580df071206fc1f58427018608fc3d94c6b8c62189c92e801101fe187c6898d19284a1b0c14782c7006a05ec2f44c6992760b741e180110dc218c430f86d90eb250948854c3782822b1a49dc2dd077e12ce2d68bf90e422c7c30f86d90ef616c495a85ab03be1bb42d082f917e6297448e86ff0f5631a45fe979f19e24c643a7888319de12fc3e584b3178d1b0e2d685b1044a080a16ec14105ba1b0c68d491d963e5abc5f946c380221bbc36c83290d8517562ea80a08d872c7c00880ff0b5a1b0c67c90ab2871205603688148d8700446888363066e32d40b8816502f632fc6658c7b016619aea2e85d58fa61fbc0c842dd802216ac16e85d5247a50e449d45d585ba14ac95a89ab163e29741d38a87172d14ae2958bfe85bb004416e42db8cbe1a2a153ccb1197a173c65b414181fe16b42d88297040e05041f28c3719f5050607f82970c621bbc153814107425e442d685b1040e16ac5f986c319be0ec493f96c2854f26bc4d594cc82830a5c07f85ad186e05041d286ef05b65b342d68bf90e4219ac07f85ab17e60a5c2d8820719ea31ac52e8c59046e1eac5ff88ff2272232c4099195054e17542358bb685b716b45fc85ab17e616c400886e10dde1b643ac85e321ea223c42482db14ba5cfc98c97aa85b71bbcb6641418c621bbc2d885af0742050409e89af135600b2008c2db0022247467494c10a22497a631d45b194531666968bfc923b247495a8011284231643d58c6298b34dac48e4a27944e334248ecbff05b6189c30f8cc719c224743a986b0923b004466394c1123a00e407f8ce305b61b8437786e70b5a1b6462c4ce18022331ca60891d007203fc67182db0dc21bbc37385ad0db233b462cc7b10a161084bd18ce118b133b6313861f091646d43a986b2944f33142e78cda923b004407f8ce305b61b8431386ed0c6216b402380450096289c50b94c119c21d4c27c89f71392) (ReplayFast.packedGroup 6 0x216245cc9f50aa226ca42ec13102a121662a689c6909f1cdc38483010f7d1ff638596ac8cb30f0432c47f98e120c04196465984821964a2144178a7e558420b89c9009614fcab084170092011402383dd031644344fb85470342285a3fbc049008e1bc4371835c8fb7012402286370c560b3220bc045008e14fc20b83dd03164fbc3ed89b50a9e04c44dc47db8a96154c0d089e8882f012c02480470a7e1cdc27e86f107ba0d72029c3e900a651e442784b126b6105a368c13d062254a21f5c30d01d5049e19b949c81d30a9c02680e9028e320a074c4850dda1bbc07580e9054e00d4057862f2f1214c41f580b503d2163c6458483024e013c1fd86d90dda130c2d68c292ea244ac0258c6287d70e4463b40e987d607a464e85b1054e16ac61f86ed009e0fec36c84c1284e1ecc2418c87285e328c25a80e8890b013464143eb809a320c15386ed0dde051c0758391191602d463b4391806a16c42d7893a85b730344d942a7809e0fec695404d817231b402681e9809e0fecbd9404d8166013463b412780920fac8da88b8809b0134022803500e604ac89540ed8e3a0bfc1c8404d808a00d4039912b024e1b4424185b10b5630fc02680af0dc21bbc2d680ed015a0a5c15988c1090a5eb40f4817d01f61f6caeb8cdf19d6339c00885cf17220f245ad41e981b6013c31786ed0b5a32ac6578cb1196e0a9c0d683e903d22e4429882db0ff91f6e02784850b6a01cc05780ad024e011401a912b0da21b8437686ef0b5616b436c817d01fa571caeb87b30022327c6448c971416173c62a4485824e120c65142db809e00cc2d585ad035a16d43da812518a903b60398045006a44ac37686ef01da03aa0cdd59d01e1049e05f8c8a80e302fc0cd404f992a16b48748071024e322c05f8c9705b63264214857d0fb6121442e87f7009d1f6e093895319161a1c653874f19450b6e0388127192a254c64580bf0b5616c42288c6d05b6328c3aa8c8d021a1f6c0cd87f12392023412a825d2e7e321a3edccbd0ada298465342db992a254c2288c6d00e2049c64580bf00721fe4646811d19721f6c64480cb18ee147414e82db0f991fe62168127192a322c10d845118da00bc0388043017e0434a4193e10fa215cc28e94a3193e31dc0bb8c808fb710b40938c9512a6322c10d845118da01c402180bf031e00e408e87db18ee01148db8229190e09748818151020e515463f47db992a254c08e8039218232242e78c6d024e322c31386310b5a027c28e829d058e1f4448b87ff00d207a411481ad190d049e64a8953007218bc30f812708ba035c2418ca30ff2325c3ed821d042232348618c888fb701c442c8c8d021a049c63680b9005e187c317845d0906328c3ed8043085a4f8242cc071024e32544a98c6d017200bc30f862f08ba120c65180d700725b748da8c77008e00ec025851d18fe325c3e8810726e51fe66358c948fb715b430f862f024e117406b8ca709031abc2464127992a01c422881270afa3262093cc9508a201c409380c11931049e3fc814b192a11440388c991902049c63b88590fb61f4c42e87ef032601442408c6b08ce325a42ccc950b5a52c442c41278b6216ac61f8c9512a6321c2288c990ff2052c093807100721bb4377804500e61b44b6e912b19123234075804104160434bca8c9708524e32665c42922fd331e216917e99831fc402747f9992a254c2d885ab187e049c067845100e200e464c857d01821fe402381172f2a46d40348c97191a082402184292ed11fe60388c9508a23264060857d0b6216ac61f8c8718fe1fe445c9439191a0fac10a8c89066e45f23fcc071020e32544a98451193215f406780392dba46d40258c9708521fe265fc5ab0b6250c461f920e98e731cc0949428997716ac2d68cba997b122c9e04cbb8636180a65cc6270c6216b42d882230402080c860834301ae4a5a42dc4350902216c2814cb5821e041c65c4c7d89a21f1a4a9c953192931ce021804119fd31c68f28be8986f00c49f047f998ee325c64c84670ff1049e0188c8680e332540938c83186e01c2622c5e517ed30de4a9804500721644bd186e10c4e05a40b1816b0f42311464f4c11840e08ca038c07118ed2986354848c945b1b8436c875c824f01c40938cdc8fd316c42d7804500e600b437686ef02c605740754127992a068463e80450c4e00e43708b2302d6058c8c5879b188a3522038c07119063254a608c95024e1bb436c84bf0b5a43a45168c37007218bc30f845d028e1bb4377862f02ce03ac30f845d023616ac2d885af2cc24a940a6802d268616c402d85ab03ba1b84377816d24760df4a1c8924824f325431786ed29721bb436c84bf024e03542c7848d0fd214fca688c448fd31bb436c84bf0b1e03542468c9f02da142c7cb412781aa163c246845102b6011c2d690e9013e00e431786ed0a62499c0b38a610a3a1f343e987e901fa02c40368167013e011c93380db29a2004493696e1181a330469183cb024d30362a591de94c331c42368c7280e301c45304b238256511a530cc950b5a21668748c9680e3325403893531932114463644838b5616b435691ac82530d24671407188ea32540388c831126051c64040718c5e11d401c86ed0c3e16c42d7812100e214c465a84830a6e26e4b30802d01b604a4a3944838dda18bc090853108ea))))) (q (q (q (ReplayFast.packedGroup 6 0x23848a0405f8e36152435d4055926e24d402a899d00be20dcb6988f280bf017c41b96d311ea0f341e588fb129123d606f88f491f7091449f89890a6e56ac4c1405f8c9a017c02e806111f61814321892912ee037c02f805d00c2281441b8915137e28242a5878d11a641f44a391ff12cd23ee47d8837126214dcb69892c91f700d401b86fb11f6242c46987b90eea0e94ab495ee91f700e43b980df0e361c6440787af11f6519448689d113ae542c29b85ad0ce6257488f89cc91f7005c20e89ed11df19ccbb94055926a24dc47d8037007219343848773006a23bc1dd95632ad257b402a48f5922614dc48848ef91de278c41b88f391e614dc47a491984765d8247dc93501be017403088fb05e624dc4ed8037210a286437b870913ce037c48c8035051642bc1d2914112d124d649b8935133a24ec38480372442254441b89e31291254632383ab04725d8c4a1494d8756233a4a4c9630a6e257a49ac93700be01740308977124600e484188c320e251944be49299252281449a490b81be584c88c866d1215251e1e59314926f24dc4ce494381be241a49bd6d30a72260a47bc2f913ed23c62369352901f193402a43afaeda463216dc8d7110e5a4a06fc8f701be24dc1d7921b0482484c16d89c3127e26744ab89a32e92203c4788035006e5d141d28fa8926f037c90982db1386239c49f88f111ee268c4a188f98e3a596247bd36b01bd23c637e86f913221ff44d148b9806e00e445c48c188ea5a4a2f3c6610d15037e01b80391246179c06f88c11321037e06f86599346105e32b865881bf239c0e085b305b6270c02f805d00c20eb447f88cb1192230c8fc881f20e2037c2f188f1127e105c9b68a0a91e31c0417c831c8cb35414b7989528bcf270c01a8015006e090490d899d0cb2264432d9345051e0e9416785e70c7a198401a803911fe232c42cc8872a7a1a3a32cc037007226ea2f3c65913450b6e16d88f7128e268c383803911f2480401c94650bce1c1c42c863f11e2484c49b83a524ee479412094430caa264249bcfc90eea1bec4988537125923e62f3870700725194909806100be017420b864311e223fc7e483a5097a130c93b86f1093e23e42d989c30f0a00dc01c806123ca486c30187b10ad6284247cd36d03fa1d541ee934091e3018402f805d082e270c46588c3110e41c48c688f9126e1984b77970311e20f141209190926f48d44ce48f9938623e44f6921b2dde28822f3c03928ca018402f805d082e270c2f38937231a27b489389c0926f484c469892b8f7228922f3c6472426018402f805d082e270c91a94c726da178c2f388d711a61ee48418937126a198437b952711fd179e4a485e7126e5bbc495494994325bbc4f5494791ee0b6c909806100be017420b89c31252277c4a388ef2106232c46191f920e246344eb94c726da5b944ea494785b623dc4ef8947242624a437d806100be017420b89c30482486c4ed86610c7e1dd435d88cb11861c64443907113ae28743c64947a42624a41d283a924ee257247bc93b2a0a280216dc93b05b623dc4c84943a46e255a47bc0372109216601b803911ee17142e6865511f50b6e02f805d00c20b6c7e48976865b1c9c2fb875685b70b6c01c893b0e0e0cb44a684c3093e2524500853712a10cb64c489c30e3a00e4a3287070eca21644a188d311b21ef41968a010e0e00e4901803928ca27c44e18495006a00e425e845909fe11d42c0818f2b6a0484097896b07920bfc98b432d8b4600e437b88ff0a6e0e94261848f0de2127c459832d05f224b24a1c9c30072519442c89c30e3a1e1c336897085b724ec7e489c312861c74383803928ca230c838894713f22674330878724020b6a4a3c9c310b2270c38e8787231a19b44e042db928e0b6a4fcc6770072519400b841d2ee5251e2a4854f13f1250e01c9465118641c44e18947224e250a512d083124527d6330863f0d7523de4fa88f6943b0f148c84a178e3a428a50ad0830eea0eac48f497d92e2449c4be4a11a076417a505d18d132d254e02e8952940b00dc01c87110c921732500c05d006a00e48f684590f5612324fbc5a323a5271e12f8f9c9387270c4e389aa93eb486c50c49c78e4a271ca6795d70ac21e8c4c189890a6e268a4f3c63b0c8618fcaee8a1893c700e490049c98de2130a36ac6d50dc6130a4e3c0390e0e48024e1c9ab0e4a533caeb85612e1a1e8c49d89c313f214e450849c38a7614d450049bb8e0a4b0a4dbc65b051d26d61d990929367105487c493b80be018402e8976875f0ebc84947ed80da02c43f696e0922f168c44b880524a9216642c89b30a9226ea42cc54b0aa6279a20bc3dd082e01a400b853f2ac221640808917138626d420f90f71276271c50a8543140924ee49d89f90a9626da4e1c53f0a1a245a4a9c48d12a526d69b681fd0eaa0d4a4a9c039006a116249dc5450aa226ea48bc737020213dcb0186f12649216620b8069007214fcab0893b122e21644a989c7140a151cb918a1492a700e42a48553136e5c8c4dd4917882e01a448b893b002e14fcab0950d083a21643018953136a27242a989c10bca270a4e4ca2b0bca28924dac9b5138e289420a8ed0936b14fc2a99573136d254e50e8553137d24ee29f95610a7e2164ab989e2922f105c03480370072230638288b98ca6173242cc8b90a9e) (ReplayFast.packedGroup 6 0x109c0294a258212265a510c6ed2d0e013a50ec76d2c412866882912d2cd91d7e10292d50ebd28562d186ff05f222ca508d7112e89282e33e86790401282608480f090b7042c268846710b5281639496da9307010c4c14a018ece4a8a49fc647127d206605c88189003083c40049f98ec656e24f8c763227127b6018937c93d715b460949e78ece5c2a48cc0431231278e315921493bf1c24859493b8cfa24ea02ec72500b9276e059945c93af0f6caa149d58cc22b4a4e8c709258d273638493c4864f1c24193495d893a25724e1c03f1c7d158e2b197789383194c8d549bf8e3258f24ddc2492799204632f8810936b1c2487f49ab8e1242b24d1c7672b4526761dd956a932f00cca3c49918092513a4c4c015045e471a01ad4db0fa2022c001800b0069260e0608cca92fb1ee483e82fb274218341c440958caa1c442049085039a130c00a840909464544898809508bd24ee18583e1049207dc49d82cc92e3005438394cb2b9e04bc9ef973d22a1182600a860892d74d1c46b49698e0644723c1c7030f05259e1dc940a92c7258c29b91c292c7273c29d8a0292bf1274285890692bb012c023850b0e5213e24abd2870e9e49124a9c4d11c4125460258047094a535a4a4cf2108ce3c924a1c5791efd24fe11c83ab2e861dd249ec33315450cae384832a92775584398817d06b924de00a90eb22cd24d622e893181961232496c66d0a96125421e84d70af211ba495c64d11de20d42d68ca924664f9415490c90d4d24a62fc922a92470054a50491f89aa478a48cc42d0f3d245e31e863f16f924561ba934092271cac3ae4911893a1ca48fd48918e6e040427c45d18ba22244237490d802a1b8c3ab86c504624aaa485c353261e0d5a483c707097d241621784372065240e0178d5a91cf196cac292a5013a439cacf48e1a98e4a7a44ec7290e0e5e0241bc641046e0b441324829874e0bec0e086ff1192203e40f831c8ffb196c1238095051d1e7e01893208cb3092c16245cb85160a440d881dc8b431ebcb354417802a54249524329802a01a48da822f0eb10a4e00a80d7233246d43ac40df8cf6552c9fd94b480c319242fe935c80ab005402391ee8073009422195ca806f00543848329275e1bc48c24035806610bc42140178c3a18b41494015807200d402a80df002a018490981ff082e22744d58907127e0bfc1e3803706be465c4cb956f0ea2005a01bc41701be241c01a9213127e196401c8037064a0e94b939222882f105c4ab4039882e255c01a80390b424b144c845a1806a00dc01c85a1270a26422d0c8e70cb20eac01a9213082e1c2401b80391322172c32485f50ffa267200bc0df002a005c9448837254d105e91b803480bb1e9c3cf4035882e268c01a88e701be241c491805d0bc6238444e88cd13210176407899d1286248c20b866513461bec31f803511ce0eb416885a0806b037c02e8061101e0bcc01a80370cb620a414749019c5240bc1508fda91f70b44a8848f5878e542a44ec80f133921662f1956e901f105c02a89ab0f4a203a3fec0df120e239c16887fc906f15a420e47fd81be241c4cb8957127e0a8e11d82a28ff3199496e477f8e061df63ce861d0ef5172637f9302877b172475343b78c8a245a02ac76501be017401b8061128619bc02a885905e61c0c4ce83bd079a0f2c49f895724260edc473823705a21df21dec94300aa21644ce870301be017403082f30cde1e143b28035006e0ef4473823705a21df44da921312ae24fc1f2952d231e3e6a3bec7fd1322037c02e806105e600dc49181c11f4253a41d2877911e90ef64a1805510b254144c4899d01be017403082f3006e0ef4ab183b712460e944ab88bf107e236cb81854b12e10ece38187ad0efd015602a89a307660e943be43b38f5620dc4a1866f113a248c3fc83b312ae54b4909893e913b1ff44c88837006e07047d6889d0772255a44ec64b128620dc11b866f0796541c47c883b0e32204c44e899691f30bec9a448f58ffa00d401c892313221914879891691c715ec74948b987721df241bc83700aa268c3bec64b0e061df241bc055106e268a42cc055134520de1e088e68ff3192c384877d8f561df21dec0df00ba01841de82f32ac5172618b8eb480ab250c42c85c900aa0ec43fc405580aa198441b82d11171238601b80392b2122e631f80350072116423a868f1256229241bc0550d02172447d88e68b93216447088b900aa18fc2e4894311ea23e441b88e291f3015431f894311f2237c4ab48f98cb621644a188f500aa18fc01a80370072247c47983a52bc5237e1d488f28b93216447088b901be09542e4890d120a0eac99c88c9103e484c48082fb11be5dac48a48df802a00e432995ae8b93216447088b900aa18fc3308037007242a416888f5123e285446688cb12ce221c32995250b91216647088b900aa242c46f88f921520b4442c893c91f3237c48588e11172037c48288f91205237e47080df0072244c48688df0a7254544884913927e238445c80550cc200d401b83cd10b253ec16783a50516239a485c0550d0223ec48588e691731bd437c86f711722752485c05512860b4449f885980aa18fc33080350072452442c88d691f7037c02e8035006e018432d824505e60a3a47ac0550c7e1fe41d2895711e70f2c48c48e19f9201543408952906f)) (q (ReplayFast.packedGroup 6 0x15d621c810f0aea1f1a858c0c110321fbc3f887dd23924d64a1544c1883a4a4c25084c0a15f046c28c50ad8ec64b6a486c707121a241a854c6170d0e35227d9c5a50e3e1404248885f882a22cc42f90f89e8b377c7a2829d1ea529f60868e2a94eb1e145398a7494f7041c4b74a7594ea29f2539ca7b0a8a15245394a7b9506150453d4b6f8e3a1c6438d8b6e9b4703240344d979b2e35a405d8e909b2f02f40618d5e982f305c6b480c11ab5305e05e80b91cbd2cfe023804906a52cde9f7818d030e031c03440218372094c0108312966b01241128068966306cc0ef4b2f8cca198c32f8acc94eb153c53a49c7938e15142a48b2e938f2cdc2a78b3084c32cfc59c85411669096e6d189c704b609846cb49c7938e3642444c21d021a305c1b645c98b92222483c4d8f8e525b8a5d1d76d2de12bbe6c694951bc920067e990091f66200479241bf8c4a18740df4aaf806600c40178d8e954f2a9c5d18b7b078e2bba553caa7155e0f345a54aa787960f2455350a3853e1fb2605c7270bea5b124f5cc0b13d5314e014802b06253016033851893d730144f58c5292ab23544aa4801835a2002849c6fb07525aca845c709259a0c9437283052e7e1d62843d433030541a69b790d11e4140ee2228447005940ce18281da9fcb157c2cc4fdb8e120dcc3ac4fc98ace468268bc4451a2d3eb637984bb1f530fec0274c1f983e4b427d0c06306f93e6e0bb91829e430c041b9832a9d37179498c413d862204f41ce4e7b9d563a6c1998e7a9a9b35340ff4e298cca225a6a6c223044a1d626a0c70105f65d6a69cc72524124694301875898a308ac118832a92e30f4c4b84c1f876232aa600c2fb13ed2e6691a91ca96cb15242a78c50959f344cae980689353096c18b8a3c93370fc4205498f84825a624c0c02f017645fa0ccc33503324734504497d875225f23f0d71d15460f2455547d78b561c14379419b8caa4d72004c301064d001e10687e10fae02840038009033525be05891cf0a5524b61e5933490cb089c193478b8c2621948cf84151259184e2a288d90f16151446c86130f1920f639385f50da71c143ac46138e361c742a288d92e0614dc4b7895517ea20f4309866d130214d439385ad183e2d946048c010ed61c0caf28657093a2e6436986f29303151446c97030a6e25bc336866f159d25be4c096f511b215144b74981adea151446c895517ed25be8ac878d10fe25ba4bac7030bee48cc9f295a123661d5c08e829292df596c91a8b6692ab199cbac45f9843e56620fac1f50bf25842490c09d2ad24a9246ec45101263422445c3370035069641b9717100904d669e8995130e04d40d2897a90471c1418ec49d0a16493a0d2c995034a268429b96231301069639487032dea266c0d2898f250e1e8c4d48823231a235c46a8887103e0c742f1888b0c825034472488bad5225ba18ed40b222e0c744c085351c510c761d28033009e00c43df82f70642248418e91f50e0225d2411c54b12dd069694196f51336069442588a7110641c42f2863d0cbe1e8c34489a90ae2463209ac9871a9a263c09a8d39034a2684b7a899a826b2374019804f1106222c83888231e42268437b85370a7626044ba91a12306127c9ce853f026a04e44aa918d1a8226a4490872519322342790c6572dea5b7c4cd87a32de226a26a6c9871a9a26843288f2113521e8cb6f4f21adea266c79096f09a9b261c6a68f9b13013c864b78f2111a93e6e46e84410a7625d420492630a2a328a790d10910c21c7c2a38415213a050c2f18e29a3ea25d26a6c537130d34f669e8e291a9a14e44ba4d4d932a35344bd920d1f36263c3d38d391352220c38c90712dfe25ba6a6c5111a9a235479089a91f3b1e9c8524f9ba41a22743b082311f36180a6a6c84b221234e44c791f50bc6353269cc0310066190c69c4f9b8f5e14447cbc1a122e53c86333922e9b671c1c28887a70e4a1d6a6d6cd791b6613446d64e3f84520df2714d5751301353684e896e9a7b54144d041a58c7a34f20d1c1a3034a01a26a4d09d225a449a569c3cd15a5350601883a92c7d34f601880330bca16ea69cc6f70b7934de0d895549a67042419a8a09293642fa591c6510ef61d4492245e9987a17a2429c71f082a19a42a6843d092a214c2374015802a2c8a697c015236d0d8e00a83629a530054a664a87802a2a1a3f4c0150fd1348e00a977e9a2f0054adf4d13802a3f92688c015211521ee00a887a839700540e54d0b802a469a389c0150e25342600a965e9a0b0054abd4cff802a44ca540c015150133f600a958c99f70054b1a4cf9802a57c267ac0152b3533ce00a95c499e30054aca4cef802a532a676c0152a8933ae00a908699d300548bd4ce7802a5422671c0152a2d338600a951899b70054a7e41d7802a075a668c01529a5333e00a91b49997005495f413f802a04fa65ec015233132e600a94488a4b00542924cb7802a4eaa657c015255d32ae00a92ac994700549d64c9f802a49a264cc0152309325e00a926a992b00549334c8d802a490a644c01523cd321e00a91e8990300548e348b7802a22da63fc01520d131f600a90fa98ef005489f4c6d802a44d2635c0152261318e00a915098ab00548954c13802a4302606c015217500b600a802c80d300540344b7d821631f2569c1e5143128ae12e89ec80a7) (q (ReplayFast.packedGroup 6 0x36fc74e810703cd0ffe017870914421ec43b6872501ce086c2588a5313160974735832126ca211c74f8e330866521408387c080e301c40068687000a3a82038c1a1000a3aa4002800d07fe21b42b6858d00e121b605f80bb1afd01c66b0802f04363a8c72a90b3087201c49f087f100064d421ffc3ff1d5120be38493790eb92056070810287ff1634089c45109790016089800d0d0e0b3c340886d000a0ffc16b881522a23b6c4178d96902b0c541df83bb02925a0c5298537230629421ffc00510da1c24510800d0d0e12c4340917b077e05340a491851db635a472587b100de1c943ae895f102a128425b8ec50866022c3e8884507fe0fa420e8eca902b1c947258c9b0e120c544e690f70de639c4183825d141238ec3fd88150f323b5a8cbc68122a1463e3718758a30b001406a886d22fb1a04246517b800a21b4089800d04361a1c38483150d024b349c486e5060245447578edb105e055c6b4825f141238ec084836d105a47248b3c08900da05746e1482fa2a24b34378870909860c04372832527120c544178e4b26d61ec45048e3b01ba52743fd833707c64ee473f515181aa1232002c86d0226003434386811cbe0014847c0af09193efe29b8a50800b1c24340886d0226003473386871cbe34ec1df87b10e4a1d741dd821b062a12c47df86f1094612dc72d843326fe05444238e2b02120012423c95f0e121ec4392875d0a2a05cc5048a692bae5d749c1961720d10016019836d105a20c4423800522fd3efe340886d0226003473386871cbe34ec1df87b10e4a32143848a2104360c544e690f70de6130c727830708a228246ad8e2b04ba04241b69647105934ee96686f104d521b6089800d0d0e0c54258856d10da34ce6998e611dbe164c76a486d843610e44364d339a66163c2c88eda9a67397c2c68e668ff7392c3fd8eba905f051c2288e5e82270c5400680bf021a044c0c8466b9ae235a42c68d6a8227043410d811286cb1e5c041426b8e12056422884c2810315cc76b400d9d4e020400683151cca02fc0848219022606420f3c06d053e1752089d35f0fe5020600683151c82399405f810d03ce020474181131c9a09ac1b28ebe84d70434417826a822702fc10c83151a66044a0f3c6f1060e0c0433592d08103079c040482f905e51d2699c33122fa15cc0b98ee083cf079c1954365817e05ec1b28dc883cf0eec8fa90d081033a9c966800d0102079c3788709062a056426184511cca3b642be82191d06399419b96fc83cf00340f3815294131d74335c5150a16040a1b2c29d0cd5079e04092cd06023904089ce83059e05c40b78ebf053634ea040c00d259a0c043728325009243bc85585db02b2054c378870900ea130c1f68cd0801b3a9c18a8113001a0cc418092cd0292042410c83651c9a20ac06e87dd14110036089800d010205340a483151a6635bc0f38e4c902b03749a741e781ba01240f380bb02da4d3c7704081801a01249669389064a1b94378830521de087c85593b90bb63efc04093b9052e0124378821f1f7e0af410c8eb51ade372412f881481030b3c04081569a673afc72687fb81ba34ca040c7090102130c1f6802c82271fec0894fbfa94a4b423fdc1651c81044e00680491c823afc0b18dc9053e044c0a68d6f0fda079e12e8e75043e344a089c11300920c9410f819f00d100367538e831f7e0b3c7dd8315001a3afc19b8109062a0d9441587dd141203740af8e4c801b0cdc084836510561fec14d81e7001a34ca7dfcea71c823efc720830102ca4d027dfce83059e058c6e4829d1a76059475f4d3b878a0ccc1618aa299b31f845634cd398d6328a650c655138f1c148474261938e0982319c633194215cc2b88cd2994318cc66c857d1a7518ce65086330ede1db468ec56d13d518ce8a88fbf0c66188468e814d08b945468a891670dd21b7caab876d0ed615b48bd87b101a60e9437588b700d20ba41138327267d45ee37486df2aae1db431486210ed61ec435a86011a2545ce3b686290c421dac3d8874f0d6934762b88d1ca2a345447df51678dd21b7c089811b09ed45462b88d4a9f7f3efc69d4fc58a86152c5f04fbf9f7e150c2a5876d0ede2f827dfcd3b0ede59e43b68bb686a30d44a774dd9808200f46ec4fbb9f7e3eec10d820d1f893eee7df8fbb04223f7a7dfc20f043a08647df4345868a592a8a4c21d2b59451e11081fea28304f40b0913fa5be00b289dc407005944e6832950d252600ac9fa4007853a001a89ac1071ca544ce31580848f373a847578e7113523a42234ce0508ce3fd2232d77b08d2119470b477d8f3605b43ce477b8f461c0c392877d0f461c0c392877b0c3a05b43cd51318dfa54d2714c23b1c5144b6201802ca257229cb5451238cd24f1a88fc6e50dba1d642ff8068a23b01140398c6b07f200b22cec50d0b39445650a88d290f71e9443d48a9972a22a45af49758e1216b439a93c28b331c9c4ba45958b321654885c11901aa248a4a6c239129943fe84f907105fe0f249e9481fa1060e9c464881f05f61becbb550fb887a198c4f850f98cc2433287bc7092c3d43d63239764a19b08e41d593d6a18b4b9c8a450c3808a34ba860c743023a5e149b28518a17f089c13c82f484eb09d485dc1b103b142e636e86f1097542ce08781111ca93cf66c0825d1e79020603d80810591) (ReplayFast.packedGroup 6 0x25ee33d95a09273044c38486c5097d044e0028751000a1d3c08983bb077e00142f18d3b064224e42f485bf097924e60898d3b064225ec3b680050e7239cc1dd867d093a08ac34084bd0b7e434449c4d3b86561bc4968497b82260eec1df80050bc61a043d8887525a212f4378832b18a216fc86886030bd219ec49cd29308c117a634085e88ff73a843fd8e3a816b02d46ef491f860e1bc40498c9890db314419585e30d0216fc0ed86031a6e19ec2f4d26f136a38f212fce5f017e247a089c005259a1bc43a792d0800b044c0028d3b1dca001671c893912f6001412f811302ae0c8c751886d0ea61a1c71d803f04360b3c6cb8e4b1ad23b54738802f0872042c12e85e89c7300143a9897b0d02001471c89390d0e097c0898ea5029a033496886f1216a08a49b58119181a12742588e4b1daa326c7658e8109a23b2c3d883732bc242ac5e785cf1cfd3a062b6858b1d023b5a752c687022638ea739c70925c23ea43794939927239cc4bd800504be055c1918ea310da1d4c0618d6f1c8239d476e803f04260974085843522053a8e3a992d090db04644364939800a25ec12f89391ce53a0e2149046927338e40a684b11d6a390449c87531db924e672684350af23a04770858b02da3afc97189389d030374a164e7382263b6271cc75302324b44436c4a3093a21b212fc1131ac238e410d868712f600140ad81470292044c1678eaf1ad2097c3a981471ad200bc71d8d971daa10e4a7287d122cd38e6002811312f6051c0a482cf1b2e35bc75a8ed904be02343e8886902b639043a9850389624b4425e8edd093a042c21a85790a0613446e8d2931da125ee089897b1ac33b9469dc6871db5260671d8ec5007e041c6b0491f9c76392c76b891f130132968598ea28f271db45348793272525ee4bd87530009298e11490b4930342cc765497b94c600144bd81590646044c2588ca513021a1c72f4ca5817e2604343821b1ad23b546638e3b005e15ec21c803f2381298e4bd92d1093a054469d800492f7298c343897b02260014968815309461274191837306f6040c6524d33813201a2652ce5f1daa15ec6994a6392f6044c00284b125a2054c251849d064656dc1bd81031303260476c8e651c823b7473a8cc7086a356401f8031042647024bdc14b00ea4b4425084a314c625ec34392d1093a4de425e92930bbe044c0028d3b194925ee089898125a2127425e9293000a12c469d897b1cc935662be857b20a525ee76c857d12f534ee08a8373102934ce72f8ed51ce2331c71d80bf28ce52b2652ce7f1daa38ec76584d10b9e2f3a4bdced91c823b747418ed1086a0834268897b16f9298e0248d3a930302fc0618f8082271a0408980d5130228ae2c7848c9303044c06a8681091a044c9bc87090b261d5a335c25d0119160e1bc80688aeb00f46e84195816a02ec6a84113800a044c18f832307761a042c19375032a0474861848d01a2054433587530e1226042ba8e668cd704741b9866a9303257c8594575815e1c2451084b10aea086c25887530e86390c7698ca926ca041c4cb8ec88aeb39046528ed11cea15d40838213132e4304763466b92be20522bacd6f1da239d46e48ee104ba11b42b98a62832b1a042c18113097a1144224844f091a24d400292d109461274031886d015e0c8c0ca8e4f1c5639846ad8e65042e097401f84390216440a0cac4b1000a0efc1dd93a925a2128c24e84bd25260544031886d015e015c19186811302086c64d819514561ec42ba92d10dd21c2451083150f2a04b43358639036a318a515c57b1dbd19ae663857b1ad639cc5158e80832b02bc02b849d059e12c4335856b02f204b4af08c6307fe19f449d819493033b742bd8ea490db0dcc081466b998e326c10d886d007e19ac6b58981295919ae01f866b005e2df43e384cf1d9d21b67168e39123252b2335cd5d1ace35640188b7c8b0721d40028113064611d438483150912160c0a8886d1a6613fc2c6811d182642cc3358e66a1674a4c20e8e7787ea130a335c0bf1dca3b4c7218e770cd63a142168107145534ce00288750912160c0a8886d0e12044c19184b126f2130469980bf0176356a699c56d1d4a326c10d84751a66331c244856d06f20dec6738c130076177c69e93e09d9b575c0564d338ada240c6998e2b1cba2df601f8b7c9d4b39947208edd1ade3b4473a80bf198e00fc017842b09a2084c3e3486d822a21b22c1c48910ea0014089831f06461c240a5809308a212f4261811d0b06128c6098e9d030a0114056959718c53a8e7708e4d1c82247c7684e9d80aa0dbc0814e3d94aa0b4455f4d61806652aa69dccd1005a06bc85a4575998e578409a8c9b1a7636dc6e28dc7007e133c2ba4d3b807a4602663c107021e38f264dc439085a3b32135cdc900da35ba089c68102264544340811304d61c242c793790ead09ae06a85930919044e002815901a2044c08e826b0de247d404e90b5268608a44e6c01d00d121b602a836f1029044e089815880e31db44e694a90205003612e8a54800b0014006868700e23a820f3c043198d01c60f380d500e245f21ffca5305a22af20f3c0051d521a040388d3b07760efc002800d105e4dfc0a8868103cd04e63848a210eda1c94073849f11a204e424680571931079e43687b11caa35841ff85731d4a05cc0bb87991c66)))) (q (q (ReplayFast.packedGroup 6 0x140e340800501ee4b4425193790e121d743ab95b706f20dec24e81030e2a0c8c08f83bf0f621a8425782f5015e140c4338e5f0af23982433c57b0afa3b52281d2d1093a128c9bc87090eba0decadb81030962140c86989031c56393c7328e61007e042c3494503a5a2127425193790e121d741bd95b702064b4424e84bd2526140a350c14b10b657a2283c57b1fed133e4718e52823f4de4384875d06f20dec38a832325a2127425195b702061d5c25e84b10a0e047c0a886a10ada040c26792930d21133e2b681030b0e38c489a84ce823f12f4258814b023d216e02280c500d1047e08f8e968d27085c8e0411f8ada391c9498e3101ba047a283c32305de12bc17a80c91102015c05781510ada4b4424e86f1097a04b463192932aca34f4258850321a61a4a281c4b1198e064c3f887f3239221a42818c9b0a0e35ac28e8dc48a071fcc4348ed90a0639023e3c227045a0caa3a0ca6325991c5696886f102b2044c69946a1808a05dc69785968d2739947278e611c56397410b8b7c899f3a5c7348e951d26357c7188e530062085c21c84cf017200fc3e346919d263a446cb8e311b7a216c7474605832617a605c80b31aa5118674a8d5f1b7a23c474740a79cf23a1c74580a71279047e7498c9b10ce3a3a089c01d23ea4d0a07bc0050d0203dc1dd809d02b2044c3aa874f0e7e4ba4192822b0c06047c4c48e98823f0eec02b8e7312f60bca089c3bb013a056438492d1097a4de4378840918a24b3494081130ea2321c069897b26f503de002868101ee1d4411885e901ee1d4400286811d320bbc07b87510e82533c34080f70eaa00143a893a912be3a942cf8c751d3103de00280f70e9e047c23086810bd35bec74c44c186b243442fa9616823f03dc3a78005023e11861178e98823f03dc3a780050d02047c0d2c2ef1d31047e07b81a50e12047c26186f10656434434086030e7e257c33d90b30bc1047e4af8681000a1c2451080f70a22145425b8461060e0c143a78403023d11863a793970656343ca7984af10d906962ff80f70a2a1d3c38480050812130c37884a109460cac0e78681023f047c016893900d1047e02b82f51d3103de2f483bf12be1c2434092d1097a4de43ad86f118a20cac2df973f21a2180c00e80f70346047a07bd2d10de20cac25e85bf18a21a0430190d10e124de43ad85e9077e257c07b811f8f6219e430240f7a5a21bc419584bd0b7e5cfc00e8c510d02180c868937912be1a4417780f700d2339c04c80d90b2e05dc0a840f7823e03dc340870912be1c5425e937925a21bc419585bf21a23144301869105de36cc0de83fb0bd20efc1d285e3000a0f9426089d508c21a4c0a880870d420694a538e8a8d4318fc59a868b2aee2952349c3a50242052c9bb847503522294451907d0f72201c34981a511522bd487f8aa8834b2e945248ab3034a2d32349c63f166a295449f883715611a4633d8605a52617822f4c709064a4b343788305098616fcb9f41a98d26181434840a79cf20a846de40058d020b3c00285e904621d043aa80a702270eec96886f10942128c97e8603013a457432d862d2b4232da053c0a70bd200143aa93a90226456c34086a124de38e448681a907fe14dc91346a18bd200143aa837b014e12f435087410462044c1678681097a4b4425186f10812180c33d897b121a51bc06a9387058e43440fc89df18d6021463140a7814e21e61dd92c8814f044c8ad85e9000a1d5425e83fb06f608c42f18681014e49bc71c863f00d221e41d28b352d9638f243cc09902b1029e2f480050eaa334c25e837b0dda1bc4374874104620b3c3408d3706463a8c05396cb0c05029e378897b2aca21e40348c63089e029c06c4ea38dd21bc43768755097a34dc1918ea29d4b15ac4f58ee29d47102422a8879250134de0ac90b50b7e4a049a1867b1a6d334e2f480050eaa4b4249cc08f1d4523f631f864111f921e6378956510f118a667683f88bd3044c8ad8005127218a4378849f18a214442f48ecf1a2517a649c85150c521bc496683bb000a0cac25b84a30226456c2f18ea51c7217a40e78cd29d4b18a4378832b1272127c089915b000a0b3c3408ea502a23b5c02b808f018a3ad276bc5110a2a31440348ecf931a269c764c53713093a9649c85110c521bc49668005065612dc1678681029604b4752805701523ad663181b1039e06bc163867b15153a963408e81891a116243cc6ed0dc61ba433d897b18c601e404181508c53044c8ad80050bc61c243408879074a0eec26183fb0c5249bc31f8b35269638f269dc305060e32646359387010921b674087618c4246fa314c939000a1cfc08987610a221c2443c886d0986052408d814d059e1a040cf8ea50c520c1c69d4b3591fe1bdc8f84629966a0cac6288e810b7e522c31484609d4b09340cf80ab166a44cc163486d90f20eec49c8113000a1a044368e390a2214543b08ca91d020c1c64c891f1d4704b40a84e818e7e31449b387d70c0521b6002893902261c243408a2110da0544096812b0e7e32a49cb8d3ba69634ec64c486d8e12130c51088790776001449c811322b61a0439f8ca910da4d2c48f8d3b80b625ec3014879800a0b3c34092cd064a1b941158d3b10f24ba43018d131ce758a4ad04e3992120b444754d3b82b2027443cc00502260c9438488792115) (ReplayFast.packedGroup 6 0x1c2451084b104d645cc3a987b1004a008c055873b27464e0c20f820704660c849b28e311b2e3a1c7478a251d1903860008071018e1a0417782f501560382066c0cd20b610b482140cd886e10a48274071800201c405ec1a1232d02c605880bd1bfd01c6000868100e25bec06680f7023e4b44251849d033a067c60684cf2b6e040a267c00509623a4c74885790d21047e002811b033e357c281811f008e01a208fc0f7000a1d4c6de8d97023d079e10e8034823f00bc01e851d0fa238c47488e971d0e04248a4407180020684340937500e1029e70293531b3101c606680010e12001403887410de2130c0ab805b02c204b466883ed06f20c94113846080e301c405341138e120de43ae40a781ee0de441740718002068400280a70002052410480cd01ee00143408753022601c47188e911d2e357c6de8d971d0e00fc21b851d005e042461e411380b603343e386f11a7503369b5808f000203340a680f70226069c08f890d25a1047e00086812df600142c88e9882271a04000808f2df603dc0028e99019a053438487b10e4a047c968875d0de20464089411f82361d4ca378325003a133a047c001029a079a000c0f7000a1c2408f808f04121a4c0a8800100f605bc070881502ee298c43a858d123e42cc7188e951d2e357c7479135005e02e4a4187f31031247e0028f5a902b023c349800102a201ec070811f000a205474c887502a205bc384858514f5245648a80b90182365248acd7d017a3d4a40ac08f0d2600040a8807b01c2047c0028e9904d7016c3848a2100ce247a070c05b0f8e019e3788307193100063498151011e047c0028681000209ac48a80670b1a3a62033c681011e1a4c0a88159000209ac48a80e1077e019c08f80f7000a3a643a9895f1029245607080670f8e0c049ba8875020509ae349811f0002023c135851102b2001434080711d3109ae34981510002038404780f7045a1f1c372830104d50006047811f000a000448a89df1d31298e340937493bf023c349815100b61f1c3788307025a326248ac6810b1a4dd22f4c5e91bb602c46be4001811e047c0028001014d21a643489df1229029e033806500b61c2474c87c70dca0ca2000c11f01ee001418a875300021c5405340018e121a4c340811f0ea603dc1778c170001277e05e80b71aa124566c280b11bbd21a605c80c101663552349c08f00ce019402d870910d201cc34989df122a114426184a3093a318c74e8a49838e0caa48ac9df011e21a434987c7023e00143408e990f8e24540f349df811e21a4349807303ce052c02d8709127e071c195822303760924a19493f98c6130c075912c923f1f1c02d87090ea645cc39d832b0de6071c63148698d02047c04781e710d2247c4ef893f0a05277e00286811d3224562888071877e019c3848a210f6245cc4af94a900e2040c3c986f11e42087c48a491f800a21a448f8e98927f16349bf491f823e144404781e702960efc34095e90f6122267ee83351fd521a6047805b123e1f1a135c7091411079e02d891f0e81023e08f80050d02023c0f395331d31079e02280f7000a0c543a98515218601a405780c9014d04e67fd81e71fdd029e74b8e530d422224743408f811e0014053813904d63a6434082ef1cce0a5c43489df1b9509ae09c80a7011e09aa454c72b1fb509ae0a8817304d63e0c5778f8c84d705cc7718dcb1ae2524c76d4139814e1a042578502814f22a40478159077e054408f80f70e12288400286810ea61ec44af85150e761db40738815027224fc524851501b201a402487150f3209ac9d180a6927f04e434080f7011e05440ac83bf1152047c3a9895f0a2a1c2451087b10eda1cec073881505de0bd4057826b8e12000600089031ab6397c7158e551b720296732851d086e00fc084821d1879000614b895f12720004052857d1b8502962be8d6900da1752050c57d1db1000e2be8e3a8003064c3f787f10fe61f4c8e480a10006000413590b3127e064c3f787d312de02946b484671acd04e634080f7011e05440ac83bf1152047c3a9895f0a2a1c2451087b10eda1cec0738815000a12bc09c895f0d021ec43848e971abe394c743802f017224e410e8ab10f323a542b981930fe6520c5314ab19c620c549d18e8b066a2224423cb5f0a6e2d5240ac8150602211a53dce911abe394c74a8e3121621354531d0b31d1d29267488d5f1ca636f4a498e9493bf35c453d8e42927f36fc8a48dc2814302840458d4e927304340838e32921b1bc4089c11300d1023e340800501ee047c454808f2dae3a62281c0051d31023e3848a210a060efc0a587b112be145442d808f2bd123c62be85731ff1023e3b685150e12011ca54879300e201a408184a1011e4dbc79081af0059140e3a9850291c7173c56648a98a22047a051ce471d2236f40518e9490db02cc70f48699cce219e2be8eda8e2b4cec7378dfe8d433a442be8e528d27011448f4503864a4b3418284cfa3ea076a08fc0f7000a1c2434092d126f21bc4251849d0eba1d5cadb837906f6040c38a83bf0646047c3d886a102a2133c022807b02ee318c0ba95d7286a4e0c102862d0375133e340800501ee4b4425193790e121d743ab95b706f20dec24e81030e2a0c8c08f83bf0f621a8425885031ca6133c74b8e931abe38c47348cc7087200bc05c803f0d25)) (q (ReplayFast.packedGroup 6 0x2e258800b1ae629f4281d4db0a061a82005c033007e04244cb884329b60f9c00587d1011610746c146939dda3dd43498f6f0bd617b4864845f0cb6295479e8bed0e83439cab74693821200fc6c0802f2206095479e93fb0d2643b22eac21b0426086410a8fa280db01b487085d50fe20b44a0e46a180661f143e8808b0016210a349c3371e851a4605780bf018602ec2468d84899f35f47a78ee91eb200d46ed802f021210cc3a041e786ca006c00187530a221d3c0008681099e3a1c38384b10142394c0868e971c62357c746803f005e10cc0f345038fa24e2a267d08f08b1028610a80a086cb006c00187a30e761d4c288874f0e0e1db4000868107f6013c0ac815126ca0e640738365078510be086948e86cb0fec027876d23ea100c32d842f03660064873923d06a60d94016442f8cb61ff41478243270e00b402b848c86b72cc40ef825f8b621bca10ac209280e3eea050c215043a3e7a00dc0030ea614443a786810036028412f835b26fe3a821adc68106b602fc10c868126fe260476c435ba6fe3a4212fc0a10a221a049bf8e5e8143006c00187530a221d3c1ad847500e20304086825f04321a1c7638e41006610bc01f80a127c1097e74b847504bd1156913926f0a6e0ffa00dc0030e761d4c28585110e9e1c1c3b683fb08a2013c9b2801b1d420d6e74386871d4d06667a686871ec1006e00d81b30331097e08680c10d0e10dc10e86a11316261c9f0419980020274047d1f503bd006e2288001011e397c00d814b013a1e6a00dce911c9638ec05f801b066a3aec3cc808104bd023e22880010332052c038835b011e0ef40508b14833301c40cc835b9cea1a1c7344199811e390408680c11c9a028406e8ca503321e6475f408f81821a1c21b8e31021a0d6c35094ac80e3394c3438e6480071e8c28a80010d02000c04780710ea614449b88ea0811f53cc113808f02b2140c0a841e7a90a1f02052cb190bca2c5a038c69100061e8c28a850b0a221d3c3838681014a079c2618d4509424dc40388e70880304dc01640718802095471d8215021a00fc22a822100e235a4762910308663b6222ac41d1db2305c73f8ecb066e5b62200c15102b2000409783c283cf1cec3838a210eda02940a881590d22043400187a30a2a142c288874f0d024d941cc9371252639c40ac8001078609fc12a9377254a079c057840083cf09543b681e724e221a4200ce3b1db200fc10a8d69220610b476541e785be0f8c3ed8068814b1e8c28a870700021a040678005014a054c03a84cf00b6079c26186f118c606ec121824905dd079e067868100021c1c3d180a50e7614540a98a210eda039c0028753096e0274226845505de19f40f340a5814a1002348c0030a221a049b88e5e83cf1db437995ff0c720aac0dc9776835b010c0208efc81c3197ca5d4035807e079a002c049044201a2001c7a30a2a1d4c28585110e9e1c1c0008681006a023c1048227044255bc00281ad01c2029449c80c108ea1a440018e2d1c5e00c402093e08d23030401f8691007e030401891808d2335742be802f27c103860a9817501c106b621784370852374476340e19272030434980e11c6639ac2be803f186d038649c80c101c2205471640e180620c5c71a8e7b007e1eda002c475096238ac72a8e651c9e3944348803f021200c419b81ad01c2305c002946b25263972070ce4f006239540008681014a054c3cf80e126d11a4623a8f71086e10a49498f7881c3000423f8b14814b28843b6814b04fa0bbc1e1867d055a4c9caaa89c8806b1c1c51087a30a2a1cec3a985110e9e1db400084b10d021a44070815902a2140c052893910622114417803110da36dc6a7803f006a440c6e0825526ca0e641e1486d807a1f143f98294908b211475382171cd5211610a821d1ce920c621b84771b924d4c6b7482f9b76357401e802f0e8330f428e40a58d22240c6dc8e2b1ab6029472a40e180021a04a79840102a6133c10482212ade03843cf8741086e20661de8e748e8324e43488741102a38b418b8e34902b00fc2be813527c11e7e4508e55062e393a070c69301c11d066df8ea71cd615f40c9803d0f3e1fd2349c57d162903863488e2b1caa39947278e511bb2042421b879f10620382348c0b7018236e2281c22704f2076417783c327f6092433e83970599133e06796d7220201a4138867d07c62642200c27d05de5b5c1e1867d0442092c1ec82cc81135104044806d1bad09b613687d0816302c46af436999a203aa136c845080109ae79b89db1c39079e01e8dcc823f085c1088f9281ef030443640bd9b9e380c6fb8de71bfa10cc1ad408f808a368a038c0af10d2011403440059cbe3dc472a8e2b1ab6399472d810903cd000603880bd00020eec00292d10de242d43a08071259a0464340809d2b0a0eec0ab826d023d001603881a1000a023c74c80f700e2046c00083bb0d02034c1798241013a055c08fc15f159e4ddc4c840f780020eec0e883790649023e038800107765ae434087b10ea61cec19281d12b0a034c1798c8104da19f4024943d2bad01c643c800180020684340800100e2031c246808f000201c4063804501ee20bc08c8582811f000403880c7008a046c03480010342023a070c33706d1023e047800101c201c407b80050d0205740b5816902c6055c74c83bf0412) (q (ReplayFast.packedGroup 6 0x239c8fa95671075239e6fd8fe929623cba456c50306a6087c0cd88e68d071d041d28681091a5ae408d818f09fe0004167800504f209fc13782cd06a6066c31c8b2f087611641fd936505ee1a0c38a89170d1e22b43de858116ad1a0e597925b10761a843418ac5157614dc55e483b907621d6a538b9490772cbc31f86a10df6222c46591f910760fe455f93a7158120ee5c893a7171d0fe611d88f513e22d621fac6232b3d028e39d850b0e9e1c1c3b68001014619e4af09063229e10741fa83e681471a040018591033e123441d873b2bae1dec3c283f910ea26a40a380c5290e115405149a9935227260af815693531a040cf89a890eb0fe4001883b0e7612e443a815f127f02740ab48758f421874316887505210fe634080030b22067c246873b0ef600040a683f907864ddc8a743f9800605342858591033e20ec3bd873b0e9e1c1c25c89c90f2e47d4000819f029a0524a4395d9139205a41e2925b0e820e94aeb8b2f0d0212343b684ff13be06f41398285247a18e4689843b038a1164b30893f07f60bdc5048a210e6209b41fc8b1d161a2a445848b130dee5722510cb2f0d0e1a143508683157e2cd45624a098f0a028a4efd387136d272634089a9891a24869bb87a090771cecaeb8003033e164434082ef05e6089c41d819f0d0212344904875828e03140c6483b8e76575c340800305de1d3c0cf82f3044e066c08d80052ade1dec285883b00060524a4395d7074a0b3c27f8b2f04da1cc434788a50f7223fc5da8bd317ee214c5ef483b88ea000c0a684590e76575c3a78003033e046c002956f165e11d434082ef2bb21dec0a4948724b61d040a683a505e6089c0cd85910eda00041fd936505ee5944952943508760f1439886a10d062afc5628ac10bca2cd2350cb0d08f22c52341c7310d061a845c78b3517291cc631f863d17e11a0e34186a1172217945c746a184765a8ca85883b18ca225218bcf9f1fce0c5c7ef43bd9d121a1c1de44b98e9e000c0b3816502b6067c02385910eda1c1c39d94350c4e52a450486810c4e18ac30e84b902ae024c482887526c912e6340814d2ca10fe637f85bd1096229c464868911163112136cbed179a2ebc4298bd880071d4c0014075805a318c1fc40038002000c03a84e70d42045c3a781730f2212e43cc826d0e621e8c8fa800103be41dc38380471351270e219842d20611a863a78001000601d40b9879109721e8c38384e7022e1a8408184a309851a86383804712e205cc08b804700021a844e1806902a2054c04b83c29387011c000823303de26a6261815102a6318c04883c28d4305cc08b80470d4201a406781508d43088435092648973011c3b683fb0972013c0a8815327261d3c3d18a0912e2265e04e83c2930f04347504731804e06cc081873106a9260e9208bb4869f0d3c48fc1b7040d242e4858eae922b04041f3490d9efe377c2368f7692173a8418b8e70877b0ef47d544b78c7e4f8c445407580ea12dc3408511286a1874315890588be4dfc22b48a195a22b84579885315cd12de03a850b0e0e000c08b87930dda130a03ac73b0a161c1c0018117008e1db41fd84b7009e1bcc9c98793020601d40a8812d10e9222e37d974490f32e445cf8b9b10a62e8203ac0c5031201d443ac4031a0921b60218041007a37c2422d43f044e09e494c86f2908715cc6d8457784f20bba2aac79b0aee06b2017c033005e359212fc55526c2097a40ac12f02560f0c0e6802c8fa320543e84831a082109c81b4575808615d2417ce2b02123952416c043007e3c7a40bc209040a3eea050c5d50141205605f89148fa3245406180bb1b0915de060857713864602018c031005e35723e2c5731c351f062be857320ad1edeab790b7069706dc1a583128f3f31bc40b8a54899f133c7a6479b885224123a0c6d914411c5638a90031e320cdc7e547158e2a3c341998efe8e2b0cd419c8fc28d431b744e4469380663b12348cf2520123cd44458fd28cd71894b9045038e62242a210c0eb18a90f9e2d7922486db0f840c540c5818a01cc76643659dd21a1c779426da7f65a5c87341e7818256ca0d6c0c103261fcc3fa87c5130624120a0c03f035902d605f8714811701c472f405180b63412005c00b0e29006e08396330321002e06180b48007000434087070e9e144428587530e7614543d1800300360d940f386910baa1164005808b1d3e050402884331b3a01b44988e06828312c40a089390a0505060198d75007e041c421899707ce10746cd408b80021754258810d0116265c0a084331ade043422c80010d0201b449891f50eda3854864845f0cb609b46f68b3121ce55bc210426d84ba26a45298a5b1c1a14dc1e1939d14a10506a6d9474811747d4000808b0282043422c868100da09b44988e1084db11642f585ed17da55bcaf090e72192117c32d8a551c7a09740f990c31bd105068fa8dab0bd610b42f68da717c62fc45f690c90ae614dc33c845f1b522f64312865b0f3238f47cd82c8811700048fa808b1c6e0434a3e408b955e1d0409a400b80163952035c4330b6a09b4335400b88b247d434086910d26002c7b7843321923bcc6c5845f0c3a189432d8141105a4724045851d0cd601ac6f18f4129aa0f8caa0414180a247d41b6836b066e0cd47a48e5921ce1e647a091a104ba0504529853714b5) (ReplayFast.packedGroup 6 0x1a04850848d050e1e4c1abd4c12f650a1e00180710e7642bc41d8a208407116401284432581023e001873b00e250d434090a1091a4ddc06290af031101c63cc807102e6000c2c2820327460fdc3ca874f0ea61e8c85081770d02301417a848d13920a1c0a5808f08b24e1c94982c92bc2081438a8b5716be14ec5a84287864a4e2486789a925ea0c1446e408f87ee000c2c290a10d02301417a807102c21e640b9820327461e443a787530e8e12343b6814b08b25304949889f0de60c1404742758d020fe2101c0030b0a1e8c1fb80710f2a1d3c3a98747025e0f0c8508681180a0bd4246876d1352080c14381e104ea16acaaa9592850f0f0c4858b1d161e14ec58a42038b0a0a1cac981e104050a1e3ca85850eda5304aaa827504071a841e188190f99023e41795e104060a1a038c3f7000616143cc87910f2a1d3c3a987470f4642bc0a98151012642843408c0505ea12344e495f3156257a4210943300e20c5497193a306ae277c3fd808e86af0d5c97a808b14ce15f45d68bd717d22f8c25c8b8c86af20bc3b692932aaa578415c828782823eec23e847f08f62eb2038c2970eda1e141e1837f050e5cf412581d92aaa028403889df06ae023c72f80bf130101c66a2882f00e203040c887ef10820f3c75f857d086e262c9f04ab1822e1462042c44301091f363e68e88955f42148b293fb13c529f613685e51722295c5d88bf709722f6a192c325219d01d6635912d00e929ee9fb813d227d0c96819832487ef02741fb44218dde1bb421049c980b214621fbc7a707ed001e19b800688fb11dc04543f7800611f41fb81590d0242846028a7b139250d253dc67d05e624da23ec3f7135111de512847d08ee2eb24d4c15902c2055a1fbc09d0f4e0fdc00194c10c5e187c34090a1135115d601f8574948706b44e193e094170c14195483b818a57a21fbc7a71416052c1fb450387e253b21fbc73b07ee575c34080032142282c3a3873b0f4612349bb8e812142196c3b680830d02123460282f301ce146402c83bb01464a9401583f5102a102a214c429086e3fca1fbc76d0006282c3a3873b01ce1a043cc87950a0609040bb9307059a57f4982899118d60fdc41d45038f32000c3a3873b141630143a9874f21421a04179865b180a42843b6848d0a063284521845a8a07196c0b9876d01ce227c94986f32bc20e6428183bb00320fd422e4a63abc255bc20e802b03fd290e073852707ea0fdc4a24a0b813a28820d7c1af1415289609a91809443000c504d0af02a1277e5a88b550a722d7a4d4c48d08b5175613f9106814302842ea8f99042e3f7a4a2d0f704bd0a0630e862d0c4e43dc147427184e20a0431c493f8c3e18c414849398c464b6249bc61d2c61101e6318406905f24e441749179b161fb46f148f5a6ca11623c9c1170f2517663b6956f2bc243242ec48e78cb61172456c23b21f52226185893690eb08bca99468586a64fec342483b836e1bca408c6611839000e3a980028d0b2cfc6838068897308e41d590fa880f1c44b9c802c86af0d5c81243f98d0e49bc59a8e3c877b47941d38a5a86af402c19a8f26850f0f5499740b1abc21edc2719382814731ac9524003814615a43a780032bc21c1c859408f91123c12044cfbf14a5000e001859101461d3c3ca8799033e1a04044877b091a023c05885690ef6159c0b084ff00020d5caad828686af05840008357073a5cf41cf91130c4a20ec94c8b3100b656bc203914086af13fc0008286862f0d6c00c87d6850f392c75d8eaf23ca0e0443c40b18006164425c80a302c205ac3cc87910f2a15a43a780890e0e1dec047828706ae108c000831727f60b0c05883bd073a5cf409e839f25322cc4312825100b644ec92543bda3ea4fec3408e7b23ca49bc5628bf1172a529c5fb823b102102c60b083f901620e74b9e839f228232ac59886372ebd02c635091f501610c5e00185910972028c0b087990f221e543a780890e0e1dec047828706ae1db40008685062e556c35083bd23ca2ed423c8be8862f081c2d881b72e7a4d94a7583170d410d5e3b68001282e0d4c1ab8b3f22a60c2c9fd86f11a26341c0ab84c30126094caaa431790320c5c744945723ca11e460c85e5183520663438818850f000c2c884b901461e643ca85670ad2046c3a780890ef6023c340819f091a05ac0b084ff0002001417782f5059a0d4caad82270c4a4d74143871512162c0c57c8aff10a62bf2143c3530b22000414386a11cf61f368f28c2e850f1a84058c0b108f22d3a058cb771696290c40f8b78811f05ac0b0819f023600041e1973d050e023c12580b10591023e340819f091a000410387cd011e20ee34082ef0466344c71c8e908f9b47d434082ef0002077c342c2331a261a0e4b9847913190fe64a7847912890a1e59f89708113000c2c880a30e9e1e543c8879902c212e4044893e850b0a1ca594089829a0222058c005287902262b484230d02067c24685672d72576492d816b02c214fc08d876d00020e943a08683260e22b40448285016213fc4ef90ab0e2a2d6c5aa8b5310a62d3a142c707280a066c0e681d326ca520418940b18d0a1a1c59787412d72000422c92a507f64d9421d82f714421a8443a8b35171e0fe455f40899d2202c49838741074a5ae412a800113be09cc14286390876357c04487cd0fa6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20b67c58f570d0e3dfa05fc82d018202fc7fc482d9eae030c7bf419983323d721a8c18906a20612415c2e105be01a21a6c189030a0d341f2406b9eae36247b98f8b00d63cfa40ad03b293d1f5e2be86f48fa34c74657952a8f9b10cc2168ec28d2720b4349918113863b620e9c1d303351bd65f58a53171a59c45ab43cf8cc22dbc136d39f0d1d03de31e864114a9039638a91f701c903c61a98019062608cc4e640e58e2a3c64078900281c703545154071879e045c136807101ee1db4340872525e2481453481710c3a189c01480e501c64e4cb6f87d70e121c1c205954f0f9a20c402e88b088cb1194bbe977a879f01c407b920b04da1a04ad286f501ee01c4905826d2866061409092050c564bc41ed83c50d021f449bf84510a22145ca82809d2be61a0474c926f244e38e46518539079d17360e685cc8fa303dc03892050dea482c136861d2dbe0274af98e990b36115237ac6f512091f362c7937e8deb03dc038826d23da468408d920b0d021c9438385110fa202744c045e983be30422dfc12b025a194c675838b087e5cea1c5c12f078604ac096838a8ab30714420438b902a2104016426d81ee01c490285e90e4a03dc03892050c4e09b4415876d016a0e2c1b983f11e410e2e39280f700e24814313826d105602d43b6838b09131c243aa83790646140c18f438b8e4a03dc03892f1240a189c13687090d0220ac570920b07760bbc2ac815102ea04849bb848908ea145c1d89283016a0fec1d292a7165e108c1e2876d0eb2178c1f8832b05ee0e2c88f846124de38f431f8b348717256447e8e3907165b2434643f1a1ee0fc436945598d0201c407b920510564284b28426d90561a0403880f7240a02d42df920b26561464a8282ef059e0fec31592a7165e1c9427f92a508ea035c3e686f50e0a1564398826d159e34543464acf8bca2f045ed853917ed1b4e20593630da516fe07b8071240a16fc2f4c82b15c205622dfc07101ee481405a80f700e24814316861d0bd25b7c97884ff254e20ac3408ae107f611d40a8839707860a3c0de812110620e941e287250eda5224aba85bf08160fc41f386f5159d17a607b807126ee48120cac1950bd12b3e398826d0b7a220c84f8acf07164b5c17d8af68b7f16fc92c4ae1a15e163c9bb4acf97222e145c4885317152b366bf8d511ae6001c6bd4ab3820e390a558cfbb122e3d24267829d1bc5261e219842d2069047e76c811f130e06b2521c10d1d5124160d090ae8f9b145c3e6482b81ee01c490286810a2220ac521815890571a0403880f7254e1c9497892050a221db441587070c5618744829651081251fc545875894874ddc06a96509057189c9b280b484eb42ec2e0863881ef158413a40cd819a03dc9f042758d0220ac9bf8681105609d4418d0a109190ef68f283bd163909d652187550e0e20ac392827500e21a040bc9375234a1e7469c90cb1061290e415868100e21c9438387590a2a09d43b68179091a4dd48d2879d00ae108c31380e714864e4409680749487189c86080b4906318ac2048904850318b430e828f05020062415c0710e4a533c2b3868110564a0c04e82ef130120ae13a807102f21c9441542758ac209d20d6c1ad27c2290c4184339862e53b2199c339066529f6a60955494c7116432b928708ba288621f840a93532f144cbc5371775262e6be93531bb5247608e85188f8330a422a87c1200109d603882752506247439294cf0ace027434090a1180a0bcc03889819d3211563408454923b09d4504490ba3b62fa20cac0bf032922c6458815287f3196c14842758d0201c400083f911ea123439294cf0a2a1c1c8f6815302ae1df40b5816d013a1f4430e862b265a24148b283fb0d02123413a47c19f82173c7fa42758e621a043e08e9924de479413a48f58132227e0cf815487f314543838725113e12348f6874107f205b41ed88b1932e05421fcd4cf0eda1e7430e862b26ee115cb30814d28664d94201964d07f2060a44fc099033e0542420c65b04860a3a05ac61d2d1d002e05a800a90774ee4147482ba6ee1e72078c10906d620ac3ee80f101ba392a19cc339066e4012199cf1d1e020ccc789481994a60eb458a47fb86960c4c0dc82c68fa3033c880805b06511f36194805b05e51f0670f8f392036409c7fe838112391e5606783288f27358474c46a1846601a218fc6f30eb20c7c923447d84564a6223dd43302a110a62fd806887f34e4c682810287ef1d0447a432186424a621e7cb87178a29344588bbe864b175c1ac42878de20d6209cc53b0a6a2f7a038c7a700e1023e38483c280e3023c1fb800321420a1c0b883250e7601c4062875302be20bc3d1874f0d02123460282f52bae0f84af98a63040a108c7dd8141011602d41e7813503221fd422a8138879f02d41fc432580061d4c850808f050e057c4178681091a0fdc60282f50fa21e8c39d874f139201c4aeb83e107b604acaf9812d14c608142118fbb02820f3c04583f91d5e04d40c887f5027249bc8f28ceb06490fe64178476879f108c0a090a10d02301417a8fbb105e12343e889c909fe0e941e1845919d60fec045840b005610fc0ed845d006218ec1e78e9107fe29f43e043cf84ea23c421493e0850f000c8508c0513920a1c08b8068850f000c850873b00e21e84857867d2c11023e04780030e8e) (ReplayFast.packedGroup 6 0x5cc0b884eb057229d452180ff832203fc3f891c9011a355c14f8da485733ffc9c080a683db01b412a802f0d02123406a80af26fe131c0f6818b072e086610c829707ca0cc415c82d31cce006c2178f1285733c2400d8f5a843320bc15c80ff1bca1fb46c640ff832203fc3f782190fa6367c2958e08857338146cc8f5b057225ba0f6c179105e07b474c8a75122e3aa20f6c1ed14ea06443f891c9011a36946bc83351b3d07b67f68f09066a3f82036c681005e123494181ed0e96015c39483a5057e040472b806d04290afe0f6874b005e1a04941848d01aa015c3948287072e0d940c54287874a0f0c143818b042a0f7418084c11e410ae62368ffe850f05e49d182158dea277c533846102721984a968b8683db1ca401787590e0a1c2436e86db0d024a0c24680d526ea4dfc09781ed0786196c10a84fd02e2040414382c30482439c147428784aa0ae4147898f1f760a1c53a8a4301fe0db470742b9815e439ca348fbb0bbe0a1c53a8a432a0603fc512898712010a1e7e08fed1c0a3f84150893c842b196c382870920e602d4058845f21ce1f620f6c12f0d024dd4017947709c605e488783c30cb607b4161929b048249820f6c1ed0bb6539c316883a83db08144ef815d86663a12017c50b005e05d40bb868102ba1cbc3d080c50c3a18ac49a415d8d0200bc0b7815d00f605d40bb8045024204ac0a58131025e005449886810e8e206c51587b10ef21dac39d850f0e9e01141d282150de2327c88781ed0c0a20b20f6c681050e561c124806903da594416242878d02206c1d286f5082223c210ac68109fa1bcc10a8ced0626586c1a982b90c720afc33f4215805606cca768458805f0524098850b0e521d1c01740f19b0a377c486935281430854050402f8296143c3a7802f01e245cc0b8817901b24ddc22c82870de2129c26f85030816176c2e082d907ba54ec1ac42d9a70e4ddc3a780d9072e42ac16383e50f4616fc02d897702722632143d55709fa01a41f6828681e303c427284ed031503c63a3850f0e9e00bc340812b029604bc06c80f1008e05cc08084e1002a01a4097814b26ee1d84a1a86f3050e28ac62940f18a1e1d3c0c5856909ba1a0451580d906ae4e1c9bb87610de603c402481b718d644943d8402f8a1600ba143c05b025604b400a802d0de606dc0d9823281eb0a1c1f2406d8ee20e6469486f2805f1a042639375091a4dfc02b80af0e8e1d3c39d802f28ee15a42718179105e0d9407a8e530d0228ac40d836b03221fc48e4806d06da0cc41aa82d886db2a9c3f0846086d70b0c05e93fb06620b6600d836d1e0e087421740f58e8e0d94271882f02f215a429f873b0e9e048434084c7074a0054515881b0bd6240c64290d925322a9486b8575052e502405e85c706620b641b580f51ae60974773436b8fca20cc1b58d7f0d0e37722f5c5eb074a2a922f5c2c3017a4fec198891706db064400d87f51e163c4448c8ef686cb1dc41cc8d2921b102c632d83f508bd01ae37a80359f8a0d92017c681091a015c00a812d025e04ac39d874f0e8e02bc9bf9375005e435c0358171105e00d405887b709fa129c73187df07c60db43d195e108aa16fc1028c2904aa102c5668ab10bd6440a3efc681074a206c140c28107ba181623686f4899f2a0c29a8a7088db11842a5967a88c32f1c29a8be085031a041ff8c590a8a489a058c74f21ae1d1c24680af00ae4dfc267846121d2500426f860519d602c2035c12f02561cec3a78747031647ac08084e1017a11841408681074a28ac40d89d50f9a1dac48a831707fe316491394ed0a8a14d403544619bb63d5c7a8846d131500be340848d00ae0054097812b0e761d3c3a3937f26ea0484017818b23d6040427080bd08c21044140c76d0f461e8450e828108a9104634083a51036104455247cd94ce0b445568a88882315cc1ff40bd85864a6c93c90f121de02d401594ec80db364c28e8dfa805f04bc340873b0e9e1d1c24680af00ae4dfc0b8882f017a1edc2ba84fd094e01b41f1836d0f46578422a85bf1852205c12a840b005e1f342b98bad27c217ac2088ed08f9b35b477087cd220501b634083a5103601b42b983ff07ba1bd2036cd6d00da371a3dbc681091a015c00a812f02561d3c3a3937f09be18141f187a308aa16fc32d83bb2802117c3db83f28c0b1cec3a7874726fe4dd43d88a2b10361dac32b87de817b05c4417848d00ae0054097812b0e761d3c3a380af26fe4dd43f9876d0f4616fc23084df2802251474a85730c0a1fc43fa91c9017a14746af47f38e761d3c3a3937f26ea1ec4515881b0ed6195c23087df89be1bcc1a5929926ba500422f80b50fb317741f946878fbe1f8c8e487d92c0a0b442954365acf62eda135c1910fde1f4c3f98219085e0cc41f28297253609ac09a94831c26276c79940078d0e0d946f180071e912ab655685350a762b9a556cae30a722bb2552c68107fe489c62c8535170e425c55b4a89954a2b7ca968aac94eb37946c690a31ed9245e10c842e90374adc3d842d994aa245c16c85ed103529ce383875894d337949a98d8c94570efc3d849cd9c4e4d4c6da49c3a76216e24c0ca7514e62a22482c71127350ae615c90c691fb0f74a04405180a24a62160cc0718965e9c62f42bb87f6013c16082bb2aa920c688d91210bcd0d569fd929906a9)) (q (ReplayFast.packedGroup 6 0x1fc48e48d710a3a0ae46ea4053a1a20eec87340438086014a15cc7ef0fe21f748e4935901e50a063308a108073024c01c41cb8776072a135c7670951087e3218b34842b1c0c591420b8c9616620e9c0d327a906be31f96a8835b082c9ab41998bfe074a0cac21f035d06462b389d682b71c2c96940e587ba33a206dc6f11931036633485d0817b1dbc67e40a78ede33e2045c63719b5006e77c8d76801714ec51940078036001c3aa8793001600be340893080371d4c003400b8a16001c005814d023a1d4c3a187550e9a465cb11819f1826006c10c8459270e4ddc0348287058e177411487c107da53b2005c08b0016001c08e87530eaa31a40a59623013a01b40178219013201a41bc83c30ee20e4c50297850309022e0a8800b01b2001c08e87530e861d546348131025e00bc10c84590ec201a4646828709120f0a00dc02f000d002e340937f000e00bc3a687550e861d4c0a88131025e022c00d95fb031647ac080868126ea0ae41d280bd00160eec923401b82a205c4003808b025e04c408e802f0eaa1d0c3a982190b7e0afc2638195016a029c06d83311cce242c00d846d1e5902fe55680be81b70e9444280b10429022e3408151025604b4246841326ea05e40988007005e1d4c65484dd0e9a1d543a1875321b20c7c1a082c30116494c05fcad715ba14dc56a408b8272242a017c7532505006627284ed0309001e28580068017299c3e682d10cc22ab456f4007803205340058007005e0b4c73392f910ce242a039cbeb175a15445eb400ba506001e28587290032001c00580c500e5001e169800b000e00640a6802f0d0201b40c280f909da45cc3d887470e9e575c1ed84eb2bc21384276804706ae287404e834f0786026487b86a080e71a0400387b08017001c34085690f61001e28587a3000e00640a682d30eee1de43a7800b077e022c00c83bf06ae143c42d87290ed600bc27584df030e1bcc1c983c100e6255c22b835b07e608cc0f9943280e701cc02283ed057634441f2408b85a600640058357005e0534287885b04121d3c39480070eee1dac97c83a5011619acaa794330bb60f041dc80bf09c203f40bd86f3223a06dc16240bf830e0af41ee80bf1ca60a0441640bf828220bc37a81350aaa11b405f869081171ca43b583c10772022c08084e101fa02861f383388117061c15d943280170b4c00c814d005e1d3c39480070eee1dac03681850202138407e83bf07820ee41f3831729da0d5caa7815b0de5001e00c814d05a600bc3a784e309ca13743bb87790ed60e941ab809d077e0ee4049800708ae553c4ab80a1087610fc2ed835b1a8a15a440880f709ba14fc97c800b008a027c68886f508c201448ab88d710aa221c06d84712d262ec42f28bae8017139c41784e30aea002c04581ad0afa1a4a003c099013a139c28784e509ba15a497c80070302216ca19868507ce102c89e86f500a21c5406dc57d011501465a8853516a9001e0498099013a137427283570de6139c41784e30ad214fc97c84ff098e01b400583c505b210142e393fb03660144a7383131f76036c37a846103220664729800701c906462ba819108ee1fbc74887dd04d650ac78642d988160d6c00f802900d20d2c11942d38d024dfc00c415b87261fec1a640f58c4247f2053c56922dd0066285801881471cbcaef40198a1e028c07a8019005e11640ad816902d6058c1018b3681471ca416980f5003200bc97c83a502a24ddc3be84590432344c16c9401081600a401580a32a6e029c22a88fd28120f5c10a42d98e0a17fc3ac42d38032298c07ac02f01e90b260b4815084071ca40f687590bfe0afa07ac68122a20542072c58110fa5c0a00cc15b0d02454400c816b02d20394397892081cb056c00c80c702d2011434091510e8e1ec43bc8d13270e4ddc07f8203227a0b14056401982b61a048a891730e9e1d1c01780f501ca011c0b3810109da138407e8c950de624843d88a2b0ef225a400c83131a2606dc11940e582b603d4340915122e61d3c3a3802f25f206342b487b11456206c3bc896909c611649c3835726ee080c22e90d905920fbca7693fb00a20394169836d1b263fa450f8dfa85a70ffc91384790a6a2e9a072cfbb01c903d6340815b22a21d3c01792f902da059407a87b10e5e1e5c8a7845904060864689828707861c4c15fc40b2802129c27e4287a54a074c510421992c6274c509853913f503d60ad877b0ef2056c3a7868122a205b40b287470e7625a4515881b08b24e1c9bb845d07de102ca768c0b27f6107c16380f509f9056e017815081ff24c449a807b94421162036c18309ce0622017c14b0a1601b401786811262298c340806d005e24c403d816f02ee01140978761270e11641ab872901fe0f0c952865b051e0fbc36940ff8e520fc419586f126aa3342036c50b029600bc0368681025a15a48b7861d2dbe57ec0b8872f254e594405a806500ae07b4874875909fa180c37884a7193e0e2c0e7832a80db04c4017806d01fe05cc0ad84eb029611945348465139a15cc5d640ff8292052c03680ff005e298c0c5839700161ca4263845903da1d641438255043107b639486db20e613f207fc06d005e138c0bc814b250620bc005938726ee0b240538e6701fe095422a40a79ffa11a4053406d805e1a04246937f015e0354036825503da) (q (ReplayFast.packedGroup 6 0x133e3a287390de50b6e16d970289832dbc3c344a98e4e278a1a9c1fd06a5112e22585790af63d9a244c42d207911fe6d7857d1b0d11de6ac8f810af23e1a1e7c0f7079d11b62b785731ed111a60848ef088c31be437b86fb165110ce601843315b90146323805088a718e403c97248897408c2be8f688867309c5b58ad3186510be0fc82c6882743945f444119a8e15ec66e43fd8cc2426c29043f18b461da417d955120f103b61f880ec87e71da460043f18cae1e0a1f7cf6b0af640a21f6ca4d07562e1a0e6c1cd00c10fa612493ce87a30dec2c143c186f60de41cc43bd8db61b8c3ab43659a461d5a159c36505650e66245806887170f940c1436d848600b2076c0ed06d704c40a94369af063e242bc8f8286b71c1c96542b386b6250c7c2429585660a521b2c56f0ae615c47be435b8af615f48284357a65649ea1a7c6f70d750d360978154869710f4438967481db5b3c076433596260eb452842959f1a15ec82e40ed866a0a5419a834b01d90ce62d1863d21a90ace2b785731f1103b609c8bdf17fe2f4c5b2871b092a0acc0768b1d17fe0ce43d893bb17e2168c17d88f90dfe2b140b1861517322fda159cbdf17a612545ff871b16ca04e462e834d0566125438d93bb17e20d3c076c15302424c8c8e580ed16bd0d3e1de8b1d2bd60bec56289f711aa24b21a6d1770002235446983bd163a44dc32d809d05f605544fb812117e2148420490f286970cd414a853717c214dc09c8bc90a921c6c1a583390f624eec5ec86430dee23cc35d96b31576199c5aa923517b50d2e1d592c914a10ce680e857b1ec90cd619a833917962fac5c68bd72646054c5ab80190242184496b4339866a2f5c5f48b150a722ef45c68be917962fac38d88f9157a0ce43d895eb2776294c40f8be2867347842b5901e866b2e345f483ab2592294a199cbe9171a0ea458a42b78d320ada194c7fd00e90c861b48074860b0c14524431f88a61ada18bc6992a9d0bae22e86990c710b9e02783fb013a34aa172c10107ba0d4a16ec8d723f20aeeb4390788573112c15bc6a30c710ad6826905f0b9e3f6206dc64d2cc2036a159cbdd0a6e2fea09cc13913510a565ca853717150a1e0278433084e34d213fc73721b9098e41f94c4840714ec5e341ed8f463e420cdc2e505ce01a20ccc2e905d601a20c9c3c916b905de2fe925882df062c1cb818482c71d9438c9285231903fe33b80a9260d03ce32685fd1a46122c04c806c81e34ddc35a408f811e5bd42859623019303245e28bbb0a6e2ef2064c13917d214e45eb40a182024e8a047d6230a16001c5e1800717ce001c29a8bdc810314dc5ee407b97260f2c561406ba0fe24b2028c64314a9010e29a8c5a804b14dc6154007800e18bc30f83172a9a013a00cd44d17d5001e2858681000e00641e080250e9e1de4021953f222e01440a680fe80a300640038043004a1a041e082ef2c461e8cb8f82b30ea60ee418b83a500d6139c1a9807b0dea11e42308051170a59c4525407b86a61c5402886f480d700640038043004a1de43b5868107820bbca3696230e9e5c7c39983f305661e8c1dc8317221a0e9403d87d700d6398a03dce5f01021bd2021c681000e0064012874f0ef20c5c02180d3029a42fc88b806d80f61172021c681000e00641e080250f461d3c177808f09c64f444088019000e1a041e080250e9e1ca43b58703077e1374422911721b2138c273853f2c461e8c3a9877907720c5c1d28043029604ac0bc8339066a4e1c4c888890141010e34082ef20c20b3c263806d02a20f1415a82ab07ba021cb6b8a7d041203243cd86f51a8a15d4417847908fe45fc3f1857d01e6010a064c0f70d1e2294451880720e21e345e386f5099e14d41318c5703822ce2047c317000e0e9400c83b9077e0f04340876b0e5200943bc874f0ea61e8c047814b0e060bbc14b84c708ba11649bb843f081653b4b62822727f60ccc874832109c25d74064882f10d203c40b181931c760ae46b4416390861f1408fc51d0faa14aa047c68105de1dac0c4909102a2426415782b5055613aca798a7d011e032637a857d0ae2398a047cd4510da397c040811f0166370a012d2830033142c18b80070d020064022807d004a0adc15882b32baa1ec404784e5287a05dc0a8809d20c203243ca408f8d021ec40228317000e023c0a6816308b25b741018d12811f1a043d88317000e023c0a58881013a061c43a84ed0eb2032636e870907f9023e064804508b2023c394850f03da0ca2047c16f02a1009606482ef015a0bcc13f8199004a110c20584568033588c18b80070d02023c00c80d302360534b288459270e00140cd8991059a344c4c4828705dd066e08d872901a605940b681ed04320ca2047c0070d021ec43a795d50aee0bbc952827d033601ea00cc317098e00648f5806d029621a404784e71db60c7c55982bb0529023e1a084651759006600c834b02f2054200cc0070d02033c0a5809d2dae0b7400c906100b60f5c047832886970c5c1a084c710d205440b88e6715660aec0c9434186823e0c2b99058868315c42be8f8c8673052c22c43358c561874b034333908a170c8e2431f9f064a2c53443178d024dc400342d985560ad431c42d39c1e0a6c14f8df4857f1f841e88cd8857b0fa4213841881e703cc06e8e4480873bbc0218eec8577) (ReplayFast.packedGroup 6 0x18c4377861f18a234a402087210b6e0562020c055145a07a465d8225041215b4074942700821ecc213890a80ab01543d781e902f60b9c63a417b80aa1d443d68803009e0fec008856d0b5616b42d8820d02b205ec109837307760c8c9fe879f241e32e4027803301d2509c3d98c73050e4f82109c6310c3e350c2db420d80aa1d440f485870f5a200c008856d009e00cc2d685b10e4203a4a1387b318e60a1c266820d28a64ff465f850519390836008814b192204bc48a417b872e240a02ac17b03d100460f4856d0dc218bc37686310dde1b6402a875b145a32ec3d687a70b0e08246288225002214cc0a888b107465234bd682cb18f2109c48584d5009a335a02ac15100aa0dcc1bc837b03d21b8431386310db249f40a9817b0f5e1e9c11787e124ba339a0bdc6e10b5616b436c8757090e4a0202ac1512f5a0152075c6270c6253540bd82c480ab01543a886ed0dde15b410680eb025232fc1438c7310061214435420d850e31cc2b6804f07f616c42d79751005a011c0248cbf042501560f480d11a861bb42b686e10dde1b643ab84830462015407597ad072231cc2138183042608341a186c2884f109c027421381d2084c43549158dde42d4318861f051a3132486c959124a0ea44d3490b900621aa106c20d1915084e65a821290d7013c01993e122fe3354435890a8fc31f84008490b896a4772481c3b11a52016c02c837c872f1b843778d29072e48ea3f0c3e50fc2324a401d44519051656115860286370c6c9ba8cba88a7164c3ab85950eb5084e66a810b19590106020803f19610836109820d19bd0a1614284528f8729441c5c535149906b6a19838a8213331465680e9009e00cca1487c31006289c0d64107820e33240848cac820f041c0868cb29203092417648fda04e15fc8154253ae4a282c12941ff8c4a06d40ff48f198c612fa18fc675063d17563b886230d4a18e2218c69b0ba9109e21384311a61137e20585ea88d310dc21a8e82821f043c26f84691ebd001e003807090c71cdc1ac42918516537c14845d7880229ea2c1c58310c505be056816e83f707ec2eb4889879a2ada152c66f0549081e1698fed1f820a8470241ff840e07fa442c625242d081e4948206910343a444845d78bae1eea438c49d09f1160e14d8870864b3f1c7f1829d1c1504466638110851359cc1f2427784ee0a2431c427d864a244a117c27d110208bcb6b44e989d248a2088c583021638aa087c10f022121f621495488a1f143c03448758bea271a039c40525d900d601a807290e30a7c6f747f78fee2972434c22321e1219e1ed834690c73ef46fc485b80ca3e822e5c65b0b9521165698b2a84d30704322826890870f94816483b8e3e26ca305d1090c1644aa26dc6f1091e105438f88612212136a105c7ab0ce6082a236c14508d920ceb5b8b1a905b1c1c950482588463f3a40fcad31689098e1e582632d45206e63f95aa902f46348938bb08fc71f8c5ff48118eca19bc11b9074900f489c5ee47fb8c7a270a1fec49507f91fde52083cd14611fd61688ab68fe71fcc2a8854f18111fce60785531871135626a85510a9e2ea226ad67717550cf60f283cd0cce169417c871b032e22cca3d882509aa0cf23f8c72311ed1fbe0fc84a88fcb1c1c97f47e3958a0f345af41978cde0f3417c92e5032d1f7e323918688bb121c326845c8fbb19eca7147d985a22ae2133c64105a208dc13347d7847208ec51c47d587922d3a3e9c3dd2b151deea868bf482c716940b146f58c5618dc1ee877b2a820f74a8f86f48ef70f743bd86f4885f092421747c18e121f023e8d32b19791f36180832a8f8b2e0c6238c6683e707cc2fd95488f830f443ad47b7822a4e523d0c3c916a911ce15084728f3711d4b33435386be0d4a3c9c7050ead1dee0e7951e8d0f17d4343929e8ef319ec0fc85e08eef1be437d8b0e8e8b107494f47398e3e4dbc43193a28e17194c38544db89b644121b1c36307ae45a43ed8d0a8e6707342e2840500591c4e25092ca8e17102438893f480870c2467780430e5648ea37ac447088a1f6c01646d38a7e0f148b640d9882a036235bc5e31a911ad60c096728ae31b842b846a18df65cd2349c6fb21591a461fd821e8d0f4a4c65046858df61bdc59d46558e4e1c149e5464b99de1f42311c24b2cb902de05b95468c431c8c17f91d08c2b0ffc5f3406b879601ac45f46118812328a302c54d182917ae2209460836f06dc6a645738de215ca2edc02b083917469b2845e8b9b2e345f583cb1579170e311862b0d61170637287588b7f1b6c8c7400d801a3f8a212c42522ea39da2ccca731809160e6638e608aef418417783c3265249ea021c70727be0c242b94025804a14ec0214573995e0e8a292c5250a6115c636c86ef0dda3eb22b7c22903b1018e031848c845f08bc3ae4025804a30d21f6c3ed178900369188fa7001a36822aac7f7191914ae311862b0d69021612680848a3b4a4c864946081e3193407845078c4a18b435a41c5838a06ea281cc63259600b2276c6550b9913ae32186f72e99139e75884b51d59044608581111dd5137e08681071e1d137626e84df0afa15e46f0829d1e8d139632d893922ba117c1238243225911b6b4f949e87df11b41f744e18af215ec6c244dd8a0e13747a944df9e8a141c2bd8fd1053a386226ec5791ea9)))) (q (q (ReplayFast.packedGroup 6 0x2f8c05087b117d214e45de850b0e0e000444e928f0666178c34840a18b4610f438192b714a65a341a988d7162a02848ac43538dfe0bec31e85a304725db41d3952d2d1a070430d9159231a2d5c4108319078a2f9408083528c1f157cb21441397ae183cb60841281430f14050944a88272f9c00084128c1f2f9c3138b15281a593c1bf83330c1e512c2e68be9298e1bec31f973717c9183e17d81290e0a5c0c30788d511a625f45768631063a30c2318c4930e0228040b1871d18c2531c5bc462f88124a3a313cb152c9e0bec5d68a53087a08e41d386410c36189c285849d0e0a4a3c9eb8b57298e2202313cbbd01be124c38089bf17c9186e1bf8abd0b9a01ac45f883f0c3517ce2af856917d503062f9920727f6308a059c0b3018211c2274c50d034213a230fc4a51a2e44a2303d6ab0c4a25a22ebc1312a3917561e6871d2c3117463d3856125e116de180930d0b6348e428c45af8e521c1c2d6c49d04fd11ce20a85a50ed2125421e88b328f6226c42884730c0d16ae17d86fb07524ccca5e45918c8e1dd22c6c71b245e153c24a91888b13198c44b4571824205ea227c43d02f5056e0de815a86db091c1b64449889e1124143453397160eac52844f189e228f2292c88916a114163d08b8a89e32c345489713162d13a62af8fa50de21cdc08083dd2cca13a2277c3cb157513a664f81f706b9133e0998400899b1c7c06c401180221a5a18fc011063d10c60088430896b00442ea44b3802213a213bc01104ed12be00887b6890b00442e843e980220fa2241c011279d120600884ce84e3004413842b780220ada229c01127e10a16008828485b3004416c42b980220ae2175c01105d509d60088274885f00449ca4427802245a2210c011109d1046008977087fb00443df43f18022582a041c01101050e6e00890bc872f004427843918022543a1b3c01124e101e6008807881cf0044073433f80220cfa1b0c0110d4d0d6e0089392864f004498e432380224c1218dc011272d0b9e00893648597004446842a9802243aa153c01109dd0a1e008863884ff004437942638bc645e20cbc71d032d097e32693e4845f189431686b0844b19dcb4e421d95760f345aa4211a13a2b92107d3f70bad07fe37d86f7162d07ce008830327e227420f4c7d9149d05ee2a783fc825319bc13141098a4a2312083c6ff07e103fe15481fe81fb1ab43e840e989420d6a066c2e301fd023e080827e80ab19ec217404f8cf607ca020d503019900ee323894c80671c7c3c5401581ae333a008c04f07f618bc30f845f0c3e00ec3c18015008200cc0088591028e1d0402a4041802a004402783fb0dda1b6402084bb054e051cbc48055a3160862020c0330022013c1fd85932f6500ce008804f07f618c4377861f2dbe34ac173814d028e0e84377801500b616c42d581db216a0c8a00ac01103d2035400a858f0082120400a80410e9e00ec01981e90022163c30f87830dde433c54386310c3e03a41468322808300ec54380330022005408d81e901aa01a430f87830dc218c437786d905261d64115808e8067004400a811b03d20354034803b0c3e1e0c318875307a222dc02a4015802207a406a80fd020e00545308a2c802b041c0f4801505ce05ea00ac1e90022046406a89230076187c3c18041002a2a1c3738571009e0fec31386310dde16ac30f828d1a565d443f489ab084200cc626812902ca084468d8583058e2b62083c1e900221b8436c875722161d6a07ec1e900221b8436c858908a501561148a8700a903a602783fb0dc21bb437385ab0b621b640ef825f127e02440a38c5508421d0407e8c04811f0c9c02ac28d044900ee008804f07f618bc30f814d08bd00ce02a804e80230044165831b06c2015c01986af096500ce165822f0dde023c01983270b5616c461f889280670b2c117801106361d3c1b08049041e012c0238107287e00cc143820f020e33240848cc28067012c143804f006600ec02380e9230108460278ce50b6a347a107c20f043a084467b420f9a32083c6814361845e0b2c04786310dde187c1b0832b0f062a1c4558323989a324218dc2cb0dc21b641178759090607a2165c08f0dde08bc86785ab0b620b2c17381de8597023c30f8783045e18c41469439124a2c7454391e5192108be0088753194d08966268d20811f0044047804d0e82272428c8117009e0fec695814b2ea21082047c011009e0fec653858d2f650136286808e802300440268a2d063607a2109d4e9189908365c68a5307562fa20bdc22d0d5e12ba026c04d02f605641068751042601061738040842707a41068213045a1abc17396d6842701340bd8c91025e187c3c18914841b01340bd8411009a07a400881590b561b8436c87570906187cb6f85b10e42509c64887b3041a0b9cb9f420d8e4218c4377861f216a0a34638813b150e0e6c07584cd13d105ee30f804f07f618bc0a5845e809b0134641857b193903ae1ed856a809b07a440180111906054c0a8804d1a1a1eac36c92b7009e0fec37086270c6208bc645861524ba5d44210812901d60b1a026c0d1231601341b3804f07f616b461482192ea2108408a8129124632fcbd6804f006631cc2138d01096a470202ac4b51939010602783fb0c3e16c411492f28023015451681e9197608ac02d84830db21b843ad87ad0022) (ReplayFast.packedGroup 6 0x135c24b85718a6e263224bc04b008e125ca70897e892f049c4b989af0a9a10f40228047092d135e4b9843d008a011c51784d70b3e19244f987af145206842b881848c93012c02394e08b3f278429a8a1289af25cc51784d70b3e25744f9459f942628bc2a8843d0096449c24a88d3226e148409093ef078a1ec401988ef1445135e2a8843d008a011c26989f3092f449c24a88d3226e0684b448520824f13ec09395731405049e324812712ba25444e741278c92049c24b8631234227ea24bcbbd0b36273a093c1272ae6273a093c56d12e6011402580472342281c4f589e50116449c38d88d711aa4654430859f008a012c023808b13ca0124710873b0e9e1d4c2ef85c313fa183c88284d7200e125c09346498a7618c4ab989fa8c6326142cdc045008e0684b524245803a14e4b2089b111a600043dc8927210652f444588ed12b60e9404e824508b210249a244fb89f6166a307c049008a173c6f984671fa5170e02580452096389423390568b7b1c9c4bd45a193de158c4ff459b8f4626ba27dc7ad0b365ae44b983bf131a152c3d588eb131a007402d81d900b2015c0248045008e0bd44cf84fb08f238e416882c310020f741be43bf877e54022cfc4d10af240fa2cdc9730096011c2cd84ff09ea26344bc850112fd16764f7850113b9166e022804b131a25e42a585351c4226144a889c889f7012c02284fb1fe1134e28484d28a3f012c024867329ed145e331969489f738042338ff889e30bbc62c8e9889db04bc84644cf837a164225dc70919a209fa254c001170d118638095ba83f307e4254445b8bca1fea0fcc1f9134e31342b683a50262110432d809d257a116c2308c7c895312a419941f983f20ea44868c4d074a110432d809d257a12ec5c98461026231f225dcc4d121a0e94340845b09530e940d0836a88c31a7449b41f988ba2c4c58e81ad03f1117658e81ad0a6e0cca209c23b082505de324817688b74af404e937526e227042e5438d8a3e0e3222bc65f08f2560427d441791fa3db2200c50b00e102160498084867b49bc74c43378d025bea14cd1a5084509ee8e48cc084bf013428c4259822a526210ec5371625069e10e8be0826f13545f0854d17a9022e4a48dd280e701cc1da829880e701cc188813324fd01ce1da808b22be196c3b8807320ee0b6412f4073813a0ed41229345034e022c88888ab22be089c32d813700e600b4af5840526e2116a0d3c3b50116444412288ab22be089c04e8417034e02d40aa8405099d01ce099813704b200b434e807284bf0ed4045809d048a4d1488888ab22be089c32d96cd0622096434e92a484b3022c17980d327e6053c202840083f32c54b75853b161d06b6a828b1d035a2c3caba85391625079e3078f9c835b5b9c58981ad093a2c440f38b1f0a9e07e458c918d11ae00a458d8259232a2c6458b9701161909668fa85e31a922c320fcd505163a07e454882590c8618fc4198b1683f319ecb738b13035a127458881e7163e153c38d84a309421bc43749505163a2494586950d087a5bfc57b88d3226e41f49f581212a522c24ba58a3d064612a40fc8c6a84b306b424e8b1103ce2c7c25186e30db65b9c5899505163a068449282970cde48bc46b88d323f21ee412c827b162e1bdc47f83a52cc6318c12f927323ca0a66097938e84bf2c6c0d6849d1622079c58f96e716262c3421e817b0242097a13dd16508122abc2768c6a84bf541458e8763162e13c447f83a52a450966337922f11ae221c42a854f08ea121c58d8b0d0d1210f414c85e3067247d458b41ad835a2c7c0f3c7a70ac25b9c58981a1254e4294b3f859b163213fc588847510a62c320d6c5110e0e12ec1fd96e71626541458e876300522c6c31f8661035a235c46991f90f722c3421e8409162e1bdc47f96270b7a0e9411a81bd04b222ac51e41adac822c447d28af70e3a5bfc58641a3a7f655e2028c1a11fc900a63d7848700521804028850d0b3a157c26981a280a31ebca82848704be00a42f18f970a22145c27f81a12aea03ccb34853f12e6269c0f381ad00a1079e4f28539139506b6334841520ce12542488bba80a3276429c89fc80831c943d44029834216843d784870b861174067864d08ae1ac433b859f0a2200a402d801f0816018413d82ec805316843d784870b861174067859f0a2e00142cd8c89199e00a4395923f0dba4992014c5a1090e1ebc2cf85170332170c22e864d08ae14440678c89044e4d74205802b0052333c10480050a1a097c87483fb0d6219dc32e862d22f234f4a82856d2b62338402087092e621e540d6814b27650106a19886d105e18c41f280512d9e0e94020833d0d221a9c23082f90b92070419b8f931f2a079c79d46a794a21a5e29c8a4c8d232fcc5f68abf179a2b4c5d74461962614e45874041905e0104715433d98ba11845f88bd3178a2b145fb8bff0dfa30b419e446196662d1c550881f164901461e283e52d9e0e945af805108c21a445b6853916e91a465b7929c8c732c145808b0718f62c0a318c183025e052c15f8c4d1d55189e02692568c3719f43ce460f8a1a01c22f9c7630fbd16463238591101a0992269c04724a1132626984c91e55132e82484cb1e4511ce3d1928288271c7c23943538e520ff20a2c145103502862af85f32c9e15942b4853f06fe104c3078bad17ce)) (q (ReplayFast.packedGroup 6 0x47c4a0897f0e6e142427d40598e0e2574024851101b2007402b801f08ea016402d89a712b2267c4bf863f0cc20b0c000871b124a047c045927f20ee1b9418483c506fa446c3ae93dd11ad047e38d929d0d760f1429f93ee81b301243d691ec80db1324265401d80da007406c89a6803b047c00e853f00ae04841df96b9124a23ac093812f12b1049e02582fb074e08e484b838f121220fc46d918d234626648328940823f25e4036898d0a6a04c44c2401d80da263400e89790a6a55cc4c2401d80da263409389a700ae048400e804500b60efcb5c892511d607648d089850a8a540438583a50772052c4c989590382425c6c8811f1bd5049e29b853b130a46844bc406d8242015c00f8127043225e4269897f048a2614243806d133d0916093859a8433049ca8289a70a7218c2093d505134e049c2ab8554824f54144d3853f024e076c4cf863f00ae198449286fb12fe1c6c35d812f1219076e243801e824f007c0938487133d049ea8289a7000225e429c84d680db05ec21e897280af26bc03687a70f4a015a045c3ad11d5015e02b848d003d01b602489af0082147a024c0d9134e007c02b96f50919007e0458127133e00740ed8257134e007caba8985064e000420492b30e15007e4cf80570092007c022805b00da2494000840b08b219acaa7809d05ea091474c406d93260c5491e8219009601144b9846500ae012402d865b013a4a940369377270e0fd4b74943d05e508660228dcb009608644754257808a372c025870f0f024a1c492923d11d6264c10cc1c11f623ed4233897283b708644d7808b024e267c0ed8257250e269a12bc98d024e267c161853704ae2612161c6f90df625e4000892484af022c0938219133e18fc4c689af0cc21d940228dcb00ae012c024805b257a0bd44758e991c720b0c4b98683078a152c69f904322b20a0423588d704ae22520edc98d079a269c0ed8537257a26120edc9930c7a263402b8049003a007c022805b05ea076c74c82c71c722494161800112e61a0c1e2840b0a9640e47da85b505b50f364c9801d00b61e040ed82c726d62492163c8eb03821a0c7da421992e6022c093851f079a012c0228dcb058e267c022804b08ca125c10c898d08f2012c82180451b96015c02d856907c601c41798e99121e415228fc99f0a3e01c4852451f8096011c2ae94e087670ee41d943cd879a0f142e880d8879b269c1e287250efd06fe1688e98824f25cc1e681270116147c0df96df134d147e025808b024e01146e582c704320a844844497808a372c0258047092d0f36093808b0799125eb7c8f22879b0f341a38219008a372c02582c70542119424b81a12c9a04bc4848677037e1ac42f18959135e0f244bf89411a92147c4cc44978ad6242409887db293e15c21e6c045009611942af8045009611942b28ec913190b1e81384672041049e02588ef0116049cafb83e312e608644cc894103ca2422093c127135d08660228dcb009601247e784671fa9049e045804b008a049c2329283138a00a44de853b0a6e26c48d089b8824f1e1404592830052049c10c82c713c1086601480d8824f00a424b40d9931a14dc29d89852dd625e2045c1270116036410c85630aca0f342b8c98d0a7625e22b1c56b0aab25744c283278a7225e210cc08b0ace1e94045879901b2049c02c805b0ac60c9c198837d0432283c29b89fe84331dcc0008218864f022c09380d90f321e942b485630e920d7c3c88057008e15c44ff894b27461554193892f0b5625822b8d7750ae214dc506457192fe169402b80470e3e125429b8a0f129e18fc9d18555064e24cc34989648ac72cfc4a08049008e1c544b9857113f611e44ff44fb893a26b206cc4fb01b2267c3d185628b3b1c0c95b456381161c0c29f805700b6195c9b594e912d24adc1d282f512e625644d7866311d60124022952d124a250417d812912120f7416140d989f6049c045853f1452284c2b197751446159c501859d0ad227144f9843d10a61c7c06c85010bc617944f091f51435167623c89c48ac7049c3d844fb824e022c3d587a5058e278424bc95d079b5bac2b542c7945e012c4778a23142614fc16389f30a6a159450142c7a31a2354430850110762712122c2c71c71049e0458127079a1eb43d7899f134e09142f185e51326125c26bc55b1309125e29c91f512f1091629f918d11ae465424b89850a7225e44ae897f1a92091224bc55712e642744bf43cd811615844d741279332022cbba853f0096012402389af0f5a1ebc2de8727134e267c2f085df0c7e18ac2f185f50ea2264c37b812712822cfc1ac83c506020c244868280824f242438e83cd10624a9471c408b824e1e9c4b981270096011c24b84d70116151c27d84f52be6279227dc4d70a8e53442b185a08117049c24b84d709f6167423c808b0ac701c42b189848117012c81f80451c36011c04584f51c42042c26889e50fd604c479a459d80b2012c02289ff0ac63f2428c859d1c4113ee3d2812689af57cc4fd4497892e150c4c64497824e5dd427d804b008a263424b84d71c42167c23c8003207e14d43a789d90c1e170a2cfd4d10096011c4f78a290e5e51c429c89dc89af13ec09384970096011c27f84f512fd125e4c680450096011c04584c7092e11e40388953207d125e4c6853729a228a2093c4fb024e) (q (ReplayFast.packedGroup 6 0x3a6a00bc67d25ee005a314c02d048a18a23d6c6df120d16d639485b48a13142403847a986de2f722c1c0011611158e5dc853917910dbe0008b1280130eec004956d0cb60274193836f0ac50c962c1832484ef054c0a8827709791e86316819528be0a3a332c6650cc62a4a226c1ed178509de22682768f3f024c03a426b84d6235c8c64783874e323cb46469fabce09a2311d51300e5152e8418a5487eb4a9404e83f48a8f2b1c2a38aa30e3a44643368ab48a8f151c311854b1569188e55e85470c462ae42a98ab48c47151c0808ab50aa24cf455d4547a2b22ad2240c70708a61cac240875c83ab1a5434f828682ab075402b40cf8f02033c44283030a8d033e1818783025e0e8431180cf02a911b6258846d037d1e561bd89d08f231e2c3c88bb50f2714dc5d547918f222f2429b8bd28f231e445ff853717c11e464238791157614dc562479195a62fdc29b8bda8f172d5c5f58abd17ca2eb45698bca81d715ac07583468f030c0c097878101a2227a3c1c22d10c91e061e890ce844f089c99b460f89a61ae2166c2cd0c1e4194124824d061a33b23bfc1d7177d1dd63038bd68ee71a040314741861658aa399c09d0e651cd608c8e3e8e6704bc0ab4547825e0e822a1c543181e150460445438a8e150c61c45dba14e451c2ed88ee8e5f0afc42147218812194c8b2937f08bd0d3e322834e8e2f4fec308471591461a322bdc4410af61454931470f8e4a1e4a19ec2ef06791bce1e18c4d1d6d1bbe206858c8c2f19b420a858c8af315e430b4611883a17820c9cb9303262ff22e0c6dd0b8116ce2d98610836f1b740db46218ed21882374c7691c511a9eafa86a683e71dc40f944e586fe475a183c09d09c90ae634c82b881b70c1c06d42cd87ba0b32361c3010d85170e08f906a89b710fc9da442b8856170a0e2c24303890036145800c86430164190427d8e4e09f213ac6e309b5078613a81e08dbf145402b458f8dbe1ba427b444b89aa2eda1b0c58f215d01f603e8360857b50dc3f384d1057910660688056844308840ec43f9885a1062146c6610cc62eda0e8c44b02f20aca04dc5710482196c1fc828d0136074402b46ed8e6a0c3413f46e78812255a20dd28f21d221c2166c67b03fa419430782cd083602ac24646d3a2321b4c3c346e18e525e6236cc50d0b2d1b0e4ba90650c1e4ffa107c4ad005904f609e820e8d5b145c2c488a28d4f0274b4290e70d390d8e09783628d3b0b8c120962c8b131d9c21e85888afb1a44a82857c8d232f1c29a8bea8d071ec4278457d97fe11fe29c8bc6876708ec4f8404b809638642be8de0837f0ee4a8081bf11722f0a0dfc59d037e259c5df424b8d020bbc74c81ed8fea29320dfc24b178e293434087a303da0bbc0df8ab684972eec1d985450496235c8ab96f116a245ac5dc424b87662eec23f8a4d0bca2f0439386610c7a168c3b588870cae092c55b823713462e9a125c24b0da20f5c33d93bd00b60a1a334c703077253a223fc5450c7a5cac45388a3109641c48bb97032de21c5c1e2866908fe2ee2334ca4d26322c3a1d9c3b31779197e23c87190a9629ba0f7c4950a9e058a0e2c1ef0389192e24885a50e3e217a173c48d05cd19261d28d4086df090caae42e58f0a00d48c68bdb03fa4db43a882e480130dbc0e880088c63218441d461f826216d2308c1bd21ce2164a8d42198e120c0c10c9730865b23bc39385f70e120cb43ac84e3180a42841bd8c0c8b230eac11c85908c1f040499245ff8bfe07549ae4609910a1684bc341cb839601ca2e1c435087241022dec66f2e1d12ee1d3806a87130bfc1c4401d803a12ea039c01d00e513a600e84e8828b00740a245b5803a187a1b6c01d06d9083e00e820e802b007400a45ab803a1f022d0c01d2215167e00e88f08b37007443e4429803a10a2287c01d0a1d164e00e873281fb007407e457b803a18422b9c01d0ae5042600e8108878300741e04503803a140a190c01d06410d9600e836487a300741e84399803a0e62194c01d0651139600e84e4833700740cd40f3803a03ca06dc01d01b5066600e81988ae300744154569803a20522b1c01d2a6d157600e87948aab00743254407803a101a03ac01d00e9147e00e8c1e89f7007446e44e1803a25c204ac01d012900de00e80368527007414944d7803a246a269c01d1a45132e00e8d12839700740e544c9803a21ea24bc01d1a11123600e8d04890f007467f447f803a2a0205ec01d0179119600e8cfa814f007405343cd803a33d21dfc01d19e50df600e8cf081cb00740724327803a339a17ac01d13390bce00e8ce285b7007467041d7803a075a163c01d199d0b0e00e860884db0074665413f803a04fa12bc01d195d091600e8c9e80cf00740334219803a325a0edc01d1919076600e8c80824f007445b411f803a31fa06cc01d18f9022e00e8c7680d30074636405b803a31aa02cc01d18c500b600e802c80af0074034404b8af615e46ef404989c211fa023cef50afe3ca2022c66104d9007e7808fcf09a23f5a00ec04900ae25fc2af8045003e012400e804b008e13d42c7818480af012402b805912f2156c4c285392a0a269a02bc047003a01140c2805712e6154c024801f0b1e164c025804720ba5dbc82640598092076c06c8049003a015c02c837f134e267c31f866105860004492890d2126) (ReplayFast.packedGroup 6 0x181cb0a841b16a901160d1859d148a2e2c20d80451691068ea828775171904d605e95050a3600d4a8282d50e06167418a81a3026a0e941094135834604d429a8b872dea2e4c1728b910dfe1d9438181bf047a0be438e82dc837f06fc46b96f11712082e0808d8e837f07048fc880b263220dc2f1936d1555068e28d81be826b146c2ce950514a606fc52240bd8b3a068c09a820b017a0ebc522860714a206fe29a81be875f068c09a80bd081e58541d796f517250ebe0d18135017a103cb0a9505041614fc070804517161d94381866105ca2e441d78aab046e0b44a7483a5076e10f45c24045ac2a1914b1181312dea2e245c28b930f6611e45c880452a3a1f7a207c0e10416103c20d8b490c0e2d5220dc6690e3a1d945c592832c465bb43d58b89091e2e4c88a96f0881f14fc070820b047a14d438e82f90dfe1d9438192830cd21eac5c38b9305bb0b748ab423d8cd22d22070c669171d02f609a81a30a7e1c0ca8282fb29d20e9409480bd0e82038428d823d081e2afc5ac83af17d9103e38194e901c2146ca82856b009a1ca40d18135017a08f429f83a525061d0411c82fb02521eac10587650b4619142078499075e2d745a786610a6a10f420d8b50893319142d18765156a19b429a843d156e106e38b87c8881f2d6c080853508362f021fccab915860e3ebb69640847f2d745d18b52847b14fc94182390f564634bb68bef0c8209ac5d740e18a7e068c38194e9074a02f43a0823905f604a409a80e1231a234c83e838f2eda04845ec918321124be43738bae81c314fc0d1870329d20e9405e874105f604a432b81350b3a0c54a82823f2c465bacb7680390de21b8c25584ad005a0fe4070823c87f32afc4dd8bec847f54145ed8b55075e2aea11ecbc915722d4c2eb8bce81c31bfc2d1823905f61d94263871b0ad65bb4220848f0f96041c402869e817b068c17d870329d20e9429f928302521eac32b81350416167452a8a59146208f4528962302625bacb768441017a293c5258a4d091e19ec28080e114ad08f62ce92830f56296409a8a550c7a068c105823d0bca197c525423d8a36068ca82859d25061eac52c8661026a295431e82fb0e0653a41d2853f025228c447288e904161d9452b831d11ae23544698855110e41f41d78a410e3a43f447b8619047e08f424c849b092a1ed4525884d08f211bc1fc96a8875f0b342b5431dade2468c2de8a4f14820b3451842e58e323a6c9169176854f070437f880f1071082e29f859d2a0a294c5f18669171a5db41538be5041602845f396ef17950a9ea82859d075e294a09ad505026a0a9c16ac66917190a9e18a859d05aa0a9c09a82e512ce2e42172d6f505aa588c09a81a312ce0b5e5c28b8b0b3a29145c986410cbe14d42f191f5170d0b5609a8651034614fc2ce95050ad6181c09896f5171a2e4c5228b89170a1904b7884790e36235c46a8045110e218416896a91556178c4e3929311c22e4485484150876050ca4f8b86826b541409a851b0ad604d42ce950505aa294c16b850b07150b5ea82859d14a6146c381862f0f850a9e39487030ed617d40ad9117054e138c0d9856f0ca90b5609a82fb0346167418a83a705aa257c29f950502520b5c5f2853517810b5e10580df014214d455b42d58e060c7411c82fb0ca214fcb6f82658e3216943d5918d11aa28045e18ba70c8209aa09ac2fb0ca2068c3b2853f0e06167418a9505026a588c3948a5117560e9c941957d29d219b4026952d02522d5455d8265104604041728bdb083e2eec27c88d50b4a1c6438088b4826b0bec0d187650a7e1c0ca8294e9074a04a434882390e8215ac941870329d20c542ce957d034614fcb7596ed083a123c371815b026a2e9c5d8870102c504d63d581a30a7e541433686e717ea2f945e796f10e36235c46a88d910c21ef409a415b8bea177c9fd9116826b541409a8bf517ca2f0423c815b0a02050c8aa82d505ae160420794ae8dcf123c8c6816311aa1c045a88bb9156e0f7413a46918b3a0c54a828a5314a2293c51896eb01be292c5268a570e023eca325d6f1231a2f3a0d1c1a30c965bac5f0464b8fd254140d187030a361024373928f0ad5068e5e381a317c2541434841a38e021fa4328950517d614fc381859d062a181cb118b9717aa2edc3b482fb0a02192c5fc87270bea21d4949911703464a523f4d5050b3a29745f5853f062a2fcc32287e9178e15f45f086072c465bd45cb8bd5176e2ff41d384910a0203845fc86572dda00e439386f1095612b401689bb158e316447d88af0a2d1fa625887e90c0e06fa3f4d5052dea2ff42ce8a5d17e62e5c3f487eb093a15aa3f5c59d14ba5bd45fe8b970fd22f8411c87690c8a168c38182bb0dab2edc14686d48fd308e43b486450b461c0c098849f051a527c15d96568fcf0fcc52a4741879253fc83f887e8e2f127415d46d5887a1f2218cd0852afa1c5a154c70d0ed60c641af86d50e820aa402d865708bd0aee42582ba85bb168c46a88b505b91f862778b8a8b5b1cdc2d647df85a22aaa3edc43d09991ede33687b68e2b198c2c487148fb30bbc4038e988aa71b244378520808b1c6c2a980448fa304b43e0c0ab01090996166913882b719041d2880b110e056c13247bf8aa209aa23dc47b03111ede11c843d0eca541cb0e883f11a65d3a3d9d70128b2))))) (q (q (q (ReplayFast.packedGroup 6 0xf9415f80212022404c7988f6304aa09c42bf87cf1b41037631b862505b20ab40c14077845a216c3b7831308a612ac1b6802d049a0bb2006c13104da1a64351844105ba0b943a4873d0ede06e425782870d5e1e943a987512dda127c25684ab001a06c40da824929da10741f282bf201a405c8098f151f8e3cc480785cf01ba0af2006c36d005a15bc126807700c253b41f282bf00190b96019826d03f106e616e86a30ede1a6422082870e920d4c0dc9129229a314c09f42dd8ea658940ed80d50f5e1e943a980ec85af0dcc1dd931085ab00cc5f442bb80662f7a0e2c30b03890aa61be8aba84fb00cc1f642778cee134c0cd86b284d71cac92684d30479029e33b864d014e15aa134c0330de509960198bd2814f04c405342158e220c62109c0330f620cf20adc27d09e9011602c801c8067056c019936b008a2c444af8b0e82b74dac109853502b6011458941f787ba452c0fb8245025a02ac84c41c9825e0efa0dfc619071900ce10a804502b600cc9b58b130a6a2c3a019c04502b600cc3d4906f162500ce01981c9037e1e8c8f641c98002456c83787a317f900ce9b58045161a00cc1e281c909da2c220e4c045161a00cc2ce8a3d04720f241e58af7152201142ce8a3d161a1c6c2a0870d098e195cb7f88d304ca1904b7a81c884cb0114586866d087a1d9c2ce826b11322c642d19139162d00ce336843d008a167451e871b0ece1c3401996751632235c469907d29d20e941dc91f316122c5c36782392e0908f60ed8a72809721840a1404980921fb402541c9808a2c6a0add623008a056c9b58b1082b71c0c0e4871b042a152426396f50b3a04c4132826902b645dc46b88d5110e2184b7594e926d60e9411e87410c82011457b8517161e5a9c280883b2a3a2c6211ed36b0479056eb7a96eb17860724132912711aa218446b88132dda12ac25686e30de21c0ca7483a526d65bac32b82690c0e167438d82150a925bd43b285011076050c5fa840d02b600e401689bb0fae01ec6a096a7147e2d0454f82a508d65c4a134c60726d601145844265a6d60114586423f8c62235211ec0450b3a28f210ad36b042754140228b14839357cc9b581bf808a2c7a0d1c117085d04d624886fd0c4104a65c28ab5078e2d3a083c50517c1037e36b8276817b1044186830b0ad1011623980bd020e0114ab98be0808b041c05e859d008a55cc5284045817a037c8d080bd008a041c09a83a701be04a4b7a859d062a2f245ee871b2ce25bc447c8b552eda2aec3958bd907ba4214204870b039208541aa4129adea588c1058bdd2ce22d5206fc10701be588c5dd8701008a02f4a8280352c460e9c09a96f517ba59c45aa81010c821ca417d870302522aec1668bdb17560b9432f816317b2178c24792872816189c3a984f681bf02f408380df2ae62f2206fc71b008a02f408381350a9212ec18a96f501be06fcb3e81a2837f123c24892a91775037e2ce85a30b4a55cc55d8bd901be2f6a0d1c0bd008a041c09a85490e360bec3b4957317761e1c3809284826b5414ab98bd6820f011405e859d2a0a068c0df96f5020e294c5f383a70cc204d45f282131796082ca968b56842754142ce8a532dea2f9c32082390a9e09ac5d64135aa0a167452996f517ce0c5409a8bcb0e36153c25d8abd0cf6302c1c78be2826b54142ce8a532dea2f9c32083a70416512c3db8bac820f06fcb7a81a3008a02f42ce8545020e2964330813514ae0c7446b88d510aa084c488840d27b2292a109c59d149e47cc38d84950fcd04d60d1859d037e5bd40838a590a8a011405e8719231a235c46a9195026a293c24a83f314aa47d435b8a4a826b1674488840d026a22f42f28a54820f068c2a281bf2dea011405e83a70426041c5fa823d2dea2f445d9843d0af2185a083c213008a0e9c11c81a30a8a06fcb7a82fb0ed202f42ce8315047e2f4438d849500d62b0c33d8c0b17de168c37f81c113ee041c50b87cb10120fec5ae881d04d20f7404382a8847f5bd411ec20b0e822d72109c045074e08e40df81a30ed202f438186410cc259c411e823f093a082c1098b4f0b4610f415d87c8847f47cc17d8545074e04a4b3896f525060b5411f826507f10b565ac8abf04cb4db4a86874f01d108f611e8045074e068cb3886410a8a06fc05e8b5b0416192c46b976d110e2fb45d896b123e908f60d180450a8a19843208239037e5bd4a8285a505ca09ac8c688d72d1a10ec3908bae8427082c09a8b58837f1674a8281bf0716294a0dfd5050a3600d4b7a81a3008a0bec1bf859d062a08e41d381bf04261c04249823d17c62eb45f3843d0c8226fc3db8be501be173211ec59d2a0a146c01a8535042708e45df8bc3174e190413581291782037c55b41bf874e08e417d85a30c8a4a0c1328741025206fc29a8bc317822d4455b976d059a5bc45dc41bfaa0a2f945ab8bad17ce2af421e90d5059a2f2a0d1d6f50b3a29740228bfd03462fcc0e086ff0b4619041d3823905f61da440786d4834715f409a857d2a0a2ff45f5851b17aa34748f991f5176e2fe42f184790fb504d6a058703009a4b3a070c1db0c4d01160228b970c0e0ee45f0846d0af90116a82804501c22f8c4b38b8c81c301140708967008a02f409a80e10a36068c29a8b8683475bd48f982d7172104d633495731715011609a81a3008a) (ReplayFast.packedGroup 6 0x20604082b7a15e460c0b091a081030b940408be6847b2f4420a8bb2814f08c40cf80a682db067c11e87531d6e013408d816d0292015c6029487041e3b8a11ec00d04790a261d58a58847b1d4c11e828901a63a62144c753047a046c0ed927b1d3108f60cf82cf02d2046c0b687430a1e0adc0fc828907c208f477142898e6a525c14442b7874a1ccc1ed9559056e3b8a287c16d02361d0c1d281690a1e304c0ed822905120f6caac80351dc50a261d284f929b21df4144454389f2150c0b4968107c9150e8b882bf1d55148e3b2854908c225521e4c23907910bb685082ec89bb068409783b102a5129647f8a5488d31c1417984690eb5127e09f908888d317f4233445d800209a2099c13302a5116e54b8a990a6e0f2a229c45d1625111e711857f1c3d10be55c932916a50bb660282ec826b168c09a442b90ea4a4c94f44298b461bdc31043c987925d5487e4411860210442db441b844a114498444138e4e10a43ac43c792fa234c1d486cb232642020c1c16f0fb20bbc0c18e98875f15142a483ae87131b34364907484030f1c3fc838881af0ea437d82fb0825019603280d70402081a00bc017126d01a623480690856414a021c05d0086064420cc4b101910f5640c82d4808704bc1ea805d0086030c1fecbbb177a14dc08a4313825e4c7a178c88505e208ba131c313085e106c1c5849510a6448c23a8262872b14dc29d8bba819f0ec406740bd826202f21c6c95f08390d1647787070a1642ca18ec0d326f50bce3ae800b0ead0b0eb30849681c31c142fe80e083f71ca408095b706020dcc43888632b1207ea107c9eb00e2534410742b7930209841d68d1d05a908f668e8332841f150c627860518810716395823c834b05bc3ec81838a6e18520b7c4830349020e14597092836106201bc64d259a00dc37580db01261a64041815682c7198c8fc88870b721a24ac781bd08ea0b3c1fa41198cb6027422f845900b6071419340b78ee204bc0d18184807b00f405b40a7823a015a04bcb2f08b5008629a82d4801755cc005837d0016046401087a506e6025c1f28565014d025e3a4873d0016025c08c80210f4a0dcc3b78565026221742578183014e50ca010c1190016119c3a4873d012e0de41bd83730ede159c179939107fa12bc098802110b9046604b800b06f20dec3a9855b064e165a00ec76f041e007204bc00b001b0de4265400b801a025c22986f105860e541e9800b023205b406e82f28017003404b845305860f4c42d81310de254a41da955f094a12b41a2876f093e1d4c1ca83c5091e06440a884c502de5234297853f0ab6119c47782b725aa111c0b1800b118641c42a3400b863a420c0058a34863b2a5429d8a9885bb1d8c9754163874e0fe41c683cb063a1c0417c81628487290416e824303722b4c10d444789ba1e2a0b7c4470a4605ba229c0970ede003422983930aef04c4061403380661e422b7c0330dc115a601986828a8300cc4b641f9806607e222ec03308b914c601987c48a5700cc31c40c980660322106c033041914a601991d88a4f00cc3f144e580661392283c0330aed00960198024886700cc21944f980663132199c033066504e60198138817f00cc05f44f78066260a22ac03308a913b601988b089c700cc43c44d780661cc225dc033114112d601984d6893700cca7a44998066596a248c0332d0512260198a3a890700cc937447380663192236c033248111ae01991ca88cf00cc3d8444580662fc221cc033134110d60198a5a886300cc4d2442f80662dfa20fc03316bd106e0198b72881f00cc57343f980662bca1f6c03315890f2e0198aa0878700cc5cd43bf80662c2a1dcc03317410ebe0198c3a874f00cc56e439180662cf21c7c03317ed0e360198aa8871700cc5b3435580662e521a9c03315d90cf60198bb4864b00cc568431d80662bd218cc03317490c4e0198b80861b00cc5ff42e580662fea16ec033151d0b6601983c2857b00cc5a342ad80662d12138c0331639090e0198a78843700cc53241b980662a320d8c03315e1059e0198b42822b00cc5e2410b80662e7204bc0972dd904160198ac50a762ada04bd573006612ac00683c3095a0db4378873d0ede04c43a885670ab6148c3d882b7072210c4a6e8673012e0544082816702da1cd42fc835c812f0db41418097012200b40dd81db25a902ee05d8c42820b10c4b1640dd9c7e525c0dd40c3823e5cf408483a3088a111c03bc311005900860628184801b04c400693ed0ace00cc3d8858b02a500360068021007f0dd42654021801a1d4cb1287a50f5e03b2006c00d0f5e1e943a98751004200fc09d852b0b8501a621b8439091100fe42d927b0d3608b425a8127022a01dc0344021801a1dbc39e87490ea20084073803f024e054a01fc4ad0a5614c2010c021090600fa03bc5270a52554c076403f806600840fc800d0f4a1dbc39e87490ea61d441f282bf2022405c809843500ee3f8c061821b01ba0c4c22983fd095e3c5401f810b072e1a043398869098a3f1c80785cf132a17c206ed0172022216c0158023072e19cc05692d5083e382c7e38325201e119c471407780421dbc34d86a508820a1a010c85b001a1d44283822d004201dc1218900804300cc00687510a0e49ec08a8105024e18dc31681f90f4a1dbc39e87490ea6039c256845301ba)) (q (ReplayFast.packedGroup 6 0x42603280c30aa219b405480d105ca191c21e80e301061d8c5e18bd11586144497d92d102822e4c250823907921f245ae83dd04ea1dea068c25501c60b941d2828901de2b0c86f8b928153019407180a90abe2444383850d251e43a46c780f90342450c193804f15850196054810917a2038c08481290186146c068806505ca191c21e871b102205062d1806317dd04a60688bfc8213020c4af8bc281df0eb40d640e381860b9429b8be681ab1cdc84a40d18a223e72061cbdd2dd602a205dc063168102a60418bc2814f04c42da408385ca14ec04140438086119c0c1408397ce55d45ee853905c9020609d810880df45444734063812a102444691f500c642141158409097a1b7c04c845922a205640a8812f05b101b63968679042901963f98c491841018e84281cf23ea08ac2048653120a12f4251805b22ca117c06880570a26018a023c55f03420f74037400f8b52003c66640258bea4a7caa5868725264fecac8401f803e57ec97885d11796159c13285371791007eafd872525e214fc041804700ca009414c801f082a02ec82485e30bca14043ab870f0e0e2efa00fc3470e4a186c3ce95fb003e0a64032930d004a011c38f85a5010618b497885d1014e0dfc0368081032a02a49b880ee81535ca4134406d867a2c3431f869302fa01b2053c01f06262e12040c06501060204392861b068e17441039371063a02a420b82a101a9007e032804701021c9430d91a50ebe007c0f28e84803f011c00f8415169d007e03287250c3646943af8025008e020c04095fb25e2030c0538fcf20920794280801f16c5030e29f80bb0bc617943878b5903ca2092012c0650e4a186c8d280250ebe011c04180812bf60d1c14c801f176610548248fcf0a0207945b4402580ca011c04195fb0e4a1e7430d8347234a174414c8025018608f482440258c56146c29b802502de1c1c04e87212ca22a2c3ab40c3808e57ec1a3823d2bf60a64032930d2042020c2808065010257ec392879d0c360d1c8d285d10532030c74c831d26e23dec2bf904281871c9414d80c31f9e09a422687d922260b2a032c7250f3a18b403295310e4a52dc8d295fb084601c427f804701060204978853f0c360d1c2e88129176610540a08fce80cb1c94a5b91a52bf6108c03884ff008e020c04092f10a7e186c1a385d100ca04a4071814183ca098c29b8b7080cb1c94a5b95fb00e2020c1a380250e4a02043ce861b068e46942e8876d00ca0c04454837326de3144b0b860280cb09a4315861d013a12144739651126a0c2c0324129a7b64b542cc820481c73f347e784150251011e8d283472bf6011c0388bf4808f020c392861b068e174407187070eae011c0a08e988153111c6f24047814e038c00f930d0e4a1c1c3ab94910106020430d879d25e246940a480a905360a7c023814682930d240be82d2808f05242688dd51e0205ac3dd8047004653520a4c61d1c463f5ca1981950f4236b47db825d14ad051e392861b0f3a4694061804304d1007e39294910e0e020c04095fb0c360d1c8d285d10eda1d7c25780a9028e3a6414d801e828f1c1c3ab8141a81e03be18e836881c7020c8d2838f0a762f0206acfd71faa15fc7a540838ba246940418be48187187414d829f1f9e385ca1987a0814f57ec14c4083abf6469421185d1175a10547694081abf6020403887250ba2020c30d879d0c3a18ac1a991a515d62b2c053909d111e2124978865d0c7e4424453868908ea030c57483470e42159c05f40c38dee55349d340a78bc617943878ae8810757ec04080710e4a1e7432e92f10a7e186c8d280831556029c06180d50176178c2f2870f0eae06c4383853b15b1035623c83f9153a14ec1d48adb105a12da061c0a70e4a186cafd808100e24bc429f91a50e121d5c2f18ac1017711e4266860b2139029e392861b014e4bc2054d2752041029e19285370ace2b22041c0810e4a186c2bb808308f22b2429b8324810715dcafd808100e21c94978853f0c36469404180a70a6e2b22053c53b014e178c3ab8707132d029e0d788a7221214dc108408387f20c942078535087a0e9c41684cc81031c9430d8347158501be180808f02021cdc8a581f704460dc40c584fd0152303201fc57d17c1006e13884350382111200ac1ad0a6e2c52006c1a106be046c0b6800d01aa168400a80571826082411487530e9a1d0c0ed83d1007e0d840408ca9068e01843048835095e45c404180e3014e0e940a482d9084a030c2b983a309860bdc1fd801b0fee01bc2b58fb880df09842e482c0803705040378f031e363bec00d8f170b9e06e4542853714fd01be0188e491cfa3a2c7368d631d723afc2e7825d00de10b453b8a4101de02ea053d539014d038e0a68147073e029e15f84f91d55020e3a9800d002a020430480d50236015c114941b029a58b2040c0e3001900fe00680e302da1d4cafd800d009a03540ed83d10236015c3a1874d0452304c00a8ca90c12020c01f84a72a720f9a01fc13d0a85003601f811b02da1d4c040804d014e049c35c800d1d32227471f81a52c460b1c04e8268858f46a4ad487d9089a14d430a41a59d320a2c13484872b52069215bc52906a902063a980a701021ae406982c681030adc85780810ea6049c74c816d0236067c00084cb182608a41fa845504d256a432c814d26ed) (q (ReplayFast.packedGroup 6 0xf741bf81c108ba07b4b1195732dda04c429f81810dc612ac3e0801d00aa14c416a830d022a0cf4132881708da012c46a41ed86fe070422e82d5054604520f4c15b021607a418640d181a20d820f4c1e9047219040ad8769078a1984aba82bb067a10f42a897070f120e2446983a5226e0684290812102a507a621a815b82160f1415582af0cc200ec000815b148210541e2810b05560abc330803b0002293429d8a5282b700041ee81ed02b614ec1ff415b80020f740f682af078a1be4180837f0e120dcc2078661007618fc4798281253a14fc38d871903d228dc286810102b50abe1e28d2d07ba000452e8bc72ca62d82155c10b0772297408583b900020f1420b8e9906c20aac15783dd178e1be4b22853b0a72164417b82ff16f62f840de81bb05b5105e0008bc7038214e4aba8be0877319841e2803b0c7e0dfc00083b914a6105c52083dd0836109c207c539081d109e330803b0c7e23cc518441b86fe09f44798a32882f198401d8415949a0dfc37c85392caa103eaba8532877314ec526403d88c600f2085c3e307c2103c0b787990f2e0004ab9810a840311e419e410b803e1c940b787a705aa10d410083b90a6a042a100c215082a0fb4100841e882b09f4151c5350575080611c8641054608041c7440fabe600040f383f9872a476a148c65b013a0a44b4843f18e36153c37d89f487d32f845c5909316a9018eb40806287cf219c031408b8116018a00fc681003d010e340804280df1a0403742138d02084a1b1c36300c5005e340801681c3038403143db8836018a1a2c34500c50f66b978062806f00dc031416f8d0205ba1e4c6812ea509ae1358062844b0894031427784ee018a03ec07d00c503ae075806287835bdc03141d583aa018a1dac6810e410e9e2ed8062873f1a042ca439d8c1e018a014c02900c50e66340856e845f08bc03143978d0215a2196c32d00c50dc6353806286cb1a7403143618d0213c2060c0c100c5028634080a08083010403140118022018a07fc0ff00c50d7e26f8062815302a403143578d020d5a1a9c6810de90d3e2c98062869717ac03143498a3a018a1a3c6810a0d03c60788062839b0734031432587d2018a18fc3c100c50c76a308062862f46bc031431386ca018a188c39900c505de0bb8062861f0c5c031419b8336018a079c0f300c50336066806285730ae403140db81b6018a0ccc19900c5020e04180628617466c03141f583ea018a178c92b00c50bbeb37806280c3018403142eb884e018a174d78700c50b96611806285c712d403142d389a6018a165c8ef00c50b1eb5d80628587132403142c18d025942154d68500c50a7e232806285370fc40314299abd6018a144d5f500c509ee1cb806284eb534403142638d0253ca12ed3bb00c508f6340937084571a049954223a46a018a10ac6810905084634091ac840f17140314205868e018a0fdc8bb00c507de41a806283cb46c403141db8bfa018a0e0c68108cd06e62fb8062836f1e9403141b18f5e018a0d7c6ab00c506963548062832f1a9403141958d36018a0c9c69900c5064634a8062831719dc03141838cea018a0bec67300c505b6327806282d7193403141598c02018a0a4c6810cfd051e34082ee827b0b8c03141058916018a067c2e900c502fe358806280ef1ae4031406d80da0fb4097807680db01b40148abc8117544cb9880cf033e0bc203bc5370a762aec8c18ab680db01b4ae6806d00ee15dc55d4077803e2b1c03183ed152204bc03690771462420c46190712c822ae48b58aa30e3a5bfc55a406d803e018c1e283ed0a8e234c3dc806d1522420c0398a3080db0fb40008ab70a720aa202ec30f00ed007e0c8805d003e018c1ec806d000e032409787c101164c9a00fc01f00c602fc20080e907b604f41da8063003e02fc20080e907b604f422a8ab507da2af41d8814680db4fdc2e8801f00c604bcaad839f073a18b412886dd0622028c0388503020a2af200fc06300da0b4400f87a7052e0644aec86151f7e120a036c06d07b60644031801f0f4e576caec812f2e7a052458a8a53119a03243858be282931e4c0a3c63f0a2e22943dc853714a2420c589406d803e1e9c031819107b6576caec82d5067a0aec21a82370c82115c356853509360e3c2d18115098e01b4222401f87b6007a0a0c50b03f504ce2a8834a81531db4054412983f2114a084c3b10265038e37281b681a31e9c18640c387621e5205dc4a109b502a6326831e811b1d940cb40838c9a0baa03dc653039e0b0a032c7b90ec628542a540639766020c5e180e300f60194b5e808d0ac22ff40548062811b038c03281a100f62964b5e856d011a030c2a68bd0811b02747c68db5017209ec046407b80f60194054c62314b101ee07180650176018c06185510f4e02a4b83918d00f62fd416681928153018c2af80c30cda154421e808311ae21540d086d908ea11bc20689111785018e06182e50cda154421e808301a2234c3dc80a914da291c14480630949034633680c3245e2f42054c0830152018c5e140a997a2030c172922f11a644dc9f581212a460e9447f8bee80cb038c054806501771e9c5fe4065815201940718ac32d6a2ff2054c06501a202a408482e50c8e030c2a8866d025202ec38d8bd08253020c1728c250d422cb205dc2e50c8e1aec1a786fb0175) (ReplayFast.packedGroup 6 0xe3c27b88bc822314e45d3408f836e06c45eb82bb17c20d8c0478b8b012e2c4c1f4822317b6044401a918c82230aec46987b9210614ec47f8a51177602545ec408f97ae0aec5c582890a66294404788d30f724ce447f8bbb04ba2f62047cbe1011e1414b458baa811f2f84111837317b6023c68e918c821b0b541c793bf0575042e13285010229042629a81148117042c04540fd8df60ea43b290830472191c46597670d7503d62cb879b09e9039e0f3804081c71c240e782e481b31d6c0ea875c818f1ad415440c58c4e15aa05cc183036e1c943be40b598a2044a058c76d0cfa0c8a026c6e50dd601340d140af8882196c06c40a58aae55ca051c09d0ffa21042cf4097875204a2034c13d2ce5013e3968610809309c41c7846104c900c675e8187034200c40c3818d21c600d406395d5014650cc16081828063061c0c680c7006250d413a8725018a0b02018d3ed13d500be3bf8a4c805704dc225401785b213e480a40139fb240b41508e26800f23dc2224005813a001c00283fb08b2223411e4005802e0e940a780050bc6087c1384005800e004c052800505be0b8436f8707028e1d5a002c007014a1c1c04e865b045600ac00280030eb20a4c1ab92a508b259843b0843f05cd00ae0098007059e005c1d28073029e178c07e92a508762754015400581d201cc003822b0026005c13c80a5074a053c383809d0cb609543ae8757045a0d5c09381c107920c9c2cb96610ec213b4246817902e6025c2cf803106ba06ac0024013802e001c13782cf074a053c32d801312be199431e802f0d1622943dc88ff04e100be2f185e50bb22c62015c63d0b46087c34583bf07961ba445140058456001406980af0eba01a412c8575022209c4275821f042e070a009c017000e09bc200876d04f202943838095013a095433e83230886533c3d380130eba0a5c25e859f22c211240dd81270562012458a401388861c1c108895f0fde167a003c007014a005c1d2814f0c7a025404e865b00260904027867b051e07749b081bd00a600ac3bc85dd0bc600bc1fd84eb0b76212c45380970eda1d8446082bc812f16bc20e402f813a03d42d786108027001c0528017074a053c3838095013a196c0098053005e02d422f80f527f217844f181b309664a3a017c1bd07f60422009c0730e0e027405889b710820fd43fe84030c6a0db402c86ed01ce09fc25f84ed0006004c00680e30bf608ca003c0a5002e0e940398707012a027400380b1136e21043fe84030c6a09041b6805906b6039c13f895f097e0fac276891f00e2000c15f83e5001a05742954007814a005c039814f0e0e025404e865b04aa06f40298273073e02e408680b508be1164a8a80f50876110c21f8475091a09fc2d784a3000e000c3ae83770232070401783df058900be332802f09122a6c04b8a9c805f0e9458483b30921000e00185110381001e38387e50eae3a64003802f0ad60984b398e271fb20a7422d410d87f6005c0de83a5029e04262758270817302541cf8017037a02941d2814f0e0e02e498084010eba216c39a917d097a0fec2758391021211da05cc0a5012a0e7c08680b9077a051e0d681c0821b0e7c48380b98e0e144428a81c11c7e1d62052d6eb035a4de4394872500e6070405c82cf0e4e1cac00b80950e7e043415f83e5014a40ba086c261012a027432d8241051e15ac2118053056a2c6205cc7250e561b8c0398707017212fc08d873b1d3215c415f83e51d8102e639387250e56005c039814f013a09540a381c11d3209e49bc85150e861cfc2b882bf07ca429c7e68da5200a3db48178faf021a02e42f689ec828f14449bc401780e6005c0d681c1028d056e04e83070256055a00bc707012a02743928401002e0a4414585cb04521d7200bd2c9013a034c00b815702be0584a1a414f812a2c5a0a3c1291d6d043e01e826882170ec43c04109855a17940b340d182de0344a97826881a305bca97843506aa08e4180864102de231c186803d067a034415d87bf0aa20e3c36193250cf607f431a94131a95034601e816f08420344208404b8abe1b62023c047170e2f1c52690f916a1011e025804701a22eec13e8b87178e29345dc86610a9e1c6c91789f511ae1afcb96968c81a3156c29681310a5e12b41a9404b895218fc0008ab704fa23cc5e3403d8216012c01e80d1021e051c1f28aab021212a45cb86f906e61c24207863f078a5834ba2871b1196221c2f385e307322e220a3c4dd021f051c0e08e9907fe14ec000824a82130b4452240d1807a012c08583d701a2070422e80f7971a14ec5c340d1aaea012c1eb803d0002030e5c580558a722e1a01ec04b007a0f5c1aa403d8216012c02a8661078a084c10a816f01a206840a7806d06060f4cb9883b1018604bc08482350c5a093c128834d02065d040ad853f0b0e16143c688d71026221c1528103034215b447a84970b3603dc1e784731a7a090c298805707a2179c21b88110412043c01e415b825e0684a468184829f012c1aa40d18e5208641aa405586320f5c06882128097042c1e2815b03d2084c1ee804b00aa080416a405583823a64384830d0cc20154520871d27d20bfc46b88870d1e06a4306863b01ee53e42f1907b0b8e17fc1d2812104c60cdc0a740558cc2190434788a320e24fa420f404b821607a40ad82cf0426)))) (q (q (ReplayFast.packedGroup 6 0x4e3c385806514aa2904b138309263500be0398007003e146c015828d1752293c588843d0df6420c1d6809b119627d409086c70e3a17cc217401b800e027c5e583d507e22c52002c0070df21bec2c18b868007001c29b80030142021c017837f000e18fc331843d000a095416c8c8f2d1a232c9d0801a800b0294043802f0006001c00280e714a602545f18059115a2af202cc00301ce02545f185a3000e18fcaea80b11796110c21f849500b22d5c391869280b35754038867d0eda24ecafc848d00b21202002c00514790296001851b008d02860738bac813f14dc00340878006146c000804781ce0322017c00700060dfc04b8001002a14dc0738bbc802b14e4003400386fe001c0178003012e00040884003800e000c12a80470df20052023c02f000e011c31f88f3156a14dc5d696b32e8a2d3c46190712c8213a45d4402f800e011c0018255051a18fc21e85510a72021c04d80152e8a0a044fa88c3070a1b1c2c44015800e1bdc37d8015000200ba04dc09b0d821af4897852081375d144fa85531185021e0038047010e18fc29c800304aa0dfc28d83a5012e0004064802f2ada168c4f3809b156d021e2a8843d10e6232c46b96ff2e0e1b2435e852107025d12023c00706fe011c2a0805f800211fa023c00708fe001c29b8beb176e000c31f8001000a025438385110df6222c5f987131196168c0b189e70bc617945638bf9071a1f72001c007008e2edc1bf8a5d09722fcc29c8bc708ba102400184bc808f0dfc00380470756025c0008696808f001c29c80070a6e0dfc02381c108ba2ef2023c007051a0dfc02f8ba7008e293421e855101fa2c3a02fc007051a14dc1bf8001002a0b644459093191e230c838964100be293c52080a10415017e003888b118641c4b20909f034218fc11c803b257216241e287d5024255fc5d4404f8a123e72024cbd700be2f22010c0070c7e4e8446190711196221c46f8abb0cc2570c5ed918d0a7e082c015401b835a2c52003c04f04ca0084186800705aa5bc446b919511aa1c6c3b2801b057612540248001023209c422283f311ee0d5420f807302b9012600380c88037013c1328021061a001c16a96f111aa21842a4871b00360454024808589ee050a00dc04f04ca0084186800705aa5bc446b854900350126220969b00420c3402782650e36001c16a96f111aa21842a48115028610340e0800f09ae235c443812909561f7420595150425003e393857b0e0a17d441e891d0ead001e059808700420c3402782650cc248bc46b880b11aa1254074871b067a04cc090801b022a003c13880070c46548c3248354800f09c419e804f04ca008418684352eae0d5400383d30109001e1388021061a013c132871b0eca107c00382f90e0a55f43a28048801f0084186804f04ca198491788d7067a125438d80870266048421e81a10ada10e421895c1007a10d4ae6835502460494b4685a7001d006e19e919523f2013c1328021061a000400d811904e2111426b86ff2632058c21a408780420c3402782650cc248bc46b88d5092a0cf421e817b02420084186804f04ca1c6c3b28087083e11ac29381cb2b4e1f04b6a82710dba0174abe8006810f04841e2919510160084186804f04ca03a43308765010a0d5415b83850706589c2228119298e04541c784f70e720122042c1a10396458ca98952f086a03441d283ed08f6099c2c38087270d013e010830d010a013c16a80a5028e0aea042d623010a257c0644085ac460aec09e8137086a19043948021061a198428681a10abe165cb81847511ae2154443868f0d1208542f1895f067a13a408a843d01ea11bc20f849308e203e4206871d0266027c19384f321b604840428113048a4e9412480dc82bb00840e080d0827b04f4b1182ba827b00841868661027a1e1c8c6871d071e107c166916b056d04f61e28021061a198446b88d310aa44dc09e82d512be0454249833d087a148409081a10abe012cb178188826f00841869623057604dc1e291a9056e11ac274814f85aa04f629a813c826f588c15d8021061a1984027813705a9051e2a8833c827b257c08a41378342012c23a855f0a1a1ca404e833d087a15448ac88d711a6215489b846f081a13cc24796c70a41013eb11895f0271008602781152be60aec0f380208253178c094404f92be007caf982bb080200041328137012a135c22285a304e23e7416a84950e0e1c4c1aa8769067a198c21e854d003611e4266838f0cf2013c87380a3059e1c54346823b114e0fb43f8950d083d04de20095f305760cf42a681371f3a0b5209bc001003e13e416c8c8f06aa10d411c864104e257cc15d833d003611e421e8589099a220c1c7931923e61112074c53f0a9e55cc15d40b3aaea0aea00dc5e3098e006c186807123ea11142f2838f01d21074af0401b867a02cc38385e300360bcc393838f0bca47d4222401b8e0e1c6c3c28765067a198c2f1800104e212c415d8495087a47d422286ff0bca17bc1c787270eba1d5c0e0878702f60ce42b688d511a614f40908235070e1fc44fb887706aa107c17b82fd0ffe01cca9783a3074207ac1a3801b27ce08541a18f8e816713fc28896eb05aa5bc446a886111ae215438d8479297e198c2f184390576163426c843d23ea10b405984450bde52ba094d6a9067904668fa91f30bc6) (q (ReplayFast.packedGroup 6 0x4311800906c60e9c009c1f70065003e3118007001200041b1808b002605dc18586e5020a003a009c623000e002400083630116004c00d801f004211f42e0401b8c46001c004800128060b2c00d40218002001c4f580eb025e0d8c00f85c102b2132c0c38185072650cc12d401f8002001c075812f003e003c0c280cb0681006e0008363000e188c0048032801f0004003800f0036188c00483630116008408b940300ae0b4c08182cb004e17a2010c01f0002001c4f580eb001e006c3118363011604bc0c29433015a008c0ef8fb8803f0004003862300120d8c0ce819f215e003438384130065006e311800900020d8c045812f040e05dc03081db01d6006c03b845104ba282200dd4f1044e074c01383508027001c0008363011601b4178801a801f188c003800900020d8c0978771074618dc07f800f05da15cc18d8013045d006e5f582d517962c545ab8be517ae1a142a784950119004e0008363000e01b43b8807d01d627ac009401597c214dc186400f825e1dc417481590e7e1d2c26581a301d6061a004c00106c613841e9953106120bb4850923905a60ba2003c0010051001613582e30389000e0368aaa8003001c000801f000a003c0018441273a09b4b0780812aea1ddc1d2853f078a0f5c140839680070004002800f025e007c00180070c7e2f84528866100122d5438e833516261bec84186bb253a232c1e281a723f25cf43e096d50da2016c36e805d2afa2f6474d907917b60fec31484d4801f00f4ae640098002007c0018be10cc20014003863f22d65324a978043179206b419a871b0df6135435d40058c4600060008005013a1104098957500de0542002c001001209a4002842108ba043caba85b6800b001c007800908ba19840028015149a43345a84015802a234c3dc80070002001499c853b2aea294a00ac007001e198400080052e92290401d962316a6449c3ea400f80120054003801b17d6003c010845d040500860008015051a008437196ec8043005400d80090002001c95e9515013a0e6c120847507f61dcc11e89372e520e941dd81bd163e13ac25b8bf30bc615ec382825f0ead003e00a801b001200041cb8131001e0524057400faa2a5bacb1196ed001e266a00dd5750001002600080152aea0702000c015000a000c003863f17c2198400081c1175600242828b5507d200ec38e974905fe2c4c1b78a5111ae23543848bbb03ae0bd441386f917b2058c09a85e30bca2f245ed839906765522004c003000e19845d5863f00422c4c1b9801b09de2aec01d88f314a20e949c480088037006c1ee84e911ae4dbc5e4919503c607f48828bda8043237c9d08abb118641c45d5801ba24e13a45e44001802a000c5f08661000a001c000801b0076294401088d711aa234c8fc897d16260dbc0eb83bb17762f6429d802517ae2d5428681351791009645485e32a424c2a010c00317c25c0c88d871b1792143401a401b802a000c5f08661000a001c31f83c5020e13bc00d8021231a5bbc5ed82cd1791008646b88d3232a1ee49d08b1327464dbc454810103c607f42f18bc90ba62f6a00dc02b09d200d2000c01500062f843308005000e18fc000810709de4c34589826905f64e8412088cb1192230c010888720e22eecae18bdb0b4a1c648c695bd0d2614fc5e4848f01a900060008003002a2f8400280070ec6349c815801b17761be40128b550e3a5d2417f9648804b001c0018005002a2f84000801b17761be4330863f261a025c58988f3253a233c4be8abb0e3208d4452919117b5006e001801b12be2f22000c003002a2f840028007078a006c5e48729004a2eec000836f29221c1c24e889d078e0fa4118832f067e14fc2c740258006001400a8be1078a006c5e484b100a2032200dc0030cc2001c01d8a510e36446c46a88d312fa2c4c1b781d7261a2eec5ec813516a90056003863f000a57cc001801506de4e8446580011756198c00d8a5108ba0b6441487a70f062f6421d83b48037221c8fc800700060dbc37d80010c7e02545ec81630bc61794980870708022f6c5eb85b30a2e0b3c0514015abe6011a002c00500062e2c003957501ed001600196eb1715000e001809f002a2e340028b97009e001c001801500a9001600d80070cc2027c0018015171a001431f802517121c6c29c86bb170e0e9400084f92a462e14090844e804b027c0018015171a068400d80070cc2146c2af804b08ea2e1421e80c31222082c20688571691006e0019719002b006c4af802f00e6001c01286610036027c31f877722d600545de8a4d16a203bc38e97150d750096012802f8392006a012c01f013e2fac0e58a5d000e2c7c841801f013e2fac00d8007119647e458f81cb14ba1dc428d850d004a2fcc01f90790b5e0fec85c4025a41a11fa00dc01f013e001c3b1828d00362edc5f5843d039629740178b1f0df60eb429c8bc7004a2b1c6968237076e2fcc2679084804b007c00d80070a3600ac5db809f17d6072c52e802f163e2f5424a843d0ec6420c46488c310de1484090932916c20b743f88bf917e619ec012402f803e006c02f80068037146c04f8007003600042b1853902222ef421e81cb02f6048401e92e2803701cc00d802f035a001c00f828d245e234c3dc88d7092a14e438d80730ec6420c4458a4b149a0e9421e817b0242) (ReplayFast.packedGroup 6 0x16e008800900921594b75837300d1004602d805d001201242b296eb07a60004098876f08824aec08f86e3004209ec00881771336553a02ec0490aee016e1348001001201242b281312dd6017484481db004101260248019072a257c02d406980020cb439583010b6e49941ee85f906550126024805b00cb053c15d404182120062019c00100660d8c0204021877a00842df405d80020274b7684ab06bd0126b75813100020454024827106fa0d54017801925f20a7c9f6826502160fb429f832d0e3624b419e823f071d01260248255062a09a402e8145083d017600c800105f20cc409d802f27320a7c8c182f104ca010408a8523071d012618a802f086a00242b2826500925bac039811503f20d540258d408093000414d400f800206c400c800f000206c400c87510372076c3a785e3009201740328445071e043438c88d711a647e40348139062a12f4966832b07f612440de86450b7501a600081b903b6111423981a505ee44c406d811480bb000404782bb17b22f6c55d90c516aa0c044da4049800206e40ed874f035e06442f18049000206c402e862300ca11cc2228271071e04341aa86ff0e32235c46a88d305f60fcc8ca953503de123c45e906d022a099420681e3122201a406383ec80d34314448841e80cb00040d8805f8a6e006202ec0190a6e0172024c0010362006404782bb17b22c4c5ed81ff1576190c333871911be43145c58b550ee2188c184833500921aec2d7853b2d410176222843504e225ac086405b806a002202bd08314bd00fe00083bb2592056c06980cf024e07643d680370d8900ce235803f006500161bb83750e0e0c44002800b0ea6015c0b596610e2612342b680990ec203c42d680d3006a0aca002c16b000a02fc04c937680b302f429f820b008500563f08046801f003c00a4055801e0312028c00f07d1013e00784688097003c15b4047801e2f82021c00f1a3901060078526807f003c272403d801e03b201dc00f07c900d6007856a8067003c18c402f801e0c32015c00f178d00a698883010f9a014c1ac4009801255cc064400d801e00aa004c00100321c1c0048295033a067c9bc8312801355cc000816b0032142c28a8009041e0034082800504ee00a2006c00f0a2a00041a0819f001a132c1ce800504ee033c3e3802b87ca0afc00b4029801e1cba013c18b00d1009604a83708033003c0128001004e0d8c5c6801917ae2fac0158a53005e0f7411182a917ca2eb40f191451432234c0148bca805f003c0158a53004a00041b18b8d17d60b545ab909305122c52015c00f004a00041b18b8d00322fac16a963b00750066007802717ae2fac16a8025000200ac5c6801904462f940178a530c8e08e43df8bac805f003c0178001005600641e28027004a003c15481f1019a0a641b880e10ad6132c072402f80020f14012812d025600bc1a78370805f003c090802b003200045c683c5004e294c10680c904ba2f8c8348b1505f60a9c95c402b804a00041b14027804a0004098829e804b0094b11800f0056009c3c5402b80560514012402b801e0b545f58abd171a00ac0078abd171a2fac0138be50e3200940178333162a01ac29f9572805f003c012802702620b5c2da878a804f0004012813102fa02bc0078027171a2af45f582d5005743d45294027800200941e68a53004e2f8c2d1800f05aa191c55e8237004a04c45f5866f0ec600ac46588c3112a41c421d86d322521c6c5e5402b85aa0094841837d1629009e39381f7004e0184a6493b8804f1c140604025804e0092014c2d512fa2c540a090e4804f2f5c16a853912be2ef2012c025004e2e343118a52804b0094007837f0b9a0b545e58bd7157a1c6c24a854f0cde1e3c46a88d320fa251c58a8029041a075c16b8be308522d5a014d07d05aa488c3678b5705ae294c0df89f8804f003c000802504aa000c33782d5171a191c0978027074a0f54a64938f06065d040fb878a804f00945eb8bcb0a9e1c6c16a802729862c52013c539177a0024097851e804b003c5f540238fa2019a007c001036e07ec0074021800204740148518801f003c102401f827215b428c811b06d5006e04e8558801f00040c181b70e4a09d4010870907c602e40bc801f001e14540a880990aba0b4c163400f800202e41f3801b001d007e00081b700421c942d580b9003e04141b44021800209d402083c102f202e407584ec803f000413a853f036e0f8402083c107ce0f8c0bf8179003e00041788b8d157a2eb43388bd705aa2f2c58a80d717c9007e00080b9036e0f9c39281830eda05ac1788423001e006c05d815100f2026403383210b560f4419581c70dbd006e1dd800102d61c9416181b7008200e40a880990b560bb448e82530151003e00080b902a500360cf800d001d004e19a82ba801300041f38008801f0b4c2e04009825e00041b186230ee200ac00787530e8604743a68755001a022c003800901d6007c0d18e3f016e49ec0c3851928660bbc12d816b07261212007c12f00020d8c3118771001e006c0d8873b0e8e065c0ca80eb05da0d9c2aa80b70442004a007c001001e06c401084e107a60c242d840218002003c0d884ff06c601b4010878b17d62f2c5eb82cb0cde1bba010c00f0e8e00041b181b1027200cc85982ca801f188c003800f003f022421a401b800e))) (q (ReplayFast.packedGroup 5 0xc14011802903ea41a40b880fb084a05943cf81508047002400c8003001e002c015802f006e1d4c383802d0046019c026803b025a0154018402d8002002c00480190006003c0088021005600b401783bb006e1d4c39d8039060a09741d28613233e0ebc383832b00a601540fb90b3008e02ec336843d007e11d427b846e807f00040b596610c66011201cc0010a2a0c4436f80db01321d841fb403780024b448b09379274a02d41e8831f099602640e88150805f00040058009006e1d4c1bc84cb007900b60018021057500ae000802100560d8c1f6402b80220084132871b0006188c21a82bb00320ebc005866f046e1e1c46b9195023211142d1864513460cf2010c0010016002400180110032017c010862300862f240478abb14a21c6c337878711a61ee48418b13076207cc12b97308043017c0058003004214cc01f809717150086000800b0012097402f8003002200040478abb171648745ec40158002023c00a401f80020e9401b84f9003b06640ad400b8016000c20c400b87fa000e00080110eca007c22096eb00160dfc1be81452576583c03982eb0006123c262853f0a4a4c4c16588d511a610cc3dc801d00422c9c4228afa8043420c37d8a41266229aa00ec0571641002e00080092dd6002cb7686f1095a00ac28c811b02620a7c2768151003a0084195845100f500ae00084410012002c3b786db0dc612ac9d2804f01b20694205866a803f0004004800b0962007c39581310056081c000876f001205ac220908927da0c3c01c86f1095612b4143802d036a4992015c0010262002400f872b009212c400593ed21120a7c01586db0de212ac20580c100c217e4932401f89625bb4255802f08165454024805b03f212c4b7684ab005e102c00c82d90962007c273405b801212c4b7684ab005e102c000813b0ede110418e83d9023e0ae2017c0012dda1b8c36d804909620024005876f002200641038061009e110400f8c05215e00bc0e682d903c20304b07865d16de14fc26088d510c214ec0428264809312c4024801dadda00040b5803906fa002437886e309560074192840b0041012600084b10012002c10381db01c6101424f813f095a4e9427d8a08808f0f0c1c58741043500be25584ad027e13ec0a8402b80024af40c980ae804300040b5876f00161104195834b061e0a12008c02f00320084b758010804300bc015853b0031004629b804680130004008800906c6022a004c05b00920024b75801102621594000908900421b141bd80f280b700040088709001201242b281312dd6016c844829f0a321b8c0ce9249210e054202dc00100b60124098829f0075) (q (ReplayFast.packedGroup 4 0xa0c0068001004a05a40ba8150801b00040b681e5004e0f74873842b2155001601580210096005c01180030032002c004800f006a003416c80010e0e02741a4801b000a0fba00dc0010e0e067425f84cb0332128c9d2822900360ca2006c001002e008c005803d033a00740064005800a00ea006c001000600d40158011003200841d7800900161c1c007800d000b001448940178056008c00b84f905b2002c0018011003200841d78035003e108c27b9018803f00041a240178002005c00580090a2a1d4c27f80230006003c00f8225000214540cc800104820974012809d06920c44b94801b21ce01d4031812b0591007e000819900560024005801f013a00040018011003200841d7802b0096002424c878d11b21ef4007834901e20b2c23a84bb0b02138c84b818f2d8d005e0968017005202441649044805300ac01182d9025a024c0ab4017804200ac00585150052000401180030022006401083af0012005c048802d006a01fc69282470105005e01580030022006401083af006a005a016c12d208900a600083c50096066c12680ab062d008e000802b0042002c0048003001e008c1e2803300964e8cadb82d71e4241a40c587d3022e03ec203815503364a32011c001001600243838003001e006401783bb04ba00dc39d87530072) (ReplayFast.packedGroup 3 0x700060014394821900020044005800f0012023c55d800d000600143118a510c8e2c4c00986fb0baa45ac5aa400f80be0036005800c800b000c4af8003000a029c1fc800500061ca430f800d80ca000a002c00b000a0aec002804112be000a005d623000500160019623000a004400480190016017c00a8051078e01641ca400b843a0062002c00300be588c5c54003804600ac0018011003200841d780090016003c00b8005006a003400d84f91d65006e00083db0979003600080050316005c011802b00160b640068365029a052c06f400d800a008c01582d90016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35496 : (runProg 6 (evenMask 217) (s35496,get4 s35496 0) p35496).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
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
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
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
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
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
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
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
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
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
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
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
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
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
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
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
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [48, 60] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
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
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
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
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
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
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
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
  intro h10 h32 h46 h64 h74 h78 h79 h96 h100 h102 h103 h110 h124
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s35496 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3503,(R Z7687 u64 64),(R u1 Z4 1)⟩,⟨Z966,Z4642,Z966,Z966⟩,⟨(R Z1738 u38 38),(R Z5713 u103 103),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R u124 Z2710 124),Z6979,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u65 Z218 65),Z3763,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1118,Z5170,Z1118,Z1118⟩,⟨(R Z2052 u38 38),(R (R Z6106 u10 10) u74 74),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2859,(R (R Z7102 u10 10) u74 74),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z538 79),Z4190,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u121 Z1265 121),Z5321,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2243,Z6430,Z2243,Z2243⟩,⟨(R u57 Z2956 57),(R Z7226 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4437 u32 32) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1450,Z5504,Z1450,Z1450⟩,⟨(R Z2479 u64 64),Z6785,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨(R Z3208 u110 110),Z7477,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3568,(R Z7781 u64 64),(R u65 Z28 65)⟩,⟨(R u68 Z1002 68),Z4694,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1815 u100 100),(R Z5749 u103 103),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u117 Z2739 117),Z7028,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z302 u15 15),Z3823,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1146,Z5206,Z1146,Z1146⟩,⟨(R u121 Z2117 121),(R (R Z6160 u10 10) u74 74),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2897,(R (R Z7122 u10 10) u74 74),Z2897,Z2897⟩⟩,⟨⟨Z599,(R (R Z4261 u32 32) u96 96),Z599,Z599⟩,⟨Z1319,(R Z5363 u103 103),Z1319,Z1319⟩,⟨Z2321,(R Z6566 u64 64),Z2321,Z2321⟩,⟨(R u57 Z3014 57),Z7275,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R (R Z4461 u32 32) u96 96),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨Z1498,Z5564,Z1498,Z1498⟩,⟨Z2507,Z6839,Z2507,Z2507⟩,⟨Z3263,(R Z7511 u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3606,Z7821,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1053 117),(R (R Z5089 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 (R u102 Z1905 102) 117),Z5798,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u53 Z2757 53),(R (R Z7051 u10 10) u74 74),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3868,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1175,(R (R Z5242 u32 32) u96 96),Z1175,Z1175⟩,⟨(R Z2186 u74 74),Z6282,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R u57 Z2917 57),(R (R (R Z7144 u10 10) u64 64) u74 74),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u79 Z639 79),(R (R Z4320 u32 32) u96 96),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1369,Z5404,Z1369,Z1369⟩,⟨Z2402,(R Z6670 u64 64),Z2402,Z2402⟩,⟨(R u124 Z3087 124),Z7409,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z882,(R Z4534 u103 103),Z882,Z882⟩,⟨(R u78 Z1546 78),(R (R Z5612 u32 32) u96 96),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2605,(R (R Z6893 u10 10) u74 74),Z2605,Z2605⟩,⟨Z3351,(R Z7577 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3719,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1093,(R Z5140 u103 103),Z1093,Z1093⟩,⟨(R (R u102 Z1976 102) u110 110),Z5845,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u53 Z2808 53),(R (R Z7077 u10 10) u74 74),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z424 65),Z4126,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1211,Z5283,Z1211,Z1211⟩,⟨Z2219,Z6354,Z2219,Z2219⟩,⟨(R u121 Z2936 121),(R (R Z7170 u10 10) u74 74),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u79 Z735 79),Z4392,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1396,(R (R Z5442 u32 32) u96 96),Z1396,Z1396⟩,⟨(R u79 Z2437 79),(R (R Z6737 u10 10) u74 74),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨(R u124 Z3104 124),Z7442,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z916,Z4584,Z916,Z916⟩,⟨(R u79 Z1598 79),(R (R Z5631 u32 32) u96 96),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2665,Z6941,Z2665,Z2665⟩,⟨Z3425,(R Z7642 u64 64),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3530,Z7720,(R u1 Z13 1)⟩,⟨Z970,Z4650,Z970,Z970⟩,⟨(R u102 Z1755 102),(R Z5721 u103 103),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u53 Z2723 53),(R Z6991 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3780,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1122,Z5177,Z1122,Z1122⟩,⟨(R u102 Z2071 102),(R (R Z6118 u10 10) u74 74),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R Z2880 u64 64),(R (R Z7108 u10 10) u74 74),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4204 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u121 Z1274 121),(R (R Z5327 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2269,Z6466,Z2269,Z2269⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7237 u64 64),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4442 u32 32) u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1469,(R (R Z5512 u32 32) u96 96),Z1469,Z1469⟩,⟨Z2489,Z6790,Z2489,Z2489⟩,⟨(R Z3233 u64 64),(R Z7482 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3577,Z7788,(R u65 Z32 65)⟩,⟨(R u68 Z1010 68),Z4716,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1825 4),Z5763,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2743 117),(R Z7036 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u79 Z315 79),Z3829,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1156,Z5220,Z1156,Z1156⟩,⟨(R u121 Z2125 121),(R (R (R Z6168 u10 10) u64 64) u74 74),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2902,(R (R (R Z7127 u10 10) u64 64) u74 74),Z2902,Z2902⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4274,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R Z1337 u74 74),Z5376,(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨Z2339,Z6602,Z2339,Z2339⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7282 u64 64),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u78 Z799 78),(R (R Z4465 u32 32) u96 96),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1507,(R (R (R Z5599 u32 32) u96 96) u103 103),Z1507,Z1507⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6860,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3298,Z7528,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3635,(R Z7826 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1062 117),Z5113,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u102 Z1951 102),Z5813,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u117 Z2780 117),(R (R Z7059 u10 10) u74 74),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3876,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1179,(R Z5260 u103 103),Z1179,Z1179⟩,⟨Z2191,Z6306,Z2191,Z2191⟩,⟨(R u57 Z2921 57),(R (R (R Z7151 u10 10) u64 64) u74 74),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z681 78),Z4338,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1375,(R (R Z5418 u32 32) u96 96),Z1375,Z1375⟩,⟨Z2407,(R Z6706 u64 64),Z2407,Z2407⟩,⟨(R u124 Z3091 124),Z7421,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z894,(R Z4552 u103 103),Z894,Z894⟩,⟨Z1566,(R (R Z5617 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2609,(R (R Z6899 u10 10) u74 74),Z2609,Z2609⟩,⟨Z3357,Z7597,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),Z3727,(R (R u68 Z174 68) u100 100),(R (R u68 Z174 68) u100 100)⟩,⟨Z1101,Z5150,Z1101,Z1101⟩,⟨Z1986,Z5899,Z1986,Z1986⟩,⟨(R u53 Z2818 53),(R (R Z7083 u10 10) u74 74),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4139 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1221,Z5292,Z1221,Z1221⟩,⟨Z2223,Z6370,Z2223,Z2223⟩,⟨(R u121 Z2940 121),Z7190,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u79 Z739 79),Z4406,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R Z1418 u60 60),Z5469,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u79 Z2446 79),(R (R Z6742 u10 10) u74 74),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7456,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z940,Z4596,Z940,Z940⟩,⟨(R u1 Z1663 1),(R (R Z5636 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2670,Z6951,Z2670,Z2670⟩,⟨Z3441,Z7653,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3539,Z7735,(R u65 Z20 65)⟩,⟨(R u4 Z980 4),Z4666,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1771,(R Z5730 u103 103),Z1771,Z1771⟩,⟨(R u53 Z2728 53),Z7014,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u78 Z262 78),Z3787,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1126,(R (R Z5195 u32 32) u96 96),Z1126,Z1126⟩,⟨(R u57 Z2086 57),(R (R Z6130 u10 10) u74 74),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2884 u64 64),(R (R Z7112 u10 10) u74 74),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),Z4222,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u121 Z1280 121),(R (R Z5343 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u124 Z2280 124),Z6494,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u121 Z2980 121),Z7246,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R Z4446 u32 32) u96 96),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1473,(R (R Z5516 u32 32) u96 96),Z1473,Z1473⟩,⟨Z2499,Z6803,Z2499,Z2499⟩,⟨Z3243,Z7492,Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3585,Z7797,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1016 68),(R (R Z5060 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1833 4),Z5772,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2748 117),(R (R Z7041 u10 10) u74 74),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3833,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1161,Z5229,Z1161,Z1161⟩,⟨Z2136,Z6182,Z2136,Z2136⟩,⟨Z2906,(R (R Z7132 u10 10) u74 74),Z2906,Z2906⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4286,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1341,Z5383,Z1341,Z1341⟩,⟨(R Z2346 u110 110),Z6634,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u121 Z3038 121),Z7353,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4516 u103 103),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u78 Z1532 78),(R (R (R Z5603 u32 32) u96 96) u103 103),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6871,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨(R Z3314 u96 96),(R Z7551 u64 64),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3682,Z7834,(R u4 Z156 4)⟩,⟨(R u117 Z1069 117),(R (R Z5119 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u102 Z1963 102),Z5821,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u117 Z2784 117),(R (R Z7069 u10 10) u74 74),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3881,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1186,(R Z5266 u103 103),Z1186,Z1186⟩,⟨Z2198,Z6322,Z2198,Z2198⟩,⟨(R u57 Z2928 57),(R (R Z7156 u10 10) u74 74),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u110 110),Z4362,(R (R u78 (R Z700 u74 74) 78) u110 110),(R (R u78 (R Z700 u74 74) 78) u110 110)⟩,⟨Z1386,(R (R Z5433 u32 32) u96 96),Z1386,Z1386⟩,⟨Z2415,Z6716,Z2415,Z2415⟩,⟨(R u124 Z3096 124),Z7427,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z901,Z4562,Z901,Z901⟩,⟨Z1590,(R (R Z5621 u32 32) u96 96),Z1590,Z1590⟩,⟨Z2634,Z6910,Z2634,Z2634⟩,⟨Z3375,Z7618,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3735,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1105,Z5156,Z1105,Z1105⟩,⟨Z2001,Z6002,Z2001,Z2001⟩,⟨(R u53 Z2822 53),(R (R Z7089 u10 10) u74 74),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z514 u15 15),Z4154,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1232 u96 96),Z5301,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2232,Z6394,Z2232,Z2232⟩,⟨(R u121 Z2944 121),Z7197,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4426 u32 32) u96 96) u103 103),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1423,Z5484,Z1423,Z1423⟩,⟨(R u46 Z2456 46),(R (R (R Z6747 u10 10) u64 64) u74 74),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7462,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z948,Z4614,Z948,Z948⟩,⟨(R u65 Z1694 65),(R (R Z5641 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2691 u60 60),Z6964,(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3470,Z7670,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3548,Z7751,(R u65 Z24 65)⟩,⟨(R u4 Z987 4),Z4678,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1789,(R Z5741 u103 103),Z1789,Z1789⟩,⟨(R u53 Z2735 53),Z7022,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u102 (R u78 Z269 78) 102),Z3803,(R u102 (R u78 Z269 78) 102),(R u102 (R u78 Z269 78) 102)⟩,⟨Z1132,Z5201,Z1132,Z1132⟩,⟨(R u57 Z2100 57),(R (R Z6146 u10 10) u74 74),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2893,(R (R (R Z7117 u10 10) u64 64) u74 74),Z2893,Z2893⟩⟩,⟨⟨(R u68 Z589 68),Z4238,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1310,(R (R Z5347 u32 32) u96 96),Z1310,Z1310⟩,⟨(R Z2290 u100 100),Z6526,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R u57 Z3010 57),Z7259,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4452 u32 32) u96 96),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1479,(R Z5538 u103 103),Z1479,Z1479⟩,⟨(R Z2503 u110 110),(R Z6828 u64 64),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3247,Z7501,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3593,(R Z7807 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1032 53),Z5069,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1838 4),Z5792,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2752 117),(R (R Z7046 u10 10) u74 74),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3841,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1167,(R (R Z5238 u32 32) u96 96),Z1167,Z1167⟩,⟨Z2176,Z6214,Z2176,Z2176⟩,⟨Z2910,(R (R Z7138 u10 10) u74 74),Z2910,Z2910⟩⟩,⟨⟨(R u78 Z634 78),Z4310,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1358,Z5396,Z1358,Z1358⟩,⟨(R u46 Z2354 46),Z6662,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u124 Z3083 124),(R Z7387 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4524 u103 103),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u78 Z1536 78),(R (R Z5608 u32 32) u96 96),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2582,(R (R Z6886 u10 10) u74 74),Z2582,Z2582⟩,⟨Z3331,(R Z7565 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3689,(R Z7841 u64 64),(R u68 Z161 68)⟩,⟨Z1081,(R (R Z5123 u32 32) u96 96),Z1081,Z1081⟩,⟨(R (R u102 Z1972 102) u110 110),Z5831,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u117 Z2788 117),(R (R Z7073 u10 10) u74 74),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z384,Z3885,Z384,Z384⟩,⟨(R Z1203 u32 32),Z5271,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2212,Z6340,Z2212,Z2212⟩,⟨(R u121 Z2932 121),(R (R Z7161 u10 10) u74 74),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R Z4372 u32 32) u96 96),(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R u78 (R Z704 u74 74) 78) u110 110)⟩,⟨Z1391,(R (R Z5437 u32 32) u96 96),Z1391,Z1391⟩,⟨Z2430,(R (R Z6731 u10 10) u74 74),Z2430,Z2430⟩,⟨(R u124 Z3100 124),Z7432,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z911,Z4572,Z911,Z911⟩,⟨Z1594,(R (R Z5626 u32 32) u96 96),Z1594,Z1594⟩,⟨Z2658,Z6933,Z2658,Z2658⟩,⟨Z3386,(R Z7631 u64 64),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3754,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1113,Z5163,Z1113,Z1113⟩,⟨Z2038,Z6050,Z2038,Z2038⟩,⟨(R u117 Z2843 117),(R (R Z7095 u10 10) u74 74),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u79 Z526 79),Z4170,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u57 Z1239 57),(R Z5316 u103 103),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2239,Z6410,Z2239,Z2239⟩,⟨(R u57 Z2952 57),Z7206,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4432 u32 32) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u124 Z1435 124),Z5492,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u46 Z2465 46),(R Z6763 u64 64),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3199,Z7472,Z3199,Z3199⟩⟩,⟨⟨Z956,Z4622,Z956,Z956⟩,⟨Z1706,(R (R Z5646 u32 32) u96 96),Z1706,Z1706⟩,⟨Z2699,Z6972,Z2699,Z2699⟩,⟨Z3489,Z7675,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3505,Z7699,(R u1 Z8 1)⟩,⟨Z967,Z4644,Z967,Z967⟩,⟨(R u102 Z1743 102),(R Z5715 u103 103),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R Z2715 u100 100),Z6980,(R Z2715 u100 100),(R Z2715 u100 100)⟩⟩,⟨⟨(R u65 Z219 65),Z3775,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1119,Z5171,Z1119,Z1119⟩,⟨(R Z2053 u38 38),(R (R Z6110 u10 10) u74 74),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z2871,(R (R Z7105 u10 10) u74 74),Z2871,Z2871⟩⟩,⟨⟨Z543,Z4194,Z543,Z543⟩,⟨(R u121 Z1268 121),Z5322,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2264,Z6442,Z2264,Z2264⟩,⟨(R u124 (R u121 Z2973 121) 124),Z7229,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4438 u32 32) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1459,Z5508,Z1459,Z1459⟩,⟨Z2485,Z6786,Z2485,Z2485⟩,⟨(R Z3209 u110 110),(R Z7478 u64 64),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3570,Z7782,(R u65 Z29 65)⟩,⟨(R u68 Z1004 68),Z4704,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R Z1816 u100 100) u103 103),Z5755,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R u117 Z2740 117),(R Z7030 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z303 u15 15),Z3826,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1151,(R (R Z5209 u32 32) u96 96),Z1151,Z1151⟩,⟨(R u121 Z2119 121),(R (R Z6162 u10 10) u74 74),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2899,(R (R Z7123 u10 10) u74 74),Z2899,Z2899⟩⟩,⟨⟨Z618,(R (R Z4262 u32 32) u96 96),Z618,Z618⟩,⟨Z1325,(R Z5365 u103 103),Z1325,Z1325⟩,⟨Z2332,Z6590,Z2332,Z2332⟩,⟨(R u57 Z3015 57),(R Z7277 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u79 Z791 79),(R (R Z4462 u32 32) u96 96),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1499,Z5571,Z1499,Z1499⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6845,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R u124 Z3291 124),Z7520,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3613,(R Z7822 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1056 117),Z5095,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 (R u102 Z1907 102) 117),Z5801,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u53 Z2758 53),(R (R (R Z7052 u10 10) u64 64) u74 74),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3873,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1176,(R (R Z5243 u32 32) u96 96),Z1176,Z1176⟩,⟨(R (R Z2187 u74 74) u110 110),Z6294,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨(R u57 Z2918 57),(R (R Z7145 u10 10) u74 74),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u79 Z640 79),(R Z4326 u103 103),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1372,Z5406,Z1372,Z1372⟩,⟨Z2403,Z6678,Z2403,Z2403⟩,⟨(R u124 Z3088 124),Z7415,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z885,(R Z4538 u103 103),Z885,Z885⟩,⟨(R Z1548 u96 96),(R (R Z5613 u32 32) u96 96),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2606,(R (R Z6895 u10 10) u74 74),Z2606,Z2606⟩,⟨Z3352,Z7582,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3721,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1097,(R Z5141 u103 103),Z1097,Z1097⟩,⟨Z1981,Z5846,Z1981,Z1981⟩,⟨(R u53 Z2809 53),(R (R Z7079 u10 10) u74 74),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z427 65),Z4134,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1212,Z5285,Z1212,Z1212⟩,⟨Z2220,Z6358,Z2220,Z2220⟩,⟨(R u121 Z2937 121),(R (R (R Z7171 u10 10) u64 64) u74 74),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u79 Z736 79),Z4394,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1397,(R Z5454 u103 103),Z1397,Z1397⟩,⟨Z2439,(R (R Z6739 u10 10) u74 74),Z2439,Z2439⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7444,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z917,Z4590,Z917,Z917⟩,⟨(R u79 Z1599 79),(R (R Z5632 u32 32) u96 96),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2666,Z6944,Z2666,Z2666⟩,⟨Z3427,Z7643,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3531,Z7721,(R u1 Z14 1)⟩,⟨(R u4 Z973 4),Z4652,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1762 u100 100),(R Z5724 u103 103),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u53 Z2724 53),Z6992,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z3783,(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨Z1123,Z5179,Z1123,Z1123⟩,⟨(R u102 Z2072 102),(R (R Z6122 u10 10) u74 74),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R Z2881 u64 64),(R (R Z7109 u10 10) u74 74),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4210 u103 103),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u121 Z1276 121),Z5338,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u124 Z2271 124),Z6486,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u121 Z2977 121),Z7241,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u79 Z756 79),(R (R Z4443 u32 32) u96 96),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨Z1470,(R (R Z5513 u32 32) u96 96),Z1470,Z1470⟩,⟨Z2490,Z6791,Z2490,Z2490⟩,⟨(R Z3234 u64 64),Z7486,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3581,(R Z7790 u64 64),(R u65 Z33 65)⟩,⟨(R u68 Z1012 68),Z4718,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1827 4),Z5764,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2744 117),(R (R Z7038 u10 10) u74 74),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u79 Z321 79),Z3830,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1157,(R (R Z5222 u32 32) u96 96),Z1157,Z1157⟩,⟨(R u121 Z2126 121),Z6170,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2903,(R (R Z7128 u10 10) u74 74),Z2903,Z2903⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4278,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R Z1338 u74 74),Z5377,(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨(R Z2342 u110 110),Z6606,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u124 (R u121 Z3029 121) 124),(R Z7286 u64 64),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨Z811,(R (R Z4466 u32 32) u96 96),Z811,Z811⟩,⟨Z1509,(R (R (R Z5600 u32 32) u96 96) u103 103),Z1509,Z1509⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6861,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R u124 Z3301 124),Z7529,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3641,Z7830,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1064 117),(R (R (R Z5116 u32 32) u96 96) u103 103),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u102 Z1954 102),Z5817,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u117 Z2781 117),(R (R Z7062 u10 10) u74 74),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3877,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1180,(R Z5261 u103 103),Z1180,Z1180⟩,⟨Z2193,Z6310,Z2193,Z2193⟩,⟨(R u57 Z2922 57),(R (R Z7152 u10 10) u74 74),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z686 78),Z4340,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1378,Z5424,Z1378,Z1378⟩,⟨Z2409,(R Z6708 u64 64),Z2409,Z2409⟩,⟨(R u124 Z3092 124),(R Z7422 u64 64),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z895,Z4556,Z895,Z895⟩,⟨Z1568,(R (R Z5618 u32 32) u96 96),Z1568,Z1568⟩,⟨Z2610,(R (R (R Z6900 u10 10) u64 64) u74 74),Z2610,Z2610⟩,⟨Z3359,Z7599,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z175,Z3729,Z175,Z175⟩,⟨Z1102,Z5152,Z1102,Z1102⟩,⟨Z1990,Z5903,Z1990,Z1990⟩,⟨(R u53 Z2819 53),(R (R Z7084 u10 10) u74 74),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z436 u74 74),(R (R Z4140 u32 32) u96 96),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1224,Z5293,Z1224,Z1224⟩,⟨Z2224,Z6374,Z2224,Z2224⟩,⟨(R u121 Z2941 121),Z7191,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u79 Z740 79),Z4414,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R (R Z1419 u32 32) u60 60),Z5471,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R Z2448 u103 103),(R (R Z6743 u10 10) u74 74),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7458,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z941,Z4598,Z941,Z941⟩,⟨(R u1 Z1668 1),(R (R Z5637 u32 32) u96 96),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2672,Z6956,Z2672,Z2672⟩,⟨Z3445,Z7654,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3540,Z7736,(R u65 Z21 65)⟩,⟨(R u4 Z982 4),Z4668,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1773,(R Z5731 u103 103),Z1773,Z1773⟩,⟨(R u53 Z2729 53),Z7016,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u102 (R u78 Z263 78) 102),Z3789,(R u102 (R u78 Z263 78) 102),(R u102 (R u78 Z263 78) 102)⟩,⟨Z1127,(R Z5197 u103 103),Z1127,Z1127⟩,⟨(R u57 Z2089 57),(R (R Z6134 u10 10) u74 74),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2885 u64 64),(R (R Z7113 u10 10) u74 74),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),Z4226,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1282,(R (R Z5344 u32 32) u96 96),Z1282,Z1282⟩,⟨Z2281,Z6498,Z2281,Z2281⟩,⟨(R u121 Z2981 121),(R Z7247 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z4448 u32 32) u96 96),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1474,(R (R Z5517 u32 32) u96 96),Z1474,Z1474⟩,⟨Z2500,Z6820,Z2500,Z2500⟩,⟨Z3244,Z7495,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3586,Z7801,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1018,Z5063,Z1018,Z1018⟩,⟨(R u4 Z1834 4),Z5781,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2749 117),(R (R Z7042 u10 10) u74 74),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3835,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1163,Z5233,Z1163,Z1163⟩,⟨(R u46 Z2137 46),Z6190,(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨Z2907,(R (R Z7134 u10 10) u74 74),Z2907,Z2907⟩⟩,⟨⟨(R u78 Z631 78),Z4288,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1346,Z5388,Z1346,Z1346⟩,⟨Z2347,Z6642,Z2347,Z2347⟩,⟨(R u121 Z3039 121),Z7377,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4518 u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1533,(R (R (R Z5604 u32 32) u96 96) u103 103),Z1533,Z1533⟩,⟨Z2560,(R Z6877 u64 64),Z2560,Z2560⟩,⟨Z3317,Z7554,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3683,Z7835,(R u4 Z158 4)⟩,⟨Z1070,(R (R Z5120 u32 32) u96 96),Z1070,Z1070⟩,⟨(R u102 Z1966 102),Z5822,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u117 (R u102 Z2785 102) 117),(R (R Z7070 u10 10) u74 74),(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3882,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1189,(R Z5267 u103 103),Z1189,Z1189⟩,⟨Z2204,Z6328,Z2204,Z2204⟩,⟨(R u57 Z2929 57),(R (R (R Z7157 u10 10) u64 64) u74 74),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u110 110),Z4368,(R (R u78 (R Z701 u74 74) 78) u110 110),(R (R u78 (R Z701 u74 74) 78) u110 110)⟩,⟨Z1388,(R (R Z5434 u32 32) u96 96),Z1388,Z1388⟩,⟨Z2418,Z6719,Z2418,Z2418⟩,⟨(R u124 Z3097 124),Z7428,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z903,Z4564,Z903,Z903⟩,⟨(R u79 Z1591 79),(R (R Z5623 u32 32) u96 96),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2635,Z6914,Z2635,Z2635⟩,⟨Z3382,Z7620,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3738,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1107,Z5157,Z1107,Z1107⟩,⟨Z2003,Z6018,Z2003,Z2003⟩,⟨(R u117 Z2833 117),(R (R Z7090 u10 10) u74 74),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z515 u15 15),Z4158,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1233 u96 96),Z5305,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2236,(R Z6398 u64 64),Z2236,Z2236⟩,⟨(R u121 Z2945 121),Z7200,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4428 u32 32) u96 96) u103 103),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u124 Z1424 124),Z5486,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u46 Z2458 46),Z6749,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3158,Z7465,Z3158,Z3158⟩⟩,⟨⟨Z950,Z4616,Z950,Z950⟩,⟨(R u65 Z1698 65),(R (R Z5642 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2693,Z6968,Z2693,Z2693⟩,⟨Z3471,Z7671,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3550,(R Z7758 u64 64),(R u65 Z25 65)⟩,⟨(R u4 Z989 4),Z4688,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1805,(R Z5745 u103 103),Z1805,Z1805⟩,⟨(R u53 Z2736 53),Z7024,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u102 Z270 102),Z3805,(R u102 Z270 102),(R u102 Z270 102)⟩,⟨Z1134,Z5202,Z1134,Z1134⟩,⟨(R u57 Z2102 57),(R (R Z6148 u10 10) u74 74),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2894,(R (R Z7118 u10 10) u74 74),Z2894,Z2894⟩⟩,⟨⟨(R u68 Z590 68),Z4250,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1311 u10 10),(R (R Z5348 u32 32) u96 96),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2295,Z6534,Z2295,Z2295⟩,⟨(R u57 Z3011 57),Z7263,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4453 u32 32) u96 96),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1495,(R Z5540 u103 103),Z1495,Z1495⟩,⟨(R Z2504 u110 110),Z6832,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3258,Z7503,Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z88,Z3594,(R Z7816 u64 64),Z88⟩,⟨(R u53 Z1038 53),Z5071,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1871,Z5794,Z1871,Z1871⟩,⟨Z2753,(R (R Z7047 u10 10) u74 74),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z346 4),Z3854,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1169,(R (R Z5239 u32 32) u96 96),Z1169,Z1169⟩,⟨(R Z2183 u110 110),Z6222,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z2911,(R (R Z7139 u10 10) u74 74),Z2911,Z2911⟩⟩,⟨⟨(R u78 Z635 78),Z4312,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1363,Z5397,Z1363,Z1363⟩,⟨(R u46 Z2360 46),Z6664,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R u124 Z3084 124),Z7398,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z859,(R Z4526 u103 103),Z859,Z859⟩,⟨(R u78 Z1543 78),(R (R Z5609 u32 32) u96 96),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2583,(R (R Z6887 u10 10) u74 74),Z2583,Z2583⟩,⟨Z3335,Z7567,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3691,(R Z7842 u64 64),(R u68 Z162 68)⟩,⟨Z1087,(R (R Z5125 u32 32) u96 96),Z1087,Z1087⟩,⟨(R u102 Z1973 102),Z5833,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u117 (R u102 Z2789 102) 117),(R (R Z7074 u10 10) u74 74),(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨Z387,Z3886,Z387,Z387⟩,⟨(R Z1204 u32 32),Z5272,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2215,Z6342,Z2215,Z2215⟩,⟨(R u121 Z2933 121),(R (R (R Z7162 u10 10) u64 64) u74 74),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u79 Z732 79),(R Z4380 u103 103),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1392,(R (R Z5438 u32 32) u96 96),Z1392,Z1392⟩,⟨(R u79 Z2431 79),(R (R Z6733 u10 10) u74 74),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨(R u124 Z3101 124),(R Z7433 u64 64),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z913,Z4574,Z913,Z913⟩,⟨(R u79 Z1595 79),(R (R Z5627 u32 32) u96 96),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2660,Z6934,Z2660,Z2660⟩,⟨Z3390,(R Z7632 u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3756,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1114,Z5164,Z1114,Z1114⟩,⟨Z2040,Z6062,Z2040,Z2040⟩,⟨(R u117 Z2845 117),(R (R Z7097 u10 10) u74 74),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u79 Z531 79),Z4174,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u57 Z1242 57),Z5317,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2240,Z6414,Z2240,Z2240⟩,⟨(R u57 Z2953 57),Z7218,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4433 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u124 Z1436 124),Z5493,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u46 Z2467 46),Z6780,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨(R Z3205 u110 110),(R Z7473 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z958,Z4624,Z958,Z958⟩,⟨Z1712,(R (R Z5648 u32 32) u96 96),Z1712,Z1712⟩,⟨(R u124 Z2701 124),Z6973,(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3498,Z7676,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3527,(R Z7704 u64 64),(R u1 Z11 1)⟩,⟨Z968,Z4646,Z968,Z968⟩,⟨(R u102 Z1744 102),(R Z5717 u103 103),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u53 Z2721 53),(R Z6981 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z225,Z3776,Z225,Z225⟩,⟨Z1120,Z5173,Z1120,Z1120⟩,⟨(R Z2056 u38 38),(R (R Z6112 u10 10) u74 74),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨Z2875,(R (R (R Z7106 u10 10) u64 64) u74 74),Z2875,Z2875⟩⟩,⟨⟨Z546,Z4198,Z546,Z546⟩,⟨(R u121 Z1270 121),Z5325,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2267 u60 60),(R Z6446 u64 64),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7232,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4440 u32 32) u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1461,(R (R (R Z5510 u32 32) u96 96) u103 103),Z1461,Z1461⟩,⟨Z2486,Z6787,Z2486,Z2486⟩,⟨Z3211,Z7480,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3574,Z7785,(R u65 Z30 65)⟩,⟨(R u68 Z1006 68),Z4706,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1817 u103 103),Z5757,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2741 117),Z7034,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z306 u15 15),Z3827,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1153,Z5212,Z1153,Z1153⟩,⟨(R u121 Z2121 121),(R (R Z6164 u10 10) u74 74),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2900,(R (R Z7125 u10 10) u74 74),Z2900,Z2900⟩⟩,⟨⟨Z619,(R (R Z4264 u32 32) u96 96),Z619,Z619⟩,⟨(R Z1335 u74 74),(R Z5371 u103 103),(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨Z2334,Z6592,Z2334,Z2334⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7280,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4463 u32 32) u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1500,Z5586,Z1500,Z1500⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6855 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R u124 Z3295 124),(R Z7521 u64 64),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3620,Z7824,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1058 117),(R (R Z5102 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1914 117),Z5806,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2760 53),(R (R Z7053 u10 10) u74 74),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3874,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1177,(R (R Z5245 u32 32) u96 96),Z1177,Z1177⟩,⟨(R (R Z2188 u74 74) u110 110),Z6298,(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨(R u57 Z2919 57),(R (R Z7146 u10 10) u74 74),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u79 Z641 79),(R Z4328 u103 103),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1373,Z5410,Z1373,Z1373⟩,⟨Z2404,Z6682,Z2404,Z2404⟩,⟨(R u124 Z3089 124),Z7417,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z891,(R Z4548 u103 103),Z891,Z891⟩,⟨Z1553,(R (R Z5615 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2607,(R (R Z6896 u10 10) u74 74),Z2607,Z2607⟩,⟨Z3353,Z7586,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3722,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1098,(R Z5146 u103 103),Z1098,Z1098⟩,⟨Z1982,Z5855,Z1982,Z1982⟩,⟨(R u53 Z2810 53),(R (R Z7080 u10 10) u74 74),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4137 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1215,Z5287,Z1215,Z1215⟩,⟨Z2221,Z6362,Z2221,Z2221⟩,⟨(R u121 Z2938 121),(R (R (R Z7172 u10 10) u64 64) u74 74),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u79 Z737 79),Z4396,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R Z1415 u32 32),(R Z5460 u103 103),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u79 Z2440 79),(R (R Z6740 u10 10) u74 74),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7452 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z935,Z4592,Z935,Z935⟩,⟨(R Z1601 u96 96),(R (R Z5633 u32 32) u96 96),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2667,(R Z6945 u64 64),Z2667,Z2667⟩,⟨Z3428,Z7649,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3534,Z7733,(R u1 Z15 1)⟩,⟨(R u4 Z976 4),Z4656,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1765,(R Z5726 u103 103),Z1765,Z1765⟩,⟨(R u53 Z2725 53),Z6999,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),Z3784,(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨Z1124,Z5185,Z1124,Z1124⟩,⟨(R (R Z2081 u100 100) u103 103),(R (R Z6126 u10 10) u74 74),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨Z2882,(R (R Z7110 u10 10) u74 74),Z2882,Z2882⟩⟩,⟨⟨(R u4 Z563 4),Z4214,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u121 Z1277 121),(R (R (R Z5341 u32 32) u96 96) u103 103),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u124 Z2274 124),(R Z6490 u64 64),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u121 Z2978 121),Z7242,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4444 u32 32) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1471,(R (R Z5514 u32 32) u96 96),Z1471,Z1471⟩,⟨Z2497,(R Z6792 u64 64),Z2497,Z2497⟩,⟨(R Z3235 u64 64),(R Z7487 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3582,(R Z7795 u64 64),(R u65 Z34 65)⟩,⟨(R u68 Z1013 68),Z4730,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1828 4),Z5766,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2745 117),(R (R Z7039 u10 10) u74 74),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z330 u103 103),Z3831,(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1158,Z5225,Z1158,Z1158⟩,⟨(R u121 Z2128 121),Z6174,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2904,(R (R Z7129 u10 10) u74 74),Z2904,Z2904⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4282,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R Z1339 u74 74),Z5378,(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨(R Z2344 u110 110),Z6622,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u121 Z3036 121),(R Z7291 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4467 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1518,(R (R (R Z5601 u32 32) u96 96) u103 103),Z1518,Z1518⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6868 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R u124 Z3302 124),(R Z7530 u64 64),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3644,(R Z7831 u64 64),(R u4 Z144 4)⟩,⟨(R u117 Z1065 117),(R (R Z5117 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u102 Z1957 102),Z5818,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u117 (R u102 Z2782 102) 117),(R (R Z7066 u10 10) u74 74),(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3879,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1181,(R Z5263 u103 103),Z1181,Z1181⟩,⟨Z2194,Z6313,Z2194,Z2194⟩,⟨(R u57 Z2926 57),(R (R Z7153 u10 10) u74 74),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z692 78),Z4342,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1379,Z5429,Z1379,Z1379⟩,⟨Z2412,(R Z6710 u64 64),Z2412,Z2412⟩,⟨(R u124 Z3094 124),Z7423,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z897,Z4558,Z897,Z897⟩,⟨Z1571,(R (R Z5619 u32 32) u96 96),Z1571,Z1571⟩,⟨Z2611,Z6902,Z2611,Z2611⟩,⟨Z3372,(R Z7604 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3730,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1103,Z5153,Z1103,Z1103⟩,⟨Z1995,(R (R Z5958 u10 10) u74 74),Z1995,Z1995⟩,⟨(R u53 Z2820 53),(R (R Z7086 u10 10) u74 74),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z493,(R Z4148 u103 103),Z493,Z493⟩,⟨(R Z1229 u96 96),Z5296,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2225,Z6378,Z2225,Z2225⟩,⟨(R u121 Z2942 121),Z7194,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u79 Z741 79),Z4418,(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R (R Z1420 u32 32) u60 60),Z5472,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2454,(R (R Z6745 u10 10) u74 74),Z2454,Z2454⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7460 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z944,Z4602,Z944,Z944⟩,⟨(R u65 Z1689 65),(R (R Z5638 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2678,Z6957,Z2678,Z2678⟩,⟨Z3446,(R Z7659 u64 64),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3546,Z7738,(R u65 Z22 65)⟩,⟨(R u4 Z984 4),Z4670,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1782,(R Z5734 u103 103),Z1782,Z1782⟩,⟨(R u53 Z2732 53),Z7020,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u102 Z264 102),Z3799,(R u102 Z264 102),(R u102 Z264 102)⟩,⟨Z1128,Z5198,Z1128,Z1128⟩,⟨(R u57 Z2095 57),(R (R Z6138 u10 10) u74 74),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2890,(R (R Z7115 u10 10) u74 74),Z2890,Z2890⟩⟩,⟨⟨(R u68 Z580 68),Z4230,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1288,(R (R Z5345 u32 32) u96 96),Z1288,Z1288⟩,⟨(R u124 Z2284 124),Z6502,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R u121 Z2982 121),Z7248,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R (R Z4449 u32 32) u96 96),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨Z1475,(R (R Z5519 u32 32) u96 96),Z1475,Z1475⟩,⟨(R Z2501 u110 110),Z6823,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3245,Z7499,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3589,(R Z7802 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1023,Z5066,Z1023,Z1023⟩,⟨(R u4 Z1836 4),Z5784,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2750 117),(R (R Z7043 u10 10) u74 74),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3837,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1164,(R (R (R Z5236 u32 32) u96 96) u103 103),Z1164,Z1164⟩,⟨(R u46 Z2147 46),Z6194,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z2908,(R (R Z7135 u10 10) u74 74),Z2908,Z2908⟩⟩,⟨⟨(R u78 Z632 78),Z4290,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1347,Z5389,Z1347,Z1347⟩,⟨(R u46 Z2349 46),Z6646,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R u121 Z3040 121),Z7385,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4520 u103 103),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u78 Z1534 78),(R (R (R Z5606 u32 32) u96 96) u103 103),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2576,(R Z6882 u64 64),Z2576,Z2576⟩,⟨Z3319,(R Z7556 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3684,(R Z7836 u64 64),(R u68 Z159 68)⟩,⟨Z1076,(R (R Z5121 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u102 Z1969 102),Z5823,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u117 Z2786 117),(R (R Z7071 u10 10) u74 74),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3883,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1195,Z5269,Z1195,Z1195⟩,⟨Z2207,Z6330,Z2207,Z2207⟩,⟨(R u121 Z2930 121),(R (R Z7158 u10 10) u74 74),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z4369 u32 32) u96 96),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1389,(R (R Z5435 u32 32) u96 96),Z1389,Z1389⟩,⟨(R Z2425 u15 15),Z6725,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨(R u124 Z3098 124),Z7429,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z905,Z4566,Z905,Z905⟩,⟨Z1592,(R (R Z5624 u32 32) u96 96),Z1592,Z1592⟩,⟨Z2639,(R Z6916 u64 64),Z2639,Z2639⟩,⟨Z3384,(R Z7622 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3739,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1108,Z5158,Z1108,Z1108⟩,⟨Z2030,(R Z6026 u64 64),Z2030,Z2030⟩,⟨(R u117 Z2834 117),(R (R Z7093 u10 10) u74 74),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z518 u15 15),Z4162,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R Z1234 u96 96),Z5312,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2237,Z6402,Z2237,Z2237⟩,⟨Z2946,(R Z7201 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4429 u32 32) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u124 Z1429 124),Z5487,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2461,Z6753,Z2461,Z2461⟩,⟨(R Z3180 u64 64),Z7466,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z952,Z4618,Z952,Z952⟩,⟨(R u65 Z1700 65),(R (R Z5643 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u124 Z2694 124),(R Z6970 u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3472,(R Z7672 u64 64),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3563,(R Z7762 u64 64),(R u65 Z26 65)⟩,⟨(R u4 Z990 4),Z4690,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5746 u103 103),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u117 Z2737 117),Z7025,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u102 (R u78 Z274 78) 102),Z3806,(R u102 (R u78 Z274 78) 102),(R u102 (R u78 Z274 78) 102)⟩,⟨Z1135,Z5203,Z1135,Z1135⟩,⟨(R u121 Z2112 121),(R (R Z6150 u10 10) u74 74),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2895,(R (R Z7119 u10 10) u74 74),Z2895,Z2895⟩⟩,⟨⟨(R u68 Z592 68),Z4252,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1313 u10 10),(R (R Z5350 u32 32) u96 96),(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨(R u46 Z2299 46),Z6560,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u57 Z3012 57),(R Z7264 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),(R (R Z4454 u32 32) u96 96),(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨Z1496,Z5549,Z1496,Z1496⟩,⟨Z2505,Z6837,Z2505,Z2505⟩,⟨Z3259,Z7509,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3595,Z7818,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1041 53),(R (R Z5075 u32 32) u96 96),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1885 53),Z5795,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2754 53),(R (R Z7048 u10 10) u74 74),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3861,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1172,(R (R Z5240 u32 32) u96 96),Z1172,Z1172⟩,⟨(R (R Z2184 u74 74) u110 110),Z6226,(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨(R u57 Z2914 57),(R (R Z7142 u10 10) u74 74),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u79 Z637 79),Z4314,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1367,Z5401,Z1367,Z1367⟩,⟨(R u46 (R (R Z2374 u14 14) u38 38) 46),Z6666,(R u46 (R (R Z2374 u14 14) u38 38) 46),(R u46 (R (R Z2374 u14 14) u38 38) 46)⟩,⟨(R u124 Z3085 124),Z7403,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z864,(R Z4528 u103 103),Z864,Z864⟩,⟨Z1544,(R (R Z5610 u32 32) u96 96),Z1544,Z1544⟩,⟨Z2585,(R (R Z6889 u10 10) u74 74),Z2585,Z2585⟩,⟨Z3337,Z7568,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3696,(R Z7847 u64 64),(R u68 Z164 68)⟩,⟨Z1088,(R (R Z5126 u32 32) u96 96),Z1088,Z1088⟩,⟨(R (R u102 Z1974 102) u110 110),Z5837,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨Z2806,(R (R Z7075 u10 10) u74 74),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z3922 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1208 u32 32),Z5275,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2216,(R Z6346 u64 64),Z2216,Z2216⟩,⟨(R u121 Z2934 121),(R (R Z7165 u10 10) u74 74),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u79 Z733 79),Z4382,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1393,(R (R Z5439 u32 32) u96 96),Z1393,Z1393⟩,⟨Z2433,(R (R Z6734 u10 10) u74 74),Z2433,Z2433⟩,⟨(R u124 Z3102 124),Z7438,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z914,Z4576,Z914,Z914⟩,⟨(R u79 Z1596 79),(R (R Z5628 u32 32) u96 96),(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨Z2661,Z6935,Z2661,Z2661⟩,⟨Z3422,Z7637,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3758,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1116,Z5165,Z1116,Z1116⟩,⟨Z2047,(R Z6098 u64 64),Z2047,Z2047⟩,⟨(R u117 Z2847 117),(R (R Z7098 u10 10) u74 74),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u79 Z532 79),Z4184,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u57 Z1244 57),Z5318,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2241,Z6418,Z2241,Z2241⟩,⟨(R u57 Z2954 57),Z7220,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4434 u32 32) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1441 u96 96),Z5497,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u46 Z2469 46),Z6781,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3206,Z7474,Z3206,Z3206⟩⟩,⟨⟨Z961,Z4632,Z961,Z961⟩,⟨Z1726,(R (R Z5649 u32 32) u96 96),Z1726,Z1726⟩,⟨(R u124 Z2703 124),Z6974,(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3500,(R Z7677 u64 64),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3528,Z7715,(R u1 Z12 1)⟩,⟨Z969,Z4648,Z969,Z969⟩,⟨Z1746,(R Z5719 u103 103),Z1746,Z1746⟩,⟨(R u53 Z2722 53),Z6990,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z228,Z3778,Z228,Z228⟩,⟨Z1121,Z5176,Z1121,Z1121⟩,⟨(R u102 Z2070 102),(R (R Z6114 u10 10) u74 74),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2878,(R (R Z7107 u10 10) u74 74),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4202 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u121 Z1271 121),Z5326,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2268 u60 60),Z6462,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 (R u121 Z2975 121) 124),Z7236,(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4441 u32 32) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1464,(R (R Z5511 u32 32) u96 96),Z1464,Z1464⟩,⟨Z2488,Z6788,Z2488,Z2488⟩,⟨(R Z3232 u64 64),Z7481,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3575,(R Z7786 u64 64),(R u65 Z31 65)⟩,⟨(R u68 Z1008 68),Z4708,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1822 4),Z5759,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2742 117),(R Z7035 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z310,Z3828,Z310,Z310⟩,⟨Z1155,Z5215,Z1155,Z1155⟩,⟨(R u121 Z2123 121),(R (R (R Z6166 u10 10) u64 64) u74 74),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2901,(R (R Z7126 u10 10) u74 74),Z2901,Z2901⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4272 u103 103),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1336,Z5373,Z1336,Z1336⟩,⟨Z2336,(R Z6597 u64 64),Z2336,Z2336⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7281,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u78 Z797 78),(R (R Z4464 u32 32) u96 96),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1505,(R (R (R Z5598 u32 32) u96 96) u103 103),Z1505,Z1505⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6856,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨(R u124 Z3296 124),Z7522,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3633,Z7825,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1059 117),Z5111,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1917 117),Z5809,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2762 53),(R (R Z7056 u10 10) u74 74),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3875,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1178,(R (R Z5246 u32 32) u96 96),Z1178,Z1178⟩,⟨Z2189,Z6302,Z2189,Z2189⟩,⟨(R u57 Z2920 57),(R (R Z7150 u10 10) u74 74),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z680 78),Z4334,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1374,Z5417,Z1374,Z1374⟩,⟨Z2406,(R Z6686 u64 64),Z2406,Z2406⟩,⟨(R u124 Z3090 124),Z7418,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z892,(R Z4550 u103 103),Z892,Z892⟩,⟨Z1564,(R (R Z5616 u32 32) u96 96),Z1564,Z1564⟩,⟨Z2608,(R (R Z6898 u10 10) u74 74),Z2608,Z2608⟩,⟨Z3355,Z7588,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3725,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1100,Z5149,Z1100,Z1100⟩,⟨Z1984,Z5868,Z1984,Z1984⟩,⟨(R u53 Z2817 53),(R (R (R Z7081 u10 10) u64 64) u74 74),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4138 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1218,Z5290,Z1218,Z1218⟩,⟨Z2222,Z6366,Z2222,Z2222⟩,⟨(R u121 Z2939 121),Z7188,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u79 Z738 79),Z4398,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R (R Z1416 u32 32) u60 60),(R Z5462 u103 103),(R (R Z1416 u32 32) u60 60),(R (R Z1416 u32 32) u60 60)⟩,⟨(R u79 Z2443 79),(R (R Z6741 u10 10) u74 74),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7455,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z938,Z4594,Z938,Z938⟩,⟨Z1659,(R (R Z5634 u32 32) u96 96),Z1659,Z1659⟩,⟨Z2669,Z6947,Z2669,Z2669⟩,⟨Z3430,Z7650,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3538,Z7734,(R u1 Z18 1)⟩,⟨(R u4 Z978 4),Z4660,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1770,(R Z5728 u103 103),Z1770,Z1770⟩,⟨(R u53 Z2726 53),(R Z7008 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u78 Z256 78),Z3786,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1125,Z5192,Z1125,Z1125⟩,⟨Z2083,(R (R Z6129 u10 10) u74 74),Z2083,Z2083⟩,⟨(R Z2883 u64 64),(R (R Z7111 u10 10) u74 74),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),Z4220,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u121 Z1279 121),(R (R Z5342 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u124 Z2278 124),(R Z6492 u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u121 Z2979 121),Z7243,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z758,(R (R Z4445 u32 32) u96 96),Z758,Z758⟩,⟨Z1472,(R (R Z5515 u32 32) u96 96),Z1472,Z1472⟩,⟨Z2498,Z6798,Z2498,Z2498⟩,⟨Z3237,Z7489,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3583,(R Z7796 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1015 68),Z4732,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1831 4),Z5769,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2747 117),(R (R Z7040 u10 10) u74 74),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z334,Z3832,Z334,Z334⟩,⟨Z1160,Z5228,Z1160,Z1160⟩,⟨Z2131,Z6178,Z2131,Z2131⟩,⟨Z2905,(R (R Z7131 u10 10) u74 74),Z2905,Z2905⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4284,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R Z1340 u74 74),Z5382,(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨(R Z2345 u110 110),Z6630,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u121 Z3037 121),Z7334,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4468 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1531,(R (R (R Z5602 u32 32) u96 96) u103 103),Z1531,Z1531⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6869,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R u124 Z3307 124),(R Z7538 u64 64),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3651,(R Z7832 u64 64),(R u4 Z152 4)⟩,⟨(R u117 Z1067 117),(R (R Z5118 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u102 Z1962 102),Z5819,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u117 Z2783 117),(R (R Z7068 u10 10) u74 74),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3880,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1182,(R Z5264 u103 103),Z1182,Z1182⟩,⟨Z2196,Z6318,Z2196,Z2196⟩,⟨(R u57 Z2927 57),(R (R Z7155 u10 10) u74 74),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 (R Z699 u74 74) 78),Z4344,(R u78 (R Z699 u74 74) 78),(R u78 (R Z699 u74 74) 78)⟩,⟨Z1381,(R (R (R Z5432 u32 32) u96 96) u103 103),Z1381,Z1381⟩,⟨Z2413,(R (R Z6713 u10 10) u74 74),Z2413,Z2413⟩,⟨(R u124 Z3095 124),Z7426,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z899,Z4560,Z899,Z899⟩,⟨(R (R Z1577 u15 15) u32 32),(R (R Z5620 u32 32) u96 96),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2623,Z6905,Z2623,Z2623⟩,⟨Z3373,(R Z7617 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3733,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1104,Z5155,Z1104,Z1104⟩,⟨Z1998,Z5970,Z1998,Z1998⟩,⟨(R u53 Z2821 53),(R (R Z7087 u10 10) u74 74),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z503,Z4150,Z503,Z503⟩,⟨(R Z1230 u96 96),Z5297,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2226,Z6382,Z2226,Z2226⟩,⟨(R u121 Z2943 121),Z7195,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4425 u32 32) u96 96) u103 103),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1422,Z5476,Z1422,Z1422⟩,⟨(R u46 Z2455 46),(R (R Z6746 u10 10) u74 74),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7461,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z945,Z4608,Z945,Z945⟩,⟨(R u65 Z1692 65),(R (R Z5639 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2679,Z6961,Z2679,Z2679⟩,⟨Z3469,Z7667,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3547,Z7739,(R u65 Z23 65)⟩,⟨(R u4 Z986 4),Z4672,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1787,(R Z5737 u103 103),Z1787,Z1787⟩,⟨(R u53 Z2734 53),(R Z7021 u64 64),(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u78 Z268 78),Z3801,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1129,Z5200,Z1129,Z1129⟩,⟨(R u57 Z2099 57),(R (R Z6142 u10 10) u74 74),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2891,(R (R Z7116 u10 10) u74 74),Z2891,Z2891⟩⟩,⟨⟨(R u68 Z581 68),Z4236,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1299,(R (R Z5346 u32 32) u96 96),Z1299,Z1299⟩,⟨(R u124 Z2287 124),Z6506,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z2999,Z7258,Z2999,Z2999⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R (R Z4450 u32 32) u96 96),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z1476,(R (R Z5520 u32 32) u96 96),Z1476,Z1476⟩,⟨(R Z2502 u110 110),Z6826,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3246,(R Z7500 u64 64),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3591,Z7806,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1027 53),Z5068,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1837 4),Z5790,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2751 117),(R (R Z7045 u10 10) u74 74),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3839,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1165,(R (R Z5237 u32 32) u96 96),Z1165,Z1165⟩,⟨Z2164,Z6206,Z2164,Z2164⟩,⟨Z2909,(R (R (R Z7136 u10 10) u64 64) u74 74),Z2909,Z2909⟩⟩,⟨⟨(R u78 Z633 78),Z4298,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1349,Z5390,Z1349,Z1349⟩,⟨(R u46 Z2351 46),(R Z6650 u64 64),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u121 Z3041 121),Z7386,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4522 u103 103),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1535,(R (R (R Z5607 u32 32) u96 96) u103 103),Z1535,Z1535⟩,⟨Z2581,(R (R Z6884 u10 10) u74 74),Z2581,Z2581⟩,⟨Z3323,(R Z7560 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3686,Z7840,(R u68 Z160 68)⟩,⟨Z1078,(R (R Z5122 u32 32) u96 96),Z1078,Z1078⟩,⟨(R (R u102 Z1971 102) u110 110),Z5827,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u117 (R u102 Z2787 102) 117),(R (R Z7072 u10 10) u74 74),(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3884,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1198,Z5270,Z1198,Z1198⟩,⟨Z2210,Z6338,Z2210,Z2210⟩,⟨(R u121 Z2931 121),(R (R Z7160 u10 10) u74 74),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u110 110),(R (R Z4370 u32 32) u96 96),(R (R u78 (R Z703 u74 74) 78) u110 110),(R (R u78 (R Z703 u74 74) 78) u110 110)⟩,⟨Z1390,(R (R Z5436 u32 32) u96 96),Z1390,Z1390⟩,⟨Z2428,(R Z6730 u64 64),Z2428,Z2428⟩,⟨(R u124 Z3099 124),Z7431,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z908,Z4570,Z908,Z908⟩,⟨(R u79 Z1593 79),(R (R Z5625 u32 32) u96 96),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2649,Z6920,Z2649,Z2649⟩,⟨Z3385,(R Z7626 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3745,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1110,Z5160,Z1110,Z1110⟩,⟨Z2036,(R (R Z6030 u10 10) u74 74),Z2036,Z2036⟩,⟨(R u117 Z2836 117),(R (R (R Z7094 u10 10) u64 64) u74 74),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u79 Z525 79),Z4166,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1235,(R (R Z5314 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2238,Z6406,Z2238,Z2238⟩,⟨(R u57 Z2951 57),Z7204,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4430 u32 32) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u124 Z1430 124),Z5488,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2463,Z6755,Z2463,Z2463⟩,⟨Z3197,Z7468,Z3197,Z3197⟩⟩,⟨⟨Z954,Z4620,Z954,Z954⟩,⟨(R u65 Z1703 65),(R (R Z5645 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u124 Z2697 124),Z6971,(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3475,Z7673,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3566,(R Z7767 u64 64),(R u65 Z27 65)⟩,⟨(R u68 Z999 68),Z4692,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5748 u103 103),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u117 Z2738 117),(R Z7026 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z281,Z3809,Z281,Z281⟩,⟨Z1137,Z5204,Z1137,Z1137⟩,⟨(R u121 Z2115 121),(R (R Z6158 u10 10) u74 74),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2896,(R (R Z7120 u10 10) u74 74),Z2896,Z2896⟩⟩,⟨⟨(R Z595 u74 74),Z4258,(R Z595 u74 74),(R Z595 u74 74)⟩,⟨Z1315,(R (R Z5351 u32 32) u96 96),Z1315,Z1315⟩,⟨(R u46 Z2304 46),Z6562,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R u57 Z3013 57),Z7272,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R (R Z4456 u32 32) u96 96),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1497,Z5557,Z1497,Z1497⟩,⟨(R Z2506 u110 110),(R Z6838 u64 64),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3260,Z7510,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3596,Z7820,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1043 53),Z5084,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z5796,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u53 Z2755 53),(R (R Z7050 u10 10) u74 74),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3866,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1174,(R (R Z5241 u32 32) u96 96),Z1174,Z1174⟩,⟨(R (R Z2185 u74 74) u110 110),Z6254,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨(R u57 Z2916 57),(R (R Z7143 u10 10) u74 74),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u79 Z638 79),(R (R Z4318 u32 32) u96 96),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1368,Z5402,Z1368,Z1368⟩,⟨Z2401,(R Z6669 u64 64),Z2401,Z2401⟩,⟨(R u124 Z3086 124),Z7408,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z873,(R Z4530 u103 103),Z873,Z873⟩,⟨(R u78 Z1545 78),(R (R Z5611 u32 32) u96 96),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2602,(R (R Z6890 u10 10) u74 74),Z2602,Z2602⟩,⟨Z3341,Z7576,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3718,(R Z7852 u64 64),(R u68 Z165 68)⟩,⟨Z1090,(R Z5138 u103 103),Z1090,Z1090⟩,⟨(R (R u102 Z1975 102) u110 110),Z5842,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u53 Z2807 53),(R (R Z7076 u10 10) u74 74),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z405 1),Z4122,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1209,Z5276,Z1209,Z1209⟩,⟨Z2217,Z6350,Z2217,Z2217⟩,⟨(R u121 Z2935 121),(R (R (R Z7166 u10 10) u64 64) u74 74),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u79 Z734 79),Z4390,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1394,(R (R Z5441 u32 32) u96 96),Z1394,Z1394⟩,⟨(R u79 Z2434 79),(R (R Z6736 u10 10) u74 74),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨(R u124 Z3103 124),Z7439,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z915,Z4582,Z915,Z915⟩,⟨Z1597,(R (R Z5630 u32 32) u96 96),Z1597,Z1597⟩,⟨Z2663,Z6940,Z2663,Z2663⟩,⟨Z3424,Z7641,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3762,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1117,Z5167,Z1117,Z1117⟩,⟨Z2050,(R (R Z6102 u10 10) u74 74),Z2050,Z2050⟩,⟨(R Z2857 u103 103),(R (R Z7101 u10 10) u74 74),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z535,Z4186,Z535,Z535⟩,⟨(R u57 Z1248 57),Z5319,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2242,Z6422,Z2242,Z2242⟩,⟨(R u57 Z2955 57),Z7221,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4436 u32 32) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1447,Z5501,Z1447,Z1447⟩,⟨Z2472,Z6782,Z2472,Z2472⟩,⟨(R Z3207 u110 110),Z7476,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z964,Z4636,Z964,Z964⟩,⟨(R Z1734 u38 38),(R (R Z5652 u32 32) u96 96),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u124 Z2707 124),Z6976,(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3501,(R Z7686 u64 64),Z3501,Z3501⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35496 ok35496)

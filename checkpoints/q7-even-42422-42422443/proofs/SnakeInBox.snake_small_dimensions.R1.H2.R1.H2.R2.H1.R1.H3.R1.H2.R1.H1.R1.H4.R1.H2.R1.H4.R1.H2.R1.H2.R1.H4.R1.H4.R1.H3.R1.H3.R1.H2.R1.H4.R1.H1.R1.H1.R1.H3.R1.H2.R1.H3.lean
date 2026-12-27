import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s38221 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211553) (lf 8560118009296671146032) (lf 90117)) (node (lf 99517145063587) (lf 126452897726548) (lf 99517145063587) (lf 99517145063587)) (node (lf 13624729795) (lf 8043744298613848326220) (lf 13624729795) (lf 13624729795)) (node (lf 1585320401457315920) (lf 16846225512) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1253509) (lf 3293521) (lf 8560262132181328658494) (lf 1253509)) (node (lf 1417261) (lf 6862972516317008347180) (lf 1417261) (lf 1417261)) (node (lf 1663171) (lf 8855473106447699329120) (lf 1663171) (lf 1663171)) (node (lf 108807751488355205487591464) (lf 990895281644470286) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 14027202705) (lf 3359103) (lf 14027202705) (lf 14027202705)) (node (lf 16174686383) (lf 8855247898978539700270) (lf 16174686383) (lf 16174686383)) (node (lf 15101206729) (lf 124804904779802) (lf 15101206729) (lf 15101206729)) (node (lf 15906676941) (lf 96767089967126) (lf 15906676941) (lf 15906676941))) (node (node (lf 12550627467) (lf 1026919677798285319) (lf 12550627467) (lf 12550627467)) (node (lf 8120639529) (lf 1116991671688134708) (lf 8120639529) (lf 8120639529)) (node (lf 53332287348821) (lf 1022420481854636088) (lf 53332287348821) (lf 53332287348821)) (node (lf 206716307046456) (lf 972885277557686304) (lf 206716307046456) (lf 206716307046456)))) (node (node (node (lf 1204359) (lf 3408175) (lf 7010609525898806263864) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 1080981567239487574) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412634141899923931268) (lf 9150611993433217990732) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876195) (lf 738667307118886924) (lf 1876195) (lf 1876195))) (node (node (lf 9597722763) (lf 3473755) (lf 127556503011396) (lf 9597722763)) (node (lf 103915460059277) (lf 9150395803058917769260) (lf 103915460059277) (lf 103915460059277)) (node (lf 121509793849485) (lf 1022420478901846028) (lf 121509793849485) (lf 121509793849485)) (node (lf 136905372803273) (lf 82473304375316) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 12013756563) (lf 981879285827190828) (lf 12013756563) (lf 12013756563)) (node (lf 12148170899) (lf 8855355985369596788782) (lf 12148170899) (lf 12148170899)) (node (lf 6107619411) (lf 124806381305888) (lf 6107619411) (lf 6107619411)) (node (lf 1958063) (lf 122055857782806) (lf 1958063) (lf 1958063))) (node (node (lf 14832607373) (lf 963872580610506759) (lf 14832607373) (lf 14832607373)) (node (lf 11584834534455803985946) (lf 8855464075059188760628) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 136904298930377) (lf 1022439173821022268) (lf 136904298930377) (lf 136904298930377)) (node (lf 3113068) (lf 91270471270436) (lf 3113068) (lf 3113068)))) (node (node (node (lf 1351813) (lf 3227961) (lf 122058139484216) (lf 1351813)) (node (lf 7046766629) (lf 1080983766396960858) (lf 7046766629) (lf 7046766629)) (node (lf 15503909063) (lf 1080987063388209236) (lf 15503909063) (lf 15503909063)) (node (lf 8707908163813707907236) (lf 7231952416195958210572) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 13758472331) (lf 3228009) (lf 127557845188696) (lf 13758472331)) (node (lf 34637904994343) (lf 963864884029325356) (lf 34637904994343) (lf 34637904994343)) (node (lf 14027415751) (lf 1022435872199081998) (lf 14027415751) (lf 14027415751)) (node (lf 811051) (lf 96766955749396) (lf 811051) (lf 811051))) (node (node (lf 14429642899) (lf 837765192095219719) (lf 14429642899) (lf 14429642899)) (node (lf 103915996995749) (lf 8855419035764380090414) (lf 103915996995749) (lf 103915996995749)) (node (lf 1531272257522401300) (lf 1022424878559035428) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1085498367650955440) (lf 990910675612794906) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14966841487) (lf 112155823800325) (lf 14966841487) (lf 14966841487)) (node (lf 12685107373) (lf 1026922976333430842) (lf 12685107373) (lf 12685107373)) (node (lf 122610379350227) (lf 15235317828) (lf 122610379350227) (lf 122610379350227)) (node (lf 3178761) (lf 107763145932836) (lf 3178761) (lf 3178761)))) (node (node (node (lf 139269) (lf 3227973) (lf 118759872987196) (lf 139269)) (node (lf 3154485291) (lf 1035953267547095140) (lf 3154485291) (lf 3154485291)) (node (lf 15638012103) (lf 9150611998930776129622) (lf 15638012103) (lf 15638012103)) (node (lf 1908841) (lf 82472901722126) (lf 1908841) (lf 1908841))) (node (node (lf 1187857) (lf 3506547) (lf 1187857) (lf 1187857)) (node (lf 8781442908838841073806) (lf 9150566939844758159404) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 999913480043151502) (lf 1044959918052671508) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1663147) (lf 8191327227616722354196) (lf 1663147) (lf 1663147))) (node (node (lf 12416393365) (lf 1035923580733145134) (lf 12416393365) (lf 12416393365)) (node (lf 9002857885867424645268) (lf 8412553066105004310580) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610110881991) (lf 124809335062566) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056371) (lf 846777889042399264) (lf 2056371) (lf 2056371))) (node (node (lf 11208532131) (lf 1117004866700378188) (lf 11208532131) (lf 11208532131)) (node (lf 12819325103) (lf 8486511182484352008250) (lf 12819325103) (lf 12819325103)) (node (lf 6376087639) (lf 124809335472216) (lf 6376087639) (lf 6376087639)) (node (lf 3326223) (lf 8560118003799113007142) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 548871) (lf 3506467) (lf 7305793455477668479024) (lf 548871)) (node (lf 99517413531813) (lf 136347495596039) (lf 99517413531813) (lf 99517413531813)) (node (lf 1613893) (lf 8855401037858544992332) (lf 1613893) (lf 1613893)) (node (lf 123710025212113) (lf 78074720927756) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1384593) (lf 3473749) (lf 127556100358206) (lf 1384593)) (node (lf 33538393350181) (lf 8486285994806401679404) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698504331) (lf 9150621013826612281444) (lf 14698504331) (lf 14698504331)) (node (lf 128108608659657) (lf 107761669537806) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1812111379) (lf 3473791) (lf 1812111379) (lf 1812111379)) (node (lf 11879686289) (lf 7896044228741662457902) (lf 11879686289) (lf 11879686289)) (node (lf 16174948497) (lf 1022420479841370138) (lf 16174948497) (lf 16174948497)) (node (lf 1957999) (lf 990895282181341206) (lf 1957999) (lf 1957999))) (node (node (lf 14698111123) (lf 1035926879402246196) (lf 14698111123) (lf 14698111123)) (node (lf 12416622745) (lf 8855401024664405458996) (lf 12416622745) (lf 12416622745)) (node (lf 66526963769431) (lf 1022431476971077688) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905641238745) (lf 120959567183904) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1335435) (lf 3260721) (lf 990896383974686776) (lf 1335435)) (node (lf 783718705347707014) (lf 1117010364392734806) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1630279) (lf 981902372551442516) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 9395503116) (lf 1876069) (lf 1876069))) (node (node (lf 10403045515) (lf 3408225) (lf 999920076843630662) (lf 10403045515)) (node (lf 103915728511117) (lf 8043618180232095678508) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306960662733) (lf 1022431474018287628) (lf 130306960662733) (lf 130306960662733)) (node (lf 8855486620552901755048) (lf 828743699054985236) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10182836929063844724740) (lf 1026915281966759980) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1482805) (lf 1008901980485746734) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 124808529051680) (lf 14430134419) (lf 14430134419)) (node (lf 13577312605488510992432) (lf 10335027226) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 120958896783500) (lf 1008908577555300357) (lf 120958896783500) (lf 120958896783500)) (node (lf 9224227824150620029098) (lf 9150666023434607001652) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1117015867454570648) (lf 16845865020) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 25502253116) (lf 96768029491236) (lf 25502253116) (lf 25502253116)))) (node (node (node (lf 188423) (lf 3391803) (lf 990896384243122236) (lf 188423)) (node (lf 11342766245) (lf 1026943867054456839) (lf 11342766245) (lf 11342766245)) (node (lf 5436416071) (lf 1117018059967332436) (lf 5436416071) (lf 5436416071)) (node (lf 57731273252903) (lf 990896381021896716) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7527046280383705464964) (lf 3391851) (lf 127558247841886) (lf 7527046280383705464964)) (node (lf 91277957943850287122169894) (lf 1035922479140995116) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16040730823) (lf 124804502126612) (lf 16040730823) (lf 16040730823)) (node (lf 1941731) (lf 990893083023835156) (lf 1941731) (lf 1941731))) (node (node (lf 2214797335) (lf 95666437783598) (lf 2214797335) (lf 2214797335)) (node (lf 103916265447573) (lf 8855446057362144362542) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232775720983) (lf 1022435873675477028) (lf 52232775720983) (lf 52232775720983)) (node (lf 203416228479026) (lf 14765211674) (lf 203416228479026) (lf 203416228479026))) (node (node (lf 122058542629006) (lf 963882479369502796) (lf 122058542629006) (lf 122058542629006)) (node (lf 12685058221) (lf 8043744288718243676218) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956933029609626) (lf 124809335324742) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293449) (lf 118758262374436) (lf 3293449) (lf 3293449)))) (node (node (node (lf 335889) (lf 3211591) (lf 127555966140476) (lf 335889)) (node (lf 3154468875) (lf 1080989263955099748) (lf 3154468875) (lf 3154468875)) (node (lf 14564335817) (lf 8412724223781565628506) (lf 14564335817) (lf 14564335817)) (node (lf 62129454243881) (lf 936826793187606542) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 5435957263) (lf 3424633) (lf 5435957263) (lf 5435957263)) (node (lf 1450033) (lf 9150593961442522431532) (lf 1450033) (lf 1450033)) (node (lf 1071978770662473870) (lf 124804636344342) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 925805) (lf 122055723565076) (lf 925805) (lf 925805))) (node (node (lf 1269787) (lf 1116988374160179246) (lf 1269787) (lf 1269787)) (node (lf 4228325399) (lf 7896125296833490157620) (lf 4228325399) (lf 4228325399)) (node (lf 119311441649815) (lf 16845684774) (lf 119311441649815) (lf 119311441649815)) (node (lf 9224480056518695862450) (lf 855787287454646304) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12013854883) (lf 117656804573268) (lf 12013854883) (lf 12013854883)) (node (lf 12685090993) (lf 8855464078357723643962) (lf 12685090993) (lf 12685090993)) (node (lf 15101321431) (lf 15235481688) (lf 15101321431) (lf 15101321431)) (node (lf 3277077) (lf 7231979452087373643814) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 286739) (lf 3227941) (lf 8560181059691454447664) (lf 286739)) (node (lf 8412526037914533249156) (lf 981902375571374166) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 55531042086981) (lf 8486484170782192386124) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709958095064) (lf 6936642381429482881036) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 1646761) (lf 3178841) (lf 108864805060676) (lf 1646761)) (node (lf 59927477723173) (lf 7527082324569524437036) (lf 59927477723173) (lf 59927477723173)) (node (lf 12249124497688531386436) (lf 1022398488668962828) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 132506789404841) (lf 990910674807488526) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5570256915) (lf 783720902088310828) (lf 5570256915) (lf 5570256915)) (node (lf 16174686353) (lf 8486340039101441851438) (lf 16174686353) (lf 16174686353)) (node (lf 123709085556881) (lf 1022435873004388378) (lf 123709085556881) (lf 123709085556881)) (node (lf 909415) (lf 107762206408726) (lf 909415) (lf 909415))) (node (node (lf 12684845205) (lf 1116991672560844852) (lf 12684845205) (lf 12684845205)) (node (lf 16711622809) (lf 8486484157588052852788) (lf 16711622809) (lf 16711622809)) (node (lf 103971162662587912732344344) (lf 15235219512) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1121531563521933528) (lf 13959299104) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1597603) (lf 3473717) (lf 107764488110136) (lf 1597603)) (node (lf 1035923583015338118) (lf 1026940570734198874) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12027736550504451858438) (lf 1117010363385823316) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 13134568224772871192612) (lf 7010510422517748121612) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 7453250302387237781643) (lf 3391845) (lf 118761215164496) (lf 7453250302387237781643)) (node (lf 130304812884109) (lf 9150422824656682041388) (lf 130304812884109) (lf 130304812884109)) (node (lf 130305886822541) (lf 1044959917515800588) (lf 130305886822541) (lf 130305886822541)) (node (lf 909421) (lf 9932374036) (lf 909421) (lf 909421))) (node (node (lf 10268876947) (lf 1035922481355735084) (lf 10268876947) (lf 10268876947)) (node (lf 31339638464533) (lf 1116988373153251374) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972369477) (lf 127558583386144) (lf 48933972369477) (lf 48933972369477)) (node (lf 132507057856721) (lf 101165404979226) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12819062935) (lf 1026922978682372154) (lf 12819062935) (lf 12819062935)) (node (lf 9224227823600260169882) (lf 8265060181606887161914) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1794139) (lf 1044959920871243838) (lf 1794139) (lf 1794139)) (node (lf 25636356158) (lf 8191183121224739258404) (lf 25636356158) (lf 25636356158)))) (node (node (node (lf 1237127) (lf 3522875) (lf 107764756545596) (lf 1237127)) (node (lf 11879653541) (lf 1035951068658057312) (lf 11879653541) (lf 11879653541)) (node (lf 5973286981) (lf 8265123247394833252438) (lf 5973286981) (lf 5973286981)) (node (lf 128108608413863) (lf 108861046964236) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1215997189231337478) (lf 3408241) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 97318524510351) (lf 8265105209906579554348) (lf 97318524510351) (lf 97318524510351)) (node (lf 16040730767) (lf 1022418280415428628) (lf 16040730767) (lf 16040730767)) (node (lf 1958115) (lf 7674692292762348781588) (lf 1958115) (lf 1958115))) (node (node (lf 3825410069) (lf 981880385204600878) (lf 3825410069) (lf 3825410069)) (node (lf 134702591025301) (lf 9150611976940543574062) (lf 134702591025301) (lf 134702591025301)) (node (lf 52232641372183) (lf 15235055652) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007251) (lf 846766893925957664) (lf 2007251) (lf 2007251))) (node (node (lf 1297089471455625232) (lf 1008918473160097797) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1564735) (lf 8855401027962940342330) (lf 1564735) (lf 1564735)) (node (lf 15101305051) (lf 16845946950) (lf 15101305051) (lf 15101305051)) (node (lf 3244301) (lf 122056797306916) (lf 3244301) (lf 3244301)))) (node (node (node (lf 598057) (lf 3342663) (lf 990900782423916606) (lf 598057)) (node (lf 12550774955) (lf 1080990363332509798) (lf 12550774955) (lf 12550774955)) (node (lf 1663051) (lf 8486529214475047567450) (lf 1663051) (lf 1663051)) (node (lf 62129454227497) (lf 90169483231246) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 3288604689) (lf 3219847) (lf 3288604689) (lf 3288604689)) (node (lf 11215841098488869093392) (lf 8855473077860397006892) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12396644407632368042000) (lf 1022425977131155478) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7315693645) (lf 828744798566613014) (lf 7315693645) (lf 7315693645))) (node (node (lf 1270064576834265106) (lf 98964972666932) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 4228177943) (lf 8855355988668131672116) (lf 4228177943) (lf 4228177943)) (node (lf 135804116066455) (lf 1022431476434206768) (lf 135804116066455) (lf 135804116066455)) (node (lf 136355885383860) (lf 999902477677985824) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 24741763391523) (lf 123154228576340) (lf 24741763391523) (lf 24741763391523)) (node (lf 12752191664) (lf 9150666026733141884986) (lf 12752191664) (lf 12752191664)) (node (lf 14967070935) (lf 127558584336488) (lf 14967070935) (lf 14967070935)) (node (lf 3211543) (lf 107763280150566) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 118759067680816) (lf 1204357)) (node (lf 2751782947) (lf 1026938369496236039) (lf 2751782947) (lf 2751782947)) (node (lf 112713432342723) (lf 8855446073854818779212) (lf 112713432342723) (lf 112713432342723)) (node (lf 1859683) (lf 990874390789013516) (lf 1859683) (lf 1859683))) (node (node (lf 1812045835) (lf 3342681) (lf 118760409858116) (lf 1812045835)) (node (lf 90673421238057828838834188) (lf 8264952087519248678956) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12249124497688531337228) (lf 1022407284762116108) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 132506789388489) (lf 127552879132686) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14161191059) (lf 918828890909671468) (lf 14161191059) (lf 14161191059)) (node (lf 3959857203) (lf 7896125293534955274286) (lf 3959857203) (lf 3959857203)) (node (lf 8855446076609772716176) (lf 15234973722) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1974511) (lf 990910675344359446) (lf 1974511) (lf 1974511))) (node (node (lf 14832607387) (lf 918836587625283642) (lf 14832607387) (lf 14832607387)) (node (lf 33539064487963) (lf 8486511179185817124916) (lf 33539064487963) (lf 33539064487963)) (node (lf 136904298930391) (lf 1022425979681292348) (lf 136904298930391) (lf 136904298930391)) (node (lf 1121531562716496056) (lf 1802272) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 303109) (lf 3473719) (lf 118759604551736) (lf 303109)) (node (lf 3825541159) (lf 1035947767908483079) (lf 3825541159) (lf 3825541159)) (node (lf 127008023060679) (lf 1080983764853276756) (lf 127008023060679) (lf 127008023060679)) (node (lf 130307497435301) (lf 7674638245168773726220) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 81000834017446539126980612) (lf 3359079) (lf 127557308317776) (lf 81000834017446539126980612)) (node (lf 8707709976289488486540) (lf 8265060173910305767468) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707800064226900869260) (lf 1022408384407977998) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 909411) (lf 990882087907393556) (lf 909411) (lf 909411))) (node (node (lf 1237015) (lf 810743599364210734) (lf 1237015) (lf 1237015)) (node (lf 11363464594523139899412) (lf 9150548926545760272430) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1531272257522516036) (lf 1022413883442593828) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1085498367919587536) (lf 104463939911706) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14966841499) (lf 1035930177937129530) (lf 14966841499) (lf 14966841499)) (node (lf 4094124077) (lf 9150503897146556252218) (lf 4094124077) (lf 4094124077)) (node (lf 1558297154224275482) (lf 1022425980218163268) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195139) (lf 7674692301558441803812) (lf 3195139) (lf 3195139)))) (node (node (node (lf 139271) (lf 3350935) (lf 8191291220809935880252) (lf 139271)) (node (lf 15637815465) (lf 1117015861816655968) (lf 15637815465) (lf 15637815465)) (node (lf 7047159881) (lf 8412724221582542372950) (lf 7047159881) (lf 7047159881)) (node (lf 9076870068535266394278) (lf 122055186694156) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 11745222795) (lf 3359091) (lf 11745222795) (lf 11745222795)) (node (lf 131403519221903) (lf 8265123224305089069100) (lf 131403519221903) (lf 131403519221903)) (node (lf 14966907023) (lf 1022425976996937748) (lf 14966907023) (lf 14966907023)) (node (lf 1859787) (lf 990899680093700116) (lf 1859787) (lf 1859787))) (node (node (lf 5973155865) (lf 1008901983103090734) (lf 5973155865) (lf 5973155865)) (node (lf 9002857885867424759972) (lf 837768492375031860) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12617996332616565440534) (lf 1022420480646676518) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2023635) (lf 891809487940616224) (lf 2023635) (lf 2023635))) (node (node (lf 1297089471455625232) (lf 1035940071326973957) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 516143) (lf 8486484160886587736122) (lf 516143) (lf 516143)) (node (lf 1826911) (lf 1044959922079203408) (lf 1826911) (lf 1826911)) (node (lf 3162383) (lf 8560081975002093977638) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1253511) (lf 3178833) (lf 8191291221909447508030) (lf 1253511)) (node (lf 11745452171) (lf 1117019160485757030) (lf 11745452171) (lf 11745452171)) (node (lf 1679563) (lf 9150666044325327929434) (lf 1679563) (lf 1679563)) (node (lf 66528037642281) (lf 96766553096206) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11879456911) (lf 3441021) (lf 11879456911) (lf 11879456911)) (node (lf 132503030849709) (lf 810743596075876398) (lf 132503030849709) (lf 132503030849709)) (node (lf 14027432137) (lf 1022439171270885398) (lf 14027432137) (lf 14027432137)) (node (lf 7315497005) (lf 90170020102166) (lf 7315497005) (lf 7315497005))) (node (node (lf 1532059) (lf 1008905279020367877) (lf 1532059) (lf 1532059)) (node (lf 1396149972701069334) (lf 1008905279020630068) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 9076770979996205891734) (lf 11811971120) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136356019618006) (lf 120959030247456) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 55528894341157) (lf 125351037140999) (lf 55528894341157) (lf 55528894341157)) (node (lf 5570650179) (lf 1026932871938080844) (lf 5570650179) (lf 5570650179)) (node (lf 53332690018385) (lf 1044959923018727518) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162395) (lf 999920074696146982) (lf 3162395) (lf 3162395)))))) (node (node (node (node (node (lf 548869) (lf 3244321) (lf 101166881374256) (lf 548869)) (node (lf 125905424130211) (lf 131950321729620) (lf 125905424130211) (lf 125905424130211)) (node (lf 14161600707) (lf 8265105227498765598796) (lf 14161600707) (lf 14161600707)) (node (lf 1585320401457315872) (lf 639588115048153100) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 1384581) (lf 3342673) (lf 118760007204926) (lf 1384581)) (node (lf 33538124898341) (lf 783720898799976492) (lf 33538124898341) (lf 33538124898341)) (node (lf 1794251) (lf 9150621011627589025888) (lf 1794251) (lf 1794251)) (node (lf 108807751488355205353373736) (lf 103363622961166) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 936845489248256140) (lf 3383707) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 132503030849681) (lf 9150395804158429397038) (lf 132503030849681) (lf 132503030849681)) (node (lf 16174948553) (lf 1022407285701640218) (lf 16174948553) (lf 16174948553)) (node (lf 15906676909) (lf 7969822184643240591382) (lf 15906676909) (lf 15906676909))) (node (node (lf 14698111115) (lf 1026919680147488820) (lf 14698111115) (lf 14698111115)) (node (lf 8120639513) (lf 8043744285419708792884) (lf 8120639513) (lf 8120639513)) (node (lf 48934106603593) (lf 882806688678707256) (lf 48934106603593) (lf 48934106603593)) (node (lf 206716306915384) (lf 120959432949792) (lf 206716306915384) (lf 206716306915384)))) (node (node (node (lf 1335431) (lf 3440943) (lf 7674692312553558081592) (lf 1335431)) (node (lf 96218610196643) (lf 1080981567373705302) (lf 96218610196643) (lf 96218610196643)) (node (lf 1026930679425286276) (lf 8855473095452583051340) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892579) (lf 792710503452639244) (lf 1892579) (lf 1892579))) (node (node (lf 10403029131) (lf 3490139) (lf 8560226107782356140102) (lf 10403029131)) (node (lf 103915728511141) (lf 7527109346167288709164) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510062301381) (lf 1022421578413490188) (lf 121510062301381) (lf 121510062301381)) (node (lf 136905372803241) (lf 84672327663636) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 14161240211) (lf 1008900880973791237) (lf 14161240211) (lf 14161240211)) (node (lf 12550824099) (lf 9150503890549486485550) (lf 12550824099) (lf 12550824099)) (node (lf 6107586579) (lf 124806918242336) (lf 6107586579) (lf 6107586579)) (node (lf 1974385) (lf 127553416003606) (lf 1974385) (lf 1974385))) (node (node (lf 103364428988556) (lf 963872583899070522) (lf 103364428988556) (lf 103364428988556)) (node (lf 11584825526706189451290) (lf 9150611980239078457396) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 136904298930329) (lf 1044959920737026108) (lf 136904298930329) (lf 136904298930329)) (node (lf 25502253116) (lf 6789194542823244169252) (lf 25502253116) (lf 25502253116)))) (node (node (node (lf 1613957) (lf 3277113) (lf 127555697705016) (lf 1613957)) (node (lf 3825606697) (lf 1117012563281772634) (lf 3825606697) (lf 3825606697)) (node (lf 8486466154191170060422) (lf 1117015860944044116) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003056068993060733092) (lf 990893082486964236) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 11611021453) (lf 3309929) (lf 1044957174105440350) (lf 11611021453)) (node (lf 26941189316623) (lf 981879282807242796) (lf 26941189316623) (lf 26941189316623)) (node (lf 14966989003) (lf 15234875406) (lf 14966989003) (lf 14966989003)) (node (lf 614443) (lf 7010591491709087449108) (lf 614443) (lf 614443))) (node (node (lf 963853893275631750) (lf 837765197262700590) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 103915996995733) (lf 9150566940944269787182) (lf 103915996995733) (lf 103915996995733)) (node (lf 1761367) (lf 1130511269615927332) (lf 1761367) (lf 1761367)) (node (lf 1085497268139327664) (lf 8191327230915257237530) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 104463940632718) (lf 112159112200268) (lf 104463940632718) (lf 104463940632718)) (node (lf 1548475) (lf 1035930175722389562) (lf 1548475) (lf 1548475)) (node (lf 122610379350171) (lf 16845930564) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211529) (lf 108862657576996) (lf 3211529) (lf 3211529)))) (node (node (node (lf 204805) (lf 3260741) (lf 999920076172542012) (lf 204805)) (node (lf 3959791659) (lf 1035953267681312868) (lf 3959791659) (lf 3959791659)) (node (lf 14027399365) (lf 8855473100950141190230) (lf 14027399365) (lf 14027399365)) (node (lf 62129454243941) (lf 990876589946519566) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1140973581) (lf 3252619) (lf 1140973581) (lf 1140973581)) (node (lf 8781505959783715651726) (lf 8412724198492798189612) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1071971074081079438) (lf 15234924564) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 9224444023323630321834) (lf 118757188632596) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14563877013) (lf 1080959577006932014) (lf 14563877013) (lf 14563877013)) (node (lf 4228325427) (lf 8855274923874838855732) (lf 4228325427) (lf 4228325427)) (node (lf 135804653084887) (lf 1022439172344627238) (lf 135804653084887) (lf 135804653084887)) (node (lf 1859795) (lf 972878680487821344) (lf 1859795) (lf 1859795))) (node (node (lf 11476967587) (lf 1117004866834595916) (lf 11476967587) (lf 11476967587)) (node (lf 12819341497) (lf 8855446063959214129210) (lf 12819341497) (lf 12819341497)) (node (lf 123710025195735) (lf 999917871176597592) (lf 123710025195735) (lf 123710025195735)) (node (lf 3178773) (lf 101166210285606) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 155659) (lf 3522851) (lf 7969876242132420296752) (lf 155659)) (node (lf 125906229502117) (lf 136348502523988) (lf 125906229502117) (lf 125906229502117)) (node (lf 46734412128323) (lf 9150548943038434689100) (lf 46734412128323) (lf 46734412128323)) (node (lf 123710025179345) (lf 5682263784414951669772) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1646737) (lf 3490133) (lf 7674737355146901635140) (lf 1646737)) (node (lf 26941055082509) (lf 8855220876281263800364) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 9150666049822886068324) (lf 1679437) (lf 1679437)) (node (lf 128108608659625) (lf 990900779202691086) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 3422724115) (lf 3506559) (lf 3422724115) (lf 3422724115)) (node (lf 16174686381) (lf 8043618181331607306286) (lf 16174686381) (lf 16174686381)) (node (lf 123709085556937) (lf 1022421579353014298) (lf 123709085556937) (lf 123709085556937)) (node (lf 7584211047) (lf 103364159832086) (lf 7584211047) (lf 7584211047))) (node (node (lf 14698111115) (lf 1080962875541815348) (lf 14698111115) (lf 14698111115)) (node (lf 16711622837) (lf 9150548929844295155764) (lf 16711622837) (lf 16711622837)) (node (lf 53332287332425) (lf 1022435875017654328) (lf 53332287332425) (lf 53332287332425)) (node (lf 136905641238713) (lf 1044943972181000224) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1597579) (lf 3309873) (lf 104465953177656) (lf 1597579)) (node (lf 8486285992611741450374) (lf 1008926169741606917) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12027664485213765386246) (lf 1008923970718318676) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 57731139018789) (lf 6936714439023520940044) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 11476787339) (lf 3490145) (lf 14765572166) (lf 11476787339)) (node (lf 130304007577741) (lf 8264979109117012951084) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510062301325) (lf 1022435872064864268) (lf 121510062301325) (lf 121510062301325)) (node (lf 9150634525732254580904) (lf 846758097832902676) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10182981044251920580612) (lf 1026915282100977708) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 33538661834773) (lf 1026916379263664174) (lf 33538661834773) (lf 33538661834773)) (node (lf 14698569923) (lf 124809065988128) (lf 14698569923) (lf 14698569923)) (node (lf 13577312605488510795824) (lf 90170288537626) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 990895282450497676) (lf 1008908580038639674) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 9224227824150620029082) (lf 918836584202731578) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1117012018962432152) (lf 1022431477373730878) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 7449862207) (lf 7010591500505180471332) (lf 7449862207) (lf 7449862207)))) (node (node (node (lf 319495) (lf 3440955) (lf 8560145037491505184828) (lf 319495)) (node (lf 11879653543) (lf 1026943869403299936) (lf 11879653543) (lf 11879653543)) (node (lf 5973286983) (lf 1080990361923141716) (lf 5973286983) (lf 5973286983)) (node (lf 13208364209916567371846) (lf 104463000387596) (lf 13208364209916567371846) (lf 13208364209916567371846))) (node (node (lf 1171471) (lf 3457387) (lf 1171471) (lf 1171471)) (node (lf 91277957943850287122169870) (lf 1080958476085788716) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027382927) (lf 1022407285298987028) (lf 14027382927) (lf 14027382927)) (node (lf 2056429) (lf 8191183112428646236180) (lf 2056429) (lf 2056429))) (node (node (lf 3825410071) (lf 95666572001326) (lf 3825410071) (lf 3825410071)) (node (lf 134702859493557) (lf 9150593962542034059310) (lf 134702859493557) (lf 134702859493557)) (node (lf 48934106488855) (lf 124809335046180) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023669) (lf 122056126218266) (lf 2023669) (lf 2023669))) (node (node (lf 122058542596238) (lf 963882479503720524) (lf 122058542596238) (lf 122058542596238)) (node (lf 1548469) (lf 8265105217603160948794) (lf 1548469) (lf 1548469)) (node (lf 9224362949183415074970) (lf 1022439174492110918) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326217) (lf 999920074561929252) (lf 3326217) (lf 3326217)))) (node (node (node (lf 598033) (lf 3227975) (lf 7969876249829001691198) (lf 598033)) (node (lf 3959775243) (lf 1117018059967332359) (lf 3959775243) (lf 3959775243)) (node (lf 15638077641) (lf 8486511200076538052698) (lf 15638077641) (lf 15638077641)) (node (lf 66527500755017) (lf 120955808776206) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 2214731789) (lf 3449251) (lf 2214731789) (lf 2214731789)) (node (lf 62125695688749) (lf 8486529189186280128556) (lf 62125695688749) (lf 62125695688749)) (node (lf 1712209) (lf 1022407285433204758) (lf 1712209) (lf 1712209)) (node (lf 7584194637) (lf 127553281785876) (lf 7584194637) (lf 7584194637))) (node (node (lf 50031738707979) (lf 837768495663366196) (lf 50031738707979) (lf 50031738707979)) (node (lf 3825524759) (lf 8043699249423435006004) (lf 3825524759) (lf 3825524759)) (node (lf 135804250415255) (lf 1022418282294476848) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712114405) (lf 936852081955274784) (lf 16712114405) (lf 16712114405))) (node (node (lf 12013887651) (lf 119855693643860) (lf 12013887651) (lf 12013887651)) (node (lf 104466222612656) (lf 9150611983537613340730) (lf 104466222612656) (lf 104466222612656)) (node (lf 15101321431) (lf 16846094424) (lf 15101321431) (lf 15101321431)) (node (lf 3293461) (lf 990896382766727206) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 548883) (lf 3260709) (lf 108863462883376) (lf 548883)) (node (lf 8412526040113556504708) (lf 1008923970718318597) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926090784102505085681668) (lf 8855419052257054507084) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709958095056) (lf 7231790286609372577804) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 7379454317793767374980) (lf 3211609) (lf 8560226106682844512324) (lf 7379454317793767374980)) (node (lf 90673421238059478307651620) (lf 810742496564248620) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12248998395249496195084) (lf 1022399588180606988) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 136904835915977) (lf 118756785979406) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10134659219) (lf 810742499852582956) (lf 10134659219) (lf 10134659219)) (node (lf 8855234388183685070992) (lf 8855274920576303972398) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 132505178579089) (lf 124809334964250) (lf 132505178579089) (lf 132505178579089)) (node (lf 7449927727) (lf 990900779739562006) (lf 7449927727) (lf 7449927727))) (node (node (lf 14832328853) (lf 1116991671687872519) (lf 14832328853) (lf 14832328853)) (node (lf 1116994424494424216) (lf 8855419039062914973748) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 103972048137830297584074776) (lf 16845832248) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1121531563521933496) (lf 120960775290912) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 7158066364012550996100) (lf 3522869) (lf 108863999754296) (lf 7158066364012550996100)) (node (lf 1384489) (lf 1026940570868416602) (lf 1384489) (lf 1384489)) (node (lf 118210990497987) (lf 1008926169741606996) (lf 118210990497987) (lf 118210990497987)) (node (lf 130307766132933) (lf 91268860657676) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1155085) (lf 3424613) (lf 999920077514719312) (lf 1155085)) (node (lf 6936768500368374268044) (lf 918828887621337132) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306960629901) (lf 15234859020) (lf 130306960629901) (lf 130306960629901)) (node (lf 893027) (lf 7010501419716539875348) (lf 893027) (lf 893027))) (node (node (lf 12147925139) (lf 1080958477495304236) (lf 12147925139) (lf 12147925139)) (node (lf 33538661720085) (lf 8043744282121173909550) (lf 33538661720085) (lf 33538661720085)) (node (lf 48933972369429) (lf 1859616) (lf 48933972369429) (lf 48933972369429)) (node (lf 132507057856689) (lf 990895282449776666) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14966546583) (lf 1035930175722176517) (lf 14966546583) (lf 14966546583)) (node (lf 1548349) (lf 8412634134196832010298) (lf 1548349) (lf 1548349)) (node (lf 52232909905947) (lf 12751495230) (lf 52232909905947) (lf 52232909905947)) (node (lf 210014103650366) (lf 8560118002699601379364) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 1368199) (lf 3195197) (lf 108864268189756) (lf 1368199)) (node (lf 12416524453) (lf 1080987063388209157) (lf 12416524453) (lf 12416524453)) (node (lf 7047028805) (lf 8412697199984778100822) (lf 7047028805) (lf 7047028805)) (node (lf 131407143297191) (lf 114358605185036) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11745239183) (lf 3441009) (lf 11745239183) (lf 11745239183)) (node (lf 105015240155303) (lf 8412679162496524402732) (lf 105015240155303) (lf 105015240155303)) (node (lf 14966939847) (lf 1022420479438716948) (lf 14966939847) (lf 14966939847)) (node (lf 2056431) (lf 103364025614356) (lf 2056431) (lf 2056431))) (node (node (lf 5972893717) (lf 981880382318559239) (lf 5972893717) (lf 5972893717)) (node (lf 103915996881045) (lf 8855473078959908634670) (lf 103915996881045) (lf 103915996881045)) (node (lf 12617996333166656897094) (lf 16845668388) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 2007219) (lf 11006148640) (lf 2007219) (lf 2007219))) (node (node (lf 158336117121048) (lf 1008918475643289676) (lf 158336117121048) (lf 158336117121048)) (node (lf 4228341807) (lf 9150548933142830039098) (lf 4228341807) (lf 4228341807)) (node (lf 14832853197) (lf 1022435876628267088) (lf 14832853197) (lf 14832853197)) (node (lf 3260685) (lf 127554355527716) (lf 3260685) (lf 3260685)))) (node (node (node (lf 79791760605869320014184452) (lf 3440973) (lf 108864402407486) (lf 79791760605869320014184452)) (node (lf 11611234443) (lf 1080990363466727526) (lf 11611234443) (lf 11611234443)) (node (lf 6107537483) (lf 8855464095949909688410) (lf 6107537483) (lf 6107537483)) (node (lf 66527500738633) (lf 91268994875406) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5436088337) (lf 3375485) (lf 5436088337) (lf 5436088337)) (node (lf 11216124826914795094032) (lf 9150666019036560490540) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12396716465226405969936) (lf 1022431474689376278) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7315693613) (lf 972859988789952534) (lf 7315693613) (lf 7315693613))) (node (node (lf 1270064576834265098) (lf 98961684070407) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 1396149973103820838) (lf 9150503893848021368884) (lf 1396149973103820838) (lf 1396149973103820838)) (node (lf 9076798002144061571270) (lf 1022435874480783408) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130791) (lf 12616957984) (lf 16712130791) (lf 16712130791))) (node (node (lf 29140078338083) (lf 123151745449991) (lf 29140078338083) (lf 29140078338083)) (node (lf 12617973936) (lf 963882476215369804) (lf 12617973936) (lf 12617973936)) (node (lf 1827035) (lf 1802339) (lf 1827035) (lf 1827035)) (node (lf 3227927) (lf 108862791794726) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1335429) (lf 3375405) (lf 14765391920) (lf 1335429)) (node (lf 3154452519) (lf 1026938371845161046) (lf 3154452519) (lf 3154452519)) (node (lf 125907840311491) (lf 9150593979034708475980) (lf 125907840311491) (lf 125907840311491)) (node (lf 827491) (lf 82472767504396) (lf 827491) (lf 827491))) (node (node (lf 1812062219) (lf 3359067) (lf 14765555780) (lf 1812062219)) (node (lf 97318390292645) (lf 8412526040109193527340) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510062301387) (lf 1022408384273760268) (lf 121510062301387) (lf 121510062301387)) (node (lf 132506789388457) (lf 675621310113693716) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10403111059) (lf 94566926155820) (lf 10403111059) (lf 10403111059)) (node (lf 483379) (lf 8043699246124900122670) (lf 483379) (lf 483379)) (node (lf 1728595) (lf 16845586458) (lf 1728595) (lf 1728595)) (node (lf 16175194287) (lf 118757322850326) (lf 16175194287) (lf 16175194287))) (node (node (lf 12684796045) (lf 102263507550266) (lf 12684796045) (lf 12684796045)) (node (lf 34638576115739) (lf 8855446060660679245876) (lf 34638576115739) (lf 34638576115739)) (node (lf 123709622509721) (lf 1022431477239513148) (lf 123709622509721) (lf 123709622509721)) (node (lf 1121530463204868280) (lf 14898937888) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 565253) (lf 3506487) (lf 999920075904106552) (lf 565253)) (node (lf 7046766631) (lf 1035947770123173978) (lf 7046766631) (lf 7046766631)) (node (lf 14430036163) (lf 1117012562409111636) (lf 14430036163) (lf 14430036163)) (node (lf 134705543946405) (lf 990888684440387596) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 9887797121270128132100) (lf 3408231) (lf 999920078051590232) (lf 9887797121270128132100)) (node (lf 8707709974640019669132) (lf 8412634126500250615852) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132620) (lf 1022413881966198798) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 909387) (lf 90169885884436) (lf 909387) (lf 909387))) (node (node (lf 10256777027746147745798) (lf 810743599498428462) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 103916265447603) (lf 8265123225404600696878) (lf 103916265447603) (lf 103916265447603)) (node (lf 1531272257522515988) (lf 1022418281489170468) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1085498367919587504) (lf 990900780007997466) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12819030159) (lf 1080966174076698682) (lf 12819030159) (lf 12819030159)) (node (lf 4094074925) (lf 963872580610719802) (lf 4094074925) (lf 4094074925)) (node (lf 1558297154224209946) (lf 1022431477776384068) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3416479) (lf 103365099356196) (lf 3416479) (lf 3416479)))) (node (node (node (lf 204807) (lf 3547567) (lf 114361826410556) (lf 204807)) (node (lf 15637881001) (lf 1117015860944044039) (lf 15637881001) (lf 15637881001)) (node (lf 13490512069) (lf 8486511197877514797142) (lf 13490512069) (lf 13490512069)) (node (lf 8781695141208057757862) (lf 127552744914956) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1171595) (lf 3391859) (lf 1171595) (lf 1171595)) (node (lf 96218744414351) (lf 8412697176895033917484) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040648847) (lf 1022431474555158548) (lf 16040648847) (lf 16040648847)) (node (lf 1859755) (lf 107762072190996) (lf 1859755) (lf 1859755))) (node (node (lf 10268893333) (lf 1026916381478387758) (lf 10268893333) (lf 10268893333)) (node (lf 9002857885867424759956) (lf 7896044232040197341236) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610110882003) (lf 1022425978204897318) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023603) (lf 936845484885409824) (lf 2023603) (lf 2023603))) (node (node (lf 1335331) (lf 1035940073407561804) (lf 1335331) (lf 1335331)) (node (lf 12819325103) (lf 8855419042361449857082) (lf 12819325103) (lf 12819325103)) (node (lf 53332690034775) (lf 13959454800) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211535) (lf 96768163708966) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1384583) (lf 3211601) (lf 114361960628286) (lf 1384583)) (node (lf 12550758563) (lf 1117024657909678192) (lf 12550758563) (lf 12550758563)) (node (lf 13758980291) (lf 8486529217773582450784) (lf 13758980291) (lf 13758980291)) (node (lf 108807751488355205487820840) (lf 7231952417295469838350) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 14026940559) (lf 3473789) (lf 14026940559) (lf 14026940559)) (node (lf 11879702697) (lf 8043591159733843034158) (lf 11879702697) (lf 11879702697)) (node (lf 15101206733) (lf 1044959918186889238) (lf 15101206733) (lf 15101206733)) (node (lf 16175177957) (lf 7305658333195195957270) (lf 16175177957) (lf 16175177957))) (node (node (lf 1794203) (lf 1008905281503756340) (lf 1794203) (lf 1794203)) (node (lf 1515577) (lf 1026919677798547508) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061472918) (lf 15235153968) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2039929) (lf 999903577189629984) (lf 2039929) (lf 2039929))) (node (node (lf 88253503491431971867082756) (lf 125353386082388) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13356277955) (lf 1035940071327039564) (lf 13356277955) (lf 13356277955)) (node (lf 53332690018337) (lf 15235530846) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195163) (lf 14765309990) (lf 3195163) (lf 3195163)))))) (node (node (node (node (node (lf 90119) (lf 3277089) (lf 103365904662576) (lf 90119)) (node (lf 99517413499043) (lf 131950455947348) (lf 99517413499043) (lf 99517413499043)) (node (lf 14161633475) (lf 8412679180088710447180) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401054597152) (lf 6493893502061884063756) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 1646725) (lf 3375445) (lf 14765506622) (lf 1646725)) (node (lf 24741897609229) (lf 8264925065921484406828) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663115) (lf 9150666047623862812768) (lf 1663115) (lf 1663115)) (node (lf 132506789404901) (lf 990896381156114446) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1204243) (lf 3408255) (lf 1204243) (lf 1204243)) (node (lf 11879686313) (lf 7527109347266800336942) (lf 11879686313) (lf 11879686313)) (node (lf 16175079633) (lf 1022408385213284378) (lf 16175079633) (lf 16175079633)) (node (lf 15906480301) (lf 990893083158052886) (lf 15906480301) (lf 15906480301))) (node (node (lf 14698373275) (lf 1035926877187244037) (lf 14698373275) (lf 14698373275)) (node (lf 11511308765289616048152) (lf 8265105214304626065460) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526426882133) (lf 1022424879901212728) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905775456473) (lf 1044942872669356064) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1597575) (lf 3457327) (lf 8191201146618365050936) (lf 1597575)) (node (lf 127004935774371) (lf 1117010364258517078) (lf 127004935774371) (lf 127004935774371)) (node (lf 1026932878448541828) (lf 9150621000632472748108) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1859779) (lf 936825693675978764) (lf 1859779) (lf 1859779))) (node (node (lf 11476770955) (lf 3318163) (lf 114362497499206) (lf 11476770955)) (node (lf 97318390243469) (lf 837764094328520748) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323589) (lf 1130511268005314572) (lf 130306155323589) (lf 130306155323589)) (node (lf 9150666052579048063176) (lf 738671705165398036) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7748434236364146507923) (lf 1008900883457245228) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824083) (lf 963865983540953134) (lf 12550824083) (lf 12550824083)) (node (lf 14698602707) (lf 124807186710560) (lf 14698602707) (lf 14698602707)) (node (lf 62129454063665) (lf 792718200034033690) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 120956615032972) (lf 981886982274367546) (lf 120956615032972) (lf 120956615032972)) (node (lf 11584834533905444192282) (lf 8855473082258443518004) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1117015867454570696) (lf 12617277500) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3113020) (lf 7674638258362913259556) (lf 3113020) (lf 3113020)))) (node (node (node (lf 1105927) (lf 3309881) (lf 7674701321951836094524) (lf 1105927)) (node (lf 7046832169) (lf 1117012563415990362) (lf 7046832169) (lf 7046832169)) (node (lf 1646665) (lf 1035953265466703956) (lf 1646665) (lf 1646665)) (node (lf 9003074083391570215076) (lf 101164465455116) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 13758505101) (lf 3342697) (lf 14899970142) (lf 13758505101)) (node (lf 34637904994319) (lf 1008900880974118956) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027415695) (lf 16845488142) (lf 14027415695) (lf 14027415695)) (node (lf 13355938164704931299370) (lf 7674674278363839266836) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 1253401) (lf 918829990421299246) (lf 1253401) (lf 1253401)) (node (lf 99517816152213) (lf 8412724199592309817390) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106587159) (lf 1022425978070679588) (lf 48934106587159) (lf 48934106587159)) (node (lf 811059) (lf 118757591285786) (lf 811059) (lf 811059))) (node (node (lf 122056126677134) (lf 112155823800327) (lf 122056126677134) (lf 122056126677134)) (node (lf 12685107381) (lf 1080966172667183162) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956933029675210) (lf 1022431477910601798) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227913) (lf 114360215797796) (lf 3227913) (lf 3227913)))) (node (node (node (lf 335877) (lf 3342661) (lf 14765490236) (lf 335877)) (node (lf 3154468899) (lf 1080989263820882020) (lf 3154468899) (lf 3154468899)) (node (lf 14564270277) (lf 9150621006130030886998) (lf 14564270277) (lf 14564270277)) (node (lf 66527500755045) (lf 84671925010446) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 2214731791) (lf 3375481) (lf 2214731791) (lf 2214731791)) (node (lf 8781505959783715618958) (lf 8486511174787770613804) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071978771065159822) (lf 16845537300) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1941613) (lf 1044956069761974292) (lf 1941613) (lf 1941613))) (node (node (lf 14564139161) (lf 1080959577141149742) (lf 14564139161) (lf 14564139161)) (node (lf 3825623063) (lf 9150422829054728552500) (lf 3825623063) (lf 3825623063)) (node (lf 122610110881943) (lf 1044959919260631078) (lf 122610110881943) (lf 122610110881943)) (node (lf 1859763) (lf 120958627545120) (lf 1859763) (lf 1859763))) (node (node (lf 12013838499) (lf 117656670355540) (lf 12013838499) (lf 12013838499)) (node (lf 12819341489) (lf 9150593969139103825978) (lf 12819341489) (lf 12819341489)) (node (lf 15101321435) (lf 1022439175700070488) (lf 15101321435) (lf 15101321435)) (node (lf 3195157) (lf 7010609516003201613862) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 286731) (lf 3178789) (lf 8560172052492199690288) (lf 286731)) (node (lf 6641602578041397330052) (lf 981902375437156438) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 46734412161093) (lf 8265123241897275113548) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709890961617) (lf 666609712812425228) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1384601) (lf 3359063) (lf 990900782826569796) (lf 1384601)) (node (lf 33538393350157) (lf 9150368781461153497132) (lf 33538393350157) (lf 33538393350157)) (node (lf 42336231399437) (lf 9150666050922397696102) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905372803303) (lf 108861181181966) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5570207763) (lf 3539327) (lf 5570207763) (lf 5570207763)) (node (lf 132503030833297) (lf 8264979110216524578862) (lf 132503030833297) (lf 132503030833297)) (node (lf 132505178579145) (lf 1022425977399590938) (lf 132505178579145) (lf 132505178579145)) (node (lf 925807) (lf 990896381692985366) (lf 925807) (lf 925807))) (node (node (lf 14698373275) (lf 1080962875676033076) (lf 14698373275) (lf 14698373275)) (node (lf 136901614280873) (lf 8265123228703135580212) (lf 136901614280873) (lf 136901614280873)) (node (lf 66526963769429) (lf 1022439173552586808) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905641107641) (lf 13288128544) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1335443) (lf 3375413) (lf 990899682509619256) (lf 1335443)) (node (lf 1035920284480454790) (lf 1008926172224684122) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12027736542807803314182) (lf 1026938369496236116) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13134568226422340206660) (lf 7674584201973245181964) (lf 13134568226422340206660) (lf 13134568226422340206660))) (node (node (lf 11476885643) (lf 3514795) (lf 122059079008326) (lf 11476885643)) (node (lf 103915460010125) (lf 8412553061706957799468) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323533) (lf 124809334849548) (lf 130306155323533) (lf 130306155323533)) (node (lf 9150666052579047833768) (lf 972858889278324756) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 83418980840614172431630340) (lf 1035922479140667397) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 33538930286629) (lf 1035923578652622894) (lf 33538930286629) (lf 33538930286629)) (node (lf 14698569875) (lf 15235514400) (lf 14698569875) (lf 14698569875)) (node (lf 132507192074417) (lf 91269800181786) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 120958896734348) (lf 1008908580172857402) (lf 120958896734348) (lf 120958896734348)) (node (lf 9224227824150619963546) (lf 7896125300132025040954) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9150593986187843141784) (lf 972881979761164350) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 25636487262) (lf 7674674287159932289060) (lf 25636487262) (lf 25636487262)))) (node (node (node (lf 581639) (lf 3473723) (lf 104466221613116) (lf 581639)) (node (lf 12416524455) (lf 1035951066443415557) (lf 12416524455) (lf 12416524455)) (node (lf 7047028807) (lf 1117019159478976596) (lf 7047028807) (lf 7047028807)) (node (lf 13208364209916567371814) (lf 990899679556829196) (lf 13208364209916567371814) (lf 13208364209916567371814))) (node (node (lf 1215980696489771014) (lf 3285391) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 91277957943849737030778894) (lf 1116987273641623596) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16040845521) (lf 1022408384810631188) (lf 16040845521) (lf 16040845521)) (node (lf 1941707) (lf 101165002326036) (lf 1941707) (lf 1941707))) (node (node (lf 5972893719) (lf 963865986695086126) (lf 5972893719) (lf 5972893719)) (node (lf 101716973625493) (lf 8486529190285791756334) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232641470535) (lf 1022439172210409508) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056437) (lf 127553684439066) (lf 2056437) (lf 2056437))) (node (node (lf 999903581216882830) (lf 981896877879017548) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 1548461) (lf 8412679170193105797178) (lf 1548461) (lf 1548461)) (node (lf 9224371956382669815962) (lf 1044959921408114758) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178765) (lf 1044956070835716132) (lf 3178765) (lf 3178765)))) (node (node (node (lf 335897) (lf 3260743) (lf 990899682912272446) (lf 335897)) (node (lf 11745468587) (lf 1117018060974129252) (lf 11745468587) (lf 11745468587)) (node (lf 15638143177) (lf 8855446081551400173658) (lf 15638143177) (lf 15638143177)) (node (lf 66527500754985) (lf 9529720846) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 3288473613) (lf 3473785) (lf 3288473613) (lf 3288473613)) (node (lf 62125695688745) (lf 8855464070661142249516) (lf 62125695688745) (lf 62125695688745)) (node (lf 62128917192781) (lf 1022408384944848918) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584194605) (lf 990876590483390486) (lf 7584194605) (lf 7584194605))) (node (node (lf 1270046982567772170) (lf 837768490630152199) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 4228276263) (lf 8265060178308352278580) (lf 4228276263) (lf 4228276263)) (node (lf 118211661586583) (lf 1022420481317765168) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114357) (lf 972880879511109664) (lf 16712114357) (lf 16712114357))) (node (node (lf 8338730055520019054755) (lf 119852807913479) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12752224440) (lf 8855473085556978401338) (lf 12752224440) (lf 12752224440)) (node (lf 1843423) (lf 124809469722718) (lf 1843423) (lf 1843423)) (node (lf 3326229) (lf 104464745218086) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309861) (lf 990906279042613296) (lf 77978150488493595035746308)) (node (lf 8412526040113757855876) (lf 1008923973201428566) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 97926681079912863791333380) (lf 9150566957436944203852) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709958062288) (lf 990873291277369356) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 1138699) (lf 3227993) (lf 114362363281476) (lf 1138699)) (node (lf 90673421184014633310388236) (lf 7896017206044386557996) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12249124497688531386380) (lf 1022401787203895308) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 136904835915945) (lf 14765113358) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10403094675) (lf 837764097616855084) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 9150422825756193669166) (lf 1466419) (lf 1466419)) (node (lf 132506252353737) (lf 1022439171539320858) (lf 132506252353737) (lf 132506252353737)) (node (lf 909359) (lf 108861718052886) (lf 909359) (lf 909359))) (node (node (lf 12684845197) (lf 1116991672695062580) (lf 12684845197) (lf 12684845197)) (node (lf 1531963) (lf 9150566944242804670516) (lf 1531963) (lf 1531963)) (node (lf 103972048137830297449857048) (lf 855787289937690684) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1121531563521802424) (lf 14496235552) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 106501) (lf 3408183) (lf 114361557975096) (lf 106501)) (node (lf 2751782949) (lf 1035947767908483077) (lf 2751782949) (lf 2751782949)) (node (lf 14430052551) (lf 1026940568519524436) (lf 14430052551) (lf 14430052551)) (node (lf 134705812644037) (lf 7231916387398939181068) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 9887652990688889487364) (lf 3457381) (lf 14765654096) (lf 9887652990688889487364)) (node (lf 8707709976289488486564) (lf 7896125292435443646508) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898132676) (lf 16845471756) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 893003) (lf 7231862348601457147924) (lf 893003) (lf 893003))) (node (node (lf 12147957909) (lf 1080958477629521964) (lf 12147957909) (lf 12147957909)) (node (lf 11363464596172608782372) (lf 8265105211006091182126) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 46734814781461) (lf 2056224) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507057660081) (lf 103364428267546) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12819062927) (lf 1035930177802911802) (lf 12819062927) (lf 12819062927)) (node (lf 33539064504365) (lf 8486421110491804434490) (lf 33539064504365) (lf 33539064504365)) (node (lf 50033349713947) (lf 15235268670) (lf 50033349713947) (lf 50033349713947)) (node (lf 210014103650366) (lf 101166076067876) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 1630343) (lf 3244349) (lf 7969930291925018607676) (lf 1630343)) (node (lf 15637749925) (lf 1080987064797626464) (lf 15637749925) (lf 15637749925)) (node (lf 5973352521) (lf 8486484176279750525014) (lf 5973352521) (lf 5973352521)) (node (lf 135805189808295) (lf 118756651761676) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1187983) (lf 3457393) (lf 1187983) (lf 1187983)) (node (lf 97318524477583) (lf 8855401020266358947884) (lf 97318524477583) (lf 97318524477583)) (node (lf 13624729743) (lf 1022421578950361108) (lf 13624729743) (lf 13624729743)) (node (lf 1958091) (lf 990896381558767636) (lf 1958091) (lf 1958091))) (node (node (lf 3825475609) (lf 981880385338818606) (lf 3825475609) (lf 3825475609)) (node (lf 134702322458773) (lf 9150666020136072118318) (lf 134702322458773) (lf 134702322458773)) (node (lf 12617996333166656897046) (lf 1022413883576811558) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 2056439) (lf 11140382752) (lf 2056439) (lf 2056439))) (node (node (lf 158336117121040) (lf 1008918475777507404) (lf 158336117121040) (lf 158336117121040)) (node (lf 516155) (lf 8265123232001670463546) (lf 516155) (lf 516155)) (node (lf 15101305037) (lf 124809335406672) (lf 15101305037) (lf 15101305037)) (node (lf 3293453) (lf 6789194543922755797030) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1106053) (lf 3457357) (lf 7969930293024530235454) (lf 1106053)) (node (lf 11745452195) (lf 1117019159478976517) (lf 11745452195) (lf 11745452195)) (node (lf 6107521091) (lf 9150612001129799385178) (lf 6107521091) (lf 6107521091)) (node (lf 66527500738601) (lf 7674638246268285353998) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5436219409) (lf 3391869) (lf 5436219409) (lf 5436219409)) (node (lf 11216124826914660876304) (lf 6862999539014284247086) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12396716473473078722576) (lf 1022435872735952918) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 893005) (lf 120956345647126) (lf 893005) (lf 893005))) (node (node (lf 1269907) (lf 963869285229969460) (lf 1269907) (lf 1269907)) (node (lf 1396149973103820822) (lf 963869282075836468) (lf 1396149973103820822) (lf 1396149973103820822)) (node (lf 8191327264458147414166) (lf 124809335144496) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130775) (lf 936853181466918944) (lf 16712130775) (lf 16712130775))) (node (node (lf 29140078370853) (lf 123154362794068) (lf 29140078370853) (lf 29140078370853)) (node (lf 1597507) (lf 981896874993287244) (lf 1597507) (lf 1597507)) (node (lf 1827031) (lf 1859804) (lf 1827031) (lf 1827031)) (node (lf 3277079) (lf 114360350015526) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1597573) (lf 3457325) (lf 122057602613296) (lf 1597573)) (node (lf 3154436131) (lf 1035945568885194757) (lf 3154436131) (lf 3154436131)) (node (lf 125907840344261) (lf 8486529206778466173004) (lf 125907840344261) (lf 125907840344261)) (node (lf 843875) (lf 6493947545257412608012) (lf 843875) (lf 843875))) (node (node (lf 2885902347) (lf 3391835) (lf 8560289157077627813956) (lf 2885902347)) (node (lf 97318390292621) (lf 8486313016404165951532) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082829) (lf 1022413881831981068) (lf 114912724082829) (lf 114912724082829)) (node (lf 136904835899593) (lf 6789077440436839301140) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 12013723795) (lf 94567060373548) (lf 12013723795) (lf 12013723795)) (node (lf 12550840499) (lf 8265060175009817395246) (lf 12550840499) (lf 12550840499)) (node (lf 5839167571) (lf 124805575901216) (lf 5839167571) (lf 5839167571)) (node (lf 1958119) (lf 999920073622405142) (lf 1958119) (lf 1958119))) (node (node (lf 14832279693) (lf 102263641767994) (lf 14832279693) (lf 14832279693)) (node (lf 34638576050203) (lf 9150593965840568942644) (lf 34638576050203) (lf 34638576050203)) (node (lf 136903762043081) (lf 1022435875286089788) (lf 136903762043081) (lf 136903762043081)) (node (lf 2056411) (lf 15570108448) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1155205) (lf 3178809) (lf 1044956072177893432) (lf 1155205)) (node (lf 3288670245) (lf 1080983766262743130) (lf 3288670245) (lf 3288670245)) (node (lf 15503777987) (lf 1026943867054456916) (lf 15503777987) (lf 15503777987)) (node (lf 9003074085041039229124) (lf 96766418878476) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 9887797121270329483268) (lf 3424615) (lf 14765719640) (lf 9887797121270329483268)) (node (lf 8707709976289488437388) (lf 8855355984270085161004) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854107422429315212) (lf 1022425976594284558) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 909355) (lf 7010510426915794632724) (lf 909355) (lf 909355))) (node (node (lf 10268893331) (lf 837765192095219717) (lf 10268893331) (lf 10268893331)) (node (lf 101716973740197) (lf 8412697177994545545262) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544182333624451366932) (lf 1022420480512458788) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8892402629997261095088) (lf 108861986488346) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14966513807) (lf 1080966174210916410) (lf 14966513807) (lf 14966513807)) (node (lf 1423171021246464044) (lf 981886979388637242) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1558295504352788506) (lf 124809335308356) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3514795) (lf 104464611000356) (lf 3514795) (lf 3514795)))) (node (node (node (lf 335879) (lf 3178821) (lf 990910677894496316) (lf 335879)) (node (lf 8560118009301034123428) (lf 1117015861950873696) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14027399367) (lf 8855446079352376918102) (lf 14027399367) (lf 14027399367)) (node (lf 9076843046387410583718) (lf 81373390077966) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 11745222795) (lf 3424627) (lf 11745222795) (lf 11745222795)) (node (lf 7010555477762724118670) (lf 8486484153190006341676) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16040845455) (lf 1022435872601735188) (lf 16040845455) (lf 16040845455)) (node (lf 2056395) (lf 108861583835156) (lf 2056395) (lf 2056395))) (node (node (lf 12416393367) (lf 1026916381612605486) (lf 12416393367) (lf 12416393367)) (node (lf 9002839869819446395028) (lf 8043618184630142189620) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748167) (lf 1022431475763118118) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056419) (lf 120958090608672) (lf 2056419) (lf 2056419))) (node (node (lf 2617548835) (lf 1035940073541779532) (lf 2617548835) (lf 2617548835)) (node (lf 1564859) (lf 9150566947541339553850) (lf 1564859) (lf 1564859)) (node (lf 6510338139) (lf 15235416144) (lf 6510338139) (lf 6510338139)) (node (lf 3244303) (lf 7010591501604692099110) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1646727) (lf 3244369) (lf 990910678028714046) (lf 1646727)) (node (lf 12550758539) (lf 1117024658043895920) (lf 12550758539) (lf 12550758539)) (node (lf 14698520779) (lf 8855464099248444571744) (lf 14698520779) (lf 14698520779)) (node (lf 108807456308923179341512744) (lf 101164599672846) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11879456909) (lf 3506557) (lf 11879456909) (lf 11879456909)) (node (lf 132503030849705) (lf 8264952088618760306734) (lf 132503030849705) (lf 132503030849705)) (node (lf 16174948557) (lf 15234940950) (lf 16174948557) (lf 16174948557)) (node (lf 16175177933) (lf 990883187553255446) (lf 16175177933) (lf 16175177933))) (node (node (lf 12550627475) (lf 1008905281637974068) (lf 12550627475) (lf 12550627475)) (node (lf 3825639465) (lf 1035926877187506228) (lf 3825639465) (lf 3825639465)) (node (lf 9076798001593970114710) (lf 16845766704) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66527500640313) (lf 12751192096) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 88255274378863047984037892) (lf 126450682986501) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13624713411) (lf 1080976068271833164) (lf 13624713411) (lf 13624713411)) (node (lf 53332689952801) (lf 16846143582) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244315) (lf 122056931524646) (lf 3244315) (lf 3244315)))))) (node (node (node (node (node (lf 155655) (lf 3326241) (lf 104465416306736) (lf 155655)) (node (lf 125906229436579) (lf 136348368306260) (lf 125906229436579) (lf 125906229436579)) (node (lf 8338874188302428700867) (lf 8486466156383682871372) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025212121) (lf 7674485122781442850828) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 1253521) (lf 3424597) (lf 122058542137406) (lf 1253521)) (node (lf 33538124898317) (lf 8412499018511429255212) (lf 33538124898317) (lf 33538124898317)) (node (lf 14698504387) (lf 8855473108646722584676) (lf 14698504387) (lf 14698504387)) (node (lf 136904835916005) (lf 104463134605326) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1543675923) (lf 3441023) (lf 1543675923) (lf 1543675923)) (node (lf 132503030833321) (lf 837765193840148526) (lf 132503030833321) (lf 132503030833321)) (node (lf 15101206673) (lf 1022413882771505178) (lf 15101206673) (lf 15101206673)) (node (lf 1080994217999302828) (lf 101165136543766) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 12550627475) (lf 1035926879268028468) (lf 12550627475) (lf 12550627475)) (node (lf 12416622761) (lf 8412679166894570913844) (lf 12416622761) (lf 12416622761)) (node (lf 53332287348809) (lf 1022425979412856888) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905775325369) (lf 13153894432) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1204363) (lf 3211569) (lf 103366441533496) (lf 1204363)) (node (lf 127005338427555) (lf 1117010363385823239) (lf 127005338427555) (lf 127005338427555)) (node (lf 1026932878649892996) (lf 9150666036628746534988) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1859747) (lf 120955674558476) (lf 1859747) (lf 1859747))) (node (node (lf 13624254603) (lf 3375457) (lf 118760544075846) (lf 13624254603)) (node (lf 130304007577765) (lf 7896044227642150830124) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724033677) (lf 1022425976460066828) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150666052579048063144) (lf 792714901499150356) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1220629) (lf 1008900883591462956) (lf 1220629) (lf 1220629)) (node (lf 837768498751226002) (lf 981880382318870574) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14430134467) (lf 124807723647008) (lf 14430134467) (lf 14430134467)) (node (lf 13577312605488510992464) (lf 120956614082586) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 120958896783508) (lf 981886982408585274) (lf 120958896783508) (lf 120958896783508)) (node (lf 103916399648923) (lf 9150620987438333214772) (lf 103916399648923) (lf 103916399648923)) (node (lf 1008925627905540248) (lf 15235252284) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 25502253116) (lf 8560081973902582349860) (lf 25502253116) (lf 25502253116)))) (node (node (node (lf 122887) (lf 3359035) (lf 7969849227131725791292) (lf 122887)) (node (lf 7046897705) (lf 1026943869269082208) (lf 7046897705) (lf 7046897705)) (node (lf 4899528773) (lf 1080989262411497556) (lf 4899528773) (lf 4899528773)) (node (lf 1892455) (lf 103363488743436) (lf 1892455) (lf 1892455))) (node (node (lf 13758734477) (lf 3359083) (lf 15571058792) (lf 13758734477)) (node (lf 34637770711055) (lf 1026915279752036396) (lf 34637770711055) (lf 34637770711055)) (node (lf 14966988999) (lf 1022399588717477908) (lf 14966988999) (lf 14966988999)) (node (lf 1958125) (lf 7969822183543728963604) (lf 1958125) (lf 1958125))) (node (node (lf 1677910037) (lf 918829990555516974) (lf 1677910037) (lf 1677910037)) (node (lf 103916265447589) (lf 8486511175887282241582) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232775721031) (lf 1022431475628900388) (lf 52232775721031) (lf 52232775721031)) (node (lf 679987) (lf 999920073890840602) (lf 679987) (lf 679987))) (node (node (lf 122058542629014) (lf 112159246417996) (lf 122058542629014) (lf 122058542629014)) (node (lf 12685107373) (lf 1116994970223018042) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956933029675162) (lf 1022435875957178438) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260681) (lf 8191327236412815376420) (lf 3260681) (lf 3260681)))) (node (node (node (lf 204817) (lf 3162439) (lf 122058407919676) (lf 204817)) (node (lf 3959808043) (lf 1080989262411497479) (lf 3959808043) (lf 3959808043)) (node (lf 15638012101) (lf 9150666042126304673878) (lf 15638012101) (lf 15638012101)) (node (lf 66528037642343) (lf 792711602964267022) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 3288473615) (lf 3408249) (lf 3288473615) (lf 3288473615)) (node (lf 8781505959233624260750) (lf 8855446056262632734764) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071978771065127054) (lf 1022401787874983958) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 7584194661) (lf 14765162516) (lf 7584194661) (lf 7584194661))) (node (node (lf 972878684850667668) (lf 1116988374025961518) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4228325415) (lf 918833285667848244) (lf 4228325415) (lf 4228325415)) (node (lf 135804250415303) (lf 15235072038) (lf 135804250415303) (lf 135804250415303)) (node (lf 1728691) (lf 12348489760) (lf 1728691) (lf 1728691))) (node (node (lf 11476983971) (lf 117653516222471) (lf 11476983971) (lf 11476983971)) (node (lf 12819308721) (lf 8486529196882861523002) (lf 12819308721) (lf 12819308721)) (node (lf 15101321435) (lf 1044959922616074328) (lf 15101321435) (lf 15101321435)) (node (lf 3227925) (lf 103365233573926) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 548875) (lf 3195173) (lf 107763951239216) (lf 548875)) (node (lf 8412490009117514285188) (lf 981902372551442439) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 55531042054213) (lf 8412697194487219961932) (lf 55531042054213) (lf 55531042054213)) (node (lf 1013431976714764496) (lf 6051198665889813790732) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1646745) (lf 3424599) (lf 8560181070686570725444) (lf 1646745)) (node (lf 33538124849165) (lf 6862999537914772619308) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535388872717) (lf 1022395190134030348) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789404873) (lf 114358739402766) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1812127763) (lf 126452897726469) (lf 1812127763) (lf 1812127763)) (node (lf 16174686377) (lf 8412553062806469427246) (lf 16174686377) (lf 16174686377)) (node (lf 132506252353741) (lf 1022431474957811738) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584210991) (lf 104463671476246) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403094669) (lf 1116991671687872517) (lf 10403094669) (lf 10403094669)) (node (lf 16711622825) (lf 8412697181293080428596) (lf 16711622825) (lf 16711622825)) (node (lf 66526963769369) (lf 1044959920468590648) (lf 66526963769369) (lf 66526963769369)) (node (lf 136904835801273) (lf 120960238354464) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1597587) (lf 3424565) (lf 8191237175415384080440) (lf 1597587)) (node (lf 1035923583082487942) (lf 1008926172358901850) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 98531217821732469624815622) (lf 1080981565829988436) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13134568226422340206628) (lf 90169349013516) (lf 13134568226422340206628) (lf 13134568226422340206628))) (node (node (lf 13624369291) (lf 3375461) (lf 127556637229126) (lf 13624369291)) (node (lf 130303739076749) (lf 8855274919476792344620) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793800333) (lf 1022439170599796748) (lf 121509793800333) (lf 121509793800333)) (node (lf 9150666052578913616040) (lf 120956211429396) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10182981059645284720644) (lf 1035922481221517356) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 33538930286613) (lf 1080959575597416494) (lf 33538930286613) (lf 33538930286613)) (node (lf 981902380672499858) (lf 124809468690464) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 132507191877809) (lf 96767358402586) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10403111055) (lf 1026922978548154426) (lf 10403111055) (lf 10403111055)) (node (lf 9224218816401005428890) (lf 8043699252721969889338) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1117015867454455960) (lf 1022435875420307518) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 25636487230) (lf 990893084097576996) (lf 25636487230) (lf 25636487230)))) (node (node (node (lf 1171591) (lf 3506491) (lf 990899682778054716) (lf 1171591)) (node (lf 15637749927) (lf 1035951068523839584) (lf 15637749927) (lf 15637749927)) (node (lf 5436416069) (lf 1117024657037197396) (lf 5436416069) (lf 5436416069)) (node (lf 13208364209366475784230) (lf 107761535320076) (lf 13208364209366475784230) (lf 13208364209366475784230))) (node (node (lf 9961448974183116652550) (lf 3375473) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 97318524510375) (lf 8043744281021662281772) (lf 97318524510375) (lf 97318524510375)) (node (lf 14966988943) (lf 1022413882368851988) (lf 14966988943) (lf 14966988943)) (node (lf 1941675) (lf 7010609506107596963860) (lf 1941675) (lf 1941675))) (node (node (lf 2214797333) (lf 963865986829303854) (lf 2214797333) (lf 2214797333)) (node (lf 134702591025317) (lf 8855464071760653877294) (lf 134702591025317) (lf 134702591025317)) (node (lf 52232641470487) (lf 1044959919126413348) (lf 52232641470487) (lf 52232641470487)) (node (lf 2007267) (lf 828752495148040224) (lf 2007267) (lf 2007267))) (node (node (lf 158331889188880) (lf 981896878013235276) (lf 158331889188880) (lf 158331889188880)) (node (lf 12685058221) (lf 8486466146488078221370) (lf 12685058221) (lf 12685058221)) (node (lf 123709890977997) (lf 15235334214) (lf 123709890977997) (lf 123709890977997)) (node (lf 3195149) (lf 14765293604) (lf 3195149) (lf 3195149)))) (node (node (node (lf 598041) (lf 3293511) (lf 107764890763326) (lf 598041)) (node (lf 11611234467) (lf 1080990361923141637) (lf 11611234467) (lf 11611234467)) (node (lf 8560262142083443769540) (lf 9150593986731289870426) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66528037642341) (lf 7231862345302922264590) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5435957261) (lf 3187075) (lf 5435957261) (lf 5435957261)) (node (lf 62125695672361) (lf 9150611975841031946284) (lf 62125695672361) (lf 62125695672361)) (node (lf 62127843418129) (lf 1022413882503069718) (lf 62127843418129) (lf 62127843418129)) (node (lf 893029) (lf 84672461881366) (lf 893029) (lf 893029))) (node (node (lf 1270064574753816586) (lf 918833288956182580) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 4228276247) (lf 8486421107193269551156) (lf 4228276247) (lf 4228276247)) (node (lf 122609976533143) (lf 1022424879364341808) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443547829) (lf 120958896013344) (lf 16443547829) (lf 16443547829))) (node (node (lf 1351717) (lf 119855827861588) (lf 1351717) (lf 1351717)) (node (lf 12752224432) (lf 9150620990736868098106) (lf 12752224432) (lf 12752224432)) (node (lf 14967070935) (lf 127558113624163) (lf 14967070935) (lf 14967070935)) (node (lf 3162391) (lf 8191237165519779430438) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1138821) (lf 3227943) (lf 114361021104176) (lf 1138821)) (node (lf 1368103) (lf 1008923973335646294) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 8412724216084984234060) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709823844560) (lf 81373255860236) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 1006739467) (lf 3277145) (lf 990910678431367236) (lf 1006739467)) (node (lf 90673421238059478307651596) (lf 8043591158634331406380) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12249124496039062568972) (lf 124803965255692) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 136905372803301) (lf 122055320911886) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 12013707411) (lf 837764092583575559) (lf 12013707411) (lf 12013707411)) (node (lf 434227) (lf 918829987132964910) (lf 434227) (lf 434227)) (node (lf 132506252353681) (lf 1044959918455324698) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194343) (lf 114359276273686) (lf 16175194343) (lf 16175194343))) (node (node (lf 14832328845) (lf 918836587491065914) (lf 14832328845) (lf 14832328845)) (node (lf 34638710399003) (lf 8412724202890844700724) (lf 34638710399003) (lf 34638710399003)) (node (lf 123709622509769) (lf 1022424880169648188) (lf 123709622509769) (lf 123709622509769)) (node (lf 9187586568371679461560) (lf 122060555403296) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 172037) (lf 3424567) (lf 990910677626060856) (lf 172037)) (node (lf 3288670247) (lf 1035947769988956250) (lf 3288670247) (lf 3288670247)) (node (lf 15503794375) (lf 1035947767908483156) (lf 15503794375) (lf 15503794375)) (node (lf 128108474179749) (lf 7305703363693911605260) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 9887797105876965343236) (lf 3506533) (lf 122059750096976) (lf 9887797105876965343236)) (node (lf 8707655931444491223180) (lf 8043699245025388494892) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8117504253868195217548) (lf 124804099473422) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 892971) (lf 7674584206371291693076) (lf 892971) (lf 892971))) (node (node (lf 810731505810817156) (lf 1116987274514333740) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11363464596172608782356) (lf 8855401021365870575662) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 48933972254741) (lf 1022408385884373028) (lf 48933972254741) (lf 48933972254741)) (node (lf 132506789224625) (lf 990896381961420826) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14966546575) (lf 1035930175722176519) (lf 14966546575) (lf 14966546575)) (node (lf 4094124085) (lf 8855355991966666555450) (lf 4094124085) (lf 4094124085)) (node (lf 1558297154224275530) (lf 16845881406) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162371) (lf 7010609514903689986084) (lf 3162371) (lf 3162371)))) (node (node (node (lf 57349) (lf 3309885) (lf 990906279847919676) (lf 57349)) (node (lf 12416589993) (lf 1080987064931844192) (lf 12416589993) (lf 12416589993)) (node (lf 7047094345) (lf 8855419057754612645974) (lf 7047094345) (lf 7047094345)) (node (lf 9076870068535266394310) (lf 14765096972) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 11745239183) (lf 3482023) (lf 11745239183) (lf 11745239183)) (node (lf 105015240155279) (lf 9150548925446248644652) (lf 105015240155279) (lf 105015240155279)) (node (lf 14966939791) (lf 1130511268542185492) (lf 14966939791) (lf 14966939791)) (node (lf 1958059) (lf 104463537258516) (lf 1958059) (lf 1958059))) (node (node (lf 5972959257) (lf 1008901982968873006) (lf 5972959257) (lf 5972959257)) (node (lf 6936804533563976614036) (lf 7527109350565335220276) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12617969311018801217558) (lf 1022418281623388198) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 2023651) (lf 882802288551657504) (lf 2023651) (lf 2023651))) (node (node (lf 1297089471455625232) (lf 1026932874152804428) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 4228341807) (lf 8412697184591615311930) (lf 4228341807) (lf 4228341807)) (node (lf 123160135155916) (lf 1022439175163199568) (lf 123160135155916) (lf 123160135155916)) (node (lf 3326221) (lf 7010555472807673069606) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1187975) (lf 3490125) (lf 990906279982137406) (lf 1187975)) (node (lf 12550791339) (lf 1117019160351539302) (lf 12550791339) (lf 12550791339)) (node (lf 6107521035) (lf 8855473103149164445786) (lf 6107521035) (lf 6107521035)) (node (lf 66528037642313) (lf 990888684574605326) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9731956877) (lf 3416479) (lf 9731956877) (lf 9731956877)) (node (lf 11879702701) (lf 7527082325669036064814) (lf 11879702701) (lf 11879702701)) (node (lf 101553901350691461164236816) (lf 124809334931478) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 892973) (lf 10066591766) (lf 892973) (lf 892973))) (node (node (lf 1269899) (lf 981883683739484212) (lf 1269899) (lf 1269899)) (node (lf 1396146674166186006) (lf 981883680853753908) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 9076798002144061571222) (lf 1044959919931719728) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781975) (lf 972881979022753824) (lf 16577781975) (lf 16577781975))) (node (node (lf 55528357437477) (lf 125353251864660) (lf 55528357437477) (lf 55528357437477)) (node (lf 4765294659) (lf 1008918473160163404) (lf 4765294659) (lf 4765294659)) (node (lf 1843297) (lf 2056412) (lf 1843297) (lf 1843297)) (node (lf 3326231) (lf 118758396592166) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1138823) (lf 3359023) (lf 127555160834096) (lf 1138823)) (node (lf 6912598055) (lf 1035945571099918422) (lf 6912598055) (lf 6912598055)) (node (lf 918844288368394372) (lf 8855464088253328293964) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 811043) (lf 84671790792716) (lf 811043) (lf 811043))) (node (node (lf 5033385995) (lf 3440987) (lf 122058944790596) (lf 5033385995)) (node (lf 95119232770189) (lf 8855247897879028072492) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 1022418279878557708) (lf 112713566560397) (lf 112713566560397)) (node (lf 136904835899561) (lf 990874391325884436) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14161207443) (lf 981879285692973100) (lf 14161207443) (lf 14161207443)) (node (lf 12148170915) (lf 8412634127599762243630) (lf 12148170915) (lf 12148170915)) (node (lf 6107603027) (lf 124805710135328) (lf 6107603027) (lf 6107603027)) (node (lf 16040911023) (lf 14765178902) (lf 16040911023) (lf 16040911023))) (node (node (lf 14832607381) (lf 963872583764852794) (lf 14832607381) (lf 14832607381)) (node (lf 11584834534455804051498) (lf 8486529193584326639668) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 136903762043033) (lf 124809335242812) (lf 136903762043033) (lf 136903762043033)) (node (lf 2056379) (lf 7010510435711887654948) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1220741) (lf 3211577) (lf 14765457464) (lf 1220741)) (node (lf 3825541157) (lf 1080983764853276679) (lf 3825541157) (lf 3825541157)) (node (lf 127008023044291) (lf 1035951066443415636) (lf 127008023044291) (lf 127008023044291)) (node (lf 9003074085041039229092) (lf 6936804511016068513804) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 11610988683) (lf 3457383) (lf 122060286967896) (lf 11610988683)) (node (lf 1433647) (lf 9150503889449974857772) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898083468) (lf 1022431474152505358) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811083) (lf 91269397528596) (lf 811083) (lf 811083))) (node (node (lf 14429659287) (lf 837765197128482862) (lf 14429659287) (lf 14429659287)) (node (lf 101716973740181) (lf 8486484154289517969454) (lf 101716973740181) (lf 101716973740181)) (node (lf 1531270608053633044) (lf 1022421580024102948) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1085498367919390896) (lf 114359544709146) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14966841495) (lf 1116994971095728186) (lf 14966841495) (lf 14966841495)) (node (lf 12685107381) (lf 1008908577555513402) (lf 12685107381) (lf 12685107381)) (node (lf 12765570287405265141786) (lf 1044959921273897028) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3383707) (lf 990899681167441956) (lf 3383707) (lf 3383707)))) (node (node (node (lf 598023) (lf 3195205) (lf 8191327249606954909756) (lf 598023)) (node (lf 1400875) (lf 1035953265466703877) (lf 1400875) (lf 1400875)) (node (lf 14564270279) (lf 9150593984532266614870) (lf 14564270279) (lf 14564270279)) (node (lf 9076870067985174806694) (lf 990874390923231246) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433743) (lf 3473779) (lf 1433743) (lf 1433743)) (node (lf 8781505959783715651750) (lf 8855419034664868462636) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1071978771065159878) (lf 124809334915092) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 2056363) (lf 114359142055956) (lf 2056363) (lf 2056363))) (node (node (lf 14563877015) (lf 1035923578652311557) (lf 14563877015) (lf 14563877015)) (node (lf 9002857884217955877012) (lf 8264979113515059462196) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441748119) (lf 1022435873809694758) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056403) (lf 11811553312) (lf 2056403) (lf 2056403))) (node (node (lf 87650737709102135901454371) (lf 1080976069681348684) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1564847) (lf 8412724206189379584058) (lf 1564847) (lf 1564847)) (node (lf 6510338135) (lf 16846028880) (lf 6510338135) (lf 6510338135)) (node (lf 3260687) (lf 990893084231794726) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1187973) (lf 3260753) (lf 8191327250706466537534) (lf 1187973)) (node (lf 6862972516324592599178) (lf 6641611587432091074604) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13758980235) (lf 9150612004428334268512) (lf 13758980235) (lf 13758980235)) (node (lf 108807751456828358694338600) (lf 7231970431693979353102) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 14026940557) (lf 3539325) (lf 14026940557) (lf 14026940557)) (node (lf 11879702673) (lf 8412526041208705155118) (lf 11879702673) (lf 11879702673)) (node (lf 14027432081) (lf 16845553686) (lf 14027432081) (lf 14027432081)) (node (lf 16175177901) (lf 91269531746326) (lf 16175177901) (lf 16175177901))) (node (node (lf 14698111123) (lf 1026919680013271092) (lf 14698111123) (lf 14698111123)) (node (lf 8120639541) (lf 1080962874132299828) (lf 8120639541) (lf 8120639541)) (node (lf 1777753) (lf 846777891659677752) (lf 1777753) (lf 1777753)) (node (lf 206716307046488) (lf 891820483057057824) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 88255274414891845003001860) (lf 126452763508820) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14161584323) (lf 1117004865827668044) (lf 14161584323) (lf 14161584323)) (node (lf 53332287299617) (lf 15571116136) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178785) (lf 127554489745446) (lf 3178785) (lf 3178785)))))))
set_option maxRecDepth 524288 in
private def p38221 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f1290ec8952437238c43e5219861a024a90bcddf0dba010c01e84b91b8632d424789d6a42b1b4c1f4873aa4271b7c36991410126013c173481191c62042908c7550da61d3434b873b07d21e4a907c0fb012548360b28092a4170c041f8520986220c3c04943a184c60ee41d052078e360b8a902d1b921ad480e8f185cb0dc614b42958273240309bc01950e982f243a28ffc1991ef147f6192832308fd47ee1ea87b0911f23ac44751f982ca095c8fbc1010125214642d8850907320e48fac8d7117d45b61ea916ca3e7110432b490192021eba8f8d11311e547be39482e905bd47b629085db0b6d47ae47b88a8a3d30f0c0c291c8a3cf0f0c8e451e58e221eb28f1c6d90ec6172a8f0c4830dc546f644e91bca3bf1c8437151dd89fa138a8edc479096947662338092a19b087c16650cb8f3e432c1d790cd06460c948cd47f991de1fe28ebc80522bb457403950cb8f3e1b8413d827d219521064718840a3ab1ba43954845914a21128e9c6510d55474637e873891971c6c39f46c591961b128e7c6ff090646ba8ccc79f0ece0c8c19291990b991eee3dd88f4a39b1bd48bd47bf8f7e472e47987a2a3931e7c13b83db0759471e13b86e2a38b037c27251c3913a226c8de51798e0a45e28e0c271078e45e606382b8913745e444d51bf9206226a8dec5bb23771aec3d651478e321ce2455c719228d227648089050f7e1eec479889d23751ef63de88aaa37716ec8dcc6b50f4146de38687aca3471bdc2d4d1a30f5916962d2808f0b5146d637b87a6a3671e7c0c6918e919f1bd48d5457b919e1caa2bac57b0eb215d28d8c71507b21eba8d7c7190dc546b62428481006546ae3d0917f23531c443d7464f8c3a193a8d3c6230e3a11043bb865ea34b11e48c351a3a2fe1e9a8d0c24f049218fa464c6230c4e08aa410c6c50592232447b8820a33f1ea4463c6c511e6240c46348a38f7a228a8cec8f71139466e2449199890e00ca23fc47f08f600ca8cbc7ad2217442c44e51958cc619328c9c8bd120d464631286270065463e29285f10b99463647d887591ae21d28c5c729231323d447b88d0a2eb434c467481f8dda45d4394881f1206233a8c3c705228d461638687aea307037c13b83e105c546061ec8b02a2ff459c480517d8f5e45ee48091798f7e23cc3d04823904622f647588bca2ef099c164517584c20bac164517389d61caa8b8c7b522c7458c164516f818e0aea8b6c31b073d45ae133831b074945a644d9167920623ca8b2c8d71049458e41288d712114586114871f0459457e0898136a2bb23343e3515b8086029c24f80c886c3010412481e104210d5e1ab875306c14566029824b05a608a28abc14f021204a40e991558fca454e478880082e714942e3417182e6002c0b8515181d6073a08bc119022e1da28a7c31d075145363ad87670ae5158e2ad85630ed1452e01f816101254526328846122753e2e0f0820e9f0b092c12482b49eff3dfc7c584471f093dfe22684531efd134e26991490886131c1fd84b4a293116c22e84b4a28f1e7c13886e2a28b1c748a1c4790dc544ee029913aa283014c1268092801b0034000823f03f544fe23e86e2a27b23c4413513b845a00c4221513980aa118404951379f3a1c947c8480f91e2203a896c053225944ce1249132a26b003400081fb0de607fa899c05303c208b2898c2d3225544be029824d225b08b400d8092a257014c125822ea253003c002800100e610ac3e0886791de219a285c50b0125449e1c78391012544962358092a247448c3d488f30f7e211c46c839f0d821d22891c6b30d6e1d241cf88dd11d6212a890c18d223f0f7487850f58f3a179487a511d810e169a88dc51d0b02154a88cc72109d1445e3ba859d0ae544560c4818b0065444e4818846a2230c6c1d2910fa1da1eba87ed0fd0c01442e3dd89048d4f1a9c2e650fb887600ca878c79f21d309c41e083aca1c7037c1714c638c361bcc8744af195e223cc3df8c62990f1e742e9910a95e32bc464387a10dea308a867c31d06bd321e06387050f4a1e841d986ef190e188486790e3174a082c15d82bd0c8a18fc1388259083a2fb487d86aca1c70ecc1db8bed0f3e05e41ee90e2a19f1e843778c870f4a0ecc3a9876f174a0edc5f6817921e12bc68678af0a21b1604300510b82f617cc24185c8a213188431e50df8fe6238c3ee50cf98c61efc47990d098c7226c4809109219e17742ef8c7718c61e740bd90dea19f44243d887ad07a21c545a980df219e31dc0bd81c8a19f1eb435d90cea21317642f98c770bea318c2909102a20f037c0e451058f3a437a881c7ad0d7616da880c38b06b543fe2328790a1fb434c45350fb94e629c43d287a107720edc37286ef0dea2bc45d28c871846031c1c5876d0c42082c15d835906c219141378273022e43e620d8032a1ef1e7429285ef21eb120c2e250f38f3a14942f784830b9943c63cf83af04e2434457850ef8dee0eec3d150ed920a212647b8848a1d70c641cf50e983f218c2873c89b113a1efc3dd88f3120a43963d086b10f59438e13883aca1c31f644778878a1bf120c29285cca1bb1bd43d150db86360e8a86cc3230459435e28f85b6a1ab0fec22d876b0845434e4818900a1a31bdc3d050cf8b6e147c62550cd8b961d9c1d750cb8b961a9e295852d00651a9635280910d4d) (ReplayFast.packedGroup 6 0x20c11483d104c23fa4875884712061c6440d4fe983f249dc020925513693f7610f864c931300f402083b31fae26244b583bb12293f5e18582bc9f3f1c54480492f84c624bc1cf4ebd87a238c6411803d0082493c02189831222245449490eb125f1bbc3df48338ea2157c3ca4823a4f201d4041801b045249dc020803d24fe010c4c183dd104620cc1dd8939130e0f6410f8f9f051e38c2419c03f00822444489892f07b2087c7cf83331d79208e03a8083003608a401e804100864a1c419893912fe261c38a826107b2186c10f8fe91f3e38c4315828b0c9a208c164483380ea020c00d8229007e00f4020883312b629841ec821f1f3e3f947188ebd05160cc47eb83e91fb920ce37b81f9062e01d4041801b045201049418833066a0d9c7d048339066216c47f87a8a50f244449783d9043e0f0c7f2528591fe43ba941c0411f79472e37791caa5031bbc3d152778c4649da93fc30b04e20ada40dc61b115e206c317829324fb1984174873a90630cd41498831103b235c40e527b9f763b4c1989026a4f30f1401f80410eda433a875c26721d549de34687731a8549d610b927385d20b22938c3311ea549be38c85050e7d49b6346926b8e2e1cea8b3c5210bc216e2480c7a322ce2402934c5e10f591efe3df8846a47314dc91c52678aba1da2932c3270ed1498e13383d3073d493e185924ea4c300fc0209258a4bf00fc020925d863a0f141af525b807a010417c826d056d49661c5925787960d5a92ac21f1f41494e4168334a4a30c2c020803d249f0f3415e524d8dae1cfa925d165109948f63158dfea46708d46b25221a46601ca90dc073246602f2909c903108e0e7a8d1c7190a0a1ce26a1c7170cb1335e10f82610591329638d83010e75260e310876b0d2e18f2498d08920de18ac7de45958b2a00f4020893113061b7c66b8737056e13f4346879d0f3e468c37886610c361e743cf8ca51a8522d646b88b4a347276c4cb8919139a1c441dc919f0a0a274a66bc595007a010c498868d0cc2260c30d879d0dba1b4c3cf873f09721bbc185830119ae350a8cfc5dd2345350e4cd891b138627fc4f583b904c61c44239919e99af1e743cf8ca5132e24644e689450772147c1eb831b22453296377803f007a0104021861b0ec21d34208862d194a335c6a188b311d623e43d483b3051e0ccc1af89129b8717b430a47d9808e23bc3ec80cc9a3720140eb464b8e22192a5b0c80709e91f1647187c500e5201e44181d110b2201a3e7d21b00e516563a68b6112621a8c36992210e7e260c68d868d0cc218a43b0875d0dbe1c8c2ca878f0622024c0af81631b860c2c18082150f9e44ac0f64dd180e6484c0fd4dc38dde186c1ae835b03de0ecc3178cff8f46225645988eb11f11f3e67f8d93045648f22cacddf0e9a1d5469a80f30ef61e546f5845502ae17fc27a887d10f6238c47888950f9e16542c985431ba2110c1fd8dc30076104429b8ce51bee452c0ce80f9196a331404b80b69ba31b743698dd10a9633fc0ae809301f2138a924c15d0125491e169822aa48b15842b481caa48722443f7c8ef0fdd49062d1809291b723dc46d8748a47f33fc91ec36b1ad11f1e3e38072a4770744908d2110fe548e691a812b11261f9647887e4a27b1f3c89e82f4a46f0edc555523588a21652919ce010f8548c640181d8a44314143ce9220a45f041c09d522d839e454e8a987cea457145c0495229920e20de475883691bb23ac46e8748a44f238c44a52238ffe485e47787d8a42b074444a921191c6200a68dc6dd0da6346a897c87b1c0323c43e74d1b809e0154271493193062d84369873b0e7224c402080431c02354c3158dc293130ee41db8912926304043a687550f26095c908875d0da61e7c04991410046015432c838b07d20c2c1f38d1b225e26e44c4893103f20edc1ea8fb6a25f38046b486491ba1260e5b0875d0eaa1b4c3a6921713061a5c39d87390c7a1e4c31f82570202010c04980231a37095c1c5830b0419260e5b086d3242a260c12b86a30e752d863aa86d30e9a1a8439c89b188d21e424c1d2151a3626c43cf8da90622260a4d8d215242e346c36f86d30f3e1cfc6d4898301fe0ae41c589b1225e2d824d8c3b72445260e1c58983224e26bc1db897e930726c41db8982a42b485c68d87550e9a1e4c35186a11b5248541db9226a42b1e7c90a83f2a44f1d8436f874d24460d6c1dc803f244e24ac90483f2a44f0c2c1f95223930625fc1dc809324122a6c06182b8a42f346c3b087550f3e1d3490886971b520e443ca8d9302c60d6c672832f16c20fcc1dc830b153548463aa874d0f2205943c9512f87762ab268dcd350e9a1d54897879524221b4c68d92230e7e485c3a687550f261a8435186dd0da60c440499139009e138a912c7cf11e21fc2911c79d1bee183427e85d698a717746294d1b8e9a1d5489787930d421e54908879d0e4602042d1816319ca00dc68d922189fa175c6fb4d1b9bbe03cc6fb8ddf0f3a1b742eb81990916068468d8cb50972026421180b707f61f3c6e888f1089221ec279521f8a121cfa518ca331462024a90ac9b1135e4822909c80f0f8544be90a868d0d42096c90886df0da60f8c1f483911b6e1cfc6be8509225e484c6b482df0582256a909c3910f3e449c90989b107ae25723e3c7c7025623343f4521ba436)) (q (ReplayFast.packedGroup 6 0x4b9638280c709754b8e87385b70d6a1aec3d0917f0f5946ee90290e70b6e24148dd52e187161e4a96fc8a9114e1eec86990e4a207434c881488d88221bc428e85391112221445a888d0c5a154c96ec6610852195a969c6870cae1974363871f23424b4c11452db8cc215fc3bf52d983ca083296bc1850786432a96ac88b11f94b4e0f0863ea5a3093c35752cf8b421a4c3c852cd90d2214c20a52cb849e08a2964d19d0b6d4b1e209885900e54b1622f84610f214b0e3bf88ad11c94b067ca8f8d0a963bda31ec69d0c791076380841d22114afe3dd88e6a57b141c30a52bb82ca16ba95cc25b0d514ade3328780a56b09c41d752b38b1a48144738782a5630b8c172827504594abe11d87c4a55b09dc1d4482b9f3a3e543be8f6685e71f0c41582f2a2231bc4888522fa45e23aa955c905233a23aa47bc8f721914aa68b487a8a54f175430b5205a33a1eec90252a58b024a8e28e8538a54313ec23c84dea53f0bfc17d8092a53b1bd43d0529b8dea226c94b52998ac216b294bc521252b11cc2db52938b9e1712948c5d10b8949fe1288214a4ab0964354524786120c14049522f8a72221c44f521b8dee46aa901c58d0efd45be3e1882b05e945ae12c876b0d514446208862c9faf16243bf490384b21ab2270c6d509c123de820877d217d23c61fd844291df16143bf48eb88e6435a474c0352435238e3ce9202903f0bac40f46a78f3a1a9a31ec6210c792386374917a89a7015426948df87aa444246cc61d24a920ce3ac883291af0124917464b8c3a192a46ac6ff1fad233637f927e918b014c92348c18e0a45ba45cc3d322d518b630d862c825300dc09441fd807207f20ffc03903fd07ee01c81fa882b00ec20a44138076104a20bc03b082d02e601a80b8817700d405d40b5806a02d205bc035016d02f601a80bc8277012409d412d806e04b2067c047019d033602380cc81a3011c068422180960882097c037025d04ae01b812a885b0134216442f809a10ba215c04d085510c602684308c9b187432648b191ee22c23e5c9030f9522b648188b8911b240c4464863919a218a409c8cd10251f4e46687d29053233441447df919a1f7a43fc8cd10fd21b6466886c90d7238c460486191c6218240bc8e3102d1fce47187f28fcf238c3f3485b91c621aa3e4c85b0f91222e456888a90ef22b443b46c591ae1b12461c8d711a922ce47588e8905f23ac417488791d6221a432c8eb1165216642c8864914b2164462489990b22262441c859110521c642c887090bf22944614857914a215a415c8a5105520664528818902b229440a401591e20052429c8f110bd202e47888528ff723c43fd47b791de1eda3a4c8e10e91202646f87488f9723643a441df9012077a3e4c80b03bd01ce3e580728f871f2403947c18f8601ca3dcc7c100e500563dc8014a51f1044378849701660aec0f78630a32b1c2c30e91948c5f186c31746318c3618c2186c6ff0619350e3118d429fbb13f47ee49898dfa26228e0c705238143a63cf90e8a2c3014c8b051a18c4246828afc03f22bd460e3909182a31f1e748c741738f3a05ca8a7c79f229d3e2e1248f8aa293093c8a4422980a608a2115c053045508b6029822c8463014c118444380aa110a117c053045d083e020820ea1b3014c86c45c98f3a17222e3c79d0b8d0ec63cf83b08b9b1e742e645c58f3a17122e5c79d0b9507b631381ec880f1894203465f8c46197a0a1c0510285032601e80c8826f00fc09b463f8c4218fa321c6210c851976311865c8cb7188c32d46598c46196232bc6230cad0836020820c842b010410a421180820842109c041042510860218420883f010c20f442580861092211c0430845109e021842687531e7c1d443ab8f3e0eaa1d6c79f07590ebe3cf83ae8c83188432046458c421912718c0411c61260e37d8982a4b71bfc92d51e38f3a478a464c0531191435602190d4a51b0a341448e2e8f6f1edc00a528b9ffe1c947fa4403888618942018768a5131da4092927ca50f149c2948032a5073dcc82d85ff20c149f636d927ca473054c01d9238a4fb1b640589190a4b306b40d380a301914956388864ca4a31d3c3ab8790a49f1dac34b8790a4831bcc0fc8292a3e71dd438c86230d1a47ca186c30d125d18f63b590ff0c791e6e3ba85770ea21e523ccc7990e961e6a90fcfe90c2d47ae24280db01613fa62d092409fbb1c6423c84e49d7b167c2ba4e3180f6008c10849898e3213f439f492f8e32487a45fc7190d42140c39c481b903601fc0418081194a1a34042912d06021c6c1ef80df05c9206e01f804124b2206a411c61d0e263f7240dc8230086260c4c4881b127225fc4b586ef11e9206e41189890086260c45f86f71036256c4d788f587ae3e7a40dc8231312206c45f81f911ea24fc1ea928291eb0f6402081f91f7922fe0218983117e494449448bf904601d400d80830dde08a493b88bf127e25841ea8711120122fe1ec8e30908f1814412d1eb11e9206e41189890086260c03a801b01060f441149277103624e44bf896b130e186c133831b104a0e7a40dc0750106006c4118989045249dc1e8804313063af440d895b135e298413090eb0c3a209610f8713109a235c41288bf0e320b2493e864c9037208c4c48ebd062e0f4440d892f127d206e41189891d7a07e400d86f700ea) (q (ReplayFast.packedGroup 6 0x9ec1d452cb8cbe4b2c32b54958c8a095488454938e02106c32254918e0a0aeaa47c0fd020212e2a46c6fd0a1a106425c50cb830a174c865548b8e6a1cbc371548980a2013c0e65487831a52068cc9480a90b51fc1d7548388fa173c2e45481831a51fc1d851998ece4662a3fc6e104f609f4353547d86161ceaa3dc47909fa4bbaa3cc47d0b8951de0168210a8eb1c5c3468738a6cb1d040f79364a8e723943c153378a424b8a94bd337252d1d0e90487418e861b1c3a054718dfa143c39c546fa2d216f2a36c7a1257e1dfa456c8ad11e551ae47d88c30e4d46662e68489233151a622087770ae5519e3e29230a36746cc0c686e107615196337877ea8c706341d551458c464512a30d0d323c9517e3d786bd073d517641788b311ba0cdc2998782a8b71e0445988d2a8b31ddc32b54578d0a1c5c39c54558b361852a29d38d0f5d514645a88a0916f18b42488877116d43fe213846721fd513e12a8214a89b119c213544b862e1f2a375c70d0dd613b4393544984c60e7aa23c66105d21ca2a22c4fb23b5510e3ad8358a883082c38182b4a87f417c483543d8cde18b2458c8b111cd50ee38685dd287323843d65437864204cc1ad54358e0212d425e910901fe1a7c34e8092a86704d492354318eb21e5aa17c3b70f4550b68ba87aca857192486351938e06464aa14caf11901509e351881b0125509628c942381f613a2a10c11d023e507a9e3d3c7083d507e3c487850ed1507607281cea8370cc40fd541982ba1e343c394178286505608f811d0ed14d8623c872126c1504e215941190e21f8225fc6a9268a1aba25bc4bf0d9a12da259c4b309421b8a403c0f3100e13c2a07c32304f60ebaa06c8450fd5502e3248220a81305741268392a287108c20f870122854cf62d285af011a4cf43564633806a03bc3dc44a58c661294210540781d600d402481070f8d50161a68136a8071e3c23686ab0c8a50063c793e30df61aaa9ffc60d0e7d4ff63b7864489cf21c43fb44e189c2139a9fdc5ff217d4fe620993f790b21f5a9fac08d0b594fce0808518a7e312ac28c53ef84b21e629f6c5d326014fae36386d509754fa69f4858d0b122b029f4cacd0b022b5a9b0c70526c14f9e39290c8a7cb198c20a53e38f1e1ab29f0c09b0fb1462e374918aa7bf11343e253dd8d9a1b8415a53db870e0faa9ecc23f007201240a5915ca7af15842d353d5a3ea20229e9c0f727414f4631b8422a79f0a04107412182421da29e6c10702554ee608393b8a797079410853c98c1a169a9e3c4fb0b4d4f161248228a78704a400580b4a7831e3c1c948158a86169a3eac8150fa94efe40887d101694ef6251841ea777042409553b991ae1fc43f2812aa76f002c05b53b5902a1faa9d9c3fb11e21a1c21153ad812e4eb29d8ce010fb54e16094938502754ebe04b80cea75b03349d687da8fe7043c0b7813b0fe61ff29d6ce01016d1f3604c80b502de1fe43e647458e8a4eae3d790ed073d4ea624185f30b994e4694393910ae643ee0a090faa74f0944108518ba3161e82996c5dd26594e960a49397021e1f743f9813aa3b3010c8ec53a38c6e109a9d0c0a101914e7e23c85d525c9417e4598780a0ab17849714f6da0be41542fe8f6c91db1e0447688e5116a434c316939d8d621eba9cdc7cb11c94e6607380e51eb54e5e04d80cca72b03cc0748e66a0171154227900aa72700dc01d80391d69220622a8dd890bf217c44047c38f86217c3415391a50e15da9c7c267059523c622d88f0a71b22cc483538b83ba07ea9c4c2a5041d314e6298c58a70f1bbc37b8ad2a70b1f943f85383a6e631da9c0cb9303f22b7a9bfc24122b94df63789358a6f711cc24b5379973631f40fc8ae6a6ef16242c08c4ea25f03bc27b912f01714dd63d986b10f4145c638a9170a6e71c743bb84410cad4dc60fc862ea6df0c5c46e536d8d860e929b5c3c307d94da630d88dca6cf0edc87552fd87824bf29b2c6610c5d4d8e13682e2a6c309b4371535f81d602f29aec3b716014d6e37786f715d916e628f85b8a6b31044318535784160d7a997c3c5265d0e9e1d38768a6ab46b437153538f4245fc3d853518b324cfa9a7c4fb269b11e4977c71d25dd4d2e38093498ede4422969c76b25a54d1e35f85b6a68b1dcc32f4b538e2a2d4a9a1c77326694ca61ed9328a6830bdc1f7533f8eea4cd299ec7770cbd4cee18b9330a67316142aa531586364c5299bc6f525514cd63b6838b0f294cce87391bca327082c31f4839a326208a1b9c21f104620e41b953318c3a2372997c31d07554cb644e87b0a65709f41d6532984ee453a993c8b30f054c96063870504da0bdc15c53238d661e82990c8fd21dd4c7e42a87e702514c763e588f2a6370ba48e0531981e6475e8eb81cea62f024404685aea62b0c5c5b151018eda4402989c5210a3e30ba988c24d045d4c3e35c87aca56b021c28c43c7878e4ad2986c7e50f814c2e10593098e061912983c0870b5d4c1694e916911d54c0e0c290caa60311f497252ff830a4bea97ec27107514bee23e85d30b954be622b82470f9f1f3c27952f78f761e8297ac6ef0f414bce138914ea5e3081415a51bb8a3e46ea949c47d25254b4e3b992d2a5df110426f52ed8e3a1d443a584410cae1e242b952eb8b024ba696f8602a29f0efc8a752e787fe107a956c3db2559) (ReplayFast.packedGroup 6 0x1f9440081ceaa7320040ec5537820e542aa9ac3f70aa210aaa99c25522711f663ec87feaa63003c05b53df809a4f7aa97c1e5064d54b600b801f012554ae1a7833d0ed154a622484f0a78738049e1540da81a04baa93c04923ad54961fe84209177236c45d864eaa4701341fb92c686a30cf4108433f826e0cfc1a88768a777053c9dd40a5814a029c371552188d2057c2b285a6aa3f18dc21053d188ce4f42a8ec2c7019d5276124949caa37022404880c90056107a3e3c0370f8d54661fb864908594e8625693a0aa2f131426886e285b30b4416c86e2aa2b152c09d47d581fe127405380c8817702ec3ea938aaa2704241988128a23b022c88e5511846a07740ff53b9828e4ee2a87c86d22ba000c215550d81e2519aa85c1d122aa04aa892c10122494ef623193bcaa13152c67d55079bce17ec6fc5505815246429d2c0e52749540e68885ff1a1d53ee36d94faaa03014408d94ff82ee46426c0c5ff1b15332e6658d3b1b020ccc66854fd81ca32faa7dc2bb274e0ae2a7cc7251a5153de66481531a5531163338c44a9eb123c07780bca99f0cbc0a881289847188c61194cf0822309c612c6631849308e33786651846104462554e98c42188c6dfcb9f1746199c5d04dbb9b7636fc2278dd8a46753a49198d4ea9e70ccc9c554f182ae053c66e4f859f0a08b2a77d15d0efa210c1c254ed81d653ae04c80b4a74f188431393a6a997058c2d74ba7a9962e9a665d4eb19a60cb466554eb865e0cc469e54e9848208ec69b4dbb88ae114c6dd4dd183ba3742a72d4e50f81539e07580f319514f0e3f293c2a9cb1f9409754e3895e1092a70c6d10db2137aa6fc34d14b553766ec85ff1bcd32e602580471971536ea6d8d77046e3592a6dc24504763552a58c45f296134be6eb8d2b1a5e17e46944dd7a9b6374c2fd8dd6a9b717fc2fe8de4a9b333742ff8cdaa9af059422f85aea9ab1fd409d54d3821248e2a68c8750929533e3108623189e313662486631899533609d92430b21532e3318ba8a99303ac04c80b5298f454c0e84a5b8c42189c52d4c81a98e31ec3378c80a98f19943338c7c9b0b36246c2848f193d349e3158d26a98b052409d54c38eae1d8c2bc84c70aed53066ff8de90efa3642a5fc0d509c952f669694bb9baa17fc6f054b98d8616f2a5bcdc10a6e37a2a5acd270a6e34aaa59c6210c4a108aa58c6230c4a158422154af9c0202d2a56cde91bba17fc69954ab89464fc62318420860f0c1c12d873a941300fc50452c59a9e33841988d8ea3a7118c07f84a70a31464e310862300fa01ec3544e9781fe4fc2535c6a10e7126c63ab874f08d626c20c5c7570e9e4b120c4c18b0312464252dc253042129266e58de50a9633e2513c2f90e75282608a80a3232127e63108623011e023435449818ede464a4b9c5e10bba2f2a3f6cbc90bbe2f5232ac4611411015e02480571cc1194e36386cf05c507a60f483268c6b0d84a4e856f8e064422096c15f0ad2050a02ec15f0ad2016e22f85aa80af01740268e8d00ae15a4749865513f2397402d8e8921aa0fec4f3876f0c6a260474c405b93f239740268e8d00ae15a4749856f1d2e150c02e804b1ce614dc02d8973144e194c31483611ce218ac1988e991cfa1e2ca04405b8a6e3a5c2a1800700b6017c194812d0fda22642c88a278bf639b24fcc655009a3a3402b85691d2601740258e7322be0d541a8876d0ede39c473e89e71d1227e474c8a09849e474a4fcc77d0c5629aa4f3c3fb084519560268e8d00ae15a4749856f1d2e150c02e804b1ce610e4230845d08b644cc74c8e8f1d1239c42fc862b0ca614dc72e915f0ede185452446538012016c02f8591082e218c44b405780ba012c739804d1d1a015c8a48e990caa3a4c4fc808f0122116c0a18e89005a046c089822d1cca397432985371412279c3be85891cfa502419491571cd927e632a8e93009a3a340258e7322923a644fc814302b6057472e8e7d0f321df45048a270a6e16047448e9514b60fec20f85ed094618524fcc05d009a3a34017802d0226110c72e865313021dbc2118e890a6e28244fc877d0c5639f41a78e70930301740258e73281239f43be8a09132614dc1988e891ce218ec2114653809a3a340258e730ca61d2c3b690d50ed652647448e710a6e18ac4fc4655809a3a340258e7322923a6402e815f08be050c2d581130eda43543c6876b1cba3a2473e83611ce20cc4315898080bb012c739804d1d1a3314661805d02be15a422f8143005e505432a844280bb017473654a989061392a4fc56d0ae21da202ec04b1ce601347468cc5198601742b685710ed207a4a4f822d0462092c12694a787be0fc2a4fc04d08823a32918c1d710021f94094405d9d26012c739804d1d1a529c32386510caa528402e8e988cff2104918405d99863314a0a949f009639cc0268e8d00b2016c02f805d295239f43be8a090286023c0ad8e5d03ae14dc4018e8910d60fec33f8629084552a60ae940902860c8408f8768a94f3a4c0258e73009a3a344788e89294e44cc8a48e710c863a6431589f91432161453554a7a292529c0ae8798a94f050c8a4802d0f325296126822ca947044c0ad8142a943194432a8790a93f013474685ff0bf63a3c2638e96a2bf056c8af549d83c20832a4dc24b04b21972a4cc21106c2095432c54978646)))) (q (q (ReplayFast.packedGroup 6 0x3f4064562b8baa031c0d6547fa8fe46641d744b18ede58aa24fc49f09621b8ab2bc51f08e616f2b2ac4792389594e36396518daa12d2b27c6872c9b1dcc32c564b835a03f492c562b8e024424b15863eac93081c01943fd87fa107aab8d57100e5591e3b5868725a618fc321845b07f61c0420f56458b0a1e0ab21c163026d590602a843f006558fe126822aac7b02442d5563ba06e3b2429b902cac73147c2de563780a2013c0e54405880a14bab1ac6ad0c7d58cea4a809108ce083431f563182f20eaa14bc6ed052d58be28f88daa90306342f39480ac5b17b4883562b840e43e2a4ac645292a08328e2c721238958a613b83e107614b2693485210bc24b2448256278616589637f873ea4eb1c5c39e92751a85588e7de828f1c95510e3a59442a5e309bc97854478e3e0b7ca238658ac4303542705485831a5212b0fc0c70351587635e87ae8c5f1bbc317519b8ece0c848cd85ccac37179cb0cc5d12c2e44542e385c90a5a122401956178a56121c2e2561588fa031c38284bcac2711f48c3561182f2144618e83c68a171444285560f86ae4f74159818f0b9509c637f827105695836a1f9184ac17199441156098dde0edc18c92812427240447986bd2425581e13686ff0dc54e7e27d939e9157174498148a18dfe120c455484d8e2a099c1eb86c5109a22841d287470b79516e1f783ed05d20deca2d8728ac0b05ec2e648b18de619bcaff88b126e148ae28a922aa6cf50bc8f89366ac070f7c1f7544986320ed4a24560185ee0c2c5974c458cde3112affc37f0f0122ee30e88baa67b11b499e54278d42509aa1ac76b28694e462fa9390abfb1ba48be55fb8dd22402a94c0ef2a51548e2239522817708d405d433f82c20cfaa87c04d2a1d542e0a7950aa78f11749e354198c465062201c055080557961e795e4aa93043caa44973829207423f6c9730fd9501e0a49406a83b0554a0e540384b6500a3a2c6b90e8948be28f922e903f1c3c40f5157806e455aad2c31b2b4904be0a8812eab57118cad5551382a2544aafcc0e9272d57de07480ccaa33114ca8c5515829a5452a79c23529e557d60a494c8860f1bfc183412b829e04aaa05c23b2815506e11f941aa80311b4a0053e384b64f8aaf9c5eb28a94ece2f692bca59f119c9d9461f8ee64b3a0efc61f03bd1f2630f87c8abe311942d555cf82be573a108c2550421129623584a4a74303dc9d0435184a60d42a90c60b2a414f0612d93c0aa3f119ca8f555f849e557a9c5c2352715523623d948ca87b1b9ca1e54fb8d9253eaa02c1612809515e37d9456abdf038c9d7538984a24e229ccc0e927314e5607a9394a6b71ba49ad5325879a4c9246bc14711ad231612588c480af011c02b49e788b6279aaf6c46529654c2e3b7930a8b2b1b2c2ca4f8b80823e2aaf5c72101be0b9a887c3d5221e45b2ad2c26307aa0e7a900c3212b49238e063862108fa238c25e86e302fe060c20d9200abd305a447148ff90a223fc3d255e78d321072af2c76f04162304a49827304de00cc190813306bd578e23e85d30b915786af086f7158957863748c4106161bd44c48bf6a217442c3da55df8d621adc9d555dd82f24722aedc46d0b5d57664118c3ea41b095c90655d7884200ac06455d584a20832ae9c46b0e6e574612c86aeab9f15ac0a15581883e560421155cd88d216aaae5c09101160a949c48029019157263bb865cab8f01240a687c4a69308349a4820eab8b07740fe55c38ed618faae0c5f50ae94fde0388069017a4fdc20a55bf8e321cf4adec6cd09c956ee2cc8574ab731c8427153a388ce4e8a108c637042156de37f873cab6b00ec43087c50012104a870c0e3012e17f406690e109e156ce36b86e109d156c68a99150825f0cc409755af841e00c49e855ad8d8e1b5c15a55ab808603fc2538093004a1082414c829100956a60f5827ea24b1dd42be412381fe048a057c259224902b605780ad0dc5130626086e2ab4f040412c87370625569618f8032ab4700c410747d98fb207429e2c1e1278956861fd93bcab3f1c6423c86fd0dc5567637a84730921566e18f8321235956660c0817d2321565e2c6878290671d443ac879485cb15d43ba88330ae50b7617286d705b956563468798ab2723ec45a8630a40f0c0490355918dd250baa9ac26711bd54c62279534a79b051c9e65529aa6254a2ac7d15d112e164aac6c41f2aa60ff426f558b9c025532ac4c6fb0c7d048e25380c88243048c0905583812e560aac3c57d2b0b1dd42d7558381c602daac0c7010c7d0a7e14f86e2aaff0fdcaa5557d8076113c8ae557b83a24f843ff54c7a98e02daabcc45f012555de01a80f32a4f0524a9355758f0e1e3408b5573809a519aab8c88309e155be4338430aadb122c05b556b8132553aab4c48b083d559e04c80ef2442553a422c48f100d0af63f5884507090ace15986cf05795596273842eaac71fd4436842aaac317fc0eb53c182ca4f02aafc651045955761fb842aaab7119c211555988c2110aaabc20d0ade0842aaac1650f1e11b42d5553baa7604a2aa9c3fb08b6107aaa8c4650b4d553e077848f016d553604c80b6aa6f053ca9b553190fa21ec42d8e012a62552e224842aaa93052491d813aaa8f096c04953ad81c64eb2aa2c6cd09d1550e04b80e30199550634b953f8df61ceaa9ec12b2a77) (q (ReplayFast.packedGroup 6 0x1932ba8c7770be214942be85730cae5bb609f95da9b2b5bb46ca9750af1b1c6c65282dd049e4ac297bd2f711cd5e2e1dd89009b2b060c6ca56edadda3652bc4c15d02855d8637d9760addb0c6c3bd81830b4a5bb484185852f0e3172b76d75f0ef61694bc196ed2105249e37491aa830705ec879417f95ca05fc8d4851b2662241a0bfc79d124e24945728ab90e2246a497d890502d2060c0bf884911be22e48c8825f150a1c6c89f578584da510262dc77b0b4a18746d6858518b536566d997851b2a147cbbd4d959b2a31b4bc3c70d2bf95e1618d831716be5e143d088f321a659dc8c28be2aea31dec2d29751179552e6a5c83a4ae0f06a40b488deadd35c1c8fd4d95acee2f54bc18ad9079a4a3c5c6837f076e43ac6ca870aa51f1bfc18583cd2dd21e8447d88f3116a21d486987af0d761c5459d932504da3034a20928f18d15ba65168a2f0dea1bbcb748c0cacef0c6c18b96f717aa5bf45af85d907965e148d587a117c251ec9b98bb10bae1a14b3b8bdeaf0b26ac4d686f50dde1bdc5d88bdf2bca2aaaa1ec66f28795e0e13183b92e7a47c41cf5781a1da0e92bbfc6bd07495df6127822ea33306342f8919923655dee46d88dd120a23e49ce5779a1de512c479577786162622bbac7ad2e0f241cb838904aee711042ba57718c461a946ff56cd8a3a5b32b56c8b3110e1504b56877eaedf0dec1f856cb8f96221447296caa12f104484b48cb8602232abb6c5850a3a221c459976d0a794eae1eb871504ce4eaabb6d6ad11dd5dae2ec87b0aed3237444f85b6aecf19bc30d8909120e22d4459943d11b95d962fa81c6aec7444c45757618d0a1cea8f1c71b0f3a1bf48f143a187720e848da575f879a0c2c1f7575d82f65d6e2f99106aeb30c0416e575787864ab2baac24723ad5d4e2e990f6a8f3174ca3c539da73a1e82909cbcb170a5d4c1db83190dea484c94e575397962e1460183b7063205ec97d851b22455d462c29082ae9f199446c52dba6e64b6ca34574d8dfe0ae2ba5c8e306165d2636b9178ac630f0cb18574787721bdc47a574587ae5beaba1c55311f15d063378c7aa5bb0c645cd45538b0a147444788b30aa64b74477573f8ba65852b9ec3b9236923fe1db88feae774a6c60c5635826a0d5ab19c20d2c6658d2b9cc24b06255cde9ad87a0ae6b1d3c3108f8b06b125f64be8b6d23321bd4b935733830a0f1ab97c26d23c15b4e59a929d2e5e5b4ab98d44d084e118c39e572f968a4a7437a935911f105ce2f88172874347c41d0572d95725cae37a9352ac935994b2457298b8a06642e657278bb24d4ab92c18521e55c8e020803f06bd5c860b490f2a6b30dec2088865110e4d6488881ef0efa0d5c0938540ae3f186c60b571d88821ddc38e92caae3711049655719971a4a74b8bc70b11f1208630e8713043e2082b8ad1bf2e2705a4b2b5197a32e23aab88c68526e55c3e06f82dcae1b3b9c85e853721355c2e3bd85430b0a169481c5709831a58a2327c21f0c9d5c1e46e9705a33a4d1ab81c71909fa1cf2b80c5e123755bfe90b80d0adfb1fb4b7b56fb8e2a1ebaafdc70d2bf558be06f81caa1d7212c483945e8e8b46a4b1789048d831b043a248ff91fe43aa8e3c71b238d5be683090510a6e3b4ab7bd1bb17a902e604b80e30171581e38d9606adeb11942d756f38ea215f2b78c6fd008600f4b7256ef830a4cbab76c58515a15bae1e290caadd3579463456e7879e0be2b45c17b2bc5478e23e85d325f6478c295852d2d161b8ab3bc8f3237e23e444388fb10ea147cb2b841102d259dc9bd56e589fa4b9623c84b885f30be41369178a37313f423c92e48b7b147c8ce87bb237216f2b71d64125955b862328426adbf13ac2705665808601043225649ac925992812c5fd20495b763309372adb70acc0ce8356adb310445eb566f8a3a59bab6bc51d26715b564438538ada723e44599644ada307248af93d303455b3e28291c4ad9b1614b65c8ef2d5a14e2b64c179265d5b1e078824528cd5b1636c8768ad6f0c6cb5b558f88b2563a8cdc31f23355b0e0bd85d12d1959562f69654ad83049c0d256bfa4021da2b5ec15729915aee28e9330ad73120c2e456b78a3a448ab5ac4eb0c1d5ace3158414a8631d44a1856b188ae1f12b57c72109c95ab633084092211595627d9654ad571dcc32b568788225a1ab54c7530eb61e5ab53c39b11b95a9640887d129d550f63bf853128795a8e02980550cbd5a86af28c26ad3f23e43d2470b862e5172326c70b0cce1932b4ec8b52cf522ae1e288aaad37488c0e854c7813203aca6356998e024422b4bc109025148c6084814f24615a5601b803b0a7d5a4e3338780ad232c24b47d37316215a3624185e50b914996017803124c95a2e13c827500655a2624191c4ad0f14fc9bd81270166068aaf3c76f2bcd5a160698102ad0704cc1ab488b8a72222c3a456818a4a1da2b3fc03108365252b3ec1690745478639091e0acf71044a1e56798e42137a357c08f011a1abab3bc53f0166049c0d554838bce05eca415675838e07248af93d3034958be30e962eace71754b0f56718cc22602b37c5850a7559b608a8136acd7119420f566982a6563ab33c041007a0acab32d3fd2cc218fab31d30b13025986233841ea6af1dbc9ab565f8566063c1ab513f8dfa44fab2ed5530c81596e3bb8d42acb3) (ReplayFast.packedGroup 6 0x5d40a08124acbb1dfc393857f2d69578e380847f2bc600cab24c3df2c5958ce333864aac1f174487b55e3883612d2a4cc7af073324143dd85bd07321e92a2cc6fb0ede59229b7c8b30c364dbaa1ed5df120145b647986bd222645b29b7d43d11b94c7613082eb05294bf638f945884e345fc97a417f82fe0f741384c5b8eee5c6a010c02118b5471e06084b08e8b0c2c8bc86d70e892bf61db8afc9b5b1bfc39d4c038dfa0f34185874518061cea572c7bf073d231e38b97608e8b1bfc185873b2c4e11ac1e688c707e505fe572817f0e8a0c6c6d6827107a2484a572c74502fe5bf2542c20b2db51d160bf827107a21d14542831b2f0e484c28f8c6c8e8b2b940bf827107a259dc1ef8745238e4a3e28f9213aef61acc35c917ca38f2cec94788ff17191d1613883d1238e2f5423c84fd0e8a17d49778be095cb09c41e88ae525fa2a12572c27107a205fcb3b83df24265e0c56c851f0e8a22c4572971115c5484e13883d1238e2f543a285f528f62b920bfc27102fe0f7c0bd9213079a0d9498e827126730f44bc3531d9692470460c521384e20f4490992fd86365e0cbc38ae6a42705ec13883d115562c348e38be323620984175847d25f6578c483918f0a36176444788b3179645c499c836b2c8947f6b6d960e98d71ba43d088b111f623e445a88b32879238eba488e2950b5e1c5f1417f84e20f440bf83b307c60f2c0bd90f3150a5adc9094a8597962d7c1bf970a82ff09c41e88a8507be05ec0bf83650306484c28e91c70636448c1db8c6b21f22bf28e3cbb1161a470694e90f9a2fe46c2601c30b0ba6031c8bc961511aa09bc1084b1d905e0cd2360c3b70d812a1613883df02f605fc37f836503062a1413883d123621ebc5868b1d166a5b4c35c831b0a3a1dbcb654a85920e241445987bb253a300c5d8851d11de0c6c33088dd13025c7a1b2c5d32c3d05fe13883d102fe43e494e88f321a646c4586906b150905fe13883d102f6122c23e85d30dfa4becaf1918f034e1d4428d87590bb2049c3d88907120a1eec1b2831b2e7a05fc56887170aa50d96459888f17965914bb6933917be0d949b44ae597c241ac57250f997622ae4835c31b2f05316e03c813698a7095c8a54a47810e0c4a4bec30b2381106628684190969231e1c483872412024c289873e9163186c98e92f4911b4a748b4965684e309c444685b11162175c8dd85d9118e05e487896749163223462988b1118e0f0ca4b87010ef658c40bc87530eb60c9487883ad2cca59fc36b827d20d6316a458d0f9111a09c4463817912fa43c44bd892514aa22c45234c538dfa09c4b7890f9111a231c1e1949712fa46ecb1881790bb21d4c19290f1075a59fc13e9489006525f61e194970a3e16c48dd85e12c620c543ad832502f20eb436b827d12fa186c30e8c532dc631ea4bed77b11ba0f6447c897ca1f33164463506bad4600ca6d9c43b080d316e38096652c6659fc03d80328e170a2c72b4271918e0f0ca4b82710e1628bc516888d171a0dfc62c8b3b07b246c48268db3120e24141dd88b326de1eec56c87830a624a7497e90f120de3034192818121f131661e195dc911b5b24463470b918e0f0ca4b96ef030a43c41d683ab23921b3c36b86e10ea61d6c3b3949525fe554c96587670b9a1764879870a84e3231c1e18c5918d21bbc446963104e231b4386866f28b53166463818521e62232628c051009e070a5a2c6850e2e1bec9658b451a852d1e021803d09792d169e2965c92fb4bd45a2470b8ea6599418a88c721e225f41bf8b4707b246c462d870a968f2cd45a3851d0c3a5b2a4becafd07b225f2446c8c7111a31a46288dad0c365b245c6837f28962394b22488d918e0f0cb77818521e20eb41d591c90dae1b843ad87670b9a4bfc2ec888d20d60dfc62c8b45166a2a1430d851d2ef141ae83583d915f922368e3837f111a31661ec91b118b21c2eb96890707761c2a446cb45166a223458e51c7970a2e5c5b6888d8b0a2232635d29d16d909c6463831d2e4a31a45c682710c360dfc37e86ff181a2b641dd971884e3231c18e8c69171a0dfc13886ef18d64bdc95b427198d2186c463831d171a1d6c1e194970e2e52648e38c0d2e320eec56c830b04e1471e3ad87172d460c943b387650f3e4bfc51691fd238e1b8c965827d2c815b2e2c296caa1d70bdcbc246c186fe0f5418d90eb0d821c2abc0d55320d942061ea831b0b8a172c2ec81692f021ec2835c77b0b4a2e145cc8b9720d61614332944d21015e8e131910eaf43094cad683069b5b147c28e8c5098b31dec2d2861b1b5a161462c579f920e1ed2835c77b0b4a2e145b68b970b0a104483548bd8cce22f4459864d06ce1e02bcec51d236e241c44788b32f2d5e6e433954aaf2717d406f97929b2b057caed48c79b2a0f54463579987960d6a9a3c8f911e623748df9346af2f16140ead64506d215520e9c1d300ce0752bc8c169220d5e3e0bd93a8aea31ba43d0569391f623e48fa88b32d255bde2209750a3a313f48e848c79b2a231cbc796fc918f36541ec8b0d2f222f54b7b851f0bb21eac06f979317c218744638be30dd2199c3d088f911664cc4bcac3630f01231e39083011fba0b8c5d8825f08e61bd4463929caf271c849b98441223256cc270847905c611ac18093f2af233654bc7c3d92eba2c32b49d69306ce))) (q (ReplayFast.packedGroup 6 0x4c04b0a908108c614ac21151e18f3a4782595c14d2999172e025804906f116fe5fc9325165510e61ea9787087116d69b685be8b67186c37897ba88730f5418d85b30872172c2da8a03140a45b4bde965f076e2b2cb048bfc8b6b172c21c85b307aa0c6cbde85b52bc227d44f88ac522da155c1db8bf72bca2de22dad76b07aa1dec18d916d076e597cbe78907116616d418596008b6b2acc54985d50a1e5bbcaf385b50c2d597e37a85568b975efc21c45b5af5a17ac2d544398b665dac1ea8395087216d4bd28c3322da5ef437d83b7158a2de418597c913025e1448486610d0a2ca48fa95d88b6b172c2da8a03140a2ff48b697bd076e2b2cb04d5e516fd16d6bb5916d2f7a5e742da83b7120e0c2c459960187e60dec3c0866113021d042878b668b975dac2459609187245b4bde85d1076e2b2c5bf97c71302082c9859663120e198423392e7090e22cc3c085cb21020dec13396012cbd5826bb5877b2f7a45b4bce83b7120e22cc2da830b07e60dec3c0866113025c7c5bb45b5aed61decb8f8ac28b675dac1ea831b2f7a5b4cbe185b32f4a57845628c3d2c12155c185861b16f22fdc8bc96e704be2ca438a91b12a6a242448385b50d8916cebb583d5063616ccbe697d115964e7c5fe57d184e25f3e8fd91b10bb25bbcb718b16af9b2fe46238ac72f97175428780c727d6589a2d9d7cb0de2155e9a9929d242616cc47990d32226155abe5cc472ce62b1abe1d6d32f7f0f5418d928eada75ef4bb5839508725f0cbdf96d32f4a30cc4fa89f1158a2fdc18586ff264a11f42e99179165257a636b95e92a695b4ebb5839508725f2c61c8acb17fa4c941b296d3165d5f2ebb58395087209c4bced76b2f395f0ebb5839508725ef41ea97c32f4a30cc56286ff239a5f263ce91a9236230fc59486232e5d5f1e8d89363165d5f0ebb5839508721decbe1971f18715f0ebb5839508725f0abe2c5050c295f0ebb591cd2f395f063dd929caf3b1dec8d8971f2f395efebb5839508721dec61a971f187916d62da88dcaca3184c30b85eb2ca25eb42d557bd877245b2a19c98104164c2c33084670f020dec1ab943315095eee38a82670d895ee62fb83d523f646a48d885df15e22d04b968c56a6b316349ac8782af6f17d4a3456e98636177428f96e8af6b1bcc5d057b381e2475abd8c5052f5f17b430957ad82ca058c1f681b9034d594637e850f08da1194b289470a5574aac3da57ab80a2013c0e254018a0a18541f9926f0e821b34977825b28015ea69e99659090a1392a1ec50528795c7e2e890f72e3d5e9e1c4922aaf4b05fc620579dadc62c9abc9c7212cb54d8e06f83df05ee1c849b1577b88b21f12bbcc851121a213c45185210bc21ed4bb6c6bb0b7d23b628788ecaed70ecc8b6543d8ba250f2b2dc0df05c12e465c1965b17215d860ba8032ae930f548c291fb0bba2b7ab96c3df2f255c963f794c4abbf11042be51d18e324742a1ec5e50c2545b618d83d52bbe1e8c8b6943c887310e40bf960f0ef65c7e2e885e702f61b043088163034d5c6e36081650c21135e26b86e2adfb1b3436a873aac3b1ddc38f865899af0224043839291db1bf446546c18c2257343094557ac3a0e9221cc17f0d82155c21c8b5d11da2aa466b83d91616516e17b960299af2d744768aa92f0e59cc5ed48ed86fe0eec8778da52e2d155e2ab8bc92dc62c2c1ec871523622424483890522ca22cc3dd964511de4a741bd8661175e0fcca3882e906161c5c5548cd717b110e621c8bdb11da0f64b718b0a91db10e45ed88ed161646c448287bb253a2ebc2f496ee91db0c041f98301134a269c1bd8389070e48ac46587410df61bf43308bd7175e10444764439934a269c38686e92f0e0f441ec8b0b2c060bec17f83ed28b60e24330866701262f6421c92fca7070fcc8ac83ec8d8305fc18d83d527061b04bc18a972ce65b6c5c956df822a590ab39c30b2ce55b2e38b865aace71bfc937538387aa0c6c0bf96db2f064e0cb6f96e32dfa59cc33096cb0616599c1f9874106f60e241c39645142248aab65c31b07aa5e0cb658aceae331c5ca3856fd91ca2c6c869976b2ddd59ce47787812dfa2b3a9c1c31b07aa5e0c0bf93832dc617acb8c96ef16365c6c33085050c2a1d042cb830b061e0c44b39571b8f021dfc1bd857f07e61854185830f06221454b39c9212ce52c6e47388e50f76434c94e91b1163559ce48f8092a7070c6c1ea978315be4e0c5a0871504ce46c446f890502d21eec94e967318254e0e17b9785264a0fcc6398c1306f61bbc20888ed235619849c153d58c3a4f5441157198b365c4e09f81350712059aaf9c5eb2be618542cb9208ae171a3c3bb87170872195ab7ec30b2de30dec1f956ef8baa143c30956e38602580ab6fc3d506365b2c62b56db87aa5e1ab69c1692a695b2e28e92129117186c208888aad1b05ecb4655358e2a54d29a7c5e9269d155eb6585570dd246ecbc387a10bc20f441ec88f3161246fcb2a962d2e262eb22abc70d17921ba428e85852f0e0f441ec979d16161764b2a80df2c5a2ebc0e5929d0272046c0a188fb11f20574461888f07d6155c17484292dbe1caab65cbdb2e022f42b5acbb52cae05a4b1656778dd2516a06cc17701b20722b3ac1750282071a31fc0c102ee06a220dc7010ede442420d863f040e12c494392010266) (q (ReplayFast.packedGroup 6 0x1d161e5874491c7599c3ce85d311c530464f3865697231c74b7b4b1b8cca2c6a2f1c5e30a4a120c87b94690c1a4bba5c7c08b260d2df606f9118915322a43004b7ba3e22b2258dd2bf24052beeaf9874095ef13ac30a4ac98636498a55bc17b03892a16083938495071ddcaef4a2798661624614442187f610822dac849233a16d2490c6ff0e36289a48ec0d502051b7e38c84e28b8f13ac39e45c587be037c0e145bf8e221b122abc3df0bea441a258c17b08730f7cbad441b8e1a1c9a104c0eb23ad06ae23c84bc82230824bde83d5063606ac90981110ba6155c35b86b10dea237c55981690a3a43cc55a4111835610e42fb85d707aa24ec18d9213041245b41db97bd08725dac54286b70dca1ac437787af11be241c0888af715f61dbcb32841b0b1a5ba499396ad0efe24841bd838302521984a1b87e309621fe404a816e883710e4bde8209150a0f54bc38b7b0d621ebc48491650d6e2b0c2ee9337158211e438c84fd0bea4bbc27291c51592032c8668a82835706ac241841a8aaf120c2e341ab83560824bde843907aa155cbc38b7b0b7e1bd455b96e9156516fe2df93532356177c56e9711159d155e0d5820922da0edcbde84392ed60f542e285570dea1bbc55d45578b7e1e8455b8adb1586304447c41ab835611f420dc3d50636155a0d5c2092f7a10e4bb583d50dbe1c0458d876f2cca24ec54286b70d62237c3d78169120e106c4908ac30b1a4c9cb56877f06f6049c3309437238e06aa20dc6df0872082458d97bd2ed60f54bc38b7b2bce2a1435886b711be05a4380876f2cca1774b749337123a2b0431f81a70352106c09a80c50d36024a5bdcacb2dd22b7a542c3d52f0e16fc3d08adf11e6434c5424b1ba2da0edcbde8afb952e5ba454946df84125ef421c86df0dde2bde56d96e9158d1b7e1ea84392f7a082436f85bf22f62a161ea91fb235217642ef8add28f62b3a2e2ca9b0b8a2a5a36fd7bd2e924d6c8bd45c7a426146c9a987a10bb223cc2e690d3222651e22e2c6ef0b7d155e909851b2102171435b972684135b6c8b683b708725dac1ea831b0412171c909851b12762a1436f86f50aae4a745c79352950b1c0c4c0876f0cc259943bf8781286616341bd8a850616281236fc3d50b8e0c6c90982090e0618848b683b70dbe174c5b3851d16d22bec57b97212a692bee3ce972e95f34b7c300493b91ce23943dd90d327391b7e18d83d50b8e484cb6d916d076e10e42fb976b0bae4c94063893b0e2a099c8d895351212241c4859165106e22cc3de86df17262ddc18588d50b1a14748bc93c50efe1b5c3308b912b6e087c27582cd06f24e9430246dfa36224248fa82092db645b41db84392ed65ba45bf830b22f21b5c36f86610d0a208c5be46dfa2da0edc36f8b7e92772be4b748afa8b8f0824b6d916d076e10e4bb583d5063624ec37a8557253a233c909935311e6146c2ec90d322261ebc8d886bd074a05a42e394cd2f7226048758685167d24ee10496db2ed62c6c49d8b7b261643acb3183ff090e420412f826728820c2c5904b7b92762c6c8b683b707aa0c6c5b392130a3a43dc5b4493b96360824b6d916d076e10e42fb976b0ef6031cb0a80431276260410595e51182235402980550dae281499e858d217924ee49d953502d20d9249dd61500864c943ce8703160224ecba54b1b84125b6c8b683b708725dac5bd92f117ea2dac2c6898121d6198458d877ea5e31c0c063936d0ede082cb3288d5148257925bdc2092db645b41db84392ed60f5499685dd2dd205a48fd890923ea587c5b38bfd130243ac3428661162e208c5fd482981e20bd4295c829039d0826b6d84392ed60f5418d8b7b04121bbc2df852b253a233c909935311e6146c2ec85df21a6444c3d786bd074a05a45c391b12f720c2c37f92f126c62cccb8e8b3e982322cc9ac452b87aa10e410486ef0b7e5b6c18d852b24264bd49a991ab0a3623cc2ec85df21a6444c3d786bd074a05a49808b8718214c068d885d3264a2cfcbdc947b166514ae10486ef2db610e41ea831b0a56304498085d90f42484c479851b21a6444c2e394798f5e05a4bbf530187aa0824377935298231bbc2df8bf524264bd48d5858d0a3a23e46088c0111665b743bf452b8dde0f5429593012c2a118c21197272c2d14ae99283d50dde14ac4fdd17b236114ae2df91b9168108261ea831b041214ac37a929d26a6484c47985d90a36434c88987af23621af41d28169170e4d8c59e452b84125b6c21c85f72ed60f5418d852b242627ec2eb8bf90a3a060c60249fb8ba64c9461a8c73167a163418591b122f2241c36b88b30efe198436fc4fd2b6d14ae10496db2ed60f5418d852b2426147436f8c0f21ee301236fc31b07aa484c28d80c70dbe4d4c35b86b12e0d1b7e2ec9479237231ca104cb7b2db610e4bb583d50ef60c6c996965f0bba5ba499b85bf02d22fe49718c4713f627dc61686e5018e146c18588d50572068c10482050dbe1b5c36d8273026604d41a2835500661da4a46877701261aac28995b6a6ab1c649aa4b7ba2da0edc21c83d506362dec37785bf24264bd49a9851b171f23cc2ec90d322261ebc8d886bd299a0e940b48b87890617325bdd16d076e0f5418d8b7b2dd22e3c909851d03062e1aa66d36315f54db68dc8b928b7f17749a9452b8b7e2fe461a826708fa) (ReplayFast.packedGroup 6 0x23f43de83990ede181440587170c8e1db43a5972125d218042a9815501e6115c33e88a500e62e4450c480b969e4ca4456460592fa05fc38a83d90f5e24143dd87a10dd21b9435b87a521a2242c3de890922ca163449d8783240656fc1cc8111048e19843b783290e962f3493a8d4309d6085c30282c901e20bd4413880b07792f365768be918e60634288497d87321dbcb0888f911e622cc869897d0e2a1eb43d783d7179a1d4c3a8944125852f362ec87530bc2510496d8bcc92fb52144be52db8ea24b6ab08c75121ea58441cc876f2d6a5cd45eb973d15b55ad6b08929d0ede4e7cb5a5611ac221dbc94e83992e6a4344b7b8adaae6b4a748dd85e10f424344b9b85d9270e51ec55d5485a65252142ec91bb0ede04442f28bd6a90b0f7c1cc876f0ea25214a4c837b0f0659142bf94692e295cce0b4888c981f044460754858ede52144734825904a1e92b8ac11117995bb69b997b72dda2a0ab88c3cb07e55bde3a987512ded150601b803b0a81518e1ee9462adef5ccc97f8aba8c9b10ec2be43998732173e3a9944087335bdc326876f02220e640bf858d2da60f6446791ab0dee5cd21ccc11107325d2432683d90ede42148d585cf0dea2ecaa4cc3cb07d90e663b797112e9605fc326876f07320f64b8a43998ede1934a4c83d70731526628f8be70e2a0f5ca4c9212ae971dbc08895bf17ad5d261e8864d0ede1c543d789050f764a743d090d10dd20444b9acbb3155a5ddc5f4572f8ea243d21ccd28f073246a2b8ac9b323561ba437a86f717d22eccbe58aacae2304445eb5633877e0eaa95fd2bf253925762ea80c70e0a4db2326c95d02fe25f4326932907a21dbcb7b91a9120a52163dd929d022259545d9464d92fa1934b8852c3a1ea2f5a948d6e30696482a607d32917ad19364ae817f12fa17b4b2a876f12fa25740bf92c30c9a1d449488c0f253a47145be88fb0a0a10a48fa963318e5193639086e10906037caf582e3042e0c043268c72a5874ca43b796552d6a2d3694e88f32e2a59224bec76f0ea60444a208b0e92bb1dbc9618b4d0ede56fc59e895d12b61d4c0888b0f077e25f42ec948492fb1634b698b4f23ca24143dd929d21a22c7c4be8a86a5875cbcb8848d9a5862362b97c58d2da61dbc38897210f5a4b7c3008907120a13ac45987bb24061e8433086e5265222b438d972786021cf2b90c76f2b7e177c994811117ae060c5e6571182225c1e99489b2adef04444d956e58aca1692b69c6e90cce51b2456c11117d11936374864d115a1e828b3c6530e79442e2f0910b22cd5ad60888bb2ad671d44949543fa87e46dab56d1750f5d2b7656e93730e3a016c32b4c4d988e313c3328c4a988b311462655478d2e1d02142c285092d4ba62c692e8a483137c8fcc45f088545e61e6830b22f12fbe185974c97db0eec920463d8df61a5caa0924f0c7a1ce48fc879297c30a3472b4bd988d6551a5e7c48316f92c462ef91b693672ed45f081cd179e26cc2c08bc293672ed45f081cd179e177c4d98bed136f1ba48bd91b693672ed45f081cd179e177c4db89b325be180430184eb01e62c4447288f325ea2f9c5ec8bef0efe1e0c22b9617848e4fae0aa91d697b31bec2758697228d2c465da8be1039a2f3c2ef91bf21a61eb435d871523da2c449f58bd8a90715448554bb5839a2f3c5e18bb52e022f625dad483176a4a7447990d30ba2073424185e72c2e5ab48d88b10ad5b037c8e291190a02110a949c5e7252547862f0929a839b07340c18bd88b7709d48f041cd978617d4b5681cd0a0a16ecbd856ad97c256fe2ee91baa33b0c5c46d49fb8bba26e63d99205120907360e68bec8b7716ec30a49b588d213820e6c6e9039916ee2cc8bef0c1a165c2cd857f0baa2ed44da89b90dea4a7447c88b30efe19843a181cd8b760f445f681cd2bf916ee4fd8b110b762f0a87dc43509c116ee3d088f3237e16ecb078bd88b775954b5a41cd839a1c345f641cd839a1c5458841cd839a037c38483df06024ac20e6c1cd02d2037c2fa87090d7626d44dc82fd21f614145f095bf2f260b8c11183d12cfe2f642ee85bb233a5a2648287b0acff037c2fa8483222a10ec88c55bf81be17d44da89b904f209d4ad9843b2ec143ee17e80df09ca56fc370824f2f25073638489b5137217d406f830107be0b8c16e81cd03ce09e487d95b2accb037c27142cf8496079c1678228acbf23bc9c692689ba308d46e856518916554ab1ec78d0abe1da2b18d0191d8214dc807561f9f0e3e5429b8eb0ac2b147c29c560988f213f425a4b1d963a23e28efc27723bd5806317889525e94d6637e9358abcf11cc362441988f61062aefc6212ee153363b29734a91b114cb5954798e0259fa89fc79d227d51c62ee9336a1d70f2487550f58ba243d2a20c3dd2c6150ce37e96e4a7d717ccb4453718de64dc29f1c46d27c50d460f28350a73b44e4049804f09c14c061c39300a70b0fcc1859258a6830fcc39f83872f4d435e1e693408d67147c9a387a90d661ad446e889f21ad300e1858c02a6db143c25d84b727d611ecaad9470a6b3143c39f533d8a1e5942983c4fd09bd4c0612a8356a5e30c2cbd052ef82ca58f41c952a789f6184a931c43d259547c633386651741471e0bd92faa19b143c95350818eb61962614c88711665b3258dcb1b25e9300e8bc86d71805))))) (q (q (q (ReplayFast.packedGroup 6 0x23cc86987ad0b664ca4961c111178949d62c6817e99ff07dc1cc86ef0e962cf48dd8c7718264bd420888fb11f223cc45a90d30c5a1eb433087090aa64dcc62b4b6182ae03cc5b04b43916a444259ec27123c923b65858baf11da2f6a598cb3726522f424aec8f925e9217e21d84de8c5f17a42b945b38e1a1c5459743c5a36e4e34a32434fa6e626ca0fbc34f22da1d443b6839903ee0d3c94088f321a616cc59e95bf078916ce1a787530b66217ca20862e90bf0e6494088f321a647ea426c5f52dd916ce1cc81f7069e4a0447990d30dde1db43a885dd0b6623d41e2d78f078a2f722d9d78f16850d3e2e785b3069e18bc0fb83990dde1e8447990d30eda5ba48d891fb1686177c0c18b388c5f0e6437787a111e6434c3b6836fa3622c521a7c1f70b66173c3b68751069e56fcbc78bdc869f0ee42d983b306de0c040fb83990dde1e8447990d311f220dc3b6834f07be171c1bd96e907aa0c6c8fd8ae106ea17640bd8139038d0d3e1b783010e9e1d34b0393dd069e171e1ef83ea8b67173c1d983990dde0dbc3b6874f0e9a2f1c1dc8acd0dfe0c2c93a88fb11e622d443a90d32e8a2cc438d96e72c0e09b45ff847127ba0ae40f780b30c5e171c24a428586160f24adb88d509d602cc24c4265832e12d20fbc76d03ee0a142d98ae904ca4ca4bde8be484cb1db496181f704ca16ce1b7876f0bda124623c87190a1e1bf426f85d513ce5112142c1f7050a0dbc3b7895c850b1db452c8a5d03ee1d141b74265a3622d2a0fbc76d04ca19f463785d70ede1db4132836f03ee0c2c37f83991886306c38c973108e61044377861b06521d4ca208be526c62d2c7c1884d2f76455c4448c0e83ef1db41328c1b253a09943b68ae918860e6460d84110dde0dbc391861b0ea223ec45a887526fa444414281f7092211ccbc78c6e84cb09941e5836f10be1db45ff8acd2e5e30ec67f83b90b6533fe3b6875328822f1a2d9c3990dde1ea447d847306de1db42d985bd166109961cc826511f64bd242fc76f0eda1d443a7874d0e961bfc185966707e654ac1c38389179a56b491585150e765a8c355426584ca33fa248c8750d8a124424b871108ae03bc340885f09e909961b78505116a0e6488886610e820c043b6875121ea09944b48967168657ccb808b38a5ff0f5458a42858d860a12132c8b507324df488882410cc210448b286ef06de186c3b687530ea21c5487a826504c21b14238847328821c6428285ed17ba13943a083d7271d099643a86ef06524bfc361826904ca124424b81fb01de4efa97fc8b50dde186c36284730a0a4bfc570538f81960ba49c74cff8eda1d4c67f9441177133fe3b689e113c60e64377836f0e3233fc55f936587721ea447991132b494d0605988d4a5ff0f24185936517994b0e48287bb24eb4bd41cc43c5878a57748d88b42a32b1b8426a82e68b8f19842e34d4384ee567a67fc6ff06160f249a04c0f8a3e104429f4bcd8dfe56b439f48ab8ea21d2c2f5857c908717b4270480b870a204c42145598ba2184a1b7c5590eda0dbcbc38c4e8ab31db41b783d907aa2cf4598436f8ab20dbc405876d2f0e31e22acc36f10161db41ec83d50ab11816331908886df0dbc2ec87510bc7120cb02436f87324bd4439836e8ab32f749948b4286df2f3430288fb116a0e643b688f321a622ac61391110cc2479464688f9111e202c63c874b0bc61c7463386570a3a10a43d888b106de1562455c76d10165acc63c46058eda202c63c8a7d14f64a7461388ab17e25cf43028af2979b1db464283990dde1e8447990d323ca2bc44058c79179a169463385810be642fa5e6c76d1721202e3b6880b179a313cadf8c84979b1db440583990dde1d445a685d90bba17846218c5f0a3e5bb497a8c8311f646ac8fa88b106da46525a6c39916474bd4439c8f321a646da405c3990eda202c4398c4f167a2cc444fc3d92f0d21ce28f876d0732202c3a9887307a20f642f6889f08f213ecb2a8969162a259c1df914f2c664b8ca4b86d704fa061c2f084df006610ec59c489f913e2c545a68bb8913f4ca4b199733164521ce1cc876d10161d4cbc3944117e1202e30d86ef2db6313c28f83d50636237489187cb109621cc44f83b307722214a5c8af302d24e7c4058c2697831c343d94b3da6522f1a58fccff222128662ea906492fb160480c48ad821222960a7953a9017147cb43467d8ea25e3a2dec3df25210e663b6876f073231242de8beb063619f463a851f07aa484a33ec76f07321db42de8beb063631241ea92130a3a060c63045bd87321dbc3b6932916a216f463a8751236224143dd929d25fe30822dec3990ede1db49948b51077e31243a983dd075605a42de890523610e661cc876f0ea60444a208bc08c0b174c1e580c727da5cfc23181ad06aa04d492382b287331dbc3b68753073225f40bf95bf0cfa1ba43d088f321a62c443028c0f2e122e44b8a46058ede25f40bf86052b7e229459e467d8c0a25f40bf95bf07321dbc3a7880b0e2e19f494e90d1115a2cf458f8a872c26044458748ad92fa05fc33e87a10d621b941cc876f0c0a202c38b97210b1a1eb496f8601120e13ac45992030cc25c9a33ec60512fa05fcadf876f0cfa303c59e467d8cfa2296302876f0ea604445878827877e518a33ec97d02fe163447c88b30f06480c12388870a82) (q (ReplayFast.packedGroup 6 0xdce1b98bc306e64c845ce83cb2dc50dce1c18be516960f4c427831b12a62ba437f88b902d20dcc637879d0e32120cbbb93a90eb21d8c3a486e30c3618741378c7f168a320a1b9c71512160e0c5f283d30f6a1764427831b12a62ba418586ff15920ecc41d8a5d14b2178462f8719061a0fccb13873b06f60c1c281866106ea024c1b9813902ca5dcc64147498a361d225e1d36315d12e461e98ac9043e492c1644b3fa89221449424adda6c62d2a1c1c17907860e0c18e83dd07550e0e5ce8179078647245a583831906087ca07823115ba28e457483dd07763f9259ec25b07252cc612a820e87070f740bc83c3281e472452e8a5907560eb43ad83250dae09f41c14b2d864609ec1d84b23a1a646fc29085e12eda49a256ecadd173a0f44b644adda88228e457483bb0dee0f4452e8a5907b22d2c13b95eb2306092c18090d9190a5cb438685a918be17642f0948718dd28fe290905494730f748744a0f814600ca4d0c6ef235525763ce968092a7098c1dc839e91db0734020803f06b922ae27f94be909b17f483a476f8df630a23b6c479260d18b60258dd0881f103c339862c8e9b1c5c965467d8baa4a9a33ac1e304fd197625a81a109710f161e291108caf161495146558dfe51f22e7c6e1096916f6807862b1f51154e175918a8a830f74b6443998e3a110454181af09d107363a8978f03990e0e931803283ef23ec47c91f511665d3c1b392b6839b07dc08881cc86ab104494e92d5254507361c18355039a07dc1cc85cf0aa6147c2f088b125ea23e447988b321a6150432a85bd136519560fb839925ea23ec8fa86ef23560db4ba745bd839a17640fb86550b7a4b6c5844655839a17640fb92db1661154e2e7838306aa07dc1cc8b0b07be154c459865525222f6a32ad2f511e6434c33791852f2a31aa2a9c95d073115063379795230914f6b3d83c5912a4a721aac1f702220d541e281f7073207342ec87532362242448391f51166582ca208bbd1786178496d8bba86ab07dc1aa87530cad0f161aa81f70ea60e0c4138111160d0e0e1cc827123610d560fb8111039a0d541e887ab03ee0e649949291178a19bc1e5967686ab4ca41ef92912f0e2f121a5c111177d0a5638c84de839b0d2c14a81cd0732154c3b68753079651045a68b2317890d2e08881f6852b07dc1cc92f511e6434c3d686bb0aa60734377935307b204448db829523ca0f44873876d0ea61d4433e834b2c664ca40b491bd164d0d2e4d98bbd109a47b45dd42958e9e1d346208b291a862efa0ebc29901da0a4a0e6c1f7073207348db870d0cde5d9cafe8363287d07361cc8b2d0ea2154c0e6929303ee04448dd848b0e2a1d4c56e41cd839a07dc08891bb07321bbc2a9848b0ea605fc93a87a125d20f1447c935325be1804443888f116603cc2a092030f0619cc33a838306d25b5c3e78a0f104e26820e6c1f7022246ec1cc8b3d0dde154c245876d0ea6075c0bf92750f424ba41e288f926a64b7c300888711660f441ec80f30a82480c3c186730cea0e0c3e7829523662e440e6429594725cb44a941d783ee0e640eb837b052a19bca1f429583ae0d2c3a88553252607dc08891bb07322cf4377848b25ea4d4c47983d107b2434c3d688ed0e124ca4a4b8c5b167d075e3a88553252607dc08891bb09161d4c0eb88e521a646dc8d88adc83af17ac3a88553252607dc08891bb07322cf4377848b0ede1d4c3a58655078a1dfc3c186610ce619d41c18a3f052a010c20489e7115615cc0288139027e165c56e871507b246c42d48909120e0ecc45a8887106e18c40f7803906ae075c09380e10a7a024c3a38379042e197412e830f18ed0a560fb83990cea19cc33083c50bd61bbc84f862b052a3f1c1aa8ee10a6a304214ac03b0aa60e640fb8b3d23761d449498a3f070617ac2cd81d71f3600ec2a9839903ee2cf48dd8751252628fc1c185f72a1a03ac14a4adda88223b214ac7510aa64a4c0fb811123760e6459e86ef09161db43a592f526a623ec47983d107b2207486987ad0d7a0a5456e92f311d9075e2fb87c51006075c7cd4a3f947e5c6451c465583ee0e64377876f0eda1d443a5857f0ae6279c600877d18aa18b484e88af0caa434c7f783670f6131563778531182322c41b19352980307dc1cc8781205e14dc3158ecb06aa3ec25dad1bf22052d362ea933c8aa707dc3a98553180246ec5a687150f5a24143dd929d02225cbca208bae969b30040fb91bb07322cf45a68553022216f41cc876f0ea61d2c62a85e7104e2c145da84110e2e427ca268c1098ab1d4ca208b0a98032d342de81f707321d4c32b8715165b09c43d6465782225104583455383ee0e643b687510aa6195c97a88f321a647943d68715165a4ca44268bc382222f0a596c84d1659195e2a98b4d03ee0e64377867d25ea4d4c47c88f307a222cc86987ad0e121c5432b8c01164a4ca40888bba98034b7ca388589164e18043bf830101be13ac33091668caf30cc99b8c2a8aa707dc1cc876f0eda1d443a586ef167a4d4c67f85a52f1e05fc97a88f321a61eb438488f91166480c330888f2b7e49d42eb8c550aa6195c60089e7212d3156adf8c550a3a5e5a67fc1f702fe0e6497a88f321a61eb438a8b3d2b7e33fc33e8b3f23f65c1a67fc76d0ea221325a6d38f169a1d44bc78cfea71f2d340fb8bfd253a) (ReplayFast.packedGroup 6 0x1e4c3ca81631801350e3ab86210c461d3c6a18792a6ef188c313824b0459438e36886db07be438a054c03f0c4e1894054811500652b961318ae4a67b188c313824f04594cde07280cf819e4c8690b93078ffe073a90cc6d10db6596a6dacd67243236d2965d2cb1b892206440845908ae374a440c8811bcd4b6e310862529554b2e6ec86491ab94a469488dfea54f1bbcac992f4a547188c31394a4a527188c31285ef088536e66dc862b1a894a466b386491b9d3326a5a8cc89a9318ac6a452859bfe37043158d509a4f349c6984d6f9ade35ca934cce329a63462931d4d31a0d427e36d8765213d48661608d7aa41f4dc4bb19448a40b11b48f6520384b632128f6c25906e5477631086271dc135066a38c99091e35028decd21051234928d9c6d10d921cfa6cbcca11b2e123c6cd4dd18c421894a5984250baa374258fc6ef163d45e6a5b8ce2a2cf083c1a382b8a2070b0c68f422b849e08aa87cc23f048634e2878c6230c4e0c3c180822aa1cf1d5c3a78794a1b30f241f942f5848603c417a50cb8c42189c02082512432083a85fc6230c4a15a4221509fab320eba693cd271a3942763b2874f2f31425e01c8b55847e519a249c6d90d92124a25fc25516aa11b425f507586623522835c3c9041d417e18c83b7066935be66785371add41566a88d7b051632ca817cd511b220cc46714fef849e23227e3c6210c46022c04486a89f631c946bd4f758c42189c1518ee184a2083a765cd3129f234826decd4b0c5636f26e8c6d90c421b24312846309761092095c00b0255350e3ca846d24a933fe08d9504991b1d5c31086230e9e1a941278795191711b43544c8588d60dca641c0eb18ff053c0e74c7988d248ac2d74c6f88d2483a633d05f11f1317e7a98e2905163d7a62dc17f050931567cc90b50bfa4312627cf99217a17fc85a4c4382f2070a2b1c78d0ac530a636395bc8e1700f40208fcf0e16406a613c7030d0e570a60dc5dd24ea2ed4a394c11a4ea1e0a600c6a10d46024a4cec6c72a8922a645489ad18020154027899d09f613824cec8a9135a300402a804f1332138430690c5115226b40278c0100aa138430680511822269c2f08e951e3e3e649d2888d1339304602a805121ee268ca418f1e915317dc600807900aa014403e88a9134e30442929586982317dc5f848a98bba22a44cc8c0100aa013c2bf84e108f213ac27486010e3a304445348a99802015402784e10afe13ac2ee97c1115130062f689ad1802269cadf899c980317b403c807d18013046a3089b2980317bc2d34bf180fa01e42d34be58e320154027847923b92ea603c807d0b55130e38c86cd09861ce25cec45f08d2137a5c8c68d2d552d560209532904f0c744134b47968e177c2f08c6c968f31742ee8c569687014402a857c95e70c5c1bf945c94fb593c3818687278a570a47ac17b231d1f662fc8f748993025c3ec44c18992130244dc0552af11a2e37086cf168d16d666b83ea8a230f0c86542f98a2231e40c182f90a2217cc63c42f985f2319c2ef85f70b4a4ddc85f451185f217742888ba90b6a2bcc3458bf1076e226c53e45b58a222ea417c90ef11e646fc2da8b5528e246f463381690aad16d61dd86f714fa23d42da8bf08a2314445f8868b8b6a1a2a288c5112f7a2bca56ec31b11b929f63d88a7ba2fe1e92288c5110d171ec44829205189d144634581690a222fc444dd36307a62d52345c68b113616e4627468b94fa29ec37786f515b90e863898b9085f32d0c5f883d5050a1a2c5aa82f915e62d0c5f8964902d20e82345c2f915e61bdc5a18bf108fb0ee447a42f9973a4d8c5aa847d17522d0c5f896c318f2122c23986f50bda0be4bdd868991f64a7217cca7d14f6186c30e8c8b191a0be498589812cc61c74344868b026a554c8ec8481284656325ced39f184d11f65a18bf126c611f45aa4b4398b22d0a5a5c25706252d0e5aa871507b205e41ee90f12d922bcc5d486f72f152ba61dd85a895bb5a846454a5d87aa5ada35ec0b32d8116d662c83d916a90e962f085212ef216d41d289050d7a1ed252cc4792d5d254e5a1890891ff1174221487786322b9241dc1cd0f3a1b6424496be8b9b1e74b6285cc8e93147c46e41e98c461ddc220871d15061da432f941503d11aae24280db09d1126607796688927030425e438389321ad424943738c46188435542f9879a082c985898106ae4c0423383890126491c06182b2850b0a1437b8ae90dde31fc37a8c1b12a632141c18be506e62e741e682f9169611f61eb88fe86e7297452c95e4850b0e0c5f28add076e0ee45ce8ae9050a43ac41d90f916950a1663f8c4312a6321456e838317ca0c6c1d983b7173a0ee4574830b0e920dcc43b928f18de11f460d8411078a2f0c33081ef2b5a0a1223ec6ff07062f9452e8a592dce45e423e85d32bd22d2a5e1d29d112a4df256ec38317ca0f541c18be512022b748358ae895bb1c5456e49538e1a0e0c5f283d50f5e241442487bb2b222e745a28ae912a620ee52e8a592bca20ea5a2c3b92b49213e1ea918486e70e0c5f2837307722ba41db8b9d11fa297452c884f183657944a9d2f518fd213e47e929c90774a7460d4373909e2d2c41d8ae906e6321447e838317ca4a04ac88c7f21d62e72427c84f07062b245f2483b91fa46d23a4c38307aa2f921bac6e90f45))) (q (ReplayFast.packedGroup 6 0x361a0b5c04f007a02848c881051976103c3138621271201646b3806d07ee188c3249519136621a40b583d51a7d05ae036803b0c42188c0ee862b002a05ac6384be78eca1d3c3ab87630b9a32ec207805900da00ec36d86210c46358c6a68d1519f2372c6fc81dd07ee18ac324951918e221a40dd8015076205ac5f34d8b88d654ca6b7c0a1009e00f48c887630eca04e40928105033a3332678d5630275333609c806700d601b426784cb19e2372409d83f72ac532ee07880f30ec61d9465d96771ae2013c050803d2322333409c8d75032e33be0ce8124999b013c01e80a123224e9467794f91a0e33346b78d81a7761f9440081d29adf33bca7c87650e9e1d5c3b184cf0b9a013c01e80a123224e94093806d081235bc6ba84ab0c1a175a666ccef099e53e43b2874f0eae1d8c2e685f71aea32fe25585d6990308cc1228247048233346b5412b9c021f9409580b698cb11248ae4881889a4572036cdc12bda3704a958c65110201b46f3823b2546357a036cdc11902188431294e300d9327e310862729b64e24919406d9102327c11d8cbf18ca370464092db1a6636046ae85ff00d936069518c64999b1b6c31086c90c4e34e48b38a5a80db01b403482330c42189c6668c9b2466296c10783290502360264fccbf110201b4034823318ca370464092db1a66188431394dd19c2596c52d820f06520a0464f8cb11b034f0ca9c4cbf91023194a6f965a910337a46e08c8125b652b44404ca9ab161f02440cdc10c421894ac98c811b824b6c4408c652a8a3304699815706f6370496d80430c421894a59842500fa12bca738d810f8201cc700888309e23714654954d1a1e02dcac19129197e152c67f8cf29b0300dc01c80352ab63242660d2a32cd1327e6e08c810c421894a714c659b82320431086251982319464f94e31961337608487c6993f37046408cc118ca1d5c3a787971a664b6c3108625084a12bc6558ca9193e1df42ff85d50509330636d86210d92188c3138233198209141238241047635ac69d8d57041e3dd47c24cc18466188c3138d8f047208b46b24c6598ca34ccb278dc119024b6c4408cc11a6603ac01a8dc10c42279cab98dcc9983370464092db1982319469980eb006a593c44095052ae6361a660cc651a6603ac01a87570e9e1e5cb278dc1190218843128d811b16337421289e70916371c9ef87d11981362e3be82851b82188431285d5084936066328d3301661d5c3a787972c9e370464092db110254146c0877d1ba20a126c0d0751b8d3196699964f1b82320496d88810c4253746c094d918ca362c83a89e71b8d41d61238d3301d600d46e0804d27be1f4401a87c10fca1884313862529661094048848b016e23a400582810252083c83a4c659a66370464092db29ba3604a6c80eb006a1d5c3a787972c9e220402187630c4617fc6c4877d048e540caa28dc5009a4f7c3e087d10fca4f342c09587296632fc03e809119fe54242bc92cb18c94f3636886d9279a33cc0288cff09c55516a828dc0aa0734cc6e08c8125b603aca8195452a0a3712aa2c099006a188431293df0fa256f26c0cd3301d600d4b278dc119024b6c3108625084a279c24581932a06026405b87d11b024f7c6e385ff1b893606aa282471b013446122823d0486353ca6f8d8e998302dcac18099198202a4688555b9932537c64f5545848e09046c494df1a8d298e31086230cde199c531547380a251ca2c8c45509e248742c84c819b821884312955b1b825514640567781e203ac64e4cf582ae052467a4c81990234cab34c04d0096356ab31c157100d596e9519232990352ec36886c90c2e49441428739190237fab27c1572c6705546c548c98466232491954fd81e653f2b09c28502fe2de2b08c6d10db2582e0e084deaa13188c313822ca9d3379ca848dcc974f188ca748ba7277e19bc5d24b2b821e2caaaf4c32922bd56f6ab68424ab6f096c8a54ba78c462e9ca74559389161092ac8c6d10c421b2431186a523da1cfa542c147150911f6379847ca9ff05d4a7f55878c4218942128dd5091612bcac18ca8aaf31b4436c84e2aa6718843119532aa8b118ca5955338e6e4952a95c6210c4a556aa86c51d0a7d3ec66ff8fb11bb9541631089e699e337b46e4855119ed292652495050a8e152467855059b8e154467a54f980a2046c45754b9812e550c9d8d3b1016952de36c86d109c942fe22f90bea96b03acaa454ab8eae1d8c02880550af152166408284a60f1fbc983548388d2532aa3ec4690b5932063108623190151ce0899190941f06f42bc40a9809e02a247fc6230c4a23fa45bc59124ea164a457c6270c4a00f4507440f84960b54464410d813203b405a400790062104400880f0fca054401b823f066204bc0948385000e0044086810b0f8a07ec0ff87cb0de622bc20746f18de222daa32c0970169518e199812885531b6436482a9034212d49e954498a86235aa1fc46109bd508e025823b0f8150563b2874f1eea0d6c9d3533d888a47b46dd50f1851e4e2a7f7c15505e303c429582f0997703940788cba91971b4436490f111963fbc39d48cba67a1b2465288cb27bb093c642533d8eae1d3c951933d0f2532363ab874f191a1e4a9dfc6650cc60be2871d37721c548a69148378a7530dfc55853a599de044c6675189a3120dd29c7c7570e9e) (q (ReplayFast.packedGroup 6 0xb7c11690e3227e25bcb6e83c48aef26441bd83771012186c1d88111062a23b4bab896a8a6326441bb928111f222cc404861b07621e0495b87832c8a198429888dd062a15dc476898726e625d22bbc08101060e4c0e68ca68a6300fc02185330a623b6a1d8d0ef07760dfcb8b43779012264404080430106244c47c88b30d5a0e4c1bb89f712fe0dfc1dd83370f050dde4c881110d5a244c47990d311f222cc41b864b13220104021871f0c8619043a587510ea61b1c36786fb0e020ddc2bb896b12de0f6c1d88169111a5c244bb4577922623e445989910aee26fe1bf87828aef20241dd808301021ab41c9891311f226440218337905e0dfc18b945d066e14dc6c1437793fe25c4501865906fe0c5c8db82170f0617641bb857f027215242bb89e48e3f1ab448988f911662644330877f0e3e1614aff89708e3f244c47c88b3132219843c0837f122623e445989910cc21dfc2bf86ad11e6434c47d88c30c96202437b801b130e25ac4ba871f0d0a09dc1ed877713161c3439491b7288e0ba42ec955f05c645342ba81af2c511ab648988f9116626440208043010602140e69329137e4ff432186fb0cc21ab43c0877f06f615fc47687670222266c2c297b7133d26fe08889ae92274344404464b90121bdc8bd88090dee1e844c891a907a201fc0418081010a191c896880911f2192c333891314ca1c6c180811105be09dc4d749138c3a010402186610cce190432186fb039a280c4c583bb15e5192e47d91f523520f448f285d900fe020c04080850c8e44b4325842915c920264c8880912363244088899a901320241e189bf1012324499489131322020404192ad07260c541bf8d7f28ba5a7a4dfc80907665772404c991137e0ecc4048111122926fe4c8803d008226fc48a826d24b60bdc4dd82b706ea1c1438188fb132e5a744d749bf822226464c8893724b6202464882f9076626fc1ba8a0791e6434c427499199b645b44df899123d2290a4c8ca0719b645b44df932913220c5c37b87a311e646fc47c95bf050a147c46e96490d7e05a4b1c4cdb87760ee44c89329137d33661809182999b178494b4cbb88e64b22653c3cb2e45328e1bf8317066932560fc9600992713b4a354c9187822022647cf4f06663d82638c19921e52f9e3b59308973f0f344044aff82aa3b1a572c0df2b6657aa494c6ef0dee24a2504c97706fe290a4f5c6f715c9274e04b80e327624eba345c5d90d161664308468b87be1764b96912d2bd61b843458519238921be4f585dd13e120664e985dd1399205695f88ee90130bdcb3347ab80a6013c37086d505cd15361fb807310e22054215442181f25ce21cdc0f906250aa622d842084cb061c192962883fb506c9da951282e319849ea416b86fe4aca098cb77147e2dd2054c11116b1027e49d8780813b0164699406787ee027202cc06b00da03ac0728cbb00b2539c6478d8b081e32c464d84cb194e0fdc32480671926027c64a810f015210bc27394c48153132c6538551099e32ba04fc06d0996329c1fb80a9099e324465785512aca235a033c0eb00b232eca738d8b19620394647840f1936132c6538649013e013c67f8066813f01b43108623008229843158c9880cf03ac02c8cbb01ca323c2078c9b29ce362c65884cb194e192436d87650c4606ec65183b107aa26ca02cccbb01e6038403684090c42188c313874f007a4e2402c94fd0552351c02780a1081e366c6ae809f0c5637640b581311a1e019ca3981bb19b636ac199915706ce06f46c494031bad04c631386212712351c03684090db21b245048cdb29e60a0413280c880cf03cc02c8cf3197601b431386212712351c04f862b1bb20964a7e804f007a02848c880e10ec61d9409280670fde1ffc0e98131033a024c23694ba80cf03cc02c806d0c4e32ec31093891a8e027c3158dd929fa013c01e80a1232204142078d5d00ce188c312813b0a860dc4aac96111b5505ae079805900da189c65d86212712351ca7e840f1aba013c01e80a12322041420482a900ce204c3f4816b19e60dc41b58dab07ce36220b5cd9b007a05c204fc0f30c4e32ec310938900b2351ca7e840f1aba013c01e80a12322041403684090552366c033809f1b5605ac40987e906e233cc0b8d47328c6336a0b5c1dd00d254441dd81fc813f32ec1f3805901e632eca7e840f1aba01b420482a91b36189c31093891a8e1d94311874f1b120d641968b9f06ce087c6d582d715fd0276033806b19e101660728cc300b2065c02794f9007a02848c88105199a33da02ccd6f009e00f40509191020a32ec2078d8b0c4e18849c4805900ce01ac034806d0076186426784cb17ce05ac6e68cfb1aca345c6a783f728e606ec0ee8ce11b621eac40c81290fc61fa443387f90f6e204c215809f013a44d42a685e10d8a05c41cd88089033338431386212712353c19992c507d2368a0b5c627197618849c48d6f099605ac207806d0db61d943118d051a06339c686951903ba06ec324886f0762342c4d9881907ae502a0b5c0a1009e00f48c88d6f18e206ec0b54c718ec61d94092819d19ed05ae3138cbb0c424e24050804f007a464408284cf09961d943a787570ec61734207806700da102436d81c7076251cc0b58cd91ab635146dc8cf910261fa40949513066631c267cd51106660cc4638cd9907d2) (ReplayFast.packedGroup 6 0x1b1c320481b802e01fc29a8945127e2066503929c8e3f0f34189447d802e238423e4535913e005a298c7bb2ea111f600b807f162246c44a6943b03062542116c4ed2169021600b870d00fe253465d8950802f005c29a401d87761bd430d81f9010a318c87788fb103a0074362408590ca23e48774017845a1bd4042807f0e3e005c4b88949123601d61dd8376803b123414c4017810a1c7c116848b002e14c403f8949123627dc23e899a802f01d400c8017003a516238fc03d00820f3446a422d810a08b429a470b8e2e2e4229ac08514050cde1dc8900845b00f402194331385021603f8043045a02144b1833705f204448d889bb120a14c43dd898b253a43bc4ef973f12650cde03f808512c646c448287bb253a4bd4476408580fe021429a8967022224fc03f8967010200f40208043010623344888531072624e487783bb06fe23e419b93268d17073492e4535810601fc00d82290086260c93b895b12c21bbc40d86cf0dfa1bfc4a2891108225ef48d5871f127e0f448a78938810b08b48d889050f764a7429a808510361bf4930896e810b08b429a91b1120a1eec94e803d00860214a19896e810b43440424535a36224143dd929d0102010c041832921de1a2c1c9853513c25cfc49b468ba36224143dd929d21de206c37e86ff123114d648388b3007e010c1bf87830afe49d42e8963a845b01fc01e8041045a14d4345870b12a225dc52191b1022224144d287bb119a43bc48f470b810602041c9807f007a010cadf8c5b0e16259c49c837f0a0a50cc8188e45206a123c4a2470b807a010402183d923624a3c482831706361eec4b5929d21a250cc46689188a6b08b403f8963147a14d44c5468b8ef608b4041807f003608a493b881b0dca1c2c28f87a111e6434c8d88939062e1a2a385c07f12a228dc1ec91aa8d17020c03f801b045223e49a3933126d21784385868b144a5c7453b470b80fe006c510971d14e11a2e021898324ee298229ac3d9062e4a3a298c1cd24bd08b693080850dee4d9403f822d07660efc49f837787b23e7a116c1cd00fe00fc0209723219e0c5449f89a507b24a3a042c1cd007e00f40208085022208b4867891511aa26ea116c3c9077e2452042c03d00820be449b83c911a901fe116926100fe1c2c0428b9f2caa2492042c085077601fc24583770a62261c30d871f03f243bc47c88f3105e14d2298c08500fe1c2c25885312caa28b2298c70d06ee1bdc1dd85a921de23e438584b10a3e1a2c29883172e5a4cc4527468bacaa01fa042c07f0e1659544bd407f86ee01fc8dd80848c970c5c9b443998dea4aa44754085896201fc40c89b7147901fe258864b0e1a01fcafe83d518b2269203fc3990c961c8c258822d010201fc04180850bae1a2a1ccc3770c965d4447990d3109e59240b4888d0731192e385864b13be295437a93632c9224cc9b281791375192e2ec8377045a010c38d925b13060c0440d89291032147c2f0864b045a206c366925b0e165b3c492464b8d9e4d944cf831721de23e49b493310c9629824cfc70b045a27244b589ab26a2267a4e4c3db135f037c3294819a4b6010c1168983125212c41bb808100fe020c04289cd123e28c49b28411134a1c7c99489768e1720642588377007a010c38594332b7e28f2385c5f709620ddc2eb95bf103212c451e925b06021c2c48f4819aea223cc86988fb11861ba438685f7096226bc4e486610e4e13b440c91b6939317dc2588377135e175cba888f321a62c4439189d723ca276c50693051391276e03f80850bee1c8c28c85f526e642cc27689da93af12c4116808100fe020c042868b8d1614c24d7d75111f6230c374870d0bee12c4040807f010602141ef80df135e13ac395841b05d2198416e89b70a624dcc89649af88f25d4447990d3238a17648db4997831a071a4c8c4110e3d261e116898711db29944ef876b11d9261e11680431306206c37e89d692ff230c20d49758ad2169a489c1cd25c123b6020804310df1c0432248098e1a1ca229ac3170f9614d419c471fa1de225463146ad842e49da325c22d135e29941ed830117221a34171857789961d021bbc377045a020403f80410086020c04289f713061dacb238a030c86191489686e90e1a198436386cf0e06246c2bb897121de0eec47d95fb11860f448f74577a4c208b21bbc37725e90e660bc899686ef23cc8698377073247ec8db899b19b2280a1ccc9f10bb221bc2ef89e509061494879818d0732266c4ff83d523510dde1bb837b0aee176447990d30c961ebc1e883d526d6266a325c22d0e121c343888a0313fe49dc34685050e721d0436682d509c915de47990d30f621eb41e8870d2416280a298c531142a177450645318bbe1784516437791e6434c1bb891b24b6280c4278c9113350dde4799113045a0ddc4b88b4524f2266a1bbc8f9105e07e418b83bb066908b64c8880906ee08b4088899b265225c41d8d0ef077607e41bf8317163908b61bb861b1012264408883b1045a0ecc29895dd12d514c611683b3132204441bb81cd26525c8c18a853118d626ea298c809132204441bb803d00860c04a19899708222f0c14782891c6908b601f80410a620dec92b899106ee186c94088f90a6215dc46e851f0a3a23ec45a936f10120ec4088801b010625ac4c58975141209dc38d83db0602)))) (q (q (ReplayFast.packedGroup 6 0xedc3a289849113147cb4a888910ea00d401d86f526f5257e4fe87bf146a147cb4a888711f24342432c039007618c23dfc8650f7e24b468189d88f7f21943df892c90cb1a24537803b00da00e445089b3076e26149538a5f13021a5c0888a748f7f0ee41dd89b3130a4ca48e0895e8d131efc4ec89fd253a23e444388fb10ea1efc4ec8689146a00d401d80370a7e0e0c28d84ed21ea29323dfc6e90e4627dc4d987bf1b8224b45bd83b710ca26125bdc03b00da1c8c4fb89b30f7e28d43ce86e91b8224b49b0895f16f60dd26e0c03500720ee46e449f793ee23ecba849f79186207445a84790dd200ec03680390c62297c38089f712be1c3c6e0892d26361ba439584eb13fa372c9f68a349b97147cb4a92d52ea1370601a803926391a26374803500761a223dfca6f0dd237043df8dca9b831ba401a803b1b822764344c473092e21d43444dcb94de1ba401a80391592257c9b1892d1b93098c14c881d11f646d26e2c4730f4e463424b4dc1921e00e401d83b7077226144968cdb254e297a432c90f19b6297c377803b007218c443288f9146a174c8dc975114dd340e48783bb0772261468189b2821b03b411b9221021936e6a79833310261fa40404017802e4e3a6d9c01729fd36c600b947298df005c6374dab802e56626ccc017213d31e600b8c789803005c600483b802e20ea44dc0171135144600b85109b13005c9814afb802e2bea6c3c0172cfd1d0e00b87429b07005c9c24d7f802e4e726b7c01726a9300e00b8c028e8b005c3a24d63802e57ca6a7c0172bc5351600b94869a2f005ca3f4d15802e4662687c01723c5343600b96189a07005cb754cff802e590267cc017290133de00b964a8a17005c2854cf3802e466a678c0172c35339e00b922a99c3005cacd4cdb802e579266cc017240132a600b920c994f005c96b4c91802e4452057c017015d31ae00b95008313005c0c44c65802e50d2611c0172721306e00b928697b3005c94f4bcf802e49625cfc01725112e4600b927c96c3005c9234b1d802e487a579c0171fd129de00b920894e3005c8d6447f802e11fa532c01723211a9e00b86a694c3005c8a04a55802e44e2019c0170065024e00b8092949f1c548854a438062556251ec28d051238b251bc4470a9928c6723828b1f7528b61ec92fe944f57fca2588e483ef1bbc97a81f72355289609f81ca9443005c23491f6942b17dc60d4a0d88aa2d82504c7752c79281e2f4940092ef01344bb463d8c7a4f12095c0eb025521de1db88768c5b00e4316434b82fe0d2a501c70d2cbd27fe2ee972a923357b448c465f8bea197a4fbc79f23bd27c617f9684915711e445549e58e4246524f0c5df25d502060a3808093bf0424a6749db888e557206ec48501b90f4e22f83d288430b5421049d78be62f3a4e6c5271b65106637e841893930734a1b4359839a0d621afc1cd06bd0d6e0e6835a8ee307343b848e38e02238a4e1c6fd26d926ee1e791fc935752cc8a149a5a4ea289a4cfc03b2a45266e611806c932f0fec9e3498b8bba4b8a4c3d5f70bfa5a6a040c1070251001624795b50fa202dc002800f010125ee00b82a52712028cb2c81972bc525de0798c6492eb123c48a46b7828e041c2a8893329a90e7e3dd8849063250bc35b839e92e30bdc2e3496f8d8e1b34271496b8e961d442bc496782ae05543c1496380aa0144292912491d723aca28911092435d448bf8b108c7b005c38d91330ee61a34490949d1f16073431e496182be117c4ba44dd83ba07f226bc4dd09ad0d760e6835c92b7485445b4957839a457a4a8c6fd24ee188c2ca926d28ea0b3c23c948a8d231a44935494d851a04324a4c017224d251600b8bd8927f1544aa44939806a32a249bc15101d6001c8a8477d9c8a396c3be8e5492671f7c43680cd001e10aa20bc3f7088e105a494c253069a51dca024925889e00ec07981550f81247e01a80e30f71246e0b18137039a501423285ab2aaa1e1cac083ff067d24660b184650b5e169c3c687870f1e55d419f94050a4e5602355c0eb01e6394a32fc0170e421ddc220865f16fa1aac11391ad250e05042be40bb851e02ea48ac0eb2a990e8e2278457211d0a4e01b80351c19075e1da8263063207e437988fb11f223cc45a881d105e444c631829303ae417c19c83a308a6090c0a88cdc922305340a5903691db00e49bf48d5839a0c841af48cda4ea316c2c08bd29037053409d40dd84f20374058468b802e024c90682590f25196600b8101015e48343c9453d8df61a5cae14535802e0144924447d81d203421e9c569025a00bc22143a1a55258e2042c6fd0e2e14343478738810700d40759526810300ec247844f258d01fe37084b88087066480d404187a64d9a01fd0051c7a0a3c7d4403d84ce0e8200dc333066238fa00cc3311d81005e29a8017003201fcbde893e802f006400b807f008614d44a4893f12220c6c1ea928f2e7e254200cc3c3007e00f40bc81a2802f14d400b870d2bfa206c01f80410d16020c1e8801700fe251494e88f321a623ec461847d12ae206c374870d010200648db85d9003602140a18996803701fc00d87750b32185427587272e3a19844b087910cc61dac4ad408380fe24e400b894512924a7447c88b300360104021808312ce14f44ad822906fe22f4aff964512c219844a687770cb2) (q (ReplayFast.packedGroup 6 0x6ae0d58518a55b1b2c36e84baa5530544a068384a54f039c734445b80aa116c0494ecf85163b3a94fc0e701da380a94bc02701914a36b7f87fea5134c840665287aa5a048a93ec14f020e54ea440c04d110149e607d91e8a4d7046c0a1526188b253ba162c2c5019d497e07f8518924b1f94492525d8dfa5822381c703194b1dac8844653994a0c043294cdd829e4eec66e87e90012218c209522d829e48b292dc15f0b4d496602480370f72495e3f794490b4d492622f856902be16b2923c04d23ad287e2a58a1e9bfb377c69a85fd1bf948ae227956692c313ac91585f712c206ec27052438d921b6425c522b9f3617e47ca52218f72487e90b95429fc307341a287688533192414c4fd9854a59627eacfd91faa091411b8fe09fab3f647ea823b20013f6611c824704863f6290acfe3046e400a906c1e122b13eae19783331f55425e0aa9096a417057c44d5209848e5ac2900c1b30ae50b5616a8857849608a23f5d697072e1fac42b83bc9baf4cac0194a158a3e2852009d2390a6e002c0098dd6946342d472b848f213500162278004807f00fc9468a30a3fb1ae4bba51f78e1626ca8f7cbd92c0547a6231851892cf259c8eb4b3b8b422cea8f1c04f27a602848efc47f080e00ca8b4c0fd169509b613686210e061b8a2dcc5b922d246d28e3d11321a60c6c1ea945ea37323cc8d6d11316894696386910ea33b0f3455c510f84c60ee48874839907246c2637c04f18dd38b61fb885b10c24f942164b2b821e115459592751c59466e123803702a24f7a297c15302ae056475443ff8bae14bc202819d07fe12e28ccc6372b46547a8cac05508c256da8c8c0fb009e05944a2518d8bfe5af23ebc8710fad461e08394c4948f0234523513f805a009c13f512da27e1b8a86fc7212cc92cee2d18bd9294d2b6e390912c864f00a41934abb87aa2b6a201c4031576110a567cacf21be2b6259acb350bc22cea567c5dd0bbe2b3a8c1c5ff1e7d45fe18d8b569aff58846bf516781f2024a8a7cecd1d7e0dac750514d9ece40e42ff9034a28718dca27514181f20fc289fc1eb04fe0c9e0138326a2730f441f847458bd21d1289ac053049e024a896c0df2561449e12c8312a24b15fcb6a5115842a513c1c7879883cb07941094a8786322a1a885cadf18e6483c5ed50e38a42147c56050df8bc22b42867c1b507dd42c6283850101252e0e85885dd0bbe2e0a858cb8d0bc22e1284fd3fb216d41d612381550cff19fc1c25021851e3b3e315849095df022c048831295db3cbc79f8aeb8e4a3d32571c5fd0bf642c256dc3d915012b4e1ea83d916192b1e015803104fd2aee0178031064d2ab6048808d0b4d1f0e31584530f852a1e18b8b5c8923124454383dd15592a1e563849107a20c6c9478adb07be2a1c8d889050f764a7455d91c70a36484a54dc3b722d918c67db902106623b3a248c4910c622ab48b683b3076e2a6c1c583ec92570c7c1074631925618c456d492b958e124428f898b23765c0457185d915a6166430a84fb213e2aea248c49115c624ac56d95bf158d24ae5778111155a18c6495907489232bbc0888aad125612443188ada89232bbc56391bb2e0217645698491157622348e081692c5a2a1a248c4fb09224d3c30a8aed15d615fcb69509f958e22348e0816923ce2a1a847c38b293120ee243883aa0eb17cc6a247138cc64dc20c3c325030e0eaa327c7130c9d16d62da80c8a0bf0f340d1504f811e4ad281bcf17091e386a7f4ce17091e3b7a7cfc25504b60d727c2c5090606035c4b7873e9ec32a5c1dc8b5c9e9f0f2c8804b538e221c345a94ec788ce0ffc2114eb587aa0f6457a4e4d86b20c7c1144e3f820e533a716c14d0b26490c40d4e0d81de55326f3c5dd0f590e7e1db839e8d7703cc3c1877f12ce4be235cc6bb0d725da26ebd54f091e4fe26e8c6210ed61da26e5c5dd0f6137260b195509b8b043c2a4813a9b83038cb4d95ee91fb09441ac46bf91fa228c2ee851f0b6e1aec35f87b5233a2412681c7730d0e1dac3c948fd921623f42ee937499f30f7c1f64beb97d62d949b88ab096f71c443da4a7588e651bc94e4a6f8a1252fa52fd0df2a85293605280c8946b11ac28c4a1d88f6101a4fec7010f3e1b8c8c3827d28f200ca4fbc035007200ec01b8eb91c1e12bc75a49d992f20edc4d449858d2e1ce24afcfd31f8619247d0492d8d2e2602487ce1b1caa152c728433980760ce482748a181fa0c4a3a3c5ed27661d1c30a47bf822e590a3a3c50112911d163b585990eea1e443ca869d0d3e0e443a292bd14a91d162cc95bb276614d2361c5d50c251a2637d85e90a0a468c937869928aa29da318c3dd19f114fe3c783f2892f0e2cb884339806a00ec01b8e4d03363b6214cc03500761d143df89d90dea0a646e28a34853327f424187bf13b21bd43a2868914de1c6401a8039007600dc3d488fb11f222d443a881d110e20bc3188383092e14fca868a5f09d61b0c3a38a1d05320ce42f7892d130a137caa9930a8f7f1a2453784fd0f7e28d445086f727da24b2450c9fd0d1229bc38c803b00da1efc51a913f04be1d1401a8039006e1ea447d88f911e620744439113053214fca86892d0e8e287445090f32cfa26ca3dfc9fd0e8a147cb4a88872d3d1d163448a6f0e32243c01d806d0f7e28d44fe895f125a22244ec91a51366) (ReplayFast.packedGroup 6 0xf2c1f8915f2c860464a7184cb038215f2a71d4bf019e0f2c8af85f503890d0e8af855f039a0d0c6fb8768a9bb507c1a187bea9b317d42708569038953563b5869f0f254b9e97395530af952fe06781a4a977070c2b281c8819f033c0da83f0a9631d2cb7953b59dd24ed482049b58bea04fc2b489b50b5d0d2e1a5828494bf395c7738e9514be3c7a067c195019d52be81f8f1f06d63fea067c3f10362033a52fca5f11ad033e7028f99019e406a178c1cf05e21ffc12192171c8a57bc73e54a7a00e3c041b49002a90f3c045428ec09d973f6c780836b200518d631a8ecaa9034914a3fc5f509c10e9e3cf83a69d9331fc0e781551d9151e622691d6a8ef235c9fec7ef0ffe31fa05cc0b905d657ba162c097058942568509095201d3bf61b483671df94dfe9bf93fd039d51d673693ad1c514f9e23c965309bd3ece7d98806a76b0cc47e850b7a16e4f9c80e51758dc207b45384e77a76a3a52610c0e501e239da60ecc1d184120268c291751011490631286230db21b44920547382aa05247824e2185120a347104c2584a23092a37c14f1d9150b6386942d0e551b9e37386ed09213096495821498433094610540b87160fca9ccd3990f120f2c3df5399a732502cb21802f084551ae22291d6a8c711b4481545f81d602daa2ed0a1091e396a94fc23f04723e82702d29f1c09516623292e72dc259ac3b59264819f033c78f5455829e0524750545188a611348485449829e0554766544788d212da544c9b3153a4d9c544543799b20d7aa1ac5d50b4950be0b285a6a83703940758e08a81b0c7c6a7892aa51706541f64fa7846e4a2a754c3a328ce3aa47d3540b8ed61c04ae18117280a1e4aa01c19b07dd42563929094a803079c11453fd8ffe200490b8e01272e245470453fb9c1e44dc57693af27f3073c911d1531229440e911901e973f1d3c3b28763173d32de8818cb6a327464c092529f81e24a7a9fac14902aa3c1a9f6cf231e021c9478b52239fb619248094e759cea488a815c37106d640aa9efcf0f1dfe0d9c78353cd87160d629e5c793022e0cfa9e3c5d7271d4ed69d68e56a76303f434553af9c7a396c3928e52a74b3b0477587251dbd4e7677b8f6706d63d52067c1491cae033c74a5399839a0d243c953918486475a9c7d0b520361c9486345bd8b7a407a9c2c4690a314dfe73280cf1c3d4dd607c868a8d2b1a540495137a26e3d7a1a0c34125b14dbe24184790bad4db60e2804f01b604943b495a90dc5028e05180c880ff1b3c03f536b8b86175a9b4d365033a490a789c0491e254d9636486d9096912f636486d9097924ae495835a9baf525c0c38dd6925724ac1ab41258eca1d8c092532b84de1a9a971ccd906b540466918ce906d6347a754c3a31d52519a800c091011a16aa7d9c44908ae40427d1c15f24d53b2e7658fb31f46090480052b582ca0e4a8aac09127e9211e95a86e9108e1e9a845c25922cd3ee6a58957885771b2436d82ba9d3b0a7415586e29d371b2436d82b8983b19bc3338c1c855f3a7474d429f855e0a7a7d6c3b715613b1601b8eab829e475a754c453089a422a752c14f02aa3b12647cc8f1d4a3aa41968eaa9da331fc8aa93ba9d6f3adc7d68ed106623ee2851c3cd16c20faa75bcfad065e0cb475b50238fa2560a7d6cfad1d8a0ccc8115093806e00ec01a8e129c4b555c9e5932a9c1f38947074fa7a146111c8494e9ba5c63a6c0a58ea89d973ecc7d34e398e46188c3528eca9c4b03c471c4e0f9c7203d40768e249aef00dc01c80351c1d34e603682b3193a35b46bb90211a714a6622f92989f5f3ebc11f82471f9946e62488b9717be46e48774fdf86d20dc47ef45cf8d9e173a9b0c09b251104960928a64a4cb18949324d1b81e601240a4957d1a354d5627284e10902110a1d1c0f303a2200c40287c512ee0e8a993c03b01e64c9a77dc0491df539d60788e74a447488c73a52a7a60e531274ec14f1d39488e07a92a69f67091411e82430c6a3eca806d1512446550a067c09722a2033c40082eb295d247e04b80350f8a247c3e882eb01694026804900d088e4042804c453089a40229a7c0e10a3238e27d3c6351f4d07960f282132657189c3b44635846618d47ea4fa7847e091c7d35327889e519a990c28909214aa611f833125514b1e0c08032923f4b1c48f4efb809a012c77d4faf9f5e090481e4f5180a6092c0494c8f991e0cbc1988f50a63b152498dc54b203a480626c9012a13f3d3c3ad933495c72b8c84f4579a40215e2985c0ef01c63a3a984c03729c94c0e123926095ff14bc57f52ff81de03cc71452b5a56a0a1297cc7ab2b714bae04b95f6a56f03cc95b52e382a2053c0a38ef0991303cc80b46718cf219c43348c88a5c3394ca328e8ea5b753d405a80971d11459e0279166a5af3cbc71e8975201d4b56a9680c8a597014c04952c7a42e57ba962d21f21721134852521f88ae112485751199cf24eb471e4f5b84a2095c1ab47e3a43e1f8a734c1cd071a1e5a71cce6901d603cc71c4e699c4603bc7ad4e0794e24462702ce051cce038c7114e039c0e39a407780e91c0539a671280e31cd1381e07580f301ca381a6e0c1491b813a760aa81491d394af602780f701254ade0728e8e9ceb4e649ca8e74a56b199cba0528788c64a1a702c0eb01ca3812959c70d2d5a106a943c0ff250d))) (q (ReplayFast.packedGroup 6 0x2184aa646718ffe1fbc46b813b24e2043c70543a78032033c0cf81a1074e0f3e0c185d6874f1e3c157859f0a86122c1e783a7055e11b407d9135273a3b2c078914f039e1ffc40087ef1c02235c777954d1c350f3e70783cf0526073c3ff88010fde38043388ea124e2385a338c8d71dde383470d43cf9c1e3c5c7c892231e7d0d4692280ce85273ac47148f29225a3bda033cf8b079e0d8200cc06705261c8c2fa8469019e3a5ca658b8f0a32128c84985af02be05940a2808d26e613ac1d9857f0a8606644da84cb01be0d44a2894b12d3219c442383cb079a08bc10a8efb2f6600621d3ce0522324dfca3a4351a03e3c8c7ce8eeb01e251da149c35100ce033c0d0829300a2157c2b5856502be067c92496f50b5e02449d29137029e06645768109275e026470785d70b625ca49fd909502de20ec24787fd072642e481a919b21490d4606781a106a2019c92480cf0aca067c85b848b0a86322489b4351819e0684149c0cf0332383c91240cd91ae24cc3fa40678b3e167406780670ad2033419d819f0e4644dc74b848b09460a4c7bf8e291f3a3e347c38e6d1c5a408a149d13718de08cc7bf82931c523ac47ce8f5f1f1a3e1c0768e2d04921f440a88f67017a094c62f42c5809a1f04039885310e20d42124c04d146d0336391859d019e1f7c74b80670ad2067c2a18249270a038407d82c501990cee63885d6819b0e9c19d8e3d2026403c0668e78874f396c85790a1019a3a6219dd09328a2091419d83a7029e385c76d8e5d019b276c04b941101990e9e02b87c522521ee43ee8867019a276c744433b80ae3b747288e8d029e247a162c5690aca1b4c2af87752dc21dac6e8879306760b141d3945893a739449d68e8c84931c8c2ce80cf0fbe3a5c0cf84a32126122c03385690b3e09247608e3d2026403c804814f01d6013488c8c6f04661532124c19f0946424c2b4859f0492396c77590af2142053c02684472f6608cc17682ef18de274c74c48619c02200464142498952128c652819f09160664124435187ee4f942174249a12615a4124814f28923a8c6728e171db63b74504891507ee0d443e88ebb10c25232124c2450ad25144078859f248e0026a288f3d1ca2424448a89390fa2012c004805710c23fcc637948d04923f0a3efc0670aca42dc2b480cf033e16742a18e1d03424b149d2814f006e383c6448e1f0fbe405c80985fd009a0744a3387ff0cd255ba70fd0b9215e51742fe841f03a20fd4bcd87fe8fbf4b143ef4e1da16e122c0d08c89a58a4e940a78037275e383c64487df202e17f47d94c89a17242bc2fe95288fbf091439292472149019e0678199019e067c2cf859d0a86019c77b8723226e3a5c6448e231e4a3a9c46b87f10fea38043ef886d1c3a38149a784a309963d5c4ed8f589c3b5534245938501f64e5c7334c899e5238a407682931c523ac47ce88d7028e09143f887f524b2220470084531f1a5534b288f8680cf1c8c2ce80cf19123a5c2a18e1f01c203ac0788e050a32386c70e84cb0946043c71b80671c69387e067819f0e4616746448e971c3d49c63ff88010fde38049db813a991348940788c889c3f150c9388e1b2446387a938d2710a86488c0a481cf0ffe1fbc46b8ea2a4e3033c777945527f2122c922d0f30bad489689b854315da4fb4911c149021e4a9a8ccc5fd298d44b646b92252a993ee608794c49f0b49142704ec9a4464542735c761225903be07281d0800b03bc002498781e6261a48dd5ed123513260a784c8941b17fc5064d879b0e43ca57fc14f15fd2a1e1948a8694df1c645374dc582ae3712632c71b1f0918f6029863c92e30f344b84c039f7252da518c2552331273611a95c48edb1c643b644818902273232cc4690cb107a62fa81e8927303ac49c44c981d613222bec3cd18050d0e70f828b1e5505ce7b392711d61039e6328023292900667d494870032400a067c0cf02ca039c0c88173033615f4aed85af08d211941a1457d81ce033c0c883490b3a1e3c010938f07c6252407d94ba868712dc9e340e7819e059407395db0b5e11a49c740e7819e039c027859d0f1e252407d938e81cf033c073819505890ce60e59637023600ca162c3e32975039e1628e05210a395c7738f992036039c74a42c587c6033a073c14f0589033e1a1819b0672039c06785431f323b9c7a4938f1462512408495db039e057c3ff97251e3d0ce62be80e706861c8c1d9846923a6132c2d7814520363e6481f909b21560ce40788243088e491a2bec0cf136a039e2cf859d0686039c2be80f707e206ec9c79135295d15f606794d901cf033c3ba859d06861c8c92f84ad0bea039c02780a109960fc40dd857d024a1d7c60d951703ce52ba073c7230b3a0d0c2fa91d301fe167c06783b3038a01442b4809304663b2419c8e6b01cd3b266108ec90ffe485c7a493971d2939ae02680471d15039e7578f651cd63d747c18f8902a2039c51b49b58bea26d40e250159dbe376c81a8fc5000e31fa518c0f101e640521a1cdf52732033c0b994e31f32383c9e394bf02c6576c3ba846d068651cca6e92e718aa07444008e011cae3d24518954ca9bb058caed87750ab637dca6e4f13809a3c4a9ccd4e3297e058c25b92ad08ca52cc2d78775273153763c494dc8da71b4c36e84e8a9cb13fc04954e3a97e11a40b185af0eea) (q (ReplayFast.packedGroup 6 0x52ba2dfcb2f2e8e2b2a14bc2970be25a2c343429780120ecc14b916d17b50a5e2fa801d07ca167c2ce8009076658dc5b085dd052e1dac976935b28521ea4a3088f2852f58dc2cf87750b3a0d9c14b8f848ac71bf4b81439994de1b34497434188761db219dc59f0e3217d4497873b0e7e1a8c6008c6f00a207120ebcbb5114d039e3778490803b0f0c1e683cb003a039c3a095470cc21e3c4c483f107a20cec0eb8b79158a2efc9078c3c83af0f0c1e683cb07661a2c1a081d723390d0637b82630dba2c7c43b8b9686771d044c4878f07e20f441d987a511e6434c3d885d9067631520ebcb1f0921039e1e183cd0012039c2b183c3079a00240eb8acb2f7a2f120ebc00907860ecc8b683b3176e1a1c5ed85dd0731039e00e83c3079a00242b183c30b3a00241d987a511e6434cba980e722da26f45ed89492272372a073c0c5123900761e183cd0796167c1d9857f09d6039c32e871923e60cec28486872a825b840eb834116f22b145fb8bbf187a30fc131871100390d0634583411532124456c83190c364a043a488f886831bdc13191b511f623e443a83410ffa31a463d84730c3a16fa3fec991082256745c6434196da305c60683190c361d220ebc34121361ff44f78bf5186a2b0c5de8b7713da300486e81d7218d1ff61a0916d2db22eba36ecc17235a472a345cbb116be2aac4c88bde8d0f0cec87b465d89d60f0c1e683cb00120ecc2bf833b21ee19743438c6d17363104573831921de23e46f987488d0f0d04bde8ade8cbb2f6c1a08be281cf2624ba984eb078600241d9857f01ce19741a083d517c50d0641283408cbb0f545ed43418bba1802073c3b300120f2c1e683c301ce1a1c1f1838f0682158e5f197bd15cd0d062cf8c6f076636dc32e87012b860d042b18a09039519769ad865c8d0f1dd43c983f10ed60f449ad865d17c62e6c573826310ed19763d188f321a646a49b98af081cf0f341e5859f0f121a2c32e9143289e1c0423c80e68cbb1a2c3c783c3079a0f2c2cf877500120ecc1f883d10dba1974a6a8687285243dc1e884ff23b2281452b8a410e2227ea32ec6610cb91b763c4886f07a2198400483b30cbb43dc32e468b8f1e1e2433083c3079a0f2c2cf87750b3a00241d984a90946174c1f883d10cba5354a4a802329c9197632e935b0f4e23cc8698dcb22162e4a32ecbe317362b9c9078c7c803301b42048dbb1a623764658957719f5002600c80090e460fa46a18f750796577c5d3902f033e37d22b2ce531bb63e4476f9035126e3f121b3c04f26e90b1623c865c8013002436e83cd00320fa41f283cb058a4f4c19d8723084217d4b3a9643034a06bca5742c589160f34391801908420fa41f29141009e0f0c1e585f501be59d45778a470626590c84585af04a21dd434594d5058a3154569836720f63df486a921f2892201a162c48b033206844fb81c70ad24b1416292ff019e4b14a248565100d1b76004801907ca5202302c5252e510b167fa82c5047642e22b2d449039e17f47748803208242b48cd90c8897f31541a5436795a624c48dc42c5a14a3e44752804d0d56475a14bc7750b3e1962124c6e9052d0026162800904920664391801907ca06540b18367085f0f34b178a4686cf150c2174249858a092400c83e906cd10be2678a5e86cf11a40808f51295d0b1600482490e46006423493f3032a122c0d78e7684930664004c00900320f94bb2400987860f2c00c815f00a211a45ec8b6100120f941d9915f02be014451082510ad615a4a4d80af08d204047a8872327e611e417481a5095a474c1244297a3121caa124c6410dce02cc2b485650abe52ecb3a84d123c639ac0f6825f04920a5c55d84910c0a2a22124c81d11f60dd2004c01907ca5d9400c846907ca0fa4080815f1ea20024067cf671efa0d9c7aa40098e46006423493f309160fa41f28e970946067c2b4815f00a202bc0808f51144208cc84980cf28920024a28804d23ae03ac7258e4506ce38ca067c56902be11a474b84a32126512472d90af214203ac1244019819e00641628199013a150c68c8d33244633f2162c019085e3ec4067872308d23a5c036803b2bda1b4436c85430aca42fc0cf9425091635ec6ff8d3319c6373c0788c8128a2053c162442f819e066439180cf0032188c4fc846d1f8e44d431086d1097e4f8c0cf81a11b22359c6a88d1919c6415426e43a78eae1b4436c87630db61d74364874f2432067c0d083cd078617d48f5936d028229921a8cf0105270da48034019819e066400c40b98d961b7425c4019819e06840679245003202e4aed816508da0d44a65829286a300646ca80b9819e0684067819901710bc607d938481730d4424587fd28ea1ff41d38569019e067c2b280190f1e167c23680b885db0fdc223842e817338142458051108e128ca24911901720bbc17682f08173424c02b81cf23ae2004700891f088e3a2405c8e4e908f51242458103108e274c89a809310c209544fb944900ae381480a89b58892475a3fec019074e06ec3fe491f9e7a5534728486184864852423d0171e5e40748cc8e3c8ffb1e3c1f843a7819e06641d347dfa422461a05cc7ff1002485c70080b88ce317f40e8429389160abc2a186711ebe38a407682928ce319c47808e3d1e5e03ac911467181e21f7c33881ce8fbf03c47508eef1c36) (ReplayFast.packedGroup 6 0xf5cbc38b4693a730ac2f08c328b8b0ca47cb90bb02ae074c2e288030ef60e2c420897120760e1411c823f1ff24f147e549a58a8e112c2c9491182f615ec83290c50ffb1fb41db8b828b8b316c4d28a3f185515ee266857b034e528c2e287fd038227b4569879f1ccd1ff62bd81a729461ff426681c307ba24444e98e3b1ca1274e82e8f6f02ae274a488c57b034e528c0e183dd0b8a06a43fe84cd12220fcc07e89d31ca204d41a587991802449a4e9cf6f1d02039471b481b87aa2aaa2bdc5f3036606dc3fe81790372274c266881b15a605dc0ba818f07da0fbc17480fd19ee0c04245857b0696376c4a48e51088a41747b7966320ad15ee0b484eb172e316c2bd481ba09241f47bc8f0d1d0a39440ab81d301ca0ca440092890fca025c0408e49031e3b523fec4cd26c61ff40d381a9223e528c569834b13da206c1c5940b054a510c99a49ed899e070426c90771e6e41f478690710a962caa40dc4cd26c61ff40d394a30386206c1f389111841206e2f984cd26c61ff40d394a30bb2447c0d480c70696398c061881b1cea27b45379195271e3174b9d8c6c94df06a406381a7294613344888e3714de2a2271bcf331d024d847b74a6f876e38dc5c29701171927b673489ed1f1e3e4c77a8a6f1655206e8e984c710351ff60bc81b9036606dc569907d1ef23c34742815703a6039494487ff0016025c3f78e492a2a063c06390710ffa3b5429b978093a7395c78f8f991d2a506c4e94e6993da3c9a733d441030e1d6c3b3833f07d9398e38c8bf72c4d397e0888bb09bb70e2c7a78ddb2819394672883bb246d39465af83b9153138ee1c5834a9647316c5df83b9158915ee6198c2b2bc23104591870d0af538de5df83b716f138d61528c249c5b03940838e23865e22926cac14d1b2937de00091d6934b269461d481b93da206a6cac1591de134560aa81491e05274e04b89d298d3039419788ac899b133463494a3034d308674a8f4913aa3e624f6cd151841257e85e8f1f0a9642aa40dcf271f263bd45378f891f06043c4ed84e71035133626689f6928b3d1c85d8f1d1c3e42a232ec03b23ad133663484cd0386133c62744cd989e0f7c1e885d918d206a426384cd13da031c27e84f9128a0f9c523865c928b13e427e81a9018e12b425380ff09d6069c1f98161172e25148a58a6104a6196c832864112bd308661081cf0ffe485c3f78e2325124e5c0058f411e76545477649ed899a131c0e08c69035227b46fb8e271b2a4fca713c735061626424f6cc690352131c0e089ed1b2a497a4f6cc69034e0fcc0b081a901fe25142668dad13da3e62711ce631d22397c7458e1f821e545270ec5030a12452a705ca47026d38160ae926a9bdb291c9354c6998d227da6edd10126021d6c7344c69989e06dc0d984c7217a42ac2258c68819b152c0664dd98292073a6e6c2750e420b8a6cac44518d134560ab81491e3133eead8935e98d33e6485e8e951e3e42ac0ab80e5039e152c4998804972f13fc27c894884db1c841364aaf955e0eec5b1495f92be2e5c634495fa852257c8814b978dce4acc5cb8c4492bf50a467d828912bd19761f683d102020ba427580af1ea22f6432d865d16a631a448488c323a9197632e942899f750a45658b9723c932c60729288994b05649814c8981fe028a63dc14b1de531c692f81ac98d32d4c3d94c1795de4fca606c27707b6481a0f5c67504fe07ac1ac4af98b1a2be2100c20106b12d661dc83bb16b1039e37b80e697ef140c284894916a21e625cbc90b0f7a24143dd87a1221a4e1a5a8c73707e52bc683e90770bfe3de256ccb0f02222d42544cbd517621fb45f18bbf0e1a465a537cef51f12152c7c94911a8e6244477a4a65ad520d6252bd05d1ede17fc82b4a4b8ea21d643c84a3798021e4225ec9e709792826289850d0125078e0f18a0584a24d223e1c2410f8527de7cc90bd0bf643124fac79d239d27b69e990bd1e923a544f5c15713ab03949b049d382924a224c8c0ff149924d637f91ae92630f8468a492f8d9a1b5439f491fa90a577a43bc111175d1d363bb874c90df04445f1486187ba071a423c6d10d92564439c48258bba147c8fe452ba15a43243248ffc85eb055429582f48ffb3b547bc95371e1912f63b693d309791b7673082c31dfd1a1e224844f211912f638c84e88927124c7ae80ed1c4d124e07880eb1c750e9e0b196f4867711b4234874086071194a23429780da114c2238dcc83cb27d4525841113a9062636c8189231d00760f285f50b3a00743b186c90b3e1dd45a186871b660cea12ec5c312c507960f2801d0db217bc30241e5803a1dd4004825d0c421d8c3ae874f079a0f2c9bc81e51aa109761e6801d04ba0fa46a1425d803a188c00483b328521c4412e8935233e290212ec5f5003a1d8c3ba86210eba1d3c1e581e5001209742eb8d4b1bda17749c08c7284bb00746d9859d29661b4431186270b3e22ac2ab8093129208c41d3825d097a124c0cd8303232500761e185f5052e00742cf859d0d0d1a2e027805509c11a1e1f2963714ed0a5e0048297003a167c2ce8be307964b7452b83b3079a2f645738b4907ae27aa32ed0ab28563fea181c0510abe15a40a091de852f0f0c14b42fd85fa0c0c0494321863e0c8413f8d6e852f0a5c00e859f0b3a0fa41f2831114ee3d440288c510332)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x188c3a787911362362c93792b8993b3454036418b8eae1d3c3ca8cd30316064c30b418b9ae2334c2fb838b0eae1d3c3c894df02c2374c311862722be04dc04e814d020a52947cb8d731a3e076464e87ff07ce1fbc0e1908b031633ac676823506e234fa676cd5b2a2a357a675cceb046a33b26b9c06d00761f04a338e011a523404ab58c969ae3334c0ce86169a7717aca514d1f9a3a08d468f4d079aa208d46b34c9d80da00ec0ec9467100234dc7008c9d1ae225d46834d0b9a4a055c6ce4cd38bee34ec68540139ba61dec0368d9d1b3632840098cd29ad748e466f4d3b8c2e065c3bd85f700da49a46f44d2b80da367466994d31a1133d673a877b00da00ec8ae9467112e34ac6649234999f01b469b8d7324c6333a674cce921f208f469d414d99ea053265ecd6b2c6634aa023c04d008e32f26e9c06d089e11446e94e75a9e253da6d7c77b00da37846ea8cdf002632b265bc06d007639d465b8cb929e2519a685c06d1bd211443bd806d1bd237746718013196533260368409199133563bd806d1b5e3354a698d0a9f5734746928c97204234c26b5c15902ae348a674d0f91ad50536695814d19d13e5e025804919d9351e6ae82351a8d34de11e82371a6d3e4e03e80770a313e3e2d284cc9f134a1482a84909f031b443648f810e753e1603e807b06e53e0e0588db09f03480c39f4f7f8e364ac27bcce4b1f7a0a2c8034f71925e1b7a7b7d07b0bfe420a7b1c30f14113d2e9ef83691e9535be0a581551ded08a60e6875b282d079e36781e7045130866108f4484e700a400f802704e635ba6e3cfed20563c3a6cac08f01220e4a68ac44708a2371a63dcd951a2a31ec7b14f6da58e375a7b5d4530f052c865db83d716413d7643782f8910308ec4404f59847e091c7e94f57806e00ec76d4f4fa0863bac1988fd29e970dc47f14f4985ca29543cc4f47abbe40bc5d34b01a83631747144a8b95162c0265bccb71a410b2e38a82ca9e830f545834b8f971e2e5a79ec5990f3508c600e879a845308c41144f3b8d9e493279bc71918521cfa348c61113ee0d2a118c69104613c16225845121213bf67ef8efd1e0935166a2815528dd35167b281511d5d06260c485bb1b0d2cf60b08b3c930b3db46a28984856301541fd8c9085430a8415886e28c9b00cc60d864c941f283c2b94f3380da337c68994d31bc1159e2b39266966f2cdc5ca4ead88aa113c7c04aff8ebe15ca297caff0a5e3ab26cac1571b293c9e547811115413ab67b1815102aa3ab2761c45509e248747934a978b3e167404946959532177454b46938d261a52759cfab1d660cb47614b4f8bfe2caa545cb4f07622a2a793c4550b2535162fd85f91ed52cde0888b5c930b41642ff8f7083bf228c0ef48db8a42176c9a347cf88921f3a45dc6fb13091a7656a8b372e8e2f4220ec76b0d3a107241ac3dd1a8906362f9818c86f3087c1ec87110c3a0c5c79388db117620d42a88378966746c45994f278e2a0f6418b93312f3d3c96ad38798831b063468b4c3b822230ea55fc111157d10de38e84370d265aaa78ec1cb24d6072278ccc910d4d3c261e48b612815340e68189b29e070574a0b4c75822231d277dd1c1160d302e0888c0a984f082c613461f839a4d0c30f940b0b462d82779d43311e21db2778c71d2c993bb63ad87949dd30f741e0c30b07820fba244c907120a5c143a444878912121c3d580329a8b0634a448d449d974184785854920cd3a9e06f8ea5935e5e32751c66110713a469b18b0c9d17070c26781c6896b1b5425a4e8587be58ba740c3dd265d39de05994d09cd31e1c1f84e67829e1f0a731c4c91c8d38160e48e05039538ee36888ff09d138de38c868b0daa2e743a146d58d9a1b5439c4e2b839a0d6c713c75b0f250b7639290ae8447088c16e4e118ea21d643c944c389861b7a6edc037261a277a62ed41b01c639b2615c06d0812490a488c9111855006e708801b1c5530ce5e38589177530ae5f9858d18152f865f0858d0b022e2a5f0cb750b122e025cbcbe1172d30868c18f2897c32b8c0a94b9795c63e5251ac0ed048628d234cc69b0d32024a59ac09901363822591cba3172a2e044758b7295133ca42fd8f4a946b0a3489e894c941b13f438c953f27e127b68328be12035274e08087371469054e7cd85f91f2104a60a98128928b3f6415280292ba924462c4858117fd1ff63978e268b8b1e74241932b126915ee07e8e9d149913366fa84cd0af617140d394a310c117160bc84cd899a24442e281a70ffa41747b78f3303a61ffc3f78dc529463c223fec911099a15ec2e287fd128a1fb44e983b918b62b3c544936313d9251648889448ffb5ae43fe45c58af6171483149458af65ae22e2c5c51222069c2bd84cd1ca20ca4591877b07163e5c85d903b02ae074c3ff88030fde21041c28239048e528c7fc90c3229225122e2ca0d099a15ec48896b90b892836488857b1f2e13340d381d30ffe1fbc85d915f038a071c4a283d1099642ccbc38a0c94df0c2ca05491182f605a453789110fda2b3c13183b9236a23cc88990da922315ec83384cd14de2444194857b16461dec1c58f97217640ec0e98157100621041c28239048e08fc7fc90c31f96452489992d31f152a261c5909f0f320fcc09a86a114ed29be488817b0af613342e293630696398c4f6c7ed166a) (q (ReplayFast.packedGroup 6 0x95c009878f02ca0d1c036803b08121b64364825d291e226c6608297168e31c423484ab254614d455c9233173f02745cf91d698e3004c146825702ca01b420486d90d92523c44d878f0da21ce486f8312968f0a3412e93a7068e031c15d434980da18846d38dff196640846a8425d8692004c146825702ca2d1c23481010c1a50bc96a825c968f0d2414683470d92004c3c786d10e724a8c1f38a5b168e09745f88cc2968f0a341f3801302ca1d5c3a785990b42181c1b38e0494b71b4436d93d305ce45a21a4c28d00261e3c3688655069228f6234860d27e50d263ab828d068e4e9c15d81970eca1d3c3b183490bae17cc2e647259b4e338c1998d50851b0d1c1f9838b068e004c3c7828d14b61c92207cd331362338a146c34707e60d1c36d86c9051a103c25582b900261e3c646440f851a0d1c03684090eca103c51e936906b528f6207828d1856004c3c78a3d018e33b251ec34700da10243b2936906bd103e1a383f3051a01b42049369068e296c009878f1f6246cc1468c2b0c4217542e980c1018a065c1f78a3d071e2a5c2078a68947b2fc409281bf168e37ea392c6db0d920ad403684090c42367c6ba8df11a9636f4990453f8eca18841ac8ce91a72457c1798a3d0e4a00621d7c06d00760eba12ec5d7068e330c12e81a2851b004c3ab86d10d921d3c146853f0e761e4ca6f8c71191611a492f865c98e30a343ab874f0a7e1e4c009806d0076188c31285f70b3247e414b8cc12546536c699805928ce0524a518cfc851b0d1c36480130da2322c234853f0e760a34638828d00261d5c3a7853f0f2605943648c8b068e1b6436d85990c16069c0d68c89056a38ec1298c6e851b14fc00987570e9e1e4c64584690d921b4439d83470db6183492f8cac85130a241468c989987189c31285d71922068a645c53f0eae1d3c3c986c9068e1b6c6458cad85723236676865c9917004c29f87570e9e1e4c1a38c8b0716296a645c6c90db60ad49e98c028a7f0d1c29f801298d70274036803b28ce2e7e0a78149198d2cc6036803b1a96337c7338df093f3537c32e4347868e37d24d8c06d007601640a79466868f067c1a3401d8b3200723aec06d08121d5c3b1875d0c42189c3a7906b1c490ebe4d891d6868f0d1c3ab874f0f26004c1d7860d003a2cc40d0819908d2183403684090db21d8c4fc84cf2e5250cc2eb4b318c1a18843118aad19150ebe1d787570e9e0d1c3c949b1829e055466843af868e004c4d88199075d26c636886210d92188ca0a82550e7e322a1d7c34700260ebc3118625136200748fc8a0f808e24924fcc7570eba169c5f8815f173d24960368d331bba35446718d191b2208fc492951293630ebc009846d0eae1d3c2d1860706ce06840368d331bba37ec6618cb3089e123c87043af868e004c23686d10d921cfc67489f9075e22be00e85a6875f0d1c64680130c4618942cc91f92cd206841d7434783320d1a32ec6db0d920adc03684090c423e22207c06d247a35421a3c013068e1834234801d285d0d1e009878f068e188c3128349003a47e466081a1254648cc1d7c06d007634cc6ee8ce31a3232cc0a7922a8693004c2cc86072481004e00990e6817719740364047808e103cb3440138026058466980ba8317347469391bd092102ee05d8df4821b044c3ab876300a2528c5c884cb141d02ee00980bb033a537c0cf87570c42188c3a787911362362c12d92b9254604146bd818b1ace34dc70e804b00da00ec0288055029a32748eb8d01192e388408641e5871639420c5c06d007636746848d0b194234f46b68d5908a20a2c025810c8177004ca6f8161031601b420486210c46189c312834903220454b368329294a0ebc9b294bd031e079401980951baa352c6568d9f1ac2123c05d43af8026064c1a4c013115e0ebca5e81a90692457c0a6806d1a5a37546898cad091e531a55cc2bb00da18847d543af80da102436c86c9115e12e400994df031652b459882bb075e34a468e8c971a4a123c1478ab8875f22bc00994df16620aec36d8765075e52b46e9818b00da00ec02c838b254639446ac8d0b1a7a012c11a94669663067c00948af802606746fa434780da10243ab87630eba18843a78253068e3892009cdf5002634ca179c06d0c42328469e8ecf1b45004e31087570e9e1e440098d8b00b20bcc0cb8e7500da00ec36d86c90c4e066415c8b311af64a8c6b38d3718d6012ca6188ff193a475a179cdf500260bcc0d188af1b164942457c4ab01fe1b6c1c58a5b071e0e4436482b513624b52179c38b14b64a8c0098e7503161d5c31086230e9e06841f183e90f2226c495c87231312359c0258d7b1a6e0414036803b0eae1d8c3b2874f0bae17349498c9d1b6a0bca082c0591a4203b464b4013831601b42048dd300264d94a5e8ccf1b5e01b431081e50ef622bc0828d6b1bc1333e009877b1e65004e0c58ccf002634bc9b581971855004e1c5806d08121b6431086c90332065c25c801329f607946d58e50999f062c3bd86db0eca333c1c583e907ce0ebca568cd51a562b4c17b8e5099db01b420486c90c4e094c9a44ccf99d646cc6e9877b0eae1d3c3c894ad04b627e47e393352546295452d8cc1199e33d2675c0591a5203d46904cd3871659b250dc06d0c42272c4f484111435062e3ab874f0f2a062c3ab86210d92) (ReplayFast.packedGroup 6 0x5c002801300da102436d86c90c4e05440ce82b90176532c048846d2692197205dc15101760fca086c4cf172102ee002801702a2067427b828d020a1884a6f818b1a7234442638cc1193a064c0ce80bb021a0532146ca490d921b4439e86db05721884a6f8d39051a0a2436486d10e7a52b47d88ae6856b480c5a8418b8db61b2415a806d081218840c54151833e005a092c1511bb502fe3b286210c4e2c8c10940178a7e0fcc1b9853f002e0014009834919da3a6c05f81972dca04921a4c6c90db60ad41a486c90da21cec31a8fb108d23a5a31ac01305f21d941af86210c4650a439291f11bfd14fe1b98005002e0684009865d262e1d721b9c0050026005c236931706e5103e73a806d007601648eb40178da21b24207801709ef004c31186210d4a3e0436886c916a21cfa00bc6d10d92005c207c73b159d005e00986d10c421b2431186a50e7e131c0d081050026188c31086a51cea1b44364873f190a095411993dd0e4601b401d8c9d2cd235ec82a916e800b001427b8017081e362c30685f70db21b6c3118627033a064c29f8cbd07da231412e8d330c6a23fc2658f83298518d664e8047180514fe6c5853e89ef067c00bc005081e362c36491a3002d103e009840f09ee3e041f9819f081d13de00986210c461a940ce819f13f20fca207c0050d9249bc00b401983420fca00bc60d159d001600b8c2b0da20014009806d0c421b243118019240a1ce46ff8ddd1966266c2478b828033005c368800500261b6c31086c90c464ffc3528019057232341f940198026188c31086a50c4e0f2c1e682130cb9005e0ce80050d92068436880130eca18843138017271248141af87391e8e001436886c90342005c310862727121d941af8013240a1ce46d380fd00da102499e85f704ae0f9c0b2889b008e175400c90d72546296a00ccd510da21b2439c80131192338c19989b1174e34c200bc0050d92068436886070bee004c03684090c42188c31393ff0d4a36ec1f985d5032e005c9e994a5193e32e42074017817e049485f94e0800b17546e985f7002601b43108623151600140cf8193002e13dc29f80191a52325c55c8d011a62123c8ee8099183a0a04897401989ee016400c453fa9be0aea27bc01323da118402386230c421b44352962723ba232c39186151ba617dc69d809d029a35cc68f805900da10246b984f703b2350440082351c02326c68289751ab902c66e9806d0812365c68584f6803332f46e985f70c2a02c49bb825d1f2e35ca00bc005033e36640c98a8b0baa17dc0098621173e313400b8c971a4a340471c8d21146a348a00bccbd0db61b2415c8ceb1ba607644008e01002e0064a668fd51ae6012c64d8d55129a341200cccbd0d921b4439e86db057233ac6e9801300da102431086270e9e457c10986350032299c6b98ba70a7e0edc48b4c4d973e1884a6f8d391a221b24368873d19d617dc30a8fb11a76299e6e980130c42053400c8d731336299a002ca8b000a31166d981a2959f004c036840922f22b3caef4b9f80261b4431086c90c461cfc3524005951617dc00986d10d922e7c7ba83cb07d2307c73a8dd3002601b431086232b221a9423087231196011c6228d29192e332468f8004988b01b4204805909ee350484b8d84983f1ce47a34b9f9516188431383cb079a084c00986d10c421b24311873f0d4a1972567c0130c42188c6228ace951717542e881a1033a065c5454b2399da0d6a545c6210c46189c30a85d915164e2459193d3173e0fb44628cb912492e7e2fb93d30c42189c9c48e751ba64a8c65c806d007634cc6838b9e96471d94310862727120d7c07e80130da2188c05f9627060a04943528c1f199653045d38b22983f004c6ca8534980701b401d8b9f80b2519a545c61507de2e7c9e987650026188c31086d10d921cfc3528a4919da0d7c7d882f91ba617dc31396032c7e2a2c4648cb6973f02fc0df8124851b30ac009806d081218843118d97051a368c5c1cc1d183d13de5c18d1f03b2201443f84f71a8d2e0e036803b00e6519c44184f71a512b3e00986210c463132058c6d90db636c40de80b09493004c36886210d92188c39f86a51f62530417c4a0f9492286a1a3c3471b410ed65c18acf076a1fb21a3c06d0c4237e465790211a990a360368d3d0c56368a12ec25d048e08ec6ab425d9b1e08e46b2401780da366c65089751a11004e14687570e9e09743c98d8b002e004c0278c02802f0a343ab874f04ba1e4c009846d1a860d1c50780171be9283e3b2835b06b2058c8654017851a1d5c3a7825d0f26362c6a186c9002601b420486d9141e523c25c8017284e057c06081970249283e14693a7173e1d5c3a7825d0f26362c00986230c4e1894635859f02c6175c8fc8c91141d31ae14687570e9e09743c9801308da29dc6a14b9f851a1d5c3a7825d0f26004c2368d430b4629da12ec25d1be92d1e306924484bb097400983470f1e2cc6a6f819d05770aec1a4425d87161b24009828d04ae1e3c0b2806d0076102436c93a704ba2cc4a479365113611a49518cc1052e14d49198b9f1a652cc612e828d068e33dc12e828d274e0d1c00982570f1e05943bd82bb01fa226c6608297168e11a49518535246634cc04e8c6b27e61c8c5984c6b8bee31aa5a3c013068e0974601804f1b66069a12ec28d274e))) (q (ReplayFast.packedGroup 6 0x17841db8b890e8a2e82393cb1317d24c549ea8d028db31da42ea92c317fa2f1417c84730dea0f542808bc5165e1d9413393430796312ca0582e91041197636c85010cba1ba43b485ed0c2a13ac38697012ea223ec47988c321a61c9c330884f2ea223cc86988f923622c2458a937303b1197637485ed0e8e18543cc84eb0cc21974ba846d98baa1b64280c3df0bda4eccb24962f0c2a06642808cf92c060bec29a46d98ed21b643b18bff0f8704445d54763adb63bea36cc6e90ed21b643b187bf8bda1d7430a46d988e61da42f687470c2a20cc3cc84eb0a021efcbdb96db0db11efe33087bf0e8a495499c83f08f7f1ba436c83d525651b6636c8bba8ed31e7c0bc83c328820f7488f91e707da0fbc3ad8767064a45a419f81a28ecb2cbc5bf936717891d8e5d58b6700822c5a368c47308221b423aec3cb0716427ca058799026a02ba3abc3d925551d3e79283f28e7330ec5de47258a0a370a1a7c6610cce0d3a38fd4b51c791bc628f86b925551b8e55f8aa28db74b0c17c46d98b664b22368c8eb0de2176457b46c997562ee42c28bac8d4b0c2c86c469598ea2f5a32ec97f11f509ce1f383e9075100160028272845300141144567800a159a150c005054118d60028f028af700142bd45c5800a1712313c0051fc116ee00285ba8c4b00143fe4623800a3a72310c0051321186600289f48b9b001449a4321800a0c822a6c0051cd514fe00293ca89ef0014a0b429f800a0a7a26bc0051499130e00287be898300144fe449f800a127a259c00509ad11be00284c0883700144ae40ad800a02b2207c0052c0d0ffe002959e814b001405242d9800a0b62090c00502410ebe0029516867f001419f4373800a55d21aec00529150d26002949e868f0014a104339800a12ca19bc005283d045e002811685e7001437142bb800a1da215bc6e908350ad61c3838919cd0a5e1ea91b116150a3610982f885131b3c36b873884bb120cb3c4243a92e3db2118c111176d084e0888bda83cf079c58941d983b25e1a0f3d1c1176d076642788bd1365062e17483d107d505463a98eec82673cf4118411989861382086ca0d0e81041616781e681c702cc62e40bf81c652e200bc091002d02c63069482813b47348db409580761532045c11907fd01b60ab895a80cf0ce40e4405980721f0a023c2431fdd005e045871e80271bdc19b40059bea001400b801300f201f42d780052956004c7c2805500a601443118de919fa4a4450f8dce802f001402a805100261d5c3b185d5002e2d0c5d48a0e802f175400980051f0a0154028807d0c42181c30488472956005c50d94e914c6266c5364017a956004c7c2805500a218843118a2314d229cc9df94e8800b005c0238059000a004c03694831b16004c04a806704ae387204ac013013a247a036c047033a0432033d4c1013a0a1202cc059008e005c002801300da00ec20487570ec61b6c3b286210d92189c312874f020a067c0c982b90b9a0434a4180bf00ce537c9a482131f160fac65e8233065204cc2eb80331722122c04a84cb052e59a43e081bb01621f147008803016e40440ec85fb1955019e36d86c90572004c310818b1a720d1c17982890922019c142817f158904363b2874f0ec6005c3ab8047032617340028c2b0bad02fe023819f09ed02c6036803b1bf236349308de480cf01b4a8385fb1a9101660ce804780ce02c400b8047017e043405f806d007634cc6718dff196601640a7845305764e9c8ee832905024f0ca1192a31acd0436a0a82ba8163011c7ba80b100ce0a3205fc0130da21b646c5943f23d902c61f48046813b37ec69985fb1bd1019e3b2874f0ec6005c3ab81970b9a001465f8005002e011c0d0809d0c42189c9c480670da21b2439c409d8c42189c9c480670c42189c9c4835c80cf1d941af8013240a362c69787252c25011e00b80050da21b240238067013a1cec1ae80bf1d3603fc2559385159d027600986210c460ad43524067813a0684082806d007618846998dff19c619742298c8100ce359c0258eaa813b001400b804700261b643b18765240632147cf82552e52068436d86c9056e37ec81790550d29011e36886c90e7e004c48f8dfb1bba17f46994017802e02c40a88047033a067c0c98d8b05764e9c4e4810c808f054400b80b10692362c313862307da231412e84c7052e011c0df809c8693054400b941503420a3630c8d331b22354467189371965054600b80b11b160fa4598801701620fa40a68d8b098e0a5c0238c451b161884313938906ba232c919840f1a6502c60a88d99002e00140368409051a02c41a4819d03264da41b993a723ba04d44e48b610bae2e44009806d081217bc26c85a508dd0dce002801702a236641468349033a02c415d43498162505484e8348813b02741d790108163004c36887650c42188c90286a523da52b43919627119611841b991dd008e06741ac8e5101610dce0098765282a0d6c6659612851b05446cc8017000a0a3459886d10d921ce4310862706ba4e24622435d9bfe004c03684090eca1884311928506be1c946df428d80264814a56834a8163349402c80b082a3066400b8f75033e001400986d10eca1b240a8835d051a307a1a4c0130da21b2460f428d80264814a568c5b13e624920a8c3e9002d05360808469195102ee23694ca802f) (q (ReplayFast.packedGroup 6 0x4f4c73c40158baa14e478085f71afa153c0d781bb1e5e401c38f8ec1006e053c08488450766068471e80eb01325324a63923103a2542c37c83290ffe1fe40b6839d06320fc41bd815d106207d40f98015009a012c8098fdb2aa65024b1885991cd21e3427b401583a22004a338015088a10341fa841f201d211629c8f010a9e1f7e0dd83ee8e3f14e4780854f037618260cf83ee8a9f14e478080511cf2153c79786090e3e405c30682048e3f067471e85391e02457c0cf809b0e3e181c80e898702aa02fc4ad90028e3f13ac71e85391e0201442fb90190082055c8c68741298e231c01f46099cf2153c79780e50bee3b040a7957a8a9f14e4780819912b914e680d8539202e183480c8609203a15247af85f70fbe064c0ce871f1e5d14e629c901b033a38f429c8f5f01e6052480d85f703a21ffc40087ef1c022114aa780b7201e122caa99013123e407449f854e923f406c0c986071e5e387c80c4845a03602642a7c1931e5d14e67af80f3203605242fb8d791d82041c2a78e3d03a2542c3ff8801242e1fbc3f294c50102147418b87cb110a550c73c804f040a15fc29c844f1089153e76081071ebe03cc80d85f71af2247c80c8607203a26444b992310ffe552449f950b242e153c809831708be1f2c44285391a3608cc1be900302ca4af44bf49919322406a48fcf5f09d6406c2fb857f0c2a247c4c8c1971e5d247e07989730ffe552490b854b123e404a4bfd3971cf1247e26c891f1cf11f7e0e987df1d8125760d883ee92b70d3401f49538996404a4a6cc7f126f495c3ff493591fe3ea2499c0f301ca405c6378e788543573c150421180620842496c1650c0e1e3caed48c78916123c9d1900e8b9b112490043fd898e404a150c55f057508ae253846307fa129c23184271afa03fc2538463125a1734137829f1f520a84802840f1b5a0a0431488c70d3608ac7ed89cd101a485c49991d9257a014473c8f011b723b040c78f5f1e5e03949cb49339afa03fc2538463125a35f414f8fa9054240146d6828112663b046dc8f0102ba2d42499cd7d054236b40b08b50925b135c37d95d6924b1bfc002491fa72a4e5a464c19b07e521a698592e126164b6a351c2390476410a1e3ce591c5217ec72a417d864a05f41e346878e3a469c17991a12801167e30382048abb1cdc30b455b8bd21664be24529946628ec4f7895316f5149e866852723a21a8c5f280c515e5149e8e886970baa270a1b3c3f306020c3c18888c881eb157c2ae85270a5214942ad875f0b3a1dd42cf83670b32150c26f86e108f226ac2eb90b5203642ac84d8f1f1e261a1c07a89db007621a44388e01123e08cc039814702963b9c81f838d2c85247e2cf801d0b3a4af44f694f51cad245e03581d091ff44cc0f091612d5523aebc18490919739cc1b58e6091932bcc102874f1639231610286108f7f092c3df48a3850a222e0bf803c8d5b3d841dd83b71551183e102860e89330fb41f983d124e50d2e47c888711f621d445a851f0dea10449be9111181e56749bd85390482115c24c403d86962ca401e8bbf236224143dd81790a82447c5bc90ef15890d2e01e8c59177d00f654d8b79007a3104386884f221e241456287bb069643ac356434b807a310442789050f762ca41a586ada5ea30f21a5c03d1882213c48491f50e1a0e541a5910f158a2a6c5bc8981184e1984aec403d8d5a2a6c5bc83cb28161ab41ea82e906020c2c5948ac50e2a0ee45a2924b00791ab61ca834a807b00f48bb86ad187d217e3918768908f2efc28f8bd49077149441d918e9043010430747fd8ffa20845b4817907ba0f0c87491c9156a2c6437b8074904315043fecbad18160f54bde978722da2ad460483b70dfe0c2c5b4926d125a301c4d08c0482e30c7c0b847bfa78a3932352c38b0d491e1636b86cf0baa51144f385ed25411d960e6877507164cd43c9859f18011d8e07489328ebb165c2cd8a7685c33cec170475788da1b545ce474782be01742d5829508da1b523a2c71909c91d0e38096cc8e4f06d41f646f18e8255541f9440387e61e3c9f643a5852e100c3b442978806010430385d50ba20a5c2cc83a50e1a1bc4b6d8bab177632ec5de46f1af0e0f541ec8b0b0b675c0458443a58b4616641ef87431e390a5e2d185a10b3215fc14b8c39178a30bc5fe931306360f542f083a5252a05a44519649121616cc3da42978e8e4c4c3788bb717a217846668297076647bc58946f186360f54bde9123076e1d5c44586f10bc21c9c3a24757957a3c245b8474797b6315cbde8a5d15be0edc7848b928e87168459d80d312911c9e7848ad48807100c34682050c1a16842d187428e4b1c649aa4403840a181c2d185a10b32183453b87430f121e3c3c283f3125e1654b8883c308060a52280ca7110be00ca14bc7150ead0816392804083cf2d6455283b7152505c6102835880830a5c0f385d10ed2175460986f518722f6c146831b2f7a2b7c1e6945b168201045c9935107164d0c62b879918ee14740b8429783ce1da42e885012ea223cc86982972f0d1b661eb91848da305e443083c307ba447c74096d08cbb528c1ad41e78baa197436c85010ed21b4417c811103cd1b4628f87690da22c845db831b22460edc3df8b708da3147c3b485ed0e8e18543cc875d0cc21b4439383d50e8b147c18d86f12246) (ReplayFast.packedGroup 6 0x48241b5901f22923f6a2e6c15d1e0216f47608f5f01e6052402480431cf2006400a81b7038217347979007246225cc1b495490652201480183710a864ad49e0911d02ca3f6c80f889b11da24d22decf5f01e605747808149008639e400a8d7d0b7a40740db81c1200e0da4801891903a22004700940325ad16f60218e790b7a3cbc0c890ce8b7b058c7af815d1e02052400a85bd1c7a52d4a638543091e372480745bd82ba3c040218e791ebe006407b92bd11361194809900f0aa254c42738fb882bb010c73c81bb02ba3b04304901a8a9f151c036415d808639e40de901d1ebe05742a785bd203217ec0e945bd9ebe00640af89328a9f057463f8f5e82bb3d7c0a78127008639e40de901d035e3cbc00a880110061f9491393bb02ba4064b1885fb24ea406c4d290132aa6122c25794c71c7905760218e79035e3cbc7af87e5277638040de901d003200540af8c6f202e17f40bf828502ba00742d3846525ae0e760d0901a82bb010c3ef8e788087057479780431ebe0574797854f03623c040a481b9203a0e7407280152036064c0cb8ec11c7a041c04b8987202e11a42de8165129916f68028f5f01ca388c801454f82ba3cbc02183ee8a734c1c46b439d82ba3cbc7af901b032e38f404b901902ae32c20aecf5f02ba3c041a8c14913a905761a88f5f1afa044c0ae815702aa406480195cf073a5e221a8cec11ebe0c1e0a789d4855b22bc2d7415985020ab4a768e3c821b112c036408d9232400a044c5490bf22caa00cc0192ede043200cc08d1d82043400c901902b2022479781b1037206d47af8f01203a39e42a485fb01ca025691d9186811b02247978193203500660448f2f021a006471e81952de1006600c810d011a15a4780814b003202342b480891e5e3d7c18381b5201a39e2046c015155902267af8089091604340aa808d1d9238f2046c095021a0dec1a88f011192023404880151d8216bc5568543003a153c5424351812a006400a856915590256044848b021a08cc80c81591ebe0d4471e809520350d467648f5e812b122c25584af033a405c80796311d8203cc8058cdc811300640868f5f02aa025471e8351203a14e426590170bfa531c24780888a733d7c04c8cb11cf10d461a880951c7a3d7c00c8233099606f480b8f010b9a55da1a8cf5f021a055473c815d93aa3d7a04acf5f021a0dec04a901b033a05740d08ec1200a0cbc45694a701ca070473c4095821a3d7c04a8f0102ba406a04ad01d1ebe05a400c82330272071426590170bfa346c044d553201d00667af9013009a04341198155003238f401a80eb011226d480b4089812201ec044808d046604348098095003238f40758035009a005428c8351203e1a6429c844b088e4064b70900e8a7303ac01a93ea86a304340aa804d046651e20aec155034206748028ec1065e22b4072815d1cf20a040dd87eb200d006680d810d06f60062183c35102190886026803b088e519a04ad01b1ebe025471e80350916404c026810d046605540758221202e128c807844712723cbc0c98eab1d81088607580352026013422489390c663cbc90b95712a8617f44188e78812b122c809810d095612bc80b900f1ebe0554079804d089e00ec11987b910ce267c0468091002a55fcab8809512f9043604680890122400c530825304b63f6c80f8f5f04420434183868320261f5c245901b095e403c2de85388faf405c12d810d04a63ea40448091011a29847ed901b0466065c79787d7029e067476047d781e600e402587c10f72203c90b95f91cf24f4c0ce81a105023b04a7990048d07400c12d8221021a094c7d48039011202440468a611fb6012c7af8307202e03cc1198683002a519c2fe85ff203a40642b0942e8d0705240ab814f1e0240647608113025914e61fb92cd2a310c1e80182210456024400a8f5f060e3a5c80d43fd831e3cba183c25304b616f4807810d1f5200e40448091011a29847ed804b203e08cc00a872313121c6418380a302ba4f4c7978e79272e1f7442d886b0f8a5464341814902ae404c3bd8f0124924062115c01523a61c64115410da03e005422b8453089a405c807901323a60fec0864221a0063d7c1298fa900720224048808d14c23f6c025825b203e38f411085390fae40740e08e79102e115c22683fd202d205e075823324411f5e8018f5f1c7a03ac1298fa900720224048808d14c23f6c025825b203e08cc46390190fae114c226900f20260fec00a825b04a6023404885af0f1a56023ebc2332006096c0448091011a29847ed804b04a63ea401c8f5f1c7a03ac11091d70a733d7c037814902ae053c78090191d8206c40898f2f294604b42a190132206205c3eb843084433d7c71e80eb04a63ea401c8089012202345308fdb03ba012c12d901f046600546be9007044239e44228f01037a06bc80e8f2f118e406429c891f029e3b0448c85bd102e1f4440895e92a2114e622b844d0a71247e0758fdb0096475a463c15708b217eca334845811202440468a611fb60dc48034831836e407240bce3d29da00fc0cf901a844303ac7ed804b203e025c163951d0fba205c11083710c8e440c78083d32032055cbbd471f93b6404a37cc7750f2a4354172454f865e401229cc953202d10362b5839d8abe0cfa0f9c0e52af5005680d80151ebd057607580e51c7a)))) (q (q (ReplayFast.packedGroup 6 0x2dcc2be8d0f03fd083e0c28b65041e0a141988b0307ae1c54132433186622dcc0c28b65264a5ef45504331830a2d94107828507aa27fa107cb812e022e2c2f5867d16e62e040c28b652e022e2c2fb898f13262654446929d02d223cc1a5964921a62e8c58186d90d120be20c2c3c302f206144ca81a707ba0fb41f78d9519ae314a0c2c1850baa2dccaee91c1160506160c28c59160506164ca83c3041e2e5428881851a2e2dcc2ec86f507b24d4a107c2850e2a083c132c9fb170107762ef81dc841f0f0caee918083ff2c0cba38aa0825f05ec09781dda1e62e2a097c6f502f617dc2a185df0be62e1c2d28be10a364a747a18de326a65a9c47c40dd9ede3df2052c0a501b904ae06f85f507c20994a4b82430876381a071c3bf063a4f3205ec45f0c0e4f5a03bc113081a050a00fc01f06e23a0a00fce6d0766015474680531ce60144730802300f6052400f80771ce2083471882810c5204ac704941b004239740d680bd1d120fdc097823b046e4fdc74c80150916123c74780e313a61834749412f80aa3a347448447050201447308149066239f403c807d00ae23a4a03848f0a6e3a3c749839d0c1a1c0c2d740bd80aa3a340298e7300ae18dc74c823b089a23a424580bc8257007c03b8e7100f6008c10680531ce6031c1528015046e03c409580511cc2052402a8e8d00ae00dc05e8e89088e475a05ec02500fa107a03bc01f00a239840a480551d1a014c739807900f600e411a80771d1202f40108e5d1b720af414087e9250e25dc74740bd80a639cc00f80511cc238241478db9025501de0298e73046a00e40288e61029201547468057088e01dc704941b051e1f046dc8e011cba3a54a7681931cc901de03b8e5d003e008203bc0531ce608d401c80511cc2052402a8e8d00f201dc03d807d1b720af414087e925aa25dc0ee8e8e803f014c73980511cc201e403b807b00fa02f472e812f283603c495b8015003e39c46dc828103ba4b5200fc01f1fb207762558e94825f0ca40288e61017a397404087e910c61f4c3f2803702920ecc1988e7d00aa3a340298e7300f201dc012807b00fa015c4408e9903ba39c419e812f0f824f4474483f703fe18a49ab8417082a0e742458e8f25aa123c70441ff80a639cc11b8015066239f402a8e8d004601ec10793890502382443480e32ba61e3c749412f80aa3a340128447025d077619480511cc202f472e80810fd2204c01b814900aa3a340298e7300f201ec02b823503ba43c40ff897722ba38243148e8f088e56ac74440bd865201447308149066239f402a8e8d00a639cc012807d069a39c41fe85bd1c120a3c878862d1022111c3e88e892ad202f22dec19d1d290ff6a0d80f1031e00541988e7d07ce31421b8c3311cfa014c73980511cc20f8c1b88e868663014c02888ca825f4f44744412b80423972071c46b0466038c11b82351cfa005473881010a6a39842a5812b0a6e3a2474a84a3274504ae23581010a6a4ee473040e3889639b40a780e3006a015c11c915d0f821fa4700880f025614dc744812f1ce20cc4a8881290c52002cab6944c825f095431b93a327a2122c01893cf11d104ae02b80e31cda053c01a87c110a638048ae87e9025e1f1c984812b1ce2002c194848b04aa02d41408a31042a3a243148416873b14dc7498e9502ca1e3c30695da857b0ccc04042938e32474a115c5f707ee00ec026824100e621c442c948d09da0164aa5877b02bb150c2d2415980964aba086c9570345034619782bd1c7d025600e88a2811b54d40684089874e00746e44043a8264e5a00cc7f70fde22643ff8917116d00560218e790112405c26580192032057478080431cf2025479781b7203a15247af85fb011a38f40758015021a404a04ac0431cf2022480b8f5f011a38f40758019203205747808149021e132c80993072a29022600c901902ba3c040218e791ebe005404a8f2f169e022498d40958032406422a8f5f0bfe023471e80eb02ba3c040218e79002a06dc80e854900d9023604a801920323d7c0ae8f01029205643f787ff011a010c73c81590fea21b411584cb0e3e403a0acc15d1e023d7c46b8fb907fa3b0204ac15d1e02006480c8043263a39e2046d01701e6558200ccf5f0032405c0ae8f010292023440080f3039d023680d8159033a056470080431cf202547af8019202e17f480e81c1200e06dc0ae8f01002a35f496b8369011905663fd87e51c02057478080431cf202547af8019202e17f480e81b71e5e043c2bf8ec12776056471e80991c1a25d4917816e82b33d7c0218e79012a006480b85fd203a070480d81a107dd00660ae8f01008639e400c8c6f02c6059480182931d82010c73c81b503823cbc80e84cb02ba3c047af90130aa2235c54287f106520cbc1988e01200a3ea40ac949d06d63f6a04ac15d1e02010c73c8019012a405c637816302ca3b04801839d06d2401c26588d70382404c2a8901c873b05747808ec1020e400c7af87f10fde1f943ff94cf200a16f4075839d1c7916f60ae8f0112e63d7a04acf5f02ba3c040a480f30b7a3b0404a815d1e0216f47608f5f01e6010c73c85f9036a401c1b4900302ca173480e8149002a154480981d108be24da2fcc5cd203a057478085bd1d8200dc7af80f30292012400a8f2f12e624fcaa488032026150c22f942f2006) (q (ReplayFast.packedGroup 6 0x2132010cf1b1dee17fc78b401f8e32120c2744001800200841ef85ed2c6d0006010804f00a20ff42f6833d038a05a41f080210bda58dc1e8804f00a207140b483fd000213ec00f9779008a251c45c8998808b00842f6963707a2013c02881c502d20004282801f008a02745278964803f00842f6801f00a5011600f85d9008a1784029d7ab02d205e4b1b89a307be54d44a740458bb2013c028804507fa0714b1b816907be0f82022c5d90679008600f805500f2014c03e808d00f201540108001008a13ac51d91e512161ef488689ee811b01f4a38807880fb01e402a801f142256fc4f4407980f20ff44d64079803e285c02a8a2f0bc200840228a5107aa0c6c5bd89072d7600f202ac04f00a205ec2f981c48043007c00084eb11460cc401080790bbe01f44f7852100a901f6451801f0662008403c807d2b7e291203ec00109d6177c57c4079803e000427589e91422147c2ee805583ae1802010c01f11460004275833d0bb200844f48af91451008619e85d9003e228c198800109d600847c9860100f6229c38a90d30f620f441df896915f2252a010c01f00f20004a3e85d30041007e02a80510bea15d4000804f00fa17dc30683fd038a22a40b4801e80fb015402885f50aea01e403e834b00aa01442fa8575009e02341fe81c52c6e22a40b483df2a6a2562046c5f5009e01441fe81c52c6e05a41e883df265a0f8203dd0fd0f59014e2ef85dd1421011638e805500a64d1200fc04f00a2007c7cc8f1f01ca05240e887ff242e0232012cfe706d6409a011c3b72245008602a805112bd0006010802300021a2c2ec83fd18a210344de8169148222748fd40018042008c34585d900a6013c1e883fd07be26f44b2871502221ed417c8909120a45944248ac9073e007c1d9898d00f60004012940a8047013c028801f0046011404f8ef71e2e4adc23e92170ffe073c0e9945527ea055c2fb83e307ce3c6c9f684030175027e0118045009e007c02a8051013e210ca3f83df129e2fc4960409fa56e4a346ec404580461a2c027801f00a601ec00081b91eaa0d44796402587a20ba41648f5504d20092000c07b009e007c0298051058600541f3939d009e007c02a8045256e0524658800104360dac8eb9033089240d203dc04f003e0154029804500a23c5c77f8f150dba03a4224801507ce3bdc78393f5047237dc658402380461c34027801f00aa01441fe884318a205a41ec807b1efa22a47b789ac80471c34011804f003e01441fe894318a205a403dc3d511be3c3c7be826b004b0524658402380aa013c97c402186e2008401183fd009e015436f87ab09060e741ea89430e2a51fc65d89a2804700841b88055009e2f9436f87ab128e0f5c1fe899880430dc43918055004a013c03e801f20f641cc22480211dae10ec2458417083e41ba010c02106520dc483d805520e61124027801f01d2014478787230d6e02043f4887f2e5613ca010c37120f601548398449009e007c07480531fda01447878723008a008c03d841528ae008476b8037028e027c27987cf10f608dc11a8e01002a3ef4ac1820d054a392a04fc05520e601447878449009e007c07486b7210e1c8c20a809f0fba21f49cb84f51e7227fc84285c3119e28ea04fc6f500a23c3c0a3803700a63fb402287c502b208e4844809f0d2e46ac53c443b81d213cc43c887b242e38049cb95831e72063c7254415804a01f47188fbd082a108c837441580a63fb411a803900aa41cc027801f00a23c3c02283f7082a008476b4417891e42140ce8e4a882b1124074814700e61f3c43888cf08590dc602a804f06e217642704371882a1c8c1e8868b17ca013c02a81190cc21b7c24183711416291498289e286e31ec448388b30efe0dc48e689c686e3241c459927511de0dc220acbe500aa1c2c1e8804f02321b7c3308697090610544ee89cf138e1c444dc44158a52473498291e5140110360bd8c5087fb013c02883dd18850f864d3953512a90efe029804f2eb10e764d383d712a90dc62f48a2317ca47344e5434b92c616ba19ec04f00a22ada198c331141616244f44331a4ea160451442db8bb22ba215cd38d1fad07a6292879d0eea3742082c1a92dbe06b207ac33101ea2a0c0af93732bb61ddc38e96a326e611b48d3824f01ea2a0c0af80930d1a1e240ee962109fe31bc87f94250da612042428347066e083c019832303d103d69b9846d234e093c3bb871d2d46060c08295db012607743c7801d0abe1d9c3af87510a8603d408084ff18de03fc4ce95b305723e2c2eb83590986297a082c55f0ece060c75e816502c604149a685d7288212fa082cebd0ebe4dcc8d381830a860cf4a3d8731020a2d442eb81c5032a297a082c3af05b6041219ec75f0ea24dcc8d3871d0d5e413c23c870109d20bcc16d868681eb1d4407a84e086634dcc23691a7049e1ddc38e96a30b3642c46bf4265a7a606d40d14225919a30ca107c1cd19b20aea0ffd71d234e110421b8225259604fc75e41dd88824b4a002c6ff0f3a00142e24185890605ec2f986a6825f083c5ca812f0bce5a2c87a85d12e3e05ec5b9852d0c220ecc30985c90dea590c86e84eb08e2069473b88fa825f083c5ca812f09622c0a097c12f050a0be4387820f172a23840c28b6507ae1ecc0bd81dc825f0a141078b95030a2d944ca817b025e) (ReplayFast.packedGroup 6 0x19844d9888711665b3432b966f2c8a1b1c204812706f6190c1ad93c521010db614b81cd06c62c4c37482c903aa2c242c2975128da23e4337888711661d0c5874363852e0f2c0e682c90ef60d445a68b0486a30b240ea8b090b0a4a741aa88f90ede2c3a14bc5ed03aa2c2414b83510bc22c2a1a8c55906a21744308802d2c8605ec2e481a5034e0f343ea429795ea2c1c14b85d50ba22c149828b0a852f2c1c0ea8b0905921dec30886c102c60a5c1e6971f2c562c2c94d8b04852f18440b1815f0c262a041dd9067052e06940b4817b0b722c2a14bc195038a13ec9e941d5960e0b2414b8b130dd21e8447990d303aa461214bc297161a17a414b8b0d06c62c3c2a182c92dde2c1c58283c50cc21994b484363852e121458642db920a1eec94e8b0525ea1e948688b0f07662a04166c30b077d0b261668b0905920a5c58642cd962a0b2458682cd16262c1cb808b0b02f60b6c3d2929d07662c141b290d115010b6e2ef88f911e6223c869911b23ca10a48fb42cd8592248458642c98bda2c541d286110b322c2458397012d1a2c2a0eac1d5161a0b3458582db059226ca0eac2970b1a2c2428e85df1622241c44788b303a90b2632382c9161a0d8c330968f0b650d8e5018b090bd60b7e07a865e85b7147c3918667117a280c4698b090bd60b6c2bf865909d60ada16dc61d11b21dfc1b6939a859b5b0c58642c9904a0d8c50a4297960e56fc0c18b0a8243045c09081a284ef096c29a42258caa11acb1340e38bee0892065c117026d01ee0658bff00f60ec458b40cb819601ec58b803f0e460f7c1d28769210a0f545d540cb807a01ec58b803f2f0e24844db83d50ffa17745d5859b00e901ee44f803f80f600fc58b80e317f6087c1ec8fed22564c441f8407b807e2c5c1e896fb121201ec0718bfb17fa1c64282962701962aca01fc29717fe2ff4180871b02222eac1ed8c0d265209dc1e082df27a62acca4e83c3007d0a5e03d8bfd074a5ec203dc0e317f62ff403d871107ba3ba455986f7052e209c41a82db16cd0a5e37b803d00ea175c2ee919f210a470c1d983d902d2472458b407b80f600f40718bfb17560b2403a85dd052d0b265d5818317e6038c5fd807b007a177c14bd1e5120a0a5c0718bfb17fa1c44352910f15650a5e3dd8bfd16ce43bc1cf8ab307a25d7a03dcbff007a038c5fd8711052e2fcc48885df05924794335866d120e242c45987bd1382271403d860301e6259a14bc0e317f61c4401e818300ea17746f39333120a05a43dd90d11566447c3e140e397fa0a5c16680e317fe0ec40888bab02f20f741e184c1281e10fc3a643b1822231645d542cd81c62ffc5f98b67059a00f4488947100ea0ec4559811122422eaa1d8d0ef06cf23e445989be859b038c5ff8b670e2e1414b13945715660ec45fc429797fa038c5ff85410f85038e14b8bab0e1649dc34687172aa6260c5fc86ef0caa18f455980e316ce0eec1bb8b17060215dc60642978e2e1a3432a97bd1565099e0888acc80eb01d413383cb052d099e03a8739052e0d9c1338a6f1871099e1b3864f164e1c5403a8bbd04ce1a2414b873907160f548c2890922ca170c166849886cf01d45de8689052e1ce41c583d515860d9c5a28c3910a224348c2464f80ea0a5c39c838b05ee5c4203aca391586150437b8074859b087c61b42c98bbe3f5c9c691e4819747d48b287190e2209841ec821f0c9e208c16682c90852198406582e912de1cf203acb7707ba0f0c87495dd158601d4593429796ee2ef41db873907aa1a24afd8c39052e5ec2344c395007a1a2c1ef86890e722c9c484890515365d1c46187bb16ee2b0c3528c390d262fd497a86eb2ce230d2349c26925ea30d2345c3950e722a6c5bb838b0d1625c4bde8ac28d170e5439c8a9b16ee0e2c18d83d5164e1c54ba391b127562b0c48483b322ca230c35283eb18720ba43df86e90e5245dc330821f1de230da344c3df23622c9a343c5e901eb110407a468386221032107c15f08f90006000820e800b00040024185800206121b3c00106cd167e000859e8c1f0004307465f80022312095c0010255196600088208c9b000441d463380021d92280c0010a010ad600082b48c3f00043ae429780020a5a020c001008108160008204874b00041d242438002090a0a6c001029918260008f628c0300047c74189800206222fcc0010d25179e0008a968b9b000432645c580023c620c6c0010319170e000861e8b370004498457d8002314a2bac001146d14a60008bf6899b0004266452580022822190c00106410bf600082fc8a2300048ba450b80024b8a27fc001276113ce0009436898300046eb44bf8002428a258c0011c0d1216000868888ff0004260447d80022882238c00112f510ee000865e882f000432c4415800231e2206c0011801100e0008d8887fb000457d43e18002361a1dfc00111c50e760008d6286e300046a74351800234321a5c0010a150cf60008cf28663000467842c38002339a135c00119c109a60008cda846f000465442358002329a057c001015d086e00091d8841b000461141d78002306a0acc00117b102ee0008b60813f000458e409380022bca046c00114ed01f60008a7080f3000423f405580021a9a029c001229500ce000803280a30004049404f80022522022c04520fe17fc83c40458bf6))) (q (ReplayFast.packedGroup 6 0x1cc83280011e16052402481931e6a0674723803501d652d40e8893f0a86200c402905301f61f140b180011e1601246d4805b004a41a412388ed204e3eec0f9c373280903ee0b1802520d2114c22b9051132e416a012c0011e1655548a4802480e7197c0008ecb20c23dcc0008f0b029200647dc8f35001f064c8324001860e0004039800f01f6185401e40fb801e0c1c2ac8073000200f2007c0730002003c7b994a31f463b4c6c08f3480e7003c7b9830700e6419a077c46924b500060078f73060e419c00080738bfa17ec82d906520c2057c1aa4001801e3dcc039906102be000488e8aad0b4e482c232846908da414c828905b20d2013401d8fa30286140479a802d074607cc122823b1d06401416a8fe6800301cc8308f7300ee03bc02e845f02be003c7b98da929463e8c0a183d31da63cd40178027023a047c1a383c11de248c46e8941900020d8493d40ef9ee601dc039906102be003c829804d01de416c22494a31f46050c2808ed31e6a00bc0e88807006e07cc3ff88050916519c741886710fe59ac11984f520a20fdc247842d1c8e19a495e846d20d103be03990610c1a01cc830800f29463e8c0d3407781e6131482d4073860e15fc32f8f7302ae15fc007830720ce05fc45194a32df2419403690530896151c4d28891112e219c43f843108560fd49de807720b501b647890d5259e5284778400f81f64144007905b060e419c7b9807320c217ec079854308a215dc036400f80e641847b981570a8615dc18390670bf603ec8288451116e489c401800f20a6132c0778e8281f7003c829856d0ae20c1c8338f7300e641842fd85770a8636a407d848b0442416c25384a3035206b408d803d18b60cfc37c422182ae03cc2c8817f1d8503ee007955320a5003e7b9807320c2055c18390670bf615dc2a1844b116e224444988671c02276c215905107ea003c07d905b08c6107c7b9848b094e517c72340fb8a8601cc830844b1ee6055c2bb830720ce17ec45b889110ce10c421583f513b6414444b887f00ef03cc13d84f509e219a4245966120d101ce2b490530abe15ac0af85770a863dcc1839067047a140407d85fd20b6419423485af024e01cc22390510946178c2eb4073809a057c7b9807320d21e3c057902727220052039c469009a057c7b98da900e6409c03b814d1da600541228eaa824f03ac0938e4680e7091c0268f7300e64e444389005086204047a886491fcd03ee2bb803d02fe0a142ce8f730b1a416c2cd8f3503e63a0c07d81bb044203c480285b3846e0fb2110c58d20b6057c7b9859b0aee15a4829856b0abe08f401e817f1e6a07cc7418c6f046603ec142804d28ce0884832844d20a241a4251840d24f1166e7b981af1d0641940c981971cc63b4a2c6c5430ad2166c829423d9b5200dc01c823d1da515de7b9858d1da6053c18385770c2a15a4829905b0bee150c2cdc4491ee60c1c8338363100e1ffc24588672afe552c82883f52cd516362bb905b060e18542b49053089201342af856b1ee603cc30985f71b52044c19f915f033a409c3138e470a023eec01a8b548aef0c1c2a785598c221414020454f8c1a4192280c15f1ee636a40aa814f204e01dc76944c581e203ac07290051c8e3a0c27d8500860f06f40d98f351ee63a0c26283071da513162fa94a285eb1c8c02042f1832e419211ecfbb0c4e457a07bc501002a4f4c2688da9098a0a7c7dd823d0996414c26790671ee603c417a80f720a20bc42fb822102921f7c78542f185e2153c83042f5802a3dcc07884cf20ce134414087231b5a1bfc937854f20c2464417a90268a9f17ec225854e81ef03dc26791e90ab2158602086108ab303dc8f485f70a0200547b980f108c6133c83384cb20a618342ac818f02c63cd4028841f127e00bc785813703764f6a2acd0cf034d14069e98da90a01049e6d480f301e2039482d90051d06049c9e98501853a0aac1d7412781e6416c2559064808f049c813832924f6011c1b4904c808f011c1b58fe6808f0afca4e82d30502011a0f0c1e1293a4f148ac8281057e011e023801489cf3dcc8138155006e1f14401815f1bb23c2a24cc4990c16416c22b844920d2414c2b09554893305942d385af0ac21e3c829844d20d1121607980e520b6133c7414477894601049f94475891628c221fc723209d0f6e12a86372b5d0f063b987770b550bb6a8a84e705d90efeac285a685db152c17643b181fe01421b6c25904350d8e079867086ab11a49e441ff8bea110421d962103fd09ee079950e8487061c12141d78f3e0ffc13d827d02f213f438c86fd0bea075c3b6850113ce0c940a091db19de50ca1a8c50f0e810b862ea84fb2f5d0b6e23a84770f6d0b3699d88f8830309f40c083ac8593103428480d718ca4524170416b859a05ac0e681d516120b2414b8b0d0b12250449e835516260b6c3d686b1160e0d449748af925ee1aea16dc35516260a5c58681d5161251c416d8b0a859b0a5c58681d50bbe2c220b5caf503aa2c241648297161a16240b58b0f06ce4bd20b5c2c9052e2c340b58b0b15ea0754584858906ce4a7487797510f4a2c145408b1307660b320b5caf503aa2c241648297161a176c0b58b0686ab0a5c58681d512422c2214bcb07052e0f2c0e681d516120b242c2836316260db4582929d06aa2054b6988f9161e) (q (ReplayFast.packedGroup 6 0xf0c2ca871923a222ec2a68ec7066d016637e830f011a0334232965314d5003e42b912b005225440644007879604a41f280a300aa00cc18087230ef606947d18127011e003c03b912b0a7a191c4a8868d084e0abc0d280590276001c8ff8f6506d23bd209dce491c320da472140079f5e03ac641813b1bde40f40038fcc8277200c43586810cf6114c30d902d000e3efa02cce9f1d5e385475c8ed91dca01240758058801f028c0948055006606947d183e5001d049e01980a3025206947d183e506220c3c02a8301024d04a61f280a306220c3c02a80330602528c0b1812791361c2c07bd12b001d028e188830f00aa027c01984cd07960c441878055013e0c043cc87372b2a5df434b86a10e6610343968033099a0f940a885950616513c0518167099a04f407b81a509ae049c0de82c50a2212f2093c1c909a6144427140f7836606bc9aa40a387ca056c007409f812608142ae879880ab0c3c18880f700aa024c102809e80ab03dc188804f07220f9c1f48033061601540938129014603249e980270286070a094c6a1051216541ff4055809e1a8414486d507220e2c2ca813706e600b4013811507fe13342eb85f300a9049e1f481ad0622013c35080f705120fa42ca83ff0bae03ee0bd81a281ef0c44281804e80671654187830b0622156c31987750bce03dc1f4804f07221a842ba8a4b00661cd4397852508ba188488b896b22be068c9b581ac80671dd4188830f0bce03dc1c885750ea60c04027970b22561a8452583e707d2493c1858633222a156c2a18289075207b401980fb18420374941839707b2075207dc77b15a607948228f69208e3edc7f2904b02ae03cc01c82410096563a019c579086605d40bb803281ef0c4418785e70f3210342fa813f0f350336057847d0f3102f67a58dc6813317e43cc85692b9101de9e282f72939003e77e800e80e73acc318404786ae3d6c71a820b062500960b195f0801f3fac77e8f0d06d640a2000c001024e3dca000c025008e4a0c0398e83004a41840008f0b001e3b4c04c8077019a414a03bc047004a418426380768133011c0129061001e3b4c0008f0b0b0e162c9dc4073804a4184023807300ef419c2fd8f7280e7011c01284cf2505011e012906100023c2c0078ed3020e051c01b8da5008e01cc299807720a6112c04c87e7244e571c0948593062e289ca2583810482494a04cc00f1da600047858147100607447b94077808e003c01280732df2418483295530946416c2458f730baa0882039c0011e16003c9dc8ed2808f3dcc02380011e16003ca9b8ed2808f009483080011e16152c8298543001e5be42c2804700da0a12023c02520c20004785854b20a6003cb7c8a192aa500960008f0b001e3b4c08381471b4a011c2fb8f7300ee0094a8581d10ffe20043f787e511ae02042a1851d062e0df4a259027105a555419a824120d100960238f7300ee17dc0008f0b001e3b4c0a380370092519c012854f20b500960238f7300ee17dc0008f0b001e3b4c0a3844908ae414c83481d10ffe1fbc46b85430049011e039905b00023c2c0078ed3008e0244222846508be11b405e88d70a86169404c80731ee641a4829905120b60004785800f1da6051c01b804901ee3f9c47f8fbb048208ac75440f7806e012411d8eaa817b416c0078ed30fde1ffc04c8c7f1ee502660798f72808f419407b8f3500e6416c7b980f3032e391c04c804700e6416c0008f0b001e3b4c0838147006e01240b2942f125a126405e854320d2414c09d87f522ba1d8c11982451d06459c802409980e6416c0008f0b001e3b4c0a390670bfa0d8c26487ff1d061fbc0da88d7209a150c1b4809881ef3dcc0078ed300e6416c07980011e16041c0a380f70a864ff409d40f780e650bc0008f0b1ee6003c769905b01e6409c1b4904d06d63f9c456832903c249ea039c0011e16003c769814700e63cd48328f73034612ac07b89d51d050266a17902680e701cc2a180011e16003c7698107028e04ec3f787ff1ee60bc46418e4680e701cc7b9848508d250bc023d02700023c2c0078ed3020e229493d804706d64f147f34073a0ca065c723906700e6414cad09051032e391c7b980eb08d20d54a178099004a41a204cd027001e3b4c0008f0b0092114c12384e680e73dcc0008f0b001e3b4c0838551298a1fbc3ff8c82801f01cc0008f0b1ee603ec830800f1e6a02642fb80772a92152c829859f098e185a04ccf7300e6176407d800f1e6a41940ce8e470132418494180011e1605b42a584c720a505b6075800124463c2a04cc09901d600d40008f0b021e41840a48049007a228ca6395f5296a07442a2858303e61ffca3390510ff21234205816f02da1edc2db8263063608640f881de83e741840008f0b0a86152c036905281f701cc07d860720c903ee0b180011e163dcc0a480fb20ca064c0ce8f351c8e03aca5a81d10a8620046e483551c0241444ba905a81f741947b9812702c601cc0008f0b029201246d480bd20a603ec2d38dc90b4a0d54222846d20a2416c834803b04563eec0f99755204d03ee7b980011e16064c79a81490a863ee43f8819d1c02391c04c89150fe6122c2d885d680e73dcc0008f0b20ce01cc2fb85fd0bf6416c832906108d2064c0b185a71e6a150c7dc819d0fe2391c700891509162d1a039cf7320ce) (ReplayFast.packedGroup 6 0x27dc3ba933507e20b9437c928b026e02bc12c8a5513e200f456983728483039499b91d7057e0b1c1208ffb278a3f3a1c9c3ef07e20f2c1c94373a0fa41b429b8ed486db1e7406542df95362f2a0eac0f327c102a609780a9025e0db40ea8b5b0b0a1474b808b372d862d7c4f085df15f2086411080f32cde223c45281070aa907561b6837318b6583c2f58b3705be26cc0ea8b57273e59547938eb52435075637a888d238246ac0b481d507a258b21b9d5bf03062cda1b6c111025d098e17c828d147e098a1b4d74325e90d8638d840d05fa1cea09ec13d13650d4e37397b5153d0d1e73d8e6f065a39fa19cd083210e17ec7be433782be13da16dc51d15b9087638a826103f21bcc30d831707b21ed435f8909120e243445a95e70d8a20dc325886526e2318c1fc85cb0a46114c209885d05b608743e4433587aa569487687b0860f434c98787ca85e349d4b0a42e38a3e14845ba42d9ac3a4bf41138cfe858b1c64b1242a988e6147c1d087a902d223ec47c8875110e125435e853a85470a94450420180a201b410042a18eea193214fc4552b8d09ae13583588533202c0fd41e3854a09443ea88a10c4a0d7439a84a703c50a4e256849d018e0b641894215853a0aac152873708d6497c8e9914504290a26049861084f70c4c1ff93d284f30a84a5141bd832206f2131c11117a1029638e84830b76275c052843d0b89095e1ec8f4084ab31249078acc848b21dc60a423d81b61732100c31f040108ee554811115c108ae0fb89b28453050439084b105c615a42b8827904190846243918e828f051c32e419b822205aa0bfc5990cbd045e2f4811682fb166402c41178d0e183a044c611099901b61c4838700a1019612b88fc80c710343a04061806e00d40308f571c2e01b401b803900c23aec7ab80890c6e18e403180351c2e2514032874105261cea044c063006e00e40308ebb006a385c7ab83611d7e02244a2821100ca0aa477596cb05323b72044c035006e018470b8f5700db12bc7734065806e00e40308ebb006a385c7ab8ce514a6474c9d284670c6e095451895250d521c7414f406380ca00d401b80611c2e018c0d0940b1145019601a803700c2385c7ab80391d760a9445183db00c606841c58e2a80c700dc7738061806a018c032832900da391444580611c5101960328979007200d40318e2f0076393c036914312460eec00080890f321df4142406580da00d403180391c5e08a4151800114722762031c06312f2066c0ce8001007a27641dd8403124628ac063888913a1018e0e6832900da08a407e803b026a228c3bd811720623e1c030c06100c6019433f411786da1e643c98465077d01b6036803d02fe0e2c142406d92f201b40b0819b026e00044ec83bb02fa248a036c035007200ec7278e2f196a24641a68929280a228c036863b022e1dd4509406d8a86457c451806d121d08a6114897907e60fc41e683c307a2248c59f89a88453232401a80391c5e0d4c1f9422191f2241c8724219910a221c86988f921c908564818be724a90846108951e83e7037c06d827e83e305e40d441df8ee644ca0dec1930999049e37e846508da12d208cc6fd0971033e0b1808d08da0c3c23e831111360462066c6fd25c9030600383f0808b01147bb87d91ef502b698f83bc8147370c28b8515009d009601283731235027e2908bb511e61e9c35886b5259101de22080f52b8101662f5856080831834020405584ce2a92019cb1f11d5003e7829099088e429a003c0ad013e003c003803300aa0c2c18080a30342067c03b87990d06059c02c81bd019901de180830b013e003c051800709fa068423c8077286502b600783c30145027e0038311061e015404f830b060202b4ad380c0815b02b4007800706220c3c02a830b0602049c0468683088a1e6444d84650e16260c11782152726077c1f281a10aca4bfc0f0804d019e07b6a2491d6809b01340258ff283c34a7c3518fe283bf003c05141d18ea6389a093c00706220c3c02a809f001e028c1f285d702f6049c0bac5f3038d049e188830f00aa027c00385d702be049a056c00f000e067c051400f87960c441878055013e001c019800e814b02b4052416f81e200520b6c5fd0991051e3b08228827b03d4a34413b8bce3d22094c51f091101e603c847e8057149c5a6400f86160c3c0158311001e175c8e881350819003e2f9800f024f20ccbc740a380aa0fb41ee800706220c3c04f803306020c2c05181c10be6175c066c59512a21bf427e83ff08f222fc36f8ac70885029e4658e7c814701540038311061e027c01983010616028c053800f86220c3c1f6871926de2e740288163001e2d4427e80c19c225e3c2eb400fa6de0f74185874504ca003c02c40a78e9e2e5a051c05507da0f741858311061e027c728800080b32544779400f8e321654180830b0622003c93b8059067203048e8876d148609fa02cc71906161894bd4400786220154051800707da029c08280591b06069c39381b91fb90166188830b02c6590c02c9296814f01540038311061e028c04f80330b2a0c2c0e6802b02c637240468683019a226c02c89831c2214fc36a94432b9606a439386de805724ac34b8e2a800f0c4418583010066001c00792770146165409380c927a6189401580a723f21b7a093d25d094e456c03bc6fd0796))))) (q (q (q (ReplayFast.packedGroup 6 0x510c2e642af81522d4c3d78907116626fc1dd8fac83db17b43098843038a015caa981970326424c70182af014e4e7465881d3012e200c72d8e452412394a02ec1bb00ba210a0b9c5ed0d8619645238aef0b561a1ca318613290203e49e9842122ce2d2c119825107da5264054819f033215947a78d77038e4bfc22b805d009a07b40b94289800e0a2400d83e5056217b41ce860f2f6206643a381c68037001c18782890036228c18887190bda183c3ab85b280370a2418880070e321c8c1f382b11b8617b41ce96ef0eae5ea4ac68051028a058c13281a309c230a427287251c0605dc8d184010d0a142ca2780a9191e3adc0e787ff1002201490b87e510fe13d422783471962550c0058e410036533c70942b1800e228a144c0070a0a228a0eacdd903aa1ffa138c4f914b1093e30d82da84331c7453e41f7843214ea0b6c0070ed6260c34b924f2a8e11943c98517009d0206649929c80cb0e7cb4440478f3e51041e187530eb618d41f640138026011c175870d221e05ac00083bb049d011e1408013008e02040328723002a2d2c2a08cd681030f9c00a40658502004c0238a2d00020194097838707121c8c00a8aef169645a48b381011efa41ecb118e4b1d0e0d343f18ed7034605b4040908703663c3a032c01307760002009c3b3078628b4386801304e205aa023c72305021bb400a83ed00020eec09789c900ca011c0df81b10512197c096884309d601040d487d509d21c240fb428980ca00041408723077604bc5238aef050a16bc5cb89f7182e0404ad384ab0952128c245820105620f1c502947502ae0a3c7e44047802a019400082810e460fb41dd812f0f7e291c5778289050a16bc63d804705622e5c8a681b918422cd49ce8cb111950ac660b810109160c4ca3a82332836073c4018841070a39f48068e44808f03f4023818f033a07142fa86008513005403280010e460fb41dd812f0f7e0f442fb828901fa011c0c785ed03890a260f9939d03a64fd4a0d880320ea21041c2823911963bfc719881f1b8107ce7b38e7d1c8a02269fa900c80cb0004140872307da0f741dd812f1392291c57781c1036a06ec07c91670402094403294430ec20cf40f9823d0b56158404482850bae2e5c25483ae84e31c3c3768900849f1504097411783122f4c08b800107962a6c097411783122f4c1db83b9022e04ba0c4c541031228e456b4189825e1bdc1dd837718b22ce208bcad7022e0622115c1ef178507de395853111a106260c482f9079207dc99c83ec83ef0be417b83e725e628b4bc3418985f20f2409ed33907dd045e09e8ad7022e30c209ecad706160b1208bc13d022e318209ec30b079226041058b5107120aca08bc3c909d64bd447d8875022e13f43fe411788222f0c1c181ef268103d63dd87a481870fc43cc879508d645aa052c2bb0ade4b64321405981862fba00fc01f014a1c8c02c8bb128762ebc49097870ffa0f641d8816b0e0e062202cc0a501ea26cc00f8bb303ee01645dc40f5814a1c8c00f82d90bd24dcc8d3811708d6093c96880410a0e0a22052c0a517722edc38c801f176603d43fe813d175e50f45d885df2f1e1d6403d8b1b06d226ca09ec0f5147e1ff207ac0a517722edc00f8bb30bea060c5d7813d176214141fe866101e904f64c581f70a3604f207ac0a51772007c5d980f526e608aa07ac5f5176e007c5d986ef04e20c0439b839d02d62ec441c8b9701ea26ca138c5f5073209c40b5871507b220e448089b307661a3c03b827707e509c61ef80df08763a92052cbb7014a46c40b5800707be037c753868d0ca5029600f82711765007e00f8bb9014a2edc38c8207800e5502052c01f177201645d8943b175e24840c187fc803f0ea41d1801f176e0ac410380a51365081e55186f726e61ff444f816b07820f44490820687831c348be42b1803e2edc1d183a90cc25e1c15882b987b205aa158d78707a202944d9843b0ffa081c15c8b10840f037c5d896490bda58bc78e83cb1f46528c0438205179d0296ba896932f0d007e00f86610d0a1a6c4d9883902d60c041e0401f8df60e8c55186f723462ec405289b30e22007c5d7917b1bcd007e05283a9039a562410386fb22121c641d1879d09060bcc2f981f3003e23c4158910487830f7c56d40a58df6468c5d893730ffa51c45d7879d07820f640b585f301490f0637d91a307462a8c37b87fd17620efe2ef935287470ea44c083b1074626cc3429787176d0ea63bd8b5706fe0f0455183a9176e1c341d88f6b077e58321d8c3d907610ea61e08aa3075259cc5d843c187522ec45ab877b21de0eec47c882f1166328caff89bf03de19842bf83c1176e1becac486410d921d2c3a895530c5d0f063bd83bf869e1b221d4cb5706fe17dc1d48aa321de23e44598c1100f50ea65ab83a9176e0efc48388b32bfe26fc1a785890ff90ea65ab837f075201ea1dfd1b107634d8c0b543a98bee56fc6088baf12761e7424183d9081e05aa1d1d0eb13023a8c0b5405980f601642cc82d985b21ff202cc72300b217942b040598e462ebcb8080590ff90b6603d97012d862eba101c69f0406570a111c159044608a206cd67501b20b621d0c111221e2b821cbc50d0bad03fe07f8469009d0acead682b3179a4bc46d6846b07610dce4df80a885cb15f41858bce858f11b40b28050857f) (q (ReplayFast.packedGroup 6 0x1c8c1cd81f2816306ec9758e7c81130f9c1ef83e500023d9c075806503a620047008131051e3ed4128828107ba040400d831280cb04341ef83e71ece03ac032903502360c3c0588089208102c62fb85fb207e40e4058820f1d9a5124783815d0a71046e08085f7011241042fd903f207202c423493852892122c67d8281148e16ba044c1c1037206fc73e8f3127ea2752032cf6700ca07040df80891cf904361f38f6707be0f94000800702363914075813b03a6073c0a2815728924fd481c94a3036215ac0df810d00ca105c81a413b9ece391407587ff1002485c700813105020a3c5238aef1f6a09448b395431cf904c6a7580b51e62025c0da8e7c8237001c1f38f6707be0f9400081331f6a046c09d81311d9904ee0e988010fca0ccc8ab82bd1e6206c47834093812617b432f413384a20a8a098c19d207d046e1f38f67023640d481f80f300ca065c0e081bf1e6239f40ea8f06823717dc00383e71b260f7c08d811f87ca0f9c3cc82150e9d046e2348e97207d03de37086d70d9e129c2bd40efa3ae4c643558ddf05560a7425940cd955a08ba04fc3ed00120fc2033d60b0dbd011e1ee800707dd005e00b81790f3e28e4a20854107860f743a983150eb61d9c1918325075a130412f86d704fa063404f80471146175c03c80cd034612bc50e80f710c218d41f582e900ce177407740678bb6019a07bc54107860f740bc83ad04be51043ad83150ea628e43cf85d909b2070c31a83eb05d203bc033c521268e019a077c06711f64d1c40e851f05c6438c5f68c2c819b05e400b83dd28821d6c19183c309820eb413e809f0a821d4c19286d7031a175c03c804718b20c5451c94a3033a2184a1985d90812228c03388f9110e236c451818905e230b40988b25043a2b0205ec57b0b69011e0bc801707ba51043ad8323078613041d6827d013e31640c686e1064a1d9c3a985411472011c43081c309b2101c20483c3075a1b5c45185d700ea01e403388f911e6221c86992a51665011e0bc801707ba51043ad8323078613041d6827d008e027ebb2813f041a5bd4240406781ce1e82032d0410bfa3d9a00bc59f0baa1b42004c09f00ce0f0c00b800906020c2c00385d9017a2a341e583d700c902f62ec83b30669027e08880678786005c00483b3060205ac38a85d914f61eb200bc00900ce17d400483b30786005a033c00907660dd42ec8872802f17648b68bd1013e17cc5ed400f893e5962004c0170012003c00385a4801f0f9400781cb079a0fa405e401787ca003c0e380cd00cd003e0048067001e005c066c19913ed030e86085fb219101de7b38f95194a3e7200bc0ef03323152007c3cd00ce0f940e4800f028a057c0ad89f7034202640338b970e6e0c0400383e506720fa426583c3145a0f1c41588f701d645442fd880320723b8c853919b2181003e1f281c900120fa403b8143294600b416a8017001e030c84585a70f31030e00b83e501860722007c3e50392003c061c0df15dd02ae7fe804b0155003e033800907d20f948b3908b0b5a08cc12889f7172e068423b83c71aee003a00bc2f7002e02ea055d0411f363ff472c8155047200d4104407780ce023438c85030eae2e5a033c0ab00ee00241f483c3079a0f2c06180670286528c016811f2baa03345af8a99234a2e6a066d3b515362e1c3f640c3879a0fa41f281cb017b108405e407780ee057c05583e5085d02ae18583c3051101de03b88a28133037c523407787d20f9406083cd148e441c00483e900ce06f40b3400987ca002408d8077012b04fc0e3407780ee00241f2811b039203e41f488a327de04ea03bc09500130ac41f28077033206840e3813f0012001c0468397172e5bd406685d680130f9403b8199039203e40e3813f079a0fa421080090eea007404c80c3172d00261e683e500ee06640e48421038e04fc0d083c305620fa42eb8009172e0f1c25180af0156134407b40ab806a06640e482d1015619d40f0800e8013002417c82132b7e1b6a07bcb97093612a426582f30eaa2bfa03bc9f7003a0f941e6807718aa4c5c0808313041e58ba03bc01d07ca0c3c03b81c7027e083caed8e3680ef0fa41f2813303320c0403b80f68267046c1878007033227dc0af841518a9046e08d8067835e019a08dc3e90266228a03ec101171d019e1f281c9032a046c1e683c3033206440d98067051237b2033c3c307ca07240c8811b02ee06540cc81b306020bec17f8f1d011e01f478e808f0a321c8423c8b7d044e0b9c367827503560fec03342279e3a023c89d8227087a019a03ec721238a13849aa807d044e27920d9c1b3027e0afc120869108d231544514241836604fc0d782bf07ca0fa40468057058a002409682f910de31540578e57210a3a5485590c71f32351401a8097089a0902162c1b30d210afe1f483e5003a0afc3cc4205954e0edc54a40a38f1e028a0e8d0cd040a33da0a8c15108da0742159c7b31372473403d40659562019409742b189061812157c50321f5099eba88b7083db068c25581a6801f067c0cc852f0392132c026800f041220ac7b38f531d62587c954417396a605cc1dc826715760c6c94783a082e72d4c18d97a302224eac546405d851217b432c8a4715de16ac34394630afe1b0c0b983d107ca0f9c898800100ba07b407c80db22ce094415789c90402) (ReplayFast.packedGroup 6 0xf4417483b900760f741ef816b0e2a46c4484916511860b2c0748f910e56569c5b191d10c4900ee1f280010772002c7a9828f1c520064196823f07ba25b47cc8197033a3ca40928eb0801700641f2800100160cb4044803b047e05540e7880310820e143bd83dd0151022601d800b00320f941f3835906ae0c7c9c180890132111409a808c81130f941f38359063e4e0ca21968300760064005823f00020cb40aa80030126022457781cf1002200c407800d10820e143bd8099013602c4a8880ad0c5219cc0d895d11e9a275474c40b19c66228412c8fff08ae114c7fa8ff1094e546a056c77b06d6544431486732ba23c8a04dcaef063a0c7c0da81bb0382422c19e809b06d654443398f2281371dec7ff8677047a098a04cc155039e201411f803923ae4f64025805703763bfa049c3e507ce58d2044c2d700ae00ec00c800b047e00e40aa83e507ce0d5c8eb8445026a056201dc03b05ae00641f2800100160cb400183e707ba02243df8421000e02a2044c03b037603ac07980190126022470d836b1c65024e78b836b1fe9022601d800327a60b5c64380a103820f7407980e100320f94000800b065a0f9c17493a10996569c09184fb09a213e427e86410cb60264044968306b208043b391e281131ab472883530bba14aca168ba48077039400183e716024adc66283df008200ec05340418faa092c167835d114100ee0d8800307be33141f285bd002307b40d3862500822bbc74b400d901e3804196828f001a02d2005c01107ba0f9416983e70f7e085c005801902aa000c00083d105d200ec0038083022205ac38a96fb04c2458a041c3bb025d00ee125821705d2108445083131ce238bc0808097050e3f1499b898722e1002e00183e500020f9c01d83950022092c1698e4d10ae04440168043000e022421088a11d76506c916800a80873eb409740119f4200640aa836b00223be201dc01907ca0f9c0218fa106d63be40aa81b103763cac4ea803a80870f9c12583e505a6393410b801902aa000c00083d110ae00b40418ebb0112024ca0781b5008600ea049d3a9151d02260038e0a81070cbc0568a7f020e042c91491b080070f74001404381ca010a01dc0011ce20cb41de8855102200ec9c581db270639ca032c0011ea60cb41de8855102200ec9c581db27063d52021c18f039e454c005403b865a08fc0fd4011836206ec79589d51ce1000e17b8305050200641f283e70022000c9ce8e4d00c9002e73894651c5d000e01d801902aa004400181b500ae0c2417b830507ca0f9c0dc800b007208fc0448e4d014e04d4072946b00a1002e0aa8ef91ce23f440058fc301260454726822f0ca2590c3cc81930d2100ee0088003036a00641f2800107ce0d5c0448ef91ce238b475d40118362000e18482f7060a0a041f283e700220ca4b418359288639341ab8767026a01440418143037606fc0018f291ea63d54736938b101a485cafc8f91041e11742b9400385ee004404181bb00ae0f9c1f2968306ae04d40a18543037e0d64182830900a2054422280191c9a4a7c0aa809b23ae00ec01c80031f823cac738804308b63f0a04dd41b256e0674107869081070bdc00883e7060a0f94726939d060a0c2400883e507ce0d5c09a8051088a0bdc00c8e4d253e0d643b083290502055404d80390106012c1b5862d2632082478b8e1b01ca0aac14e83af014d020e00c801107ce0c141f282f71c9a4a7c1848357026a01442228eff010638cc1ab819d1ff5026e77c809386d63e82008c2f7060a0a0400c83e500020f9c008806502aa02246a98ef91e560124087836b1f420b3c9c1822f006200b43238093065e0df475d81372c8623040478fc9083e3f0401d845105da4c641048fc31f8a38bc155846e81270f941f39383005a00c418282f7045e0b3c087830b0612006400080a911821dec0499647084a3f0401d809b00d23d644568dd90ca217e475d87ff1f86058c3f795151f91026e087804902aa0e14068883d10823aec3f78803026e590ca6281d3283a413c7e48ae30b0e03bc738408980320554185830905ee0c1414083e500020f9c196823f01521dec0498385107e2104407880303f64e2c8a881cf03b6039407993831fea38cc0538d69023e0a4c9c2406580023bdc7a9939d02960cb411f93830152076c3bd8298802300641f283e70376457c0088f291ea63ac40fe84dd03b645647aa401180020554032832d047e02a43bd8385107e1f94407801103f6076c9c140659e5639c46348eba802307ec9c58011299e3afa00cc3e700ca39140448018801703940e787ff0fde1544658800b2989006608683e71ece3cc400c8f07037639f4072809b016232c49cb94490fba485c08994a310b61ffc096854303a640cc2fb89db074e40c2058c3e71e62006478381bb1cfa3d9c4f5903880330f9c7988f67029200640e089d51cf900661f38f67029204e4798810d07be0f740328e451b2641040e2801901621ffc3f78fb90a86154481984cb09b6135481a86230bfa0a24450805d22a902c61f380651c8a364c7b38363206a40fc2558625147900668208f67029240e432f8dc50bf6152400c4089832e40fa032c3e71ece03ac05983e500020f741ef810d00ca02240e990350ffe200490b8e0102620a041478fb504a202c408d805d05123d7208dc28107ce))) (q (ReplayFast.packedGroup 6 0x6601080030052001c01588a30c7e00b41858301062206b4018802f07da08dc00c8001094e5c340f340318622142c036802f8a1a049c6274029800e0084015863f005a0c2c180830f0622000c0178031083211ec13f808d0c0200e40d381ad00765c4c1c48357005211c201dc00711460c2c180830f00060fb495a8c4f003636dc1ae403980a60fb2016c0210616001c00183c3292e5b24a208243005657543a9949303ae1802010c057005a001c01088a3007217c401d403980ae001c01080390089015e02b802100720c2c00181c9038e4f4c0d481a30bae056c08981830285015e01680070042228c0bd803b8bae015a016c02d0a060232016c0390e5e1cd400183ed00420c2c188808f02c20b942eb879d09ae03ea010c039061e0084014803a804300e400183ed061e0c446e1802102ca226c36a802d0b3e0a52016c61f0072000c1f6830b000e33dcb8d802d019d017e2eb8600807700ec161402d80720c2c016405780720c2c67b8c4f18aa033c016d3d30059011630080438be6175a020c8a327d20ee4071403b80060fb4185816103a100e61858009078617dc144401994ae2bc400c8aba806b3ad455d8a2d191e3adc1bf83bb204900b60db81a88053000c0a683ec80430c3c1888003058e0fb200dcabb000200661dd8eb480232614022800d02220ae2007c37913650036041804280174d740b5400380320734006800b07ca06c400182a5001e04fc05d814104a2417c0d483450022083c2b584650b2e09e420d80b90bad00660058003001a0a940d8915f20bd003ea5181a2801b002c00183e507ce003c0af8019028e00340a140198016000c128800f041e06ec2b4947e801f002c0df865f03620f7400183e50002003c0088e51172e457c0d181ed1289004600581bf0cbe06ec02b83dd0006094400c83e507ce0ca41ad813529464cfc34888a3033a01f45cb83c7160201440578035088a01dcb0b80c2801f002c0df81b107be0f7400183e50ec21d6c3b3811d2a5e189c0d1813300522e5c00d400d805a5752005c00f0006003415282f7050200641f3800b1602004471480bf1cd9004615282811bb200844008e01016a025c9e280a68017003c001800d054a0bdc00c800b002203ac010401180060034152800b25fe0a6c1538d35075e3e42005c1b5001e000c00682a505ee0a0400c83e700160044010c36b278a38ca008cdd910023804a76836b278a3cb2007c003001a0a9414080191ade3bdc70d80eb039e200470080b529da025c77781b51cc1003600c800f00223bfc11c804b1dee003470d80eb006a35bc001825107ca00040e78209100211143f283dd0042403473040219dee06d48b381c11dde3c844ef8ea102c63c6c32f85fb026a3942008c3df278a000a007c3df00064f1400c80110472091c034800f07be00340018fff1c66569c7fa80211ce6376404b88011c02553c05b84751fe1008600c801104720f7c1238fff2b4e3fd4038800f001a000c12883e701f20c4c0e083dd015617f41444011801e0f7c0068019000609440088a4715de459c6b7836b278a38cc8068e728023003c02483df001a00646b7800304a20f94000831106d64f14719803501d637641048801088a1f940288e3f1d7e058c7fb845508b23fd4ad38ffe801b0f7c007800300320f9400083e70266003400893c5014e008491f802880430394003802106d63fd46ec880110061f9471f8ebf019e370c7fb85ff00c20a141c0829e8043015c6b78eff047200e401080cf1e3e3a840cb832f115a3bba01ccf170df64c9c7888637228d003609981c127a600341ee84fd1bfa0a22014d5a703c5004600383e507ce49fc6128ee1019e00a47ec90cd033a04d44518609189d003e00183e70015003607e825104f602841ee8674801748349ce400380320f941f38003001634d401d806b00de0034714803900224e7412582d310ae0b3c1178041114200a438b8f91001e113c7c3403980160f9c1f28019007601ac037800d1c52017c0008f53065a00e469a8f9500ee1154228844b1f223e1c7c680f707f61294237401180320f9400583e700ca000c01d806b00de003471480fd088a34d40af81b102b2014400882591f22115c7ce406580160f9c1f28019000600ec035806f001a38a407e84451a6a01949ce824b05a6215c167822f00823d4445080290e2e3e440b1800f1d59019600583e707ca006401d806b00de003471480fd00be11140008f53065a00e4a51815b00a209647ce8077089a15a47c6400d9ea608fc000832d051e003441f83850222019201dc01907ca00040058f53065a0f9c01d8359063e4e0c7aa939d036206ec79480891c522c0414796a521e1022601d83e707ca510c00080190006002c7a9835706b20c7c9c1939d037e0f7c0d88f29037639b404489131f3a0cf4a518f55063a024c18780990ad23e34a4d864902e626ca04cc82b0ac20a140ce89f6812703f401d83e707ca000c005835706b20c7c9c1939d037e0f7c0dd815b2946228415780508113056c12c80af1f22258407495f90fb61f8400688831c5213d439188a0807700641f2800100163d4c196800307ce0f44174803b00ca0e540888043000e2a7c38686e9109e2024484866122ca0f7c53f9177042e087c7788a9c8077002c7a983e500020a3c7148283052200641968d350006) (q (ReplayFast.packedGroup 6 0x443c548810d01ea09bc0c24101805e007c54d80592d862daa02cc02f003e0f5409f928f00f500be00f83d52f0e00bc008801f0796001cb88810f1b860404034803500b25ef4371402f80f6007c1ea831b2f0e056c62d95bf242600bc122415b800e125a0abc43726e6169a0aac08d0975054686991c7236205aa0a5c62b070505263cb81df14c9051e00d80e52575051600383f0828316843c6878709fe041205dc099017602fa08dc11b011203a209fc01f063245fa09dc00700d104d679f8135002904de0bd85d681db03b40788e2880ef4ce403b807900e6024c03e83dd07be0f8c036813700da013c000813b0bae27dc9e080fb0d5a1774862413b850a066c8e08e5e8273175c3484137af1e05ec3a88759000a071402982648097012c0248efe826b2bac034413381be1c842f994a92f1e120c8c7843f0a5a050c0e241318032213a05dc4c700d1019e00380930175015e39180568017019c0054017802e002a023c0470015028e051800a800f001c005412d8e462d2a095c72304cd016602c800a824f05b4005403f807e002a092c3610015048e39185608233046400540418082002a060c0c10015018e031800a823f3dfc005411d844a002a01cc0390015046e164800a800b001400541158a4e002a089cf71001500c6018800a821f0ad4005410d924a002a085cf370015040679d800a81fb081c00540fb8caa002a07cc92f001503de5a8800a81eb186400540f38a52002a077c525001503ae1cc800a81d30bf400540e58676002a070d6250015036e391938481a3194c00540cfadfa002a061c40d001502fe385800a81774d6400540b7a19a002a05ad7b100150116022800a81670b0c00540b1ac4e002a057ca6b001502b68f9800a81570c3400540a7a4de002a052c989001502862ca800a81371a5c00540998d1a002a04bc71b0015024e38c800a811b1bf4005408b8df6002a044c6a100150216289800a8107143c005407d8a12002a03cc503001501de27e800a80e7141400540718a1a002a037c73f001501ae39d800a80d31d04005406585ba429202ec05d00c31da41e1804680bb05e43b4879f000e0f741e1932f223e005c0c083ad034e07c41f586cf0dae1b8405e8b3d0ac5015e87496c907860fb466b8b4b07dd014e0b0836c808b001c503404188d2049a01fc00724d900ee2f5817e8073001c1a8403584b60b1a018c0070de100a60528e248043053ca9e400b801600842f683dd02f251041e181c9165a0c941d680db0da2175427d83710f09002e0058021005217ac0bf86da8053002c5e280210052002c61791e1007e4e7cb2a85be804300c4014800b007a177401a80f5120a46c48f28021165d00d60058035178a00a42ee83b3007246c40958b2e80730ecc00583dd292e061c0148905113a47343dd8169007e4bd474083ad0756311c36b875300f100d601485dd001600d4565916d076e2dfc8fd8905239a1eec01f92f504d2311a01ac0290bba0ee419a4031801600a451f8c2e80531da400586db0ed200a2016c3cd003500a6005802922da2f12014c00b005200b41db8bc4805b002c5bf402980520e2c1d9802d001605ec6178bc507720f54565817106ca0cc403d803d0dea0efa016c00b00ea17c441a800b178a1b6c54d802d16fd00ae0e685f10f3a3a141f089d7063e0d22014c0750017002c014851d0b02177c4f081f725be0884886888f01e61554083802b062e2292015c221060e23744799322805300ac0c18028805b05ec1504029805200c42a0802d077200d41468adf071625c45a097452382241460987bb04d24bd46394035add2002a018c029001600c4adf8b93077628e456f40318052002c01683b72dd22e4a016c00b2b7e2f6a015c00b005600b44138bd107aa0c6c909802f8a365e3a016c02917120edc3b48bd0805300a40c1802900020f343b4817b08721a72015d5bf18ad00a63d288f321a646c4015916d005100aeadf800a80532f6c62c8b4080471474a254021887650a200dc02b07e5002e010800b05f21da4b61801b17b6147c51f91bb17a2176433e823114ea47040b48557052d006e010800b02220be2005c7692d8600440be800b17262f6c62b83b714b9002e28f80230bc2147c98a86b90d660ecc00d945b00160f6409487b480472f445c4831b07aa008a010c76917c6228c0108b9b079600a45a483d7005a4f3418a8767238254d49478c1902d24bec636402d8ed22f8cba38ae7041631f497a88f321a65d12014c8a300422e6c1c5876917c65ef41ea831b15ce4a3c90982f7264a43ac636851b137630641158c7c80431da454d8be280372abc1db83b9153d006612789068023125c001908e800f001c01080190baa00442d284fd1146000c06e802100321754003801700120c2c180801b004213f400c85d526de1c6400483110052138c015806d08c24742015c00307d900a618580070032005c01085d50ba6004400480db0052169400080411bd500a627e80090dfa0c2c180800706220ffc190913f0cea07ac1af806d01160cfc04287788023008427e80070032005c2ea88a300120c2c18080030bea0d043b68fdd1bfa10d406d83ff011a19d404a819309e6004405494d7006a01ca00cc02106160c04003802d003200242fb850f00b900660018021000e00ac451801907da0c3c188802f00a5) (ReplayFast.packedGroup 6 0x1e8449088f3022e434cba98bdd0bba46da009c02b005e007c01b8ab12caa004a017c02f006f31641ee8056805f00ac558801307be122c3868bc72ea223cc8df90d30f5a00bcb61817b026500be2ec8bdd2f22595a015c02b003e47049b180bc805728e4ba888f321a64c941b740298afe0bd2012c00702b601a49e08c4e8033023404b80e9024a0214037400f8032003c1e180471145003e01e8029001e0064451815b004a186c5af83170e9223e4877802a803300a4012800f00ba0064451803d2e024bd45e588fb11864dcc33082b709d607fa00cc02500ba26cc0178b5f0032012a017c02500ba00bc55583cd001e198c38688a30716249c0c5918a805f003c331802500ba00bc0b5803705d201245af83cb11460e2c2e34049a1de225438940378e1a462a017c00f0cc61c342a940298032009402e8bd4804b00641ca802500520a141ea8a9b171a5e1c0ad4025807a147c18d88b1001d00660178025072a00641948e5122d90066451802f030600941ca800f007a00dc0ad8049103600645684049af7a009201bc03d005e060c012800f170a2a6401b8b44805f228c643801f001e060c01e83c50cc200bc0018a4b2f1d00be007803d009200bcbc7404988121044b9f801e805f146c1e2929d0cc223e48929430804b228c0308c87004900ae0178aaa804b007c0078025178600f2012c01f004a003c0fc8aab23823a42012c00f16be0f2c1c5803d190e007c1e28bc30cc247040f78a6502d609ac2f9802b155a4474012400f801e228a014c11117a9003e008804900a628e403d800f03ba00a40c1804b8dd22a6c42389b3059a1e82014d6db16bd003e03d800f16be0c6c4278907170a014c02a8b8d0f3a120c025826d266208645cc400f85be014c9b1804b00a601ec07d82192bf60edc007802880ab5c0401e405380a601ec374870d00ba394402a8a9b06ea57ec2d488f907a22b4c2ec805b03ba26cc423933a80b759d43b581e911ea05ec108952f0d9a072404a82030c8a570c069821a80ab2a648878b5e80a7014c54c8a9b00ba2aaa029c07b0e1a443c029805d16bd014e38686e9077657ec2d483d100ba2b4cbae87ec8097147401e40498092012c017849080975ef45ef83c3008d0126bc3805d07aa2f7a002c17b0be60012020c07900fa01b201bc24f109500a657e816a801b0dcc0064027840a0eec1dc8b5a804b2df49058e848007000c0b29555004a000caaa813b004e000c050878d0f0e0594aaa846906aa05342d380150bee02cc1c6824d04a6431c84d8f990c6a130c025939308a65154b6340278f0e000c0b284650b4e045409396e0804b573409d400382ca5554012835500521694800805b286a007c30385f702ca57c495a83290796000ca518fa30286068c01388d51fb244dc09a91572749000e2fb8037038e000c89b93ed002a04d485b80f1127e019201bc193032e00dc7c88f171dbe1aac93e403789de00dc81b8fe9091e041c4528e28806f3e1c76d927d1e2100a642f8025074a0e2c1c7878d0f0e059401283552aaa50bc2328041079a00dc2e980c70e0a01fc05c8121097252442028028806f1e343c380250bae1e7431a8037026e000c0ba403780820f341f78165004a0d543c3878d0bae1e7431a955527da012489b838b00a64e940a78037285e11141ef8157019a00547d397b2808350bc2328445223a0e2c1c7878d0f0e059401283552aaa01042eb879d00a618d402a93a5019204dc55b81c707c60992064d3ed020e012489b814f006e42542eb879d0b62007c9b585c115da0aec014832701924ebc7078209091e22b43e681f505de3e9202ac0250082175c374801f02ca0e3c88e889b06aa0ba41f4812d00020794276942d0bb20972020d42f08ca11140b2911d07161e343c3802506aa555424585d3083a1b9c02080b9019618d402a83e9034605a400083b523861ab202ad137275e4e9470793ed029e012467d8ec505de0052020c5d30716065c0ce84a10342010489b83ef00024e9457683d1076a1ab40b788ad17823b441958128808305941c7889b21be04b2012c70d00aa0384012942f008211a462a85d9287100961c5838f02ca03d41a58613018a041495684b707d2009408181b703490156070816506f615fcae6805b0b56119402a878311ca434c8db85d927cd015607b85a5022e01545e397012d862f7202ac11701c205942d5830308ca4bbc07b95552696031c07e84910262015200cc019230903f61dc80fc81ef4bbc07081652b9a16ac23285cf063a09cc07b40fd82ca573407b83e9000103860b280db2b9a5ebc2d240db82ca0e3c1c580db08d231bc07f85a7020a182c1f18f1c81b703dc1c580db02ca000c1f4814101c20bdc84280fb80ba2b4a06dc01f0bee447406d822c81ef55549c740f58b42013a020d5550b4a50bc3c3846906060104063891301c200249c740e18002217c72840bd80ba05aa05aca891e8902b60798b96815701cc034407b812603f200fc07b003e1e7c0bc83c30a8228e41ee8181075a011c36786d70dc2005c05e81a880f7217c00f4059874a02d2017c00701260384055811d079a03ec02780f6803f00bc00f8a9b00b2213c48287bb02550166017801f153604045b68111025e016405680bf0ffa10a42ef91fb120e223c88d807a80b300bc00f8a9b00b22dac3ce8b6f0e22)))) (q (q (ReplayFast.packedGroup 5 0x1dd403d803b01860f3c062802a8077002403480cf01de23d42eb402f8012001c05283b300ba007c37a80288057002405080ef00d203e408c80890f16108c7639264803b0024003801d005600b600480a5008500ae004802f0012007400d83b3005a0174003802b0012033c7089605014a175a015c0090136039c014c7a902a223ca00ec009001e00ac00e80890132006c4fb82ad02be00a4004802f87be030200ec799003a00243cc80070036030401d80e50b4e057c556802e807700241e183b3007e1b9401bc7a911e60f7c0a8402b8012001c05d802b0f3200dc00ec01d003500de0048007005601a43cc9521155a0304017c3df045e52ba015c00901820f7c0df8029aefa52ba013c009000e026405f80690996034200ccc6721b9005e0048097011a006403880ae8027002400b8234801300a4490801300121ba401387a111e6434c427805d1791004e643801f267200a438686e900260204330817b136e17640e380090f3a5e3c3a88759066e1e42004d3390dd200243d088f321a65e1c42783d901790026004802b003d0026014848b09da17d406f962f0012373411440098bea037c512936318b2060c01485f7004e1c3400982e900120bec17f81590492179c21a90fb0d5a2b944e981cd07160522014c00f00520b8440c801e805300a4170801e8053009c009803b10be5b0c5e480750a3a00445ae83a5253a37cc47c8a8711b9009e01383d107ba00a4170800f11c2372a014c6e90e1a004c00f82b3197627fc2ec800f00760e9432f86130afe036c275801b07660aa48b68bba804f1ba4014870d002600bc00f809d197617642ee86d1001e004401d83a50cbe4214309857f0b46036c2d0825709d612fc01382a8805f0b84017402980525954017d43b001d00ae06f872107be17d451281cb115609c411180508053004c00f8029007600aa014c01f005200ae00785dd013900a606f83df002617b409185a31e39004e009975111e6434c01491b1022202f2014d75111e6434c00980290cc246dc2ec918507a223e401b802b01b20762015d75111e6434c8db85d9005659247428fa3024500a6009975111e6434c8db85d911f222cc47d88c30e1a00ac374946d00525972015c03d027a00bc1bd802b05d2000c386800f0dd25d444db88fb0bb2230c8b98b96807b004c017837b0e1a003c37483b3079600241f183750b52005447c85d911661e043c18c110cee19e42bf858f0bf6054c4fb81990342067c05a81c7039203b475881092812132c02687c6805f006c04f83b307a257ea015c02b0a62239a015c0130f02004c01b8111069d004eb6d86e9005e007c01b8013001e) (q (ReplayFast.packedGroup 4 0x23ec43a83c3079a024c006940904ee14d4b87806b04a6022c7e78015210a3fec8638abb05820a2c0a58ad8801b0024003800b014a007c37a800107661ea44798e8b032206542498f991be63b9c78f9455020e14e445280230041002e004800700020f0c1d98003001e002c04380d5123a03ac08981a12532313a005c009000e024c03789af07e201a4330837b014a007c01a80dd003228b2002c009000e000c047809107260024003809300f201a423080f900150006004801b002e004400383ef014a000c00083dd000a17bc87981b100ed00162fa81388003002400d80170006010400380a5003e017c000929d11f222cc0098009001e02a41db80e3000a003200bc0090022001c052800f189e010c5cb40118012001c0a38003801200741c7802707c60044079807d0bce000a008c009003a00440148391002e025c003800f004a01a408585d70bde046a013c009003a00441c78007004e047c014c0090722001c06b804f00f2018a008c009003a0044007802b004a00a41f1802d01fe0412016c009003a0e441c7800f004a03bc00f86f513ee176401d40298012017400e8391071e003c015802501de007c37a800707de0ecc014402b80120074007802f0056000c0568009000e00b201dc3d126a500ae004805d003a0e3c1c88011000e) (ReplayFast.packedGroup 3 0xc005c067003d001600480590001000e00080090dea01cc04986610652001c6e180b1014e03e42bf93c10d96022c0a2801b07a20ecc1e187a306ce0024000807301260ca408b85e90ee2437426f88fb0ace22d418a8beb00660952000c0090002000c00380a5003e0ecc1e186f5006d000e0048005000e029400f86f500020ecc007800307961ea447c83c3079a0fc41bd800b00fa00340cc819f03423a2ca0485352e1e08cc129801500222aec76b8f7d029e20a2008c01501da3de462f8343145a004475d828b1c2d004645995971da10036004800707e20014005807d09d6029400f86f500020ecc00183cb0f52))) (q (ReplayFast.packedGroup 2 0x1c00080092e22043c1e58dc3008a00c2003c009000d000e00480010006001c0554005801203140aa40038002002400580010012001c053808b00e6024c05880032d8619841948dc32782051400d83d107660f0c02c8005199a1a52002c317000a483c11d85212245001664a8ccd1551000e0008009000a) (q (ReplayFast.packedGroup 1 0x6c1e180a8800b002400080070156000c00580090002001400f837b0cc2028c09792bf0f0100160008007001200e42ea8083016e03e400280348017) (ReplayFast.packedGroup 0 0x100120164001800b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38221 : (runProg 6 (evenMask 217) (s38221,get4 s38221 0) p38221).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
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
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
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
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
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
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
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
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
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
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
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
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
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
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6693 := (m.poolC false [45, 51] [48] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h46 h58 h62 h63 h64 h78 h79 h91 h96 h103 h106 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u27 Z3012 27) 57) 63)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s38221 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3470,Z7641,(R u1 Z4 1)⟩,⟨Z892,(R Z4572 u106 106),Z892,Z892⟩,⟨(R u65 Z1698 65),Z5672,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z6712 u64 64) u128 128),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z165 68),Z3694,Z7789,(R u68 Z165 68)⟩,⟨Z1076,Z5059,Z1076,Z1076⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5843,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2691,(R Z6997 u46 46),Z2691,Z2691⟩⟩,⟨⟨(R u68 Z379 68),Z3880,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 Z1217 96),Z5204,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u103 Z2061 103),(R Z6234 u80 80),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u117 Z2785 117),(R (R Z7237 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u78 Z633 78),Z4291,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u27 Z1403 27),(R Z5379 u106 106),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2243,Z6494,Z2243,Z2243⟩,⟨(R (R (R Z3074 u58 58) u59 59) u64 64),(R Z7463 u80 80),(R (R (R Z3074 u58 58) u59 59) u64 64),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3538,Z7688,(R u65 Z25 65)⟩,⟨Z940,Z4606,Z940,Z940⟩,⟨Z1761,Z5695,Z1761,Z1761⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6779 u80 80),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z202 65),Z3738,(R (R Z7817 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1110,Z5085,Z1110,Z1110⟩,⟨Z1959,Z5990,Z1959,Z1959⟩,⟨Z2709,(R (R Z7052 u64 64) u128 128),Z2709,Z2709⟩⟩,⟨⟨(R u65 Z430 65),Z4160,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1271 121),Z5254,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2095 57),(R Z6302 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R (R Z7291 u64 64) u128 128),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u78 Z698 78),Z4387,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R Z1471 u61 61),Z5404,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2285,Z6558,Z2285,Z2285⟩,⟨(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R (R Z7500 u64 64) u128 128),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3583,(R (R Z7731 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z986 4),Z4636,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u103 Z1808 103),(R Z5770 u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2609,Z6831,Z2609,Z2609⟩⟩,⟨⟨(R u78 Z263 78),Z3795,(R (R Z7848 u64 64) u128 128),(R u78 Z263 78)⟩,⟨Z1134,(R Z5148 u106 106),Z1134,Z1134⟩,⟨(R u103 Z2004 103),Z6082,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u53 Z2732 53),(R (R Z7117 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u79 Z532 79),Z4199,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1319,Z5288,Z1319,Z1319⟩,⟨(R (R Z2162 u46 46) u58 58),Z6370,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R Z2910 u128 128),(R Z7388 u46 46),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4473 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u96 Z1528 96),(R Z5545 u106 106),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2322,(R (R Z6626 u64 64) u128 128),Z2322,Z2322⟩,⟨Z3351,(R (R Z7545 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3635,(R (R Z7762 u64 64) u128 128),(R u4 Z148 4)⟩,⟨(R u53 Z1027 53),Z4674,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1854 68),Z5804,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2666,(R (R Z6916 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨Z334,Z3840,Z334,Z334⟩,⟨Z1178,Z5169,Z1178,Z1178⟩,⟨(R u103 Z2025 103),Z6162,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 Z2751 117),Z7164,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z586 68),Z4234,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1340,Z5334,Z1340,Z1340⟩,⟨Z2220,(R Z6434 u46 46),Z2220,Z2220⟩,⟨(R u121 Z2941 121),(R Z7434 u80 80),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4502,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u79 Z1593 79),Z5567,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u63 Z2413 63),(R Z6674 u46 46),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3390,Z7586,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3485,Z7660,(R u1 Z11 1)⟩,⟨Z901,(R Z4579 u106 106),Z901,Z901⟩,⟨Z1712,Z5676,Z1712,Z1712⟩,⟨Z2482,(R (R Z6730 u64 64) u128 128),Z2482,Z2482⟩⟩,⟨⟨(R u68 Z169 68),Z3712,(R (R Z7796 u64 64) u128 128),(R u68 Z169 68)⟩,⟨Z1087,Z5068,Z1087,Z1087⟩,⟨(R u117 Z1917 117),Z5854,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2695,(R (R Z7015 u64 64) u128 128),Z2695,Z2695⟩⟩,⟨⟨(R u1 Z392 1),Z3884,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1222 96),Z5226,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u103 Z2066 103),Z6254,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2806,(R Z7253 u46 46),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z638 79),Z4296,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u96 Z1432 96),Z5386,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2248,Z6510,Z2248,Z2248⟩,⟨Z3092,(R (R Z7470 u46 46) u80 80),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3548,(R Z7701 u46 46),(R u65 Z29 65)⟩,⟨(R Z964 u91 91),Z4612,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1765,(R Z5753 u106 106),Z1765,Z1765⟩,⟨Z2560,(R (R (R Z6792 u64 64) u80 80) u128 128),Z2560,Z2560⟩⟩,⟨⟨(R u65 Z212 65),Z3759,(R Z7827 u46 46),(R u65 Z212 65)⟩,⟨Z1116,Z5107,Z1116,Z1116⟩,⟨Z1964,Z6006,Z1964,Z1964⟩,⟨Z2715,(R Z7071 u80 80),Z2715,Z2715⟩⟩,⟨⟨(R Z461 u14 14),Z4166,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1288,(R Z5270 u106 106),Z1288,Z1288⟩,⟨(R u121 Z2125 121),(R Z6326 u80 80),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2881 u64 64),(R (R (R Z7306 u64 64) u80 80) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),Z4393,(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨Z1495,Z5412,Z1495,Z1495⟩,⟨(R Z2291 u106 106),(R (R Z6568 u64 64) u128 128),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R (R Z7511 u64 64) u128 128),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3591,(R Z7737 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z999 68),Z4651,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1825 4),(R Z5776 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2623,(R Z6852 u46 46),Z2623,Z2623⟩⟩,⟨⟨Z277,Z3803,(R (R Z7852 u64 64) u128 128),Z277⟩,⟨Z1151,(R Z5152 u106 106),Z1151,Z1151⟩,⟨(R u103 Z2009 103),(R Z6110 u80 80),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 Z2738 117),(R Z7124 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4214 u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1326,Z5294,Z1326,Z1326⟩,⟨Z2196,Z6382,Z2196,Z2196⟩,⟨(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R (R (R Z7394 u46 46) u64 64) u128 128),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨(R (R u79 Z755 79) u80 80),Z4478,(R (R u79 Z755 79) u80 80),(R (R u79 Z755 79) u80 80)⟩,⟨(R u96 Z1537 96),Z5551,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2345,(R Z6638 u46 46),Z2345,Z2345⟩,⟨Z3357,(R (R Z7560 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3644,(R (R Z7768 u64 64) u128 128),(R u4 Z153 4)⟩,⟨(R u53 Z1039 53),Z4680,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u68 Z1862 68),Z5817,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2673,(R Z6940 u80 80),Z2673,Z2673⟩⟩,⟨⟨(R u4 Z341 4),Z3860,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1182,Z5175,Z1182,Z1182⟩,⟨(R u103 Z2029 103),(R Z6174 u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u62 (R u53 Z2755 53) 62),(R (R Z7171 u64 64) u128 128),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨Z599,Z4244,Z599,Z599⟩,⟨(R u27 Z1347 27),Z5354,(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨Z2224,(R (R Z6448 u64 64) u128 128),Z2224,Z2224⟩,⟨(R u121 Z2945 121),(R Z7444 u80 80),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4556 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u96 Z1643 96),Z5573,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u103 Z2432 103),(R (R Z6686 u64 64) u128 128),(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3417,Z7597,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3491,Z7671,(R u1 Z15 1)⟩,⟨Z914,Z4592,Z914,Z914⟩,⟨Z1729,Z5682,Z1729,Z1729⟩,⟨(R (R Z2503 u80 80) u128 128),Z6738,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩⟩,⟨⟨(R u68 Z173 68),Z3725,(R (R Z7802 u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z1094,Z5076,Z1094,Z1094⟩,⟨(R Z1945 u46 46),Z5958,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2699,(R Z7027 u46 46),Z2699,Z2699⟩⟩,⟨⟨(R u1 Z405 1),Z4122,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u96 Z1228 96),Z5230,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2071,Z6274,Z2071,Z2071⟩,⟨(R u63 (R u53 Z2817 53) 63),(R (R Z7271 u64 64) u128 128),(R u63 (R u53 Z2817 53) 63),(R u63 (R u53 Z2817 53) 63)⟩⟩,⟨⟨(R u78 Z684 78),Z4302,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u96 Z1439 96),Z5392,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2264,(R (R Z6530 u64 64) u128 128),Z2264,Z2264⟩,⟨(R Z3099 u128 128),(R (R (R Z7478 u64 64) u80 80) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3568,(R (R Z7711 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R Z969 u91 91),Z4626,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1790 u39 39),(R Z5758 u106 106),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R Z2585 u58 58),Z6809,(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨Z225,Z3776,(R (R Z7836 u64 64) u128 128),Z225⟩,⟨Z1122,Z5112,Z1122,Z1122⟩,⟨Z1969,Z6022,Z1969,Z1969⟩,⟨(R u53 Z2721 53),(R (R (R Z7081 u64 64) u80 80) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u78 Z467 78),Z4172,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1302,(R Z5274 u106 106),Z1302,Z1302⟩,⟨Z2138,(R Z6342 u80 80),Z2138,Z2138⟩,⟨Z2897,(R (R Z7352 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R u79 Z743 79),Z4400,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1499,Z5525,Z1499,Z1499⟩,⟨Z2295,Z6594,Z2295,Z2295⟩,⟨(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z7519,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3596,(R (R Z7747 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1008 68),Z4656,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1833 4),Z5789,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2649,(R (R Z6868 u64 64) u128 128),Z2649,Z2649⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3827,(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨Z1158,Z5158,Z1158,Z1158⟩,⟨(R u103 Z2013 103),Z6126,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2742 117),Z7131,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z560 4),Z4222,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1330,Z5300,Z1330,Z1330⟩,⟨Z2207,(R (R Z6398 u64 64) u128 128),Z2207,Z2207⟩,⟨(R u121 Z2933 121),(R Z7401 u80 80),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4485,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1553,Z5555,Z1553,Z1553⟩,⟨(R u78 Z2378 78),(R (R Z6652 u64 64) u128 128),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3375,(R (R Z7565 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3651,(R Z7778 u46 46),(R u4 Z157 4)⟩,⟨(R u117 Z1058 117),Z4694,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1871,Z5823,Z1871,Z1871⟩,⟨Z2679,(R (R Z6958 u64 64) u128 128),Z2679,Z2679⟩⟩,⟨⟨(R u4 Z351 4),Z3868,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1203 u32 32),Z5183,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2052 u39 39),Z6206,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u53 Z2759 53),(R Z7191 u80 80),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4274 u106 106),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u27 Z1358 27),Z5359,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2235,Z6470,Z2235,Z2235⟩,⟨(R (R Z2998 u106 106) u126 126),(R Z7450 u80 80),(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩,⟨⟨Z865,(R Z4562 u106 106),Z865,Z865⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),Z5581,(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨(R u79 Z2440 79),(R Z6694 u46 46),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3424,(R (R Z7611 u64 64) u128 128),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,(R (R Z7681 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u27 Z919 27),Z4599,(R u27 Z919 27),(R u27 Z919 27)⟩,⟨Z1739,Z5689,Z1739,Z1739⟩,⟨Z2507,(R Z6760 u46 46),Z2507,Z2507⟩⟩,⟨⟨(R u1 Z180 1),Z3732,(R (R Z7811 u64 64) u128 128),(R u1 Z180 1)⟩,⟨Z1101,Z5081,Z1101,Z1101⟩,⟨(R Z1950 u46 46),Z5974,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2704,(R (R Z7036 u64 64) u128 128),Z2704,Z2704⟩⟩,⟨⟨(R u65 Z422 65),Z4142,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1242 57),Z5249,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2082,(R (R Z6290 u64 64) u128 128),Z2082,Z2082⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z7283 u46 46),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u78 Z688 78),Z4376,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1453,Z5398,Z1453,Z1453⟩,⟨Z2274,Z6542,Z2274,Z2274⟩,⟨(R Z3103 u128 128),(R (R (R (R Z7485 u46 46) u64 64) u80 80) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3577,(R (R Z7726 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z978 4),Z4631,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1799,(R Z5764 u106 106),Z1799,Z1799⟩,⟨Z2605,Z6823,Z2605,Z2605⟩⟩,⟨⟨Z251,Z3784,(R (R Z7842 u64 64) u128 128),Z251⟩,⟨Z1126,Z5131,Z1126,Z1126⟩,⟨Z1973,Z6050,Z1973,Z1973⟩,⟨(R u53 Z2726 53),(R Z7091 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z493,Z4190,Z493,Z493⟩,⟨(R Z1313 u58 58),Z5282,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6354,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R Z2906 u128 128),(R (R Z7369 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u79 Z747 79),Z4404,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u62 Z1509 62),Z5529,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6602,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3319,Z7525,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3613,Z7756,(R u4 Z144 4)⟩,⟨(R u68 Z1015 68),Z4662,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1838 4),Z5796,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2661,(R (R Z6882 u64 64) u128 128),Z2661,Z2661⟩⟩,⟨⟨(R u79 Z321 79),Z3833,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1165,Z5165,Z1165,Z1165⟩,⟨(R u103 Z2021 103),Z6142,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2747 117),(R Z7148 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z566 4),Z4228,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1336,(R Z5330 u106 106),Z1336,Z1336⟩,⟨(R Z2215 u59 59),Z6410,(R Z2215 u59 59),(R Z2215 u59 59)⟩,⟨(R u121 Z2937 121),(R Z7427 u80 80),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4493,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u63 (R u27 Z1571 27) 63),Z5561,(R u63 (R u27 Z1571 27) 63),(R u63 (R u27 Z1571 27) 63)⟩,⟨Z2401,Z6666,Z2401,Z2401⟩,⟨Z3382,Z7576,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3689,Z7784,(R u68 Z161 68)⟩,⟨(R u117 Z1065 117),Z4700,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5832,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2684,(R (R Z6981 u64 64) u128 128),Z2684,Z2684⟩⟩,⟨⟨(R u68 Z366 68),Z3876,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1212,(R Z5198 u106 106),Z1212,Z1212⟩,⟨(R u103 Z2057 103),Z6222,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u53 Z2763 53),(R (R Z7214 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4285,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R (R u27 Z1367 27) u59 59),(R Z5375 u106 106),(R (R u27 Z1367 27) u59 59),(R (R u27 Z1367 27) u59 59)⟩,⟨Z2239,(R (R Z6489 u64 64) u128 128),Z2239,Z2239⟩,⟨(R (R Z3050 u91 91) u127 127),(R (R Z7457 u46 46) u80 80),(R (R Z3050 u91 91) u127 127),(R (R Z3050 u91 91) u127 127)⟩⟩,⟨⟨Z882,(R Z4567 u106 106),Z882,Z882⟩,⟨(R u1 Z1677 1),(R Z5666 u106 106),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2459,Z6702,Z2459,Z2459⟩,⟨Z3441,(R Z7627 u46 46),Z3441,Z3441⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3471,(R (R Z7642 u64 64) u128 128),(R u1 Z7 1)⟩,⟨Z894,(R Z4574 u106 106),Z894,Z894⟩,⟨(R u65 Z1700 65),Z5673,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6716 u80 80),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z166 68),Z3696,(R (R Z7790 u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1081,(R Z5063 u106 106),Z1081,Z1081⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5844,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2692,(R (R Z7000 u64 64) u128 128),Z2692,Z2692⟩⟩,⟨⟨(R Z384 u80 80),Z3881,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1218,Z5205,Z1218,Z1218⟩,⟨(R u103 Z2062 103),Z6238,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u117 Z2786 117),Z7243,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u78 Z634 78),Z4292,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u27 Z1404 27),Z5382,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2244,Z6501,Z2244,Z2244⟩,⟨(R (R (R Z3075 u58 58) u59 59) u64 64),(R (R Z7464 u46 46) u80 80),(R (R (R Z3075 u58 58) u59 59) u64 64),(R (R (R Z3075 u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3539,Z7691,(R u65 Z26 65)⟩,⟨Z944,Z4608,Z944,Z944⟩,⟨(R Z1762 u106 106),Z5698,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6781 u80 80),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z206 65),Z3739,Z7821,(R u65 Z206 65)⟩,⟨Z1113,Z5103,Z1113,Z1113⟩,⟨Z1961,Z5994,Z1961,Z1961⟩,⟨Z2710,(R (R Z7067 u64 64) u128 128),Z2710,Z2710⟩⟩,⟨⟨(R u65 Z431 65),Z4161,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1279 121),Z5255,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2102 57),(R Z6306 u80 80),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2859,(R (R Z7292 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z4388,(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R Z1472 u61 61),Z5405,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2287,Z6562,Z2287,Z2287⟩,⟨(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),Z7501,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3585,(R (R Z7732 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z987 4),Z4638,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1815,(R Z5771 u106 106),Z1815,Z1815⟩,⟨Z2610,(R Z6835 u46 46),Z2610,Z2610⟩⟩,⟨⟨(R u78 Z268 78),Z3799,(R Z7849 u46 46),(R u78 Z268 78)⟩,⟨Z1135,(R Z5149 u106 106),Z1135,Z1135⟩,⟨(R u103 Z2005 103),(R (R Z6098 u64 64) u128 128),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u53 Z2735 53),Z7119,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z543 u91 91),Z4200,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1320,Z5289,Z1320,Z1320⟩,⟨Z2189,Z6372,Z2189,Z2189⟩,⟨(R Z2911 u128 128),Z7389,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R (R u79 Z752 79) u80 80),(R Z4474 u106 106),(R (R u79 Z752 79) u80 80),(R (R u79 Z752 79) u80 80)⟩,⟨(R u96 (R u78 Z1529 78) 96),(R Z5546 u106 106),(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨Z2325,(R (R Z6628 u64 64) u128 128),Z2325,Z2325⟩,⟨Z3352,(R (R Z7551 u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3637,(R Z7763 u46 46),(R u4 Z149 4)⟩,⟨(R u53 Z1032 53),Z4676,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1857 68),Z5807,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2667,(R Z6928 u46 46),Z2667,Z2667⟩⟩,⟨⟨(R u4 Z335 4),Z3854,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1179,Z5172,Z1179,Z1179⟩,⟨(R u103 Z2026 103),(R (R Z6166 u64 64) u128 128),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 Z2752 117),(R (R Z7166 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z587 68),Z4238,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u27 Z1342 27),Z5336,(R u27 Z1342 27),(R u27 Z1342 27)⟩,⟨Z2221,Z6438,Z2221,Z2221⟩,⟨(R u121 Z2942 121),(R Z7439 u80 80),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4504,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 Z1633 96),Z5568,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2428,Z6677,Z2428,Z2428⟩,⟨Z3412,(R (R Z7587 u64 64) u128 128),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3486,Z7662,(R u1 Z12 1)⟩,⟨Z908,(R Z4580 u106 106),Z908,Z908⟩,⟨Z1717,Z5677,Z1717,Z1717⟩,⟨Z2485,Z6732,Z2485,Z2485⟩⟩,⟨⟨(R u68 Z170 68),Z3713,Z7797,(R u68 Z170 68)⟩,⟨Z1088,Z5069,Z1088,Z1088⟩,⟨Z1924,Z5857,Z1924,Z1924⟩,⟨Z2696,(R Z7018 u46 46),Z2696,Z2696⟩⟩,⟨⟨(R u1 Z395 1),Z3885,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u96 Z1223 96),Z5227,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2067,Z6258,Z2067,Z2067⟩,⟨(R u53 Z2807 53),(R (R Z7256 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u79 Z640 79),Z4298,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u96 Z1433 96),Z5387,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2253,Z6514,Z2253,Z2253⟩,⟨Z3093,(R Z7472 u80 80),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3550,(R (R Z7704 u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z966,Z4621,Z966,Z966⟩,⟨(R Z1787 u39 39),(R Z5754 u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2576,Z6796,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z213 65),Z3762,(R (R (R Z7829 u46 46) u64 64) u128 128),(R u65 Z213 65)⟩,⟨Z1118,Z5108,Z1118,Z1118⟩,⟨Z1965,Z6010,Z1965,Z1965⟩,⟨Z2716,(R Z7072 u80 80),Z2716,Z2716⟩⟩,⟨⟨(R Z462 u14 14),Z4168,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1294,(R Z5271 u106 106),Z1294,Z1294⟩,⟨(R u121 Z2126 121),(R Z6330 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2883 u64 64),(R (R Z7319 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z703 78),Z4394,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1496,(R Z5522 u106 106),Z1496,Z1496⟩,⟨(R Z2292 u106 106),Z6578,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u63 Z3231 63),Z7513,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3593,Z7739,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1002 68),Z4652,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1827 4),(R Z5779 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2634 u59 59),(R (R Z6855 u64 64) u128 128),(R Z2634 u59 59),(R Z2634 u59 59)⟩⟩,⟨⟨Z281,Z3806,Z281,Z281⟩,⟨Z1153,(R Z5153 u106 106),Z1153,Z1153⟩,⟨(R u103 Z2010 103),Z6114,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2739 117),Z7125,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4216 u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1327,Z5295,Z1327,Z1327⟩,⟨Z2198,(R Z6386 u46 46),Z2198,Z2198⟩,⟨(R u121 Z2930 121),(R (R Z7396 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R u79 Z756 79) u80 80),Z4480,(R (R u79 Z756 79) u80 80),(R (R u79 Z756 79) u80 80)⟩,⟨(R u96 (R u78 Z1538 78) 96),Z5552,(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨Z2346,Z6642,Z2346,Z2346⟩,⟨Z3359,(R Z7561 u46 46),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3645,Z7771,(R u4 Z154 4)⟩,⟨(R u53 Z1043 53),Z4683,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1863 68),Z5818,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2674,(R (R Z6942 u46 46) u80 80),Z2674,Z2674⟩⟩,⟨⟨(R u4 Z345 4),Z3861,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1186,Z5178,Z1186,Z1186⟩,⟨Z2030,Z6178,Z2030,Z2030⟩,⟨(R u53 Z2756 53),(R (R Z7172 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z619,Z4258,Z619,Z619⟩,⟨(R u27 Z1349 27),Z5355,(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2225,Z6450,Z2225,Z2225⟩,⟨(R u121 Z2974 121),(R Z7447 u80 80),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4558 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u96 (R Z1653 u80 80) 96),Z5574,(R u96 (R Z1653 u80 80) 96),(R u96 (R Z1653 u80 80) 96)⟩,⟨(R u79 Z2434 79),(R (R Z6688 u64 64) u128 128),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3418,(R Z7601 u46 46),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3493,(R (R Z7672 u64 64) u128 128),(R u1 Z16 1)⟩,⟨Z915,Z4593,Z915,Z915⟩,⟨Z1734,Z5683,Z1734,Z1734⟩,⟨(R (R Z2504 u80 80) u128 128),Z6740,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩⟩,⟨⟨(R u68 Z174 68),Z3726,Z7806,(R u68 Z174 68)⟩,⟨Z1098,(R Z5078 u106 106),Z1098,Z1098⟩,⟨(R Z1946 u46 46),Z5962,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2700,(R (R Z7030 u64 64) u128 128),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z415 65),Z4126,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1231,Z5231,Z1231,Z1231⟩,⟨Z2072,(R Z6278 u46 46),Z2072,Z2072⟩,⟨(R u53 Z2819 53),(R Z7274 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u78 Z685 78),Z4303,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1444 u91 91),Z5393,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2267,(R (R Z6532 u64 64) u128 128),Z2267,Z2267⟩,⟨(R Z3100 u128 128),(R (R Z7479 u46 46) u80 80),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3570,(R (R Z7717 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z970,Z4628,Z970,Z970⟩,⟨Z1793,(R Z5761 u106 106),Z1793,Z1793⟩,⟨Z2598,(R (R Z6817 u64 64) u128 128),Z2598,Z2598⟩⟩,⟨⟨Z228,Z3778,(R Z7837 u46 46),Z228⟩,⟨Z1123,(R Z5128 u106 106),Z1123,Z1123⟩,⟨Z1970,(R (R Z6026 u64 64) u128 128),Z1970,Z1970⟩,⟨(R u53 Z2722 53),Z7086,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u78 Z472 78),Z4174,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1305,Z5277,Z1305,Z1305⟩,⟨Z2140,(R (R (R Z6346 u64 64) u80 80) u128 128),Z2140,Z2140⟩,⟨Z2898,(R Z7358 u46 46),Z2898,Z2898⟩⟩,⟨⟨(R u79 Z744 79),Z4401,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1500,Z5526,Z1500,Z1500⟩,⟨Z2308,(R (R Z6597 u64 64) u128 128),Z2308,Z2308⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7520,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3599,(R (R Z7753 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1010 68),Z4657,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1834 4),Z5790,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2658,(R (R Z6873 u64 64) u128 128),Z2658,Z2658⟩⟩,⟨⟨(R u79 Z315 79),Z3828,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1160,Z5159,Z1160,Z1160⟩,⟨(R u103 Z2014 103),Z6130,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 Z2743 117),(R (R Z7136 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z561 4),Z4223,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1331,Z5303,Z1331,Z1331⟩,⟨(R Z2210 u59 59),(R (R Z6400 u64 64) u128 128),(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨(R u121 Z2934 121),(R (R (R Z7410 u64 64) u80 80) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z4486,(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u27 Z1564 27),Z5556,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u78 Z2383 78),Z6654,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3376,(R (R Z7566 u64 64) u128 128),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3674,(R (R Z7781 u64 64) u128 128),(R u4 Z158 4)⟩,⟨(R u117 Z1059 117),Z4696,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1879 53),Z5824,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2680,(R (R Z6970 u64 64) u128 128),Z2680,Z2680⟩⟩,⟨⟨(R u4 Z352 4),Z3873,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1207 u32 32),Z5187,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2053 u39 39),Z6210,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u53 Z2760 53),(R Z7197 u80 80),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4275 u106 106),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R (R u27 Z1363 27) u59 59),Z5360,(R (R u27 Z1363 27) u59 59),(R (R u27 Z1363 27) u59 59)⟩,⟨Z2236,Z6474,Z2236,Z2236⟩,⟨(R u121 Z3027 121),(R (R (R Z7452 u64 64) u80 80) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z869,(R Z4563 u106 106),Z869,Z869⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z5663 u106 106),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R u103 (R u79 Z2442 79) 103),(R (R (R Z6697 u46 46) u64 64) u128 128),(R u103 (R u79 Z2442 79) 103),(R u103 (R u79 Z2442 79) 103)⟩,⟨Z3425,(R (R Z7617 u64 64) u128 128),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3527,(R (R (R Z7684 u46 46) u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u27 Z922 27),Z4600,(R u27 Z922 27),(R u27 Z922 27)⟩,⟨Z1744,Z5690,Z1744,Z1744⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6763 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u1 Z186 1),Z3733,(R (R (R Z7814 u46 46) u64 64) u128 128),(R u1 Z186 1)⟩,⟨Z1103,Z5082,Z1103,Z1103⟩,⟨Z1952,Z5978,Z1952,Z1952⟩,⟨Z2705,(R Z7038 u80 80),Z2705,Z2705⟩⟩,⟨⟨(R u65 Z424 65),(R Z4150 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5250,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2083,(R (R Z6292 u64 64) u128 128),Z2083,Z2083⟩,⟨(R u117 Z2836 117),(R (R Z7286 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4382 u106 106),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1459,Z5399,Z1459,Z1459⟩,⟨Z2275,Z6546,Z2275,Z2275⟩,⟨(R Z3104 u128 128),(R (R (R Z7487 u64 64) u80 80) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3578,(R Z7727 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z980 4),Z4632,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u103 Z1802 103),(R Z5765 u106 106),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2606,(R Z6825 u46 46),Z2606,Z2606⟩⟩,⟨⟨(R Z253 u14 14),Z3786,(R Z7843 u46 46),(R Z253 u14 14)⟩,⟨Z1127,Z5132,Z1127,Z1127⟩,⟨Z1974,Z6054,Z1974,Z1974⟩,⟨(R u53 Z2728 53),(R (R Z7094 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z515 u15 15),Z4192,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1315,Z5285,Z1315,Z1315⟩,⟨(R (R Z2159 u46 46) u58 58),Z6358,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R Z2907 u128 128),(R Z7379 u46 46),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u79 Z748 79),Z4406,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u62 Z1518 62),(R Z5542 u106 106),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6606,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3331,(R (R Z7530 u64 64) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3620,(R (R Z7758 u64 64) u128 128),(R u4 Z145 4)⟩,⟨(R u68 Z1016 68),Z4663,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1848 68),Z5797,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2662,(R (R Z6883 u64 64) u128 128),Z2662,Z2662⟩⟩,⟨⟨(R u103 (R u79 Z322 79) 103),Z3835,(R u103 (R u79 Z322 79) 103),(R u103 (R u79 Z322 79) 103)⟩,⟨Z1167,Z5166,Z1167,Z1167⟩,⟨(R u103 Z2022 103),Z6146,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2748 117),(R (R Z7151 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z574 68),Z4230,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1337,Z5331,Z1337,Z1337⟩,⟨Z2216,Z6422,Z2216,Z2216⟩,⟨(R u121 Z2938 121),(R Z7428 u80 80),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z811,Z4494,Z811,Z811⟩,⟨(R u96 Z1581 96),Z5562,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2402,(R (R Z6669 u64 64) u128 128),Z2402,Z2402⟩,⟨Z3384,(R (R Z7577 u64 64) u128 128),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3690,(R (R Z7786 u64 64) u128 128),(R u68 Z162 68)⟩,⟨(R u117 Z1067 117),Z4710,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1903 117),Z5838,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2688,Z6984,Z2688,Z2688⟩⟩,⟨⟨(R u68 Z367 68),Z3877,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 Z1213 96),Z5200,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u103 Z2058 103),Z6226,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u117 Z2780 117),Z7220,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4286,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1394,(R Z5376 u106 106),Z1394,Z1394⟩,⟨Z2240,(R (R Z6490 u64 64) u128 128),Z2240,Z2240⟩,⟨Z3052,(R Z7458 u80 80),Z3052,Z3052⟩⟩,⟨⟨Z885,(R Z4568 u106 106),Z885,Z885⟩,⟨(R u65 Z1689 65),(R Z5667 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2461,(R (R Z6706 u64 64) u128 128),Z2461,Z2461⟩,⟨Z3443,(R (R (R Z7629 u46 46) u64 64) u128 128),Z3443,Z3443⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3472,(R (R Z7651 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z895,(R Z4576 u106 106),Z895,Z895⟩,⟨(R u65 Z1703 65),Z5674,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6719,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z167 68),Z3707,(R (R (R Z7793 u46 46) u64 64) u128 128),(R u68 Z167 68)⟩,⟨Z1082,Z5066,Z1082,Z1082⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5847,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2693,(R Z7005 u46 46),Z2693,Z2693⟩⟩,⟨⟨Z387,Z3882,Z387,Z387⟩,⟨(R u96 Z1219 96),Z5223,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u103 Z2064 103),Z6242,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u117 Z2789 117),(R Z7244 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u78 Z635 78),Z4293,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1420 u32 32),Z5383,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2245,Z6502,Z2245,Z2245⟩,⟨Z3086,(R Z7466 u80 80),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3540,Z7694,(R u65 Z27 65)⟩,⟨Z947,Z4610,Z947,Z947⟩,⟨(R Z1763 u106 106),Z5699,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6787 u80 80),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z207 65),Z3756,(R (R Z7822 u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1114,(R Z5105 u106 106),Z1114,Z1114⟩,⟨Z1962,Z6000,Z1962,Z1962⟩,⟨Z2713,(R Z7068 u80 80),Z2713,Z2713⟩⟩,⟨⟨Z436,Z4162,Z436,Z436⟩,⟨(R u121 Z1280 121),(R Z5268 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2121 121),(R Z6310 u80 80),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2878,(R Z7295 u80 80),Z2878,Z2878⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z4390,(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R Z1473 u61 61),Z5408,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2289 u106 106),(R (R Z6565 u64 64) u128 128),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),Z7506,(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3586,Z7735,Z88⟩,⟨(R u4 Z989 4),Z4640,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1818,(R Z5774 u106 106),Z1818,Z1818⟩,⟨Z2611,(R (R Z6838 u64 64) u128 128),Z2611,Z2611⟩⟩,⟨⟨(R u78 Z269 78),Z3800,(R (R (R Z7850 u46 46) u64 64) u128 128),(R u78 Z269 78)⟩,⟨Z1137,(R Z5150 u106 106),Z1137,Z1137⟩,⟨(R u103 Z2007 103),(R (R Z6100 u64 64) u128 128),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R (R u53 Z2736 53) u61 61),Z7122,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨Z546,Z4206,Z546,Z546⟩,⟨Z1322,Z5292,Z1322,Z1322⟩,⟨Z2193,Z6374,Z2193,Z2193⟩,⟨(R u57 Z2927 57),(R (R Z7391 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R u79 Z753 79) u80 80),(R Z4475 u106 106),(R (R u79 Z753 79) u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨(R u78 Z1532 78),(R Z5547 u106 106),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2342,Z6630,Z2342,Z2342⟩,⟨Z3353,(R (R Z7556 u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3641,(R (R (R Z7765 u46 46) u64 64) u128 128),(R u4 Z150 4)⟩,⟨(R u53 Z1036 53),Z4678,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u68 Z1859 68),Z5808,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2668,(R (R Z6931 u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨(R u4 Z339 4),Z3858,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1180,Z5173,Z1180,Z1180⟩,⟨(R u103 Z2027 103),(R (R Z6168 u64 64) u128 128),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2753,(R Z7168 u46 46),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z592 68),Z4240,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u27 Z1344 27),Z5337,(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨Z2222,Z6442,Z2222,Z2222⟩,⟨(R u121 Z2943 121),(R (R Z7440 u46 46) u80 80),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4554 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 Z1634 96),Z5569,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u103 Z2429 103),Z6678,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3413,Z7588,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3488,Z7665,(R u1 Z13 1)⟩,⟨Z911,Z4590,Z911,Z911⟩,⟨Z1723,Z5680,Z1723,Z1723⟩,⟨Z2491,(R Z6733 u80 80),Z2491,Z2491⟩⟩,⟨⟨(R u68 Z171 68),Z3716,(R Z7799 u46 46),(R u68 Z171 68)⟩,⟨Z1090,Z5070,Z1090,Z1090⟩,⟨Z1931,Z5863,Z1931,Z1931⟩,⟨Z2697,(R (R Z7021 u64 64) u128 128),Z2697,Z2697⟩⟩,⟨⟨(R u1 Z396 1),Z3886,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1224,Z5228,Z1224,Z1224⟩,⟨Z2068,Z6266,Z2068,Z2068⟩,⟨(R u63 (R u53 Z2808 53) 63),(R Z7261 u46 46),(R u63 (R u53 Z2808 53) 63),(R u63 (R u53 Z2808 53) 63)⟩⟩,⟨⟨(R u79 Z641 79),Z4300,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1435,Z5390,Z1435,Z1435⟩,⟨Z2254,Z6522,Z2254,Z2254⟩,⟨Z3094,(R (R (R Z7473 u64 64) u80 80) u128 128),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3563,(R Z7708 u46 46),(R u65 Z31 65)⟩,⟨(R Z967 u91 91),Z4622,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z1788 u39 39),(R Z5755 u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2581 u58 58),Z6800,(R Z2581 u58 58),(R Z2581 u58 58)⟩⟩,⟨⟨(R u65 Z218 65),Z3763,(R (R Z7831 u64 64) u128 128),(R u65 Z218 65)⟩,⟨Z1119,Z5109,Z1119,Z1119⟩,⟨Z1966,(R Z6014 u46 46),Z1966,Z1966⟩,⟨Z2717,(R Z7077 u80 80),Z2717,Z2717⟩⟩,⟨⟨Z464,Z4169,Z464,Z464⟩,⟨Z1299,(R Z5272 u106 106),Z1299,Z1299⟩,⟨(R u121 Z2128 121),(R (R Z6334 u46 46) u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2892,(R (R Z7331 u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),Z4396,(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨Z1497,Z5523,Z1497,Z1497⟩,⟨Z2293,Z6581,Z2293,Z2293⟩,⟨(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z7516,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3594,(R (R Z7740 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1004 68),Z4653,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1828 4),(R Z5780 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2635 u59 59),(R Z6859 u46 46),(R Z2635 u59 59),(R Z2635 u59 59)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3823,(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨Z1155,(R Z5154 u106 106),Z1155,Z1155⟩,⟨(R u103 Z2011 103),Z6118,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 Z2740 117),(R (R Z7127 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4218,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1328,Z5298,Z1328,Z1328⟩,⟨Z2200,Z6390,Z2200,Z2200⟩,⟨(R u121 Z2931 121),(R (R Z7397 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u79 Z757 79),Z4482,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u96 (R u78 Z1540 78) 96),Z5553,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨Z2347,Z6646,Z2347,Z2347⟩,⟨Z3372,(R Z7562 u46 46),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3647,(R Z7772 u46 46),(R u4 Z155 4)⟩,⟨(R u117 Z1053 117),Z4684,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1864 68),Z5819,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2675,(R (R (R Z6945 u64 64) u80 80) u128 128),Z2675,Z2675⟩⟩,⟨⟨(R u4 Z346 4),Z3862,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1189,Z5179,Z1189,Z1189⟩,⟨Z2044,Z6182,Z2044,Z2044⟩,⟨(R u53 Z2757 53),(R Z7184 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4259,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u27 Z1352 27),Z5356,(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z2230,Z6454,Z2230,Z2230⟩,⟨(R u121 Z2976 121),(R Z7448 u80 80),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z859,(R Z4559 u106 106),Z859,Z859⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),Z5577,(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨(R u103 (R u79 Z2436 79) 103),(R Z6690 u46 46),(R u103 (R u79 Z2436 79) 103),(R u103 (R u79 Z2436 79) 103)⟩,⟨Z3420,(R (R Z7604 u64 64) u128 128),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3495,(R Z7674 u46 46),(R u1 Z18 1)⟩,⟨Z916,Z4594,Z916,Z916⟩,⟨Z1735,Z5684,Z1735,Z1735⟩,⟨(R (R Z2505 u80 80) u128 128),(R Z6744 u46 46),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩⟩,⟨⟨Z175,Z3727,(R (R Z7807 u64 64) u128 128),Z175⟩,⟨Z1099,Z5079,Z1099,Z1099⟩,⟨(R Z1948 u46 46),Z5966,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2701,(R (R (R Z7033 u46 46) u64 64) u128 128),Z2701,Z2701⟩⟩,⟨⟨(R u65 Z418 65),Z4134,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1235,Z5232,Z1235,Z1235⟩,⟨Z2073,Z6282,Z2073,Z2073⟩,⟨(R u63 (R u53 Z2821 53) 63),(R (R Z7277 u64 64) u128 128),(R u63 (R u53 Z2821 53) 63),(R u63 (R u53 Z2821 53) 63)⟩⟩,⟨⟨(R u78 Z686 78),Z4304,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1447,Z5394,Z1447,Z1447⟩,⟨Z2268,Z6533,Z2268,Z2268⟩,⟨(R Z3101 u128 128),(R (R (R Z7482 u64 64) u80 80) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3574,(R (R Z7722 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z973 4),Z4629,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u103 Z1796 103),(R Z5762 u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2600,Z6821,Z2600,Z2600⟩⟩,⟨⟨(R Z249 u14 14),Z3780,(R (R (R Z7839 u46 46) u64 64) u128 128),(R Z249 u14 14)⟩,⟨Z1124,Z5129,Z1124,Z1124⟩,⟨Z1971,(R (R Z6028 u64 64) u128 128),Z1971,Z1971⟩,⟨(R u53 Z2724 53),Z7087,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u78 Z478 78),Z4176,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1310 u58 58),Z5278,(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2145,(R (R (R Z6348 u64 64) u80 80) u128 128),Z2145,Z2145⟩,⟨Z2901,(R (R Z7361 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u79 Z745 79),Z4402,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1505,Z5527,Z1505,Z1505⟩,⟨Z2313,(R (R Z6598 u64 64) u128 128),Z2313,Z2313⟩,⟨(R u63 (R (R Z3237 u59 59) u61 61) 63),(R (R Z7521 u64 64) u128 128),(R u63 (R (R Z3237 u59 59) u61 61) 63),(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3601,Z7754,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1012 68),Z4658,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1836 4),Z5791,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2659,(R (R Z6877 u64 64) u128 128),Z2659,Z2659⟩⟩,⟨⟨(R u103 (R u79 Z316 79) 103),Z3829,(R u103 (R u79 Z316 79) 103),(R u103 (R u79 Z316 79) 103)⟩,⟨Z1161,Z5161,Z1161,Z1161⟩,⟨(R u103 Z2016 103),Z6134,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u117 Z2744 117),(R Z7141 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z563 4),Z4224,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1334,Z5307,Z1334,Z1334⟩,⟨(R Z2212 u59 59),Z6402,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R u121 Z2935 121),(R (R (R Z7422 u64 64) u80 80) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),Z4488,(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R u63 (R u27 Z1566 27) 63),Z5559,(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨(R u78 Z2389 78),(R Z6658 u46 46),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3378,Z7567,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3675,Z7782,(R u68 Z159 68)⟩,⟨(R u117 Z1062 117),Z4697,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1888 53),Z5825,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2681,Z6976,Z2681,Z2681⟩⟩,⟨⟨(R u4 Z353 4),Z3874,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1208 u32 32),Z5194,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2055 u39 39),Z6214,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u62 (R u53 Z2761 53) 62),(R (R Z7198 u46 46) u80 80),(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4278,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R (R u27 Z1364 27) u59 59),(R Z5373 u106 106),(R (R u27 Z1364 27) u59 59),(R (R u27 Z1364 27) u59 59)⟩,⟨Z2237,(R Z6478 u46 46),Z2237,Z2237⟩,⟨(R u121 Z3028 121),(R Z7455 u80 80),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z875,(R Z4564 u106 106),Z875,Z875⟩,⟨Z1659,(R Z5664 u106 106),Z1659,Z1659⟩,⟨(R u103 (R u79 Z2445 79) 103),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u103 (R u79 Z2445 79) 103),(R u103 (R u79 Z2445 79) 103)⟩,⟨Z3427,(R (R Z7622 u64 64) u128 128),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3531,(R (R Z7686 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u27 Z928 27),Z4601,(R u27 Z928 27),(R u27 Z928 27)⟩,⟨Z1750,Z5693,Z1750,Z1750⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6767,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u1 Z192 1),Z3735,Z7815,(R u1 Z192 1)⟩,⟨Z1105,Z5083,Z1105,Z1105⟩,⟨Z1954,Z5982,Z1954,Z1954⟩,⟨Z2706,Z7042,Z2706,Z2706⟩⟩,⟨⟨(R u65 Z427 65),(R Z4152 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1268 121),Z5251,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2086 57),(R Z6294 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7287 u46 46),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4384 u106 106),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1461,Z5400,Z1461,Z1461⟩,⟨Z2276,Z6550,Z2276,Z2276⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R (R Z7488 u64 64) u80 80) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3581,(R Z7728 u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z982 4),Z4634,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u103 Z1803 103),(R Z5768 u106 106),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2607,(R (R Z6828 u64 64) u128 128),Z2607,Z2607⟩⟩,⟨⟨(R Z254 u14 14),Z3787,(R (R (R Z7845 u46 46) u64 64) u128 128),(R Z254 u14 14)⟩,⟨Z1128,Z5134,Z1128,Z1128⟩,⟨Z1975,Z6074,Z1975,Z1975⟩,⟨(R u53 Z2729 53),Z7098,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u79 Z520 79),Z4197,(R u79 Z520 79),(R u79 Z520 79)⟩,⟨Z1316,Z5286,Z1316,Z1316⟩,⟨(R Z2160 u58 58),Z6362,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z2908,(R (R Z7382 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u79 Z749 79),Z4408,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5543 u106 106),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6614 u46 46),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3337,(R (R Z7538 u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3632,(R Z7759 u46 46),(R u4 Z146 4)⟩,⟨Z1018,Z4664,Z1018,Z1018⟩,⟨(R u68 Z1851 68),Z5798,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2663,(R (R Z6900 u64 64) u128 128),Z2663,Z2663⟩⟩,⟨⟨(R u103 Z323 103),Z3837,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1176,Z5167,Z1176,Z1176⟩,⟨(R u103 Z2023 103),Z6150,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 Z2749 117),(R (R Z7157 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z580 68),Z4232,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1338,Z5332,Z1338,Z1338⟩,⟨Z2217,Z6426,Z2217,Z2217⟩,⟨(R u121 Z2939 121),(R (R Z7430 u46 46) u80 80),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4496,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 (R u79 Z1582 79) 96),Z5563,(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨(R u63 Z2404 63),(R (R Z6670 u64 64) u128 128),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3385,Z7579,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3691,(R Z7787 u46 46),(R u68 Z163 68)⟩,⟨(R u117 Z1069 117),Z4712,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1905 117),Z5839,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2689,(R (R Z6991 u64 64) u128 128),Z2689,Z2689⟩⟩,⟨⟨(R u68 Z372 68),Z3878,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1215,Z5201,Z1215,Z1215⟩,⟨(R u103 Z2059 103),(R (R Z6230 u64 64) u128 128),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u117 Z2782 117),(R Z7223 u46 46),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u78 Z631 78),Z4288,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u27 Z1396 27),(R Z5377 u106 106),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2241,(R (R Z6492 u64 64) u128 128),Z2241,Z2241⟩,⟨Z3072,(R (R (R Z7460 u64 64) u80 80) u128 128),Z3072,Z3072⟩⟩,⟨⟨Z887,(R Z4569 u106 106),Z887,Z887⟩,⟨(R u65 Z1692 65),(R Z5668 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2463,(R (R Z6708 u64 64) u128 128),Z2463,Z2463⟩,⟨Z3445,(R (R Z7631 u64 64) u128 128),Z3445,Z3445⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3475,(R (R Z7659 u64 64) u128 128),(R u1 Z9 1)⟩,⟨Z899,(R Z4578 u106 106),Z899,Z899⟩,⟨Z1706,Z5675,Z1706,Z1706⟩,⟨Z2481,Z6725,Z2481,Z2481⟩⟩,⟨⟨(R u68 Z168 68),Z3710,(R (R Z7795 u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z1084,Z5067,Z1084,Z1084⟩,⟨(R u117 Z1914 117),Z5853,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2694,(R (R Z7008 u64 64) u128 128),Z2694,Z2694⟩⟩,⟨⟨(R u1 Z389 1),Z3883,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1221,(R Z5225 u106 106),Z1221,Z1221⟩,⟨(R u103 Z2065 103),Z6246,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R Z2805 u126 126),(R (R Z7247 u64 64) u128 128),(R Z2805 u126 126),(R Z2805 u126 126)⟩⟩,⟨⟨(R u79 Z637 79),Z4294,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u96 Z1431 96),Z5384,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2247,Z6506,Z2247,Z2247⟩,⟨Z3088,(R (R (R Z7467 u64 64) u80 80) u128 128),Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3546,(R (R Z7696 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z956,Z4611,Z956,Z956⟩,⟨(R Z1764 u106 106),Z5702,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6789 u46 46) u80 80),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z208 65),Z3758,(R (R Z7826 u64 64) u128 128),(R u65 Z208 65)⟩,⟨Z1115,Z5106,Z1115,Z1115⟩,⟨Z1963,Z6002,Z1963,Z1963⟩,⟨Z2714,(R Z7070 u80 80),Z2714,Z2714⟩⟩,⟨⟨Z440,Z4164,Z440,Z440⟩,⟨(R Z1282 u91 91),(R Z5269 u106 106),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u121 Z2123 121),(R Z6318 u80 80),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2880 u64 64),(R (R Z7303 u46 46) u80 80),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),Z4392,(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨Z1479,Z5409,Z1479,Z1479⟩,⟨(R Z2290 u106 106),(R (R Z6566 u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),Z7510,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3589,Z7736,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z990 4),Z4650,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1822 4),(R Z5775 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2613,(R (R Z6847 u64 64) u128 128),Z2613,Z2613⟩⟩,⟨⟨(R u78 Z274 78),Z3801,(R (R (R Z7851 u46 46) u64 64) u128 128),(R u78 Z274 78)⟩,⟨Z1146,(R Z5151 u106 106),Z1146,Z1146⟩,⟨(R u103 Z2008 103),Z6102,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2737 117),Z7123,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4208,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1325,Z5293,Z1325,Z1325⟩,⟨Z2194,Z6378,Z2194,Z2194⟩,⟨(R u57 Z2928 57),(R Z7392 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R u79 Z754 79) u80 80),(R Z4476 u106 106),(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨(R u78 Z1534 78),(R Z5548 u106 106),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2344,Z6634,Z2344,Z2344⟩,⟨Z3355,Z7558,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3642,(R (R Z7767 u64 64) u128 128),(R u4 Z152 4)⟩,⟨(R u53 Z1038 53),Z4679,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1860 68),Z5811,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2671,(R Z6934 u80 80),Z2671,Z2671⟩⟩,⟨⟨(R u4 Z340 4),Z3859,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1181,Z5174,Z1181,Z1181⟩,⟨(R u103 Z2028 103),Z6170,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u53 Z2754 53),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z595 u80 80),Z4242,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R u27 Z1346 27),(R Z5353 u106 106),(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨Z2223,(R (R Z6446 u64 64) u128 128),Z2223,Z2223⟩,⟨(R u121 Z2944 121),(R (R (R Z7443 u64 64) u80 80) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4555 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 Z1637 96),Z5572,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u79 Z2431 79),Z6682,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3415,(R (R Z7596 u64 64) u128 128),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3489,(R (R Z7666 u64 64) u128 128),(R u1 Z14 1)⟩,⟨Z913,Z4591,Z913,Z913⟩,⟨Z1726,Z5681,Z1726,Z1726⟩,⟨(R Z2502 u80 80),Z6734,(R Z2502 u80 80),(R Z2502 u80 80)⟩⟩,⟨⟨(R u68 Z172 68),Z3719,Z7801,(R u68 Z172 68)⟩,⟨Z1093,Z5074,Z1093,Z1093⟩,⟨Z1937,Z5954,Z1937,Z1937⟩,⟨Z2698,(R (R Z7026 u64 64) u128 128),Z2698,Z2698⟩⟩,⟨⟨(R u1 Z398 1),Z3954,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1226 96),Z5229,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2070,Z6270,Z2070,Z2070⟩,⟨(R u53 Z2810 53),(R (R Z7264 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u78 Z683 78),Z4301,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u96 Z1438 96),Z5391,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2261,Z6526,Z2261,Z2261⟩,⟨Z3098,(R (R Z7475 u46 46) u80 80),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3566,Z7709,(R u65 Z32 65)⟩,⟨(R Z968 u91 91),Z4624,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1789,(R Z5757 u106 106),Z1789,Z1789⟩,⟨(R Z2582 u58 58),(R (R Z6805 u64 64) u128 128),(R Z2582 u58 58),(R Z2582 u58 58)⟩⟩,⟨⟨(R u65 Z219 65),Z3775,(R (R Z7832 u64 64) u128 128),(R u65 Z219 65)⟩,⟨Z1121,Z5111,Z1121,Z1121⟩,⟨Z1968,Z6018,Z1968,Z1968⟩,⟨Z2718,(R (R Z7078 u46 46) u80 80),Z2718,Z2718⟩⟩,⟨⟨(R Z466 u14 14),Z4170,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1300,(R Z5273 u106 106),Z1300,Z1300⟩,⟨(R Z2131 u106 106),(R Z6338 u80 80),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2895,(R (R Z7342 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u79 Z742 79),Z4398,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1498,Z5524,Z1498,Z1498⟩,⟨(R Z2294 u106 106),Z6582,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R Z7518 u46 46),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3595,(R Z7744 u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1006 68),Z4654,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1831 4),(R Z5783 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2639 u59 59),(R (R Z6862 u64 64) u128 128),(R Z2639 u59 59),(R Z2639 u59 59)⟩⟩,⟨⟨(R Z304 u39 39),Z3826,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1156,Z5157,Z1156,Z1156⟩,⟨(R u103 Z2012 103),Z6122,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2741 117),Z7128,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z557 4),Z4220,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1329,Z5299,Z1329,Z1329⟩,⟨Z2202,Z6394,Z2202,Z2202⟩,⟨(R u121 Z2932 121),(R Z7400 u80 80),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4484,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u78 Z1543 78),Z5554,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2376,(R (R Z6650 u64 64) u128 128),Z2376,Z2376⟩,⟨Z3373,(R (R (R Z7563 u46 46) u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3649,(R (R Z7775 u64 64) u128 128),(R u4 Z156 4)⟩,⟨(R u117 Z1056 117),Z4693,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1865,Z5820,Z1865,Z1865⟩,⟨Z2677,Z6951,Z2677,Z2677⟩⟩,⟨⟨(R u4 Z347 4),Z3866,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1195,Z5180,Z1195,Z1195⟩,⟨Z2046,Z6186,Z2046,Z2046⟩,⟨(R u62 (R u53 Z2758 53) 62),(R (R Z7187 u64 64) u128 128),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4266,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u27 Z1353 27),Z5358,(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨Z2233,Z6462,Z2233,Z2233⟩,⟨(R u121 Z2981 121),(R (R Z7449 u46 46) u80 80),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z864,(R Z4560 u106 106),Z864,Z864⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),Z5578,(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,⟨(R u103 Z2438 103),(R Z6693 u46 46),(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3422,Z7609,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3501,(R (R Z7677 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z917,Z4596,Z917,Z917⟩,⟨Z1736,Z5687,Z1736,Z1736⟩,⟨(R (R Z2506 u80 80) u128 128),(R (R Z6747 u64 64) u128 128),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩⟩,⟨⟨(R u1 Z176 1),Z3729,(R Z7808 u46 46),(R u1 Z176 1)⟩,⟨Z1100,Z5080,Z1100,Z1100⟩,⟨(R Z1949 u46 46),(R Z5970 u80 80),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2703,(R (R Z7035 u64 64) u128 128),Z2703,Z2703⟩⟩,⟨⟨(R u65 Z421 65),Z4135,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5248 u106 106),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2076,Z6286,Z2076,Z2076⟩,⟨(R u117 Z2833 117),(R (R Z7282 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u78 Z687 78),Z4374,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1450,Z5397,Z1450,Z1450⟩,⟨Z2273,Z6538,Z2273,Z2273⟩,⟨Z3102,(R (R Z7483 u46 46) u80 80),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3575,(R Z7723 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z976 4),Z4630,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u103 Z1797 103),(R Z5763 u106 106),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2602,Z6822,Z2602,Z2602⟩⟩,⟨⟨(R Z250 u14 14),Z3782,(R (R Z7841 u64 64) u128 128),(R Z250 u14 14)⟩,⟨Z1125,Z5130,Z1125,Z1125⟩,⟨Z1972,(R Z6042 u80 80),Z1972,Z1972⟩,⟨(R u53 Z2725 53),Z7089,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z490 u106 106),Z4178,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1311 u58 58),Z5281,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2151,Z6350,Z2151,Z2151⟩,⟨Z2904,(R Z7366 u46 46),Z2904,Z2904⟩⟩,⟨⟨(R u79 Z746 79),Z4403,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u62 Z1507 62),Z5528,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z6600 u64 64) u128 128),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3317,Z7522,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3603,(R Z7755 u46 46),(R u4 Z143 4)⟩,⟨(R u68 Z1013 68),Z4660,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1837 4),Z5792,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2660,(R (R (R Z6880 u46 46) u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨(R u103 Z317 103),Z3830,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1163,Z5162,Z1163,Z1163⟩,⟨(R u103 Z2018 103),Z6140,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 Z2745 117),(R (R Z7144 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z564 4),Z4226,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1335,Z5328,Z1335,Z1335⟩,⟨(R Z2213 u59 59),Z6406,(R Z2213 u59 59),(R Z2213 u59 59)⟩,⟨(R u121 Z2936 121),(R Z7426 u80 80),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4490,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u63 Z1568 63),Z5560,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R (R Z2395 u106 106) u126 126),Z6662,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨Z3380,Z7569,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3677,(R Z7783 u46 46),(R u68 Z160 68)⟩,⟨(R u117 Z1064 117),Z4698,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1891 53),Z5828,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2683,(R Z6978 u46 46),Z2683,Z2683⟩⟩,⟨⟨(R u68 Z361 68),Z3875,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1210 96),Z5196,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2056,(R Z6218 u46 46),Z2056,Z2056⟩,⟨(R u62 (R u53 Z2762 53) 62),(R (R (R Z7201 u64 64) u80 80) u128 128),(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4282,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R (R u27 Z1365 27) u59 59),(R Z5374 u106 106),(R (R u27 Z1365 27) u59 59),(R (R u27 Z1365 27) u59 59)⟩,⟨Z2238,Z6486,Z2238,Z2238⟩,⟨(R u121 Z3039 121),(R Z7456 u80 80),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z877,(R Z4566 u106 106),Z877,Z877⟩,⟨(R u1 Z1663 1),(R Z5665 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2454,(R (R (R Z6700 u46 46) u64 64) u128 128),Z2454,Z2454⟩,⟨Z3430,(R (R Z7626 u64 64) u128 128),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3536,(R (R Z7687 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u27 Z935 27),Z4604,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R Z1760 u106 106),Z5694,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z6778 u64 64) u128 128),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u1 Z193 1),Z3737,(R (R Z7816 u64 64) u128 128),(R u1 Z193 1)⟩,⟨Z1108,Z5084,Z1108,Z1108⟩,⟨Z1957,Z5986,Z1957,Z1957⟩,⟨Z2707,(R Z7049 u46 46),Z2707,Z2707⟩⟩,⟨⟨(R u65 Z428 65),Z4158,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1270 121),Z5252,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2089 57),(R Z6298 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2845 117),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u78 Z697 78),Z4386,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R Z1469 u61 61),Z5403,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2278,(R Z6554 u46 46),Z2278,Z2278⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7492,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3582,(R (R (R Z7729 u46 46) u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z984 4),Z4635,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1805,(R Z5769 u106 106),Z1805,Z1805⟩,⟨Z2608,Z6829,Z2608,Z2608⟩⟩,⟨⟨(R u78 Z262 78),Z3789,(R (R Z7847 u64 64) u128 128),(R u78 Z262 78)⟩,⟨Z1129,Z5135,Z1129,Z1129⟩,⟨Z1976,Z6078,Z1976,Z1976⟩,⟨(R u53 Z2731 53),(R (R Z7106 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u79 Z526 79),Z4198,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1317,Z5287,Z1317,Z1317⟩,⟨(R (R Z2161 u46 46) u58 58),Z6366,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R Z2909 u128 128),(R (R Z7387 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u79 Z750 79),Z4410,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u96 Z1527 96),(R Z5544 u106 106),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R Z2321 u61 61),Z6622,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3341,(R Z7542 u46 46),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3633,Z7760,(R u4 Z147 4)⟩,⟨Z1023,Z4673,Z1023,Z1023⟩,⟨(R u68 Z1853 68),Z5799,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2665,(R Z6913 u46 46),Z2665,Z2665⟩⟩,⟨⟨(R u103 (R u79 Z327 79) 103),Z3839,(R u103 (R u79 Z327 79) 103),(R u103 (R u79 Z327 79) 103)⟩,⟨Z1177,Z5168,Z1177,Z1177⟩,⟨(R u103 Z2024 103),(R Z6154 u46 46),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2750 117),(R (R Z7162 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z581 68),Z4233,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1339,Z5333,Z1339,Z1339⟩,⟨Z2219,Z6430,Z2219,Z2219⟩,⟨(R u121 Z2940 121),(R (R (R Z7433 u64 64) u80 80) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z833,Z4498,Z833,Z833⟩,⟨(R u96 (R u79 Z1587 79) 96),Z5566,(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨(R u63 Z2407 63),(R (R Z6672 u64 64) u128 128),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3386,(R Z7584 u46 46),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3692,Z7788,(R u68 Z164 68)⟩,⟨Z1070,Z5057,Z1070,Z1070⟩,⟨(R u117 Z1907 117),Z5840,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2690,Z6993,Z2690,Z2690⟩⟩,⟨⟨(R u68 Z373 68),Z3879,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1216 96),Z5202,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u103 Z2060 103),(R (R Z6232 u64 64) u128 128),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u117 Z2783 117),(R (R Z7226 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u78 Z632 78),Z4290,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u27 Z1398 27),(R Z5378 u106 106),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2242,Z6493,Z2242,Z2242⟩,⟨(R (R (R Z3073 u58 58) u59 59) u64 64),(R Z7461 u80 80),(R (R (R Z3073 u58 58) u59 59) u64 64),(R (R (R Z3073 u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z888,(R Z4570 u106 106),Z888,Z888⟩,⟨(R u65 Z1694 65),(R Z5669 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2472,(R (R Z6710 u64 64) u128 128),Z2472,Z2472⟩,⟨Z3469,(R (R Z7632 u64 64) u128 128),Z3469,Z3469⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38221 ok38221)

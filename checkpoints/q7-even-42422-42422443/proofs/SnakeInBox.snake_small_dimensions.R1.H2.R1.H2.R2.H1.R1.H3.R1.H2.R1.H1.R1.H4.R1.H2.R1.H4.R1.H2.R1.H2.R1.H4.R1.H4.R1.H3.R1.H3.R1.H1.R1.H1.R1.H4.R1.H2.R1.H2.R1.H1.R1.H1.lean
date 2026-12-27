import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s33525 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3473789) (lf 1153025970023153712) (lf 155655)) (node (lf 125906229469349) (lf 126450682740764) (lf 125906229469349) (lf 125906229469349)) (node (lf 5973286983) (lf 963869283820683316) (lf 5973286983) (lf 5973286983)) (node (lf 7315497005) (lf 1022435876628267088) (lf 7315497005) (lf 7315497005))) (node (node (lf 10403029131) (lf 837764097616855084) (lf 1153040265822011472) (lf 10403029131)) (node (lf 95119232770189) (lf 9297933719155262193694) (lf 95119232770189) (lf 95119232770189)) (node (lf 101553310987325458780586000) (lf 9371873833230728282170) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7986798647) (lf 990879888481943566) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403094675) (lf 1026922978548154426) (lf 10403094675) (lf 10403094675)) (node (lf 3557072917) (lf 7600842279266732589100) (lf 3557072917) (lf 3557072917)) (node (lf 972895731106496662) (lf 9298194954321929224270) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3211529) (lf 747685509140365334) (lf 3211529) (lf 3211529))) (node (node (lf 15944730714125) (lf 139647037456496) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228243487) (lf 1135001672419770412) (lf 4228243487) (lf 4228243487)) (node (lf 1892579) (lf 1022421579084578838) (lf 1892579) (lf 1892579)) (node (lf 3342661) (lf 96767761432624) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1335435) (lf 95666571690012) (lf 990888681353740336) (lf 1335435)) (node (lf 783718705347707014) (lf 117653516156956) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15638077641) (lf 1035930175722176566) (lf 15638077641) (lf 15638077641)) (node (lf 17114718439) (lf 7231790286609372577804) (lf 17114718439) (lf 17114718439))) (node (node (lf 95117487743115) (lf 95666437537838) (lf 95117487743115) (lf 95117487743115)) (node (lf 34637770711055) (lf 837756396002263070) (lf 34637770711055) (lf 34637770711055)) (node (lf 14430134419) (lf 1135009369001033786) (lf 14430134419) (lf 14430134419)) (node (lf 17248985273) (lf 7305793436785970806798) (lf 17248985273) (lf 17248985273))) (node (node (lf 117110136283283) (lf 138547391594572) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638307581975) (lf 94563100704812) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564368585) (lf 1135024762163953750) (lf 14564368585) (lf 14564368585)) (node (lf 3195157) (lf 1153018271696814102) (lf 3195157) (lf 3195157))) (node (node (lf 52231030431771) (lf 1134993975837704220) (lf 52231030431771) (lf 52231030431771)) (node (lf 105015844126878) (lf 837765194645454894) (lf 105015844126878) (lf 105015844126878)) (node (lf 108203214782563847118798918) (lf 124807724400708) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244369) (lf 140750240350270) (lf 3244369) (lf 3244369)))) (node (node (node (lf 319495) (lf 8926265372) (lf 8560280143281303289912) (lf 319495)) (node (lf 11342766245) (lf 116554675683356) (lf 11342766245) (lf 11342766245)) (node (lf 100344827885064449117683724) (lf 1026938369496236086) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2023669) (lf 140748226920460) (lf 2023669) (lf 2023669))) (node (node (lf 113811198713999) (lf 98964972601396) (lf 113811198713999) (lf 113811198713999)) (node (lf 8781442908838841073806) (lf 927828389892030494) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 119311307530389) (lf 1144027563506122828) (lf 119311307530389) (lf 119311307530389)) (node (lf 1007675) (lf 792721505279934484) (lf 1007675) (lf 1007675))) (node (node (lf 711652314142883974) (lf 963886877416013908) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 104466155454618) (lf 927836086473424940) (lf 104466155454618) (lf 104466155454618)) (node (lf 68725987057741) (lf 1022395190134030348) (lf 68725987057741) (lf 68725987057741)) (node (lf 3178789) (lf 882793498230161434) (lf 3178789) (lf 3178789))) (node (node (lf 105014032031887) (lf 810743593928343580) (lf 105014032031887) (lf 105014032031887)) (node (lf 1613893) (lf 95665028595758) (lf 1613893) (lf 1613893)) (node (lf 15638257865) (lf 1022418281623388198) (lf 15638257865) (lf 15638257865)) (node (lf 3391845) (lf 140751448309840) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1187973) (lf 963857190602063902) (lf 8117540277710028996676) (lf 1187973)) (node (lf 11611234443) (lf 139646433230876) (lf 11611234443) (lf 11611234443)) (node (lf 114912858300559) (lf 1144052852273938486) (lf 114912858300559) (lf 114912858300559)) (node (lf 7852564533) (lf 1153042460281896972) (lf 7852564533) (lf 7852564533))) (node (node (lf 9731956877) (lf 117656804573238) (lf 9731956877) (lf 9731956877)) (node (lf 97318457376912) (lf 9298122870339612098590) (lf 97318457376912) (lf 97318457376912)) (node (lf 1761367) (lf 139646433230924) (lf 1761367) (lf 1761367)) (node (lf 141304358953151) (lf 7969822183543728963604) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 12416393365) (lf 126452897726560) (lf 12416393365) (lf 12416393365)) (node (lf 1024053) (lf 9371900847131911159852) (lf 1024053) (lf 1024053)) (node (lf 52232641437727) (lf 124805308334094) (lf 52232641437727) (lf 52232641437727)) (node (lf 3424567) (lf 936838893184614436) (lf 3424567) (lf 3424567))) (node (node (lf 12013838499) (lf 927840484519739420) (lf 12013838499) (lf 12013838499)) (node (lf 98531217785703672605851654) (lf 9297996781644673400884) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958115) (lf 1022424879901212728) (lf 1958115) (lf 1958115)) (node (lf 3457393) (lf 7010555472807673069606) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 548875) (lf 3383707) (lf 1153029268558086192) (lf 548875)) (node (lf 8412526037914533249156) (lf 102259682131996) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047028805) (lf 1144013269855109172) (lf 7047028805) (lf 7047028805)) (node (lf 138554371768492) (lf 140752723771472) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 11476787339) (lf 963864887183458348) (lf 990910671586295896) (lf 11476787339)) (node (lf 130303739076749) (lf 6862972508620426952734) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912791167120) (lf 8486457139288823463994) (lf 114912791167120) (lf 114912791167120)) (node (lf 2023639) (lf 1153012773601722382) (lf 2023639) (lf 2023639))) (node (node (lf 12013723795) (lf 102262098051079) (lf 12013723795) (lf 12013723795)) (node (lf 101716973625493) (lf 9297942734051098345516) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108003719927611542) (lf 116555749523540) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3326217) (lf 882793497961725974) (lf 3326217) (lf 3326217))) (node (node (lf 51129237069837) (lf 783713199668314140) (lf 51129237069837) (lf 51129237069837)) (node (lf 34638576148511) (lf 810743595539005486) (lf 34638576148511) (lf 34638576148511)) (node (lf 57731139018789) (lf 1022435872735952918) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260743) (lf 936849888300892216) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597603) (lf 8925921308) (lf 7674701319752812838968) (lf 1597603)) (node (lf 1035923583015338118) (lf 7516815388) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893198019) (lf 116553870311478) (lf 13893198019) (lf 13893198019)) (node (lf 17114718383) (lf 720660612170072076) (lf 17114718383) (lf 17114718383))) (node (node (lf 94567664820356) (lf 927837189810274350) (lf 94567664820356) (lf 94567664820356)) (node (lf 91277957943850287122137102) (lf 1134993975837900830) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 51132995625029) (lf 9298185936127558189114) (lf 51132995625029) (lf 51132995625029)) (node (lf 17248887001) (lf 1153030365788028942) (lf 17248887001) (lf 17248887001))) (node (node (lf 954862087049461892) (lf 963883579015348302) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1515577) (lf 1135001672419295276) (lf 1515577) (lf 1515577)) (node (lf 14832787611) (lf 126451354222688) (lf 14832787611) (lf 14832787611)) (node (lf 3162391) (lf 882787996645490710) (lf 3162391) (lf 3162391))) (node (node (lf 52231030431759) (lf 94561624227868) (lf 52231030431759) (lf 52231030431759)) (node (lf 139650795946142) (lf 9297996778346138517550) (lf 139650795946142) (lf 139650795946142)) (node (lf 128108608413863) (lf 124809335013468) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424599) (lf 107762877710404) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1368199) (lf 126452763508764) (lf 891817186132803646) (lf 1368199)) (node (lf 11879653541) (lf 1135023662652096540) (lf 11879653541) (lf 11879653541)) (node (lf 1695823) (lf 7516979254) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 8117360102938608271372) (lf 2023651) (lf 2023651))) (node (node (lf 6420178585566483398790) (lf 98964972765236) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1450033) (lf 86868935409694) (lf 1450033) (lf 1450033)) (node (lf 121510599237781) (lf 1035944469373550668) (lf 121510599237781) (lf 121510599237781)) (node (lf 141304224719069) (lf 936836693356052500) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 963857191810515078) (lf 1144030862511161428) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 483381) (lf 1026915279751970860) (lf 483381) (lf 483381)) (node (lf 51132995575837) (lf 124805308317708) (lf 51132995575837) (lf 51132995575837)) (node (lf 3309861) (lf 87971265757210) (lf 3309861) (lf 3309861))) (node (node (lf 855771900802187406) (lf 927837185984806940) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 97926090784102505085681668) (lf 1135002771931398190) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1049465172316979368) (lf 1022438072832983078) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3359079) (lf 120957017243740) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1253521) (lf 1035914784640122910) (lf 1153049061109858372) (lf 1253521)) (node (lf 12550758563) (lf 126451354222620) (lf 12550758563) (lf 12550758563)) (node (lf 936862535504150670) (lf 102261024456762) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2007253) (lf 720658413281001486) (lf 2007253) (lf 2007253))) (node (node (lf 10805715085) (lf 8926396470) (lf 10805715085) (lf 10805715085)) (node (lf 3959857203) (lf 1144001175227203614) (lf 3959857203) (lf 3959857203)) (node (lf 52232641372183) (lf 7896161339924160348238) (lf 52232641372183) (lf 52232641372183)) (node (lf 140754603131070) (lf 7969849205141493235732) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 14564139161) (lf 139646903238752) (lf 14564139161) (lf 14564139161)) (node (lf 3557138461) (lf 9298122878036193493036) (lf 3557138461) (lf 3557138461)) (node (lf 53332690051161) (lf 1022424877082640398) (lf 53332690051161) (lf 53332690051161)) (node (lf 3277113) (lf 792724804620124198) (lf 3277113) (lf 3277113))) (node (node (lf 8338730055520019054755) (lf 1026919677798285340) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 118211393151171) (lf 963869282075770932) (lf 118211393151171) (lf 118211393151171)) (node (lf 1859755) (lf 1022431477373730878) (lf 1859755) (lf 1859755)) (node (lf 3391859) (lf 7674701309857208188966) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 7969930285327948841008) (lf 1204357)) (node (lf 30239724199971) (lf 102261024309276) (lf 30239724199971) (lf 30239724199971)) (node (lf 13490512069) (lf 1135006070466281524) (lf 13490512069) (lf 13490512069)) (node (lf 7584211023) (lf 1044959922616074328) (lf 7584211023) (lf 7584211023))) (node (node (lf 7453250302387237781643) (lf 1026915281966759980) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1062946280693907596) (lf 9371729702649489375262) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1728595) (lf 963872581281824826) (lf 1728595) (lf 1728595)) (node (lf 17249001705) (lf 1153018271159943182) (lf 17249001705) (lf 17249001705))) (node (node (lf 7748434236364146507923) (lf 1144016568994218042) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098979476296319140) (lf 7600869300864496861228) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 103971162662587912732344344) (lf 1135023662652325972) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3260685) (lf 990879889018814486) (lf 3260685) (lf 3260685))) (node (node (lf 6241361941) (lf 86866519113756) (lf 6241361941) (lf 6241361941)) (node (lf 34638307647519) (lf 95663954509870) (lf 34638307647519) (lf 34638307647519)) (node (lf 107598678076771388835266596) (lf 1022413882771505178) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457357) (lf 1044936279357980728) (lf 3457357) (lf 3457357)))) (node (node (node (lf 303109) (lf 8926101532) (lf 7969876246530466807864) (lf 303109)) (node (lf 3825541159) (lf 963883575726948380) (lf 3825541159) (lf 3825541159)) (node (lf 1663115) (lf 139646433067062) (lf 1663115) (lf 1663115)) (node (lf 13577312605488510992432) (lf 828750301762093068) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 43433863667727) (lf 95666437881902) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015240155303) (lf 7822257243650597011486) (lf 105015240155303) (lf 105015240155303)) (node (lf 51133264076821) (lf 9371981919621785370682) (lf 51133264076821) (lf 51133264076821)) (node (lf 1153056760913527000) (lf 972855591146553358) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 47832447049751) (lf 1035941172919189582) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416622761) (lf 7822257251347178405932) (lf 12416622761) (lf 12416622761)) (node (lf 14765670554) (lf 1144052852273938528) (lf 14765670554) (lf 14765670554)) (node (lf 3293463) (lf 1153035863883120662) (lf 3293463) (lf 3293463))) (node (node (lf 88521357615255) (lf 954857684640038940) (lf 88521357615255) (lf 88521357615255)) (node (lf 466993) (lf 95663954690094) (lf 466993) (lf 466993)) (node (lf 9076843046387410583718) (lf 1022408385884373028) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3342681) (lf 972886381901316166) (lf 3342681) (lf 3342681)))) (node (node (node (lf 598033) (lf 138547391594524) (lf 990896377935134782) (lf 598033)) (node (lf 15637815465) (lf 1035945568885194780) (lf 15637815465) (lf 15637815465)) (node (lf 52232238784527) (lf 125351842578486) (lf 52232238784527) (lf 52232238784527)) (node (lf 1859763) (lf 7969849200743446724620) (lf 1859763) (lf 1859763))) (node (node (lf 7600842271574514024582) (lf 98965107114036) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 7583703085) (lf 927828391100006430) (lf 7583703085) (lf 7583703085)) (node (lf 121510330671253) (lf 117654187327564) (lf 121510330671253) (lf 121510330671253)) (node (lf 140754468896988) (lf 1044923084413141012) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 3825410069) (lf 1035945571099918422) (lf 3825410069) (lf 3825410069)) (node (lf 3959857197) (lf 1144008871808434220) (lf 3959857197) (lf 3959857197)) (node (lf 16913244372) (lf 1022418279878557708) (lf 16913244372) (lf 16913244372)) (node (lf 3260711) (lf 855768597904474138) (lf 3260711) (lf 3260711))) (node (node (lf 88521290481808) (lf 1026916379263352860) (lf 88521290481808) (lf 88521290481808)) (node (lf 1026930679425286276) (lf 98963563135028) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 909387) (lf 1022424879364341808) (lf 909387) (lf 909387)) (node (lf 3539303) (lf 17181179998) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1646745) (lf 1134993976442454046) (lf 972886377472131142) (lf 1646745)) (node (lf 3020251149) (lf 139646433361948) (lf 3020251149) (lf 3020251149)) (node (lf 1071970524325265550) (lf 1144016568389828666) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16980549813) (lf 720660612304289806) (lf 16980549813) (lf 16980549813))) (node (node (lf 14027071633) (lf 139647037456438) (lf 14027071633) (lf 14027071633)) (node (lf 12148170899) (lf 1035914783230836766) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748167) (lf 963883577471844430) (lf 119311441748167) (lf 119311441748167)) (node (lf 17249059068) (lf 1153029266679037972) (lf 17249059068) (lf 17249059068))) (node (node (lf 102815008776339) (lf 1144039658604183652) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564735) (lf 1135001672419639340) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517712) (lf 1022413882368851988) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522875) (lf 91270203293734) (lf 3522875) (lf 3522875))) (node (node (lf 88255274378863047984037892) (lf 1144013269854748700) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7896134315035445444742) (lf 1144013269854945332) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584194661) (lf 124807723860036) (lf 7584194661) (lf 7584194661)) (node (lf 3252619) (lf 936839988267057190) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204359) (lf 94560953008133) (lf 1153035865627951152) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 1135009369000722460) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027399365) (lf 954865381221548086) (lf 14027399365) (lf 14027399365)) (node (lf 7449927727) (lf 17181728862) (lf 7449927727) (lf 7449927727))) (node (node (lf 80999653353768227677749252) (lf 94565516541959) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941189349391) (lf 810734800788160542) (lf 26941189349391) (lf 26941189349391)) (node (lf 14295916739) (lf 9371909862027747311674) (lf 14295916739) (lf 14295916739)) (node (lf 16577798329) (lf 7305766415188206534670) (lf 16577798329) (lf 16577798329))) (node (node (lf 46732801187861) (lf 117656804573260) (lf 46732801187861) (lf 46732801187861)) (node (lf 1098979476296204436) (lf 810742498443296812) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 119311441764553) (lf 1135024762163822678) (lf 119311441764553) (lf 119311441764553)) (node (lf 3244303) (lf 7305658333195195957270) (lf 3244303) (lf 3244303))) (node (node (lf 34636696870935) (lf 86867861291036) (lf 34636696870935) (lf 34636696870935)) (node (lf 105015911243935) (lf 837765193303277614) (lf 105015911243935) (lf 105015911243935)) (node (lf 9003056068993060733092) (lf 124805711134758) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3440975) (lf 936853186835775550) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1351813) (lf 116557158711324) (lf 891813887597920312) (lf 1351813)) (node (lf 7046766629) (lf 113257214492700) (lf 7046766629) (lf 7046766629)) (node (lf 51132727140365) (lf 116554675683382) (lf 51132727140365) (lf 51132727140365)) (node (lf 958547) (lf 972865489838211084) (lf 958547) (lf 958547))) (node (node (lf 81605370723245044590043142) (lf 1135002772535476270) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 131403519221903) (lf 8486340030305348829214) (lf 131403519221903) (lf 131403519221903)) (node (lf 102762974726248130400632900) (lf 954876376337989708) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1153056760108089528) (lf 675621314274443284) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 84023517546408279848181766) (lf 1135020364721520718) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 94905178124557991190806554) (lf 8486340038001930223660) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1810525) (lf 1135033558256975974) (lf 1810525) (lf 1810525)) (node (lf 3277083) (lf 1153042460952985622) (lf 3277083) (lf 3277083))) (node (node (lf 105014166282391) (lf 1035922479140667420) (lf 105014166282391) (lf 105014166282391)) (node (lf 13624713411) (lf 927837188266770478) (lf 13624713411) (lf 13624713411)) (node (lf 57731273498697) (lf 1022431475628900388) (lf 57731273498697) (lf 57731273498697)) (node (lf 3408225) (lf 972891879459455056) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1187975) (lf 810734803405406238) (lf 7969930296323065118788) (lf 1187975)) (node (lf 3959808043) (lf 125351037239324) (lf 3959808043) (lf 3959808043)) (node (lf 100949364581849158054887438) (lf 1135033558256894006) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8389566565) (lf 1153029266142167052) (lf 8389566565) (lf 8389566565))) (node (node (lf 5435957263) (lf 8926101558) (lf 5435957263) (lf 5435957263)) (node (lf 797232803100295312) (lf 9298113863140357341214) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 9003002018649834406036) (lf 1135024762163740748) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 14093884496544902529086) (lf 7674638249566820237332) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10805780631) (lf 1144031962022789206) (lf 10805780631) (lf 10805780631)) (node (lf 8389091373) (lf 927836088755142700) (lf 8389091373) (lf 8389091373)) (node (lf 69825498701903) (lf 1022431474018287628) (lf 69825498701903) (lf 69825498701903)) (node (lf 3440943) (lf 1153049058291286042) (lf 3440943) (lf 3440943))) (node (node (lf 10805772432) (lf 1144009971319816220) (lf 10805772432) (lf 10805772432)) (node (lf 1630279) (lf 837768493180338228) (lf 1630279) (lf 1630279)) (node (lf 1958125) (lf 96763667791920) (lf 1958125) (lf 1958125)) (node (lf 3285391) (lf 1153018272636338212) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1006739467) (lf 783720902088310828) (lf 140750776680518) (lf 1006739467)) (node (lf 3020201997) (lf 7895981169550786134046) (lf 3020201997) (lf 3020201997)) (node (lf 62128917192783) (lf 8412643141396086767674) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523800679) (lf 828750301896310798) (lf 8523800679) (lf 8523800679))) (node (node (lf 1543675923) (lf 954865384510095418) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 9372080983420424912926) (lf 1482805) (lf 1482805)) (node (lf 135804250415255) (lf 1135020364117311566) (lf 135804250415255) (lf 135804250415255)) (node (lf 3514795) (lf 1153049057888632852) (lf 3514795) (lf 3514795))) (node (node (lf 12550660251) (lf 1144040758115811430) (lf 12550660251) (lf 12550660251)) (node (lf 8523341883) (lf 9298185928430976794668) (lf 8523341883) (lf 8523341883)) (node (lf 1585320401323098192) (lf 1044959918052671508) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3522881) (lf 855780696961564720) (lf 3522881) (lf 3522881))) (node (node (lf 125905692565667) (lf 116553870131228) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486466157489704943750) (lf 9371873829932193398836) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8389501029) (lf 1022435875957178438) (lf 8389501029) (lf 8389501029)) (node (lf 3375485) (lf 7231979457584931782704) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 286727) (lf 3506557) (lf 7674728336952530599984) (lf 286727)) (node (lf 125906229502117) (lf 7516635164) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047028807) (lf 9298122882434240004148) (lf 7047028807) (lf 7047028807)) (node (lf 16980484325) (lf 124808529166416) (lf 16980484325) (lf 16980484325))) (node (node (lf 11476770955) (lf 94566926090284) (lf 990906273539784784) (lf 11476770955)) (node (lf 97318390243469) (lf 9371720695450234617886) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553901350691461164236816) (lf 7896161328929044070458) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7986667575) (lf 87970460450830) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013707411) (lf 1035930177802911802) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740197) (lf 7895990184446622285868) (lf 101716973740197) (lf 101716973740197)) (node (lf 1108004270019068054) (lf 1135020364117442638) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3227913) (lf 792721505414152214) (lf 3227913) (lf 3227913))) (node (node (lf 1946378261) (lf 1144052852743716988) (lf 1946378261) (lf 1946378261)) (node (lf 8523341871) (lf 1144008871808729132) (lf 8523341871) (lf 8523341871)) (node (lf 1859779) (lf 1022424877619511318) (lf 1859779) (lf 1859779)) (node (lf 3162439) (lf 1044931881311469616) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597579) (lf 98964972404764) (lf 1153042462697816112) (lf 1597579)) (node (lf 8486285992611741450374) (lf 6443073564) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638143177) (lf 102262098051126) (lf 15638143177) (lf 15638143177)) (node (lf 16040911055) (lf 720658413146783756) (lf 16040911055) (lf 16040911055))) (node (node (lf 774698310208405636) (lf 95666571755566) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 91276186993368266130636814) (lf 86867861487646) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1728707) (lf 1144016568389992506) (lf 1728707) (lf 1728707)) (node (lf 16443580633) (lf 7674728318260832927758) (lf 16443580633) (lf 16443580633))) (node (node (lf 810731505810817156) (lf 139646903238732) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93696104730989123407855654) (lf 94564442882092) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564368537) (lf 1144031961552912470) (lf 14564368537) (lf 14564368537)) (node (lf 3227925) (lf 7674674279463350894614) (lf 3227925) (lf 3227925))) (node (node (lf 34636696838159) (lf 1144001175226662940) (lf 34636696838159) (lf 34636696838159)) (node (lf 139650796044462) (lf 8412553062806469427246) (lf 139650796044462) (lf 139650796044462)) (node (lf 108203214782563847118798886) (lf 124807858618438) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424597) (lf 936856485370658884) (lf 3424597) (lf 3424597)))) (node (node (node (lf 581639) (lf 9060483100) (lf 1153042463234687032) (lf 581639)) (node (lf 11879653543) (lf 1026937269984591900) (lf 11879653543) (lf 11879653543)) (node (lf 100344827939109294114947084) (lf 1035945568885194806) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2007267) (lf 1153011673955860492) (lf 2007267) (lf 2007267))) (node (node (lf 113810124955787) (lf 927840488345157684) (lf 113810124955787) (lf 113810124955787)) (node (lf 8781505959783715651726) (lf 954849988058906654) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 121510330785941) (lf 963886874261880908) (lf 121510330785941) (lf 121510330785941)) (node (lf 2072701) (lf 828750302298963988) (lf 2072701) (lf 2072701))) (node (node (lf 7895918115861830975622) (lf 116557293027412) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 104466155389082) (lf 954857684640301100) (lf 104466155389082) (lf 104466155389082)) (node (lf 53332555702301) (lf 1022398488668962828) (lf 53332555702301) (lf 53332555702301)) (node (lf 3195173) (lf 936836693758705690) (lf 3195173) (lf 3195173))) (node (node (lf 105014031999119) (lf 95661135872028) (lf 105014031999119) (lf 105014031999119)) (node (lf 46734412128323) (lf 1135002771931267118) (lf 46734412128323) (lf 46734412128323)) (node (lf 15638257833) (lf 1022421580158320678) (lf 15638257833) (lf 15638257833)) (node (lf 3424613) (lf 990910676015480920) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1253509) (lf 963857190736281630) (lf 8560262135479863541828) (lf 1253509)) (node (lf 11745452195) (lf 125351842578460) (lf 11745452195) (lf 11745452195)) (node (lf 114912858267791) (lf 927843783054819386) (lf 114912858267791) (lf 114912858267791)) (node (lf 7852433461) (lf 140746884366348) (lf 7852433461) (lf 7852433461))) (node (node (lf 10805715087) (lf 8926265398) (lf 10805715087) (lf 10805715087)) (node (lf 97318323159184) (lf 1026907583170740254) (lf 97318323159184) (lf 97318323159184)) (node (lf 52232775721031) (lf 126451354222668) (lf 52232775721031) (lf 52232775721031)) (node (lf 141304358887615) (lf 8117396136133673811988) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 14563877013) (lf 8926396512) (lf 14563877013) (lf 14563877013)) (node (lf 368669) (lf 963864884700430380) (lf 368669) (lf 368669)) (node (lf 69825364418591) (lf 1022408384407977998) (lf 69825364418591) (lf 69825364418591)) (node (lf 3473719) (lf 990882088713158692) (lf 3473719) (lf 3473719))) (node (node (lf 11476983971) (lf 954862082686615580) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821732469624815622) (lf 9371783757939645825076) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958091) (lf 1022431476971077688) (lf 1958091) (lf 1958091)) (node (lf 3482023) (lf 7674638259462424887334) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 286739) (lf 3408255) (lf 7674737344151785357360) (lf 286739)) (node (lf 8412526040113556504708) (lf 927843783054671900) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5973352521) (lf 8486529193584326639668) (lf 5973352521) (lf 5973352521)) (node (lf 1957999) (lf 140751448006736) (lf 1957999) (lf 1957999))) (node (node (lf 13624270987) (lf 963864887317676076) (lf 140751984640088) (lf 13624270987)) (node (lf 792728653582860428) (lf 7600842271570151194654) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027440272) (lf 954865383100809274) (lf 14027440272) (lf 14027440272)) (node (lf 17114783975) (lf 7305703364793423233038) (lf 17114783975) (lf 17114783975))) (node (node (lf 14161207443) (lf 102263641997370) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025317) (lf 9371729710346070769708) (lf 134702591025317) (lf 134702591025317)) (node (lf 1777753) (lf 1135023662652194900) (lf 1777753) (lf 1777753)) (node (lf 3178765) (lf 891800697216483350) (lf 3178765) (lf 3178765))) (node (node (lf 6241361947) (lf 810734797835190300) (lf 6241361947) (lf 6241361947)) (node (lf 69823216705591) (lf 810743596881182766) (lf 69823216705591) (lf 69823216705591)) (node (lf 107598678076773038304280644) (lf 124804636852246) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293511) (lf 972878685319921720) (lf 3293511) (lf 3293511)))) (node (node (node (lf 7158066364012550996100) (lf 9060139036) (lf 8560145035292481929272) (lf 7158066364012550996100)) (node (lf 1384489) (lf 138546787221532) (lf 1384489) (lf 1384489)) (node (lf 1695947) (lf 125351037075510) (lf 1695947) (lf 1695947)) (node (lf 16040714415) (lf 738678309214519308) (lf 16040714415) (lf 16040714415))) (node (node (lf 1171471) (lf 954858787440328750) (lf 1171471) (lf 1171471)) (node (lf 91277957943849737030778894) (lf 1144001175226859550) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51132995624981) (lf 9371972912422530613306) (lf 51132995624981) (lf 51132995624981)) (node (lf 17248886969) (lf 8117504219226196017166) (lf 17248886969) (lf 17248886969))) (node (node (lf 954862087250813060) (lf 113258623926350) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 3825655861) (lf 1144008871808253996) (lf 3825655861) (lf 3825655861)) (node (lf 14832722075) (lf 1135033558256894048) (lf 14832722075) (lf 14832722075)) (node (lf 3211543) (lf 891795195900248086) (lf 3211543) (lf 3211543))) (node (node (lf 10551960982613777399830) (lf 837764092583575580) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 516153) (lf 9371783754641110941742) (lf 516153) (lf 516153)) (node (lf 135805189808295) (lf 15235022942) (lf 135805189808295) (lf 135805189808295)) (node (lf 3473751) (lf 1044942876427747396) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1630343) (lf 126452897726492) (lf 936853182406590526) (lf 1630343)) (node (lf 12416524453) (lf 1144030862041055260) (lf 12416524453) (lf 12416524453)) (node (lf 44535523139599) (lf 138546787385398) (lf 44535523139599) (lf 44535523139599)) (node (lf 2023635) (lf 1153018271025725452) (lf 2023635) (lf 2023635))) (node (node (lf 7600770206283894702214) (lf 1026919680013271092) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3288719405) (lf 1134993975838081054) (lf 3288719405) (lf 3288719405)) (node (lf 134704738771141) (lf 116555749425228) (lf 134704738771141) (lf 134704738771141)) (node (lf 141304224653533) (lf 972865490375082004) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1677910037) (lf 117656670437462) (lf 1677910037) (lf 1677910037)) (node (lf 483373) (lf 1035922479140929580) (lf 483373) (lf 483373)) (node (lf 68725718556701) (lf 1022407284762116108) (lf 68725718556701) (lf 68725718556701)) (node (lf 3162407) (lf 1044923084815794202) (lf 3162407) (lf 3162407))) (node (node (lf 855771900802154638) (lf 954858784151683100) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 97926681115941660810297348) (lf 1144009971320356910) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 909421) (lf 1044959919260631078) (lf 909421) (lf 909421)) (node (lf 3408231) (lf 1044956070567280732) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1384593) (lf 1035914784774340638) (lf 936857580453101638) (lf 1384593)) (node (lf 12550758539) (lf 1135033558256893980) (lf 12550758539) (lf 12550758539)) (node (lf 8781587041621250719886) (lf 1035930175722324026) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2007221) (lf 6124994650483552600078) (lf 2007221) (lf 2007221))) (node (node (lf 11879456909) (lf 9060614198) (lf 11879456909) (lf 11879456909)) (node (lf 3959873587) (lf 1026907583976079390) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151174) (lf 963883576398102606) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140754603065534) (lf 855765299369590804) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 1269787) (lf 139647037456480) (lf 1269787) (lf 1269787)) (node (lf 8389042221) (lf 9371909854331165917228) (lf 8389042221) (lf 8389042221)) (node (lf 53332690051153) (lf 1022431474152505358) (lf 53332690051153) (lf 53332690051153)) (node (lf 3309881) (lf 828753601639153702) (lf 3309881) (lf 3309881))) (node (node (lf 1351717) (lf 1035926877187244060) (lf 1351717) (lf 1351717)) (node (lf 127007486173379) (lf 98962489573428) (lf 127007486173379) (lf 127007486173379)) (node (lf 1663147) (lf 1022425980218163268) (lf 1663147) (lf 1663147)) (node (lf 3424627) (lf 855775194974240806) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 8117504237917893689392) (lf 1335429)) (node (lf 56628540203047) (lf 1026922976333217820) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027399367) (lf 1144013269855240244) (lf 14027399367) (lf 14027399367)) (node (lf 7584210991) (lf 124809334472796) (lf 7584210991) (lf 7584210991))) (node (node (lf 1155085) (lf 1026915282100977708) (lf 1155085) (lf 1155085)) (node (lf 1062944631225090188) (lf 810734797969588254) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5839167571) (lf 8486466146488078221370) (lf 5839167571) (lf 5839167571)) (node (lf 17249001689) (lf 7305739393590442262542) (lf 17249001689) (lf 17249001689))) (node (node (lf 1220629) (lf 113258757996620) (lf 1220629) (lf 1220629)) (node (lf 1098979476296319124) (lf 7822230229749414133804) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12691760790363645214744) (lf 9372081013107238862932) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3326221) (lf 87970997321750) (lf 3326221) (lf 3326221))) (node (node (lf 6241361933) (lf 927828389891653660) (lf 6241361933) (lf 6241361933)) (node (lf 69823216672815) (lf 95665028251694) (lf 69823216672815) (lf 69823216672815)) (node (lf 130307766132901) (lf 1022424877887946778) (lf 130307766132901) (lf 130307766132901)) (node (lf 3490125) (lf 140749837697080) (lf 3490125) (lf 3490125)))) (node (node (node (lf 565253) (lf 9060319260) (lf 8117450199120411656248) (lf 565253)) (node (lf 7046766631) (lf 113256140750876) (lf 7046766631) (lf 7046766631)) (node (lf 44535388921869) (lf 1026933971449659446) (lf 44535388921869) (lf 44535388921869)) (node (lf 13577312605488510795824) (lf 855771899526365196) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 81604190059559036492267526) (lf 1026916381478387758) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 97318524477583) (lf 7896044219945569435678) (lf 97318524477583) (lf 97318524477583)) (node (lf 48933972254741) (lf 1135009369001164858) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153056760913526968) (lf 990869989656068110) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 84022336846697872777953286) (lf 1035941173053407310) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12416622745) (lf 7896044227642150830124) (lf 12416622745) (lf 12416622745)) (node (lf 14765605018) (lf 9371981942711529554020) (lf 14765605018) (lf 14765605018)) (node (lf 3326231) (lf 972859989193064470) (lf 3326231) (lf 3326231))) (node (node (lf 88521357615247) (lf 963864884028997660) (lf 88521357615247) (lf 88521357615247)) (node (lf 175926021652528) (lf 95665028431918) (lf 175926021652528) (lf 175926021652528)) (node (lf 9076870067985174806694) (lf 1022413883442593828) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244383) (lf 990900780410830918) (lf 3244383) (lf 3244383)))) (node (node (node (lf 598041) (lf 138547525812252) (lf 140750239809598) (lf 598041)) (node (lf 15637881001) (lf 117655261069340) (lf 15637881001) (lf 15637881001)) (node (lf 52232104534031) (lf 1135032458745249846) (lf 52232104534031) (lf 52232104534031)) (node (lf 1728691) (lf 855760901323079692) (lf 1728691) (lf 1728691))) (node (node (lf 1187857) (lf 1135006071070359604) (lf 1187857) (lf 1187857)) (node (lf 91882494582086001678942224) (lf 927828392173748254) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 134705007206549) (lf 1026938369496236108) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104597410012) (lf 140748226986004) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 5972893717) (lf 117656670568534) (lf 5972893717) (lf 5972893717)) (node (lf 3959857181) (lf 7896134299634698403884) (lf 3959857181) (lf 3959857181)) (node (lf 53332690001999) (lf 1022421578413490188) (lf 53332690001999) (lf 53332690001999)) (node (lf 3309863) (lf 1153025968546758682) (lf 3309863) (lf 3309863))) (node (node (lf 10805821592) (lf 1035923578652311580) (lf 10805821592) (lf 10805821592)) (node (lf 8412670170696942895236) (lf 1144013269854765108) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 909355) (lf 1022425978875985968) (lf 909355) (lf 909355)) (node (lf 3359083) (lf 140753058922600) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1646761) (lf 1134993976576671774) (lf 1153040265150922822) (lf 1646761)) (node (lf 3288703013) (lf 1144052852273938460) (lf 3288703013) (lf 3288703013)) (node (lf 1712209) (lf 7822347331036307374138) (lf 1712209) (lf 1712209)) (node (lf 16443547861) (lf 7010456380421731205134) (lf 16443547861) (lf 16443547861))) (node (node (lf 14027202705) (lf 102263507484730) (lf 14027202705) (lf 14027202705)) (node (lf 12550824099) (lf 9298194927933650157598) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748119) (lf 9298122896727891165262) (lf 119311441748119) (lf 119311441748119)) (node (lf 3195139) (lf 8117504222524730900500) (lf 3195139) (lf 3195139))) (node (node (lf 10671579283) (lf 1144039658738401380) (lf 10671579283) (lf 10671579283)) (node (lf 4228341815) (lf 1144008871808598060) (lf 4228341815) (lf 4228341815)) (node (lf 1585320401457348696) (lf 1022418280415428628) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3350935) (lf 1044926383753330726) (lf 3350935) (lf 3350935))) (node (node (lf 88255274414891845003001860) (lf 102258474139676) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486430125394151096454) (lf 927840485727911988) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8389533805) (lf 1044959921273897028) (lf 8389533805) (lf 8389533805)) (node (lf 3449251) (lf 1153035864956862502) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335431) (lf 94566925828124) (lf 8117540266714912718896) (lf 1335431)) (node (lf 88859811120685952419553286) (lf 1144016568389681180) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14564270277) (lf 963872580610506806) (lf 14564270277) (lf 14564270277)) (node (lf 8523735119) (lf 140753059471464) (lf 8523735119) (lf 8523735119))) (node (node (lf 81000833945388945089052676) (lf 1135001673023848492) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34637904994343) (lf 810734801861902366) (lf 34637904994343) (lf 34637904994343)) (node (lf 14295916691) (lf 1026922976333529146) (lf 14295916691) (lf 14295916691)) (node (lf 16577667257) (lf 7674701296663068655630) (lf 16577667257) (lf 16577667257))) (node (node (lf 83417800140907063963435012) (lf 9060483148) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 34638441930791) (lf 9297969755648862617644) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564384981) (lf 1144031961552781398) (lf 14564384981) (lf 14564384981)) (node (lf 3260687) (lf 7010555464011580047382) (lf 3260687) (lf 3260687))) (node (node (lf 52228882915351) (lf 1026907583170199580) (lf 52228882915351) (lf 52228882915351)) (node (lf 140200551866543) (lf 7600896323561772761134) (lf 140200551866543) (lf 140200551866543)) (node (lf 9003074083391570215076) (lf 124806382223408) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457359) (lf 972881983854805054) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1613957) (lf 116557292929052) (lf 8117504242315940200504) (lf 1613957)) (node (lf 3825606697) (lf 1135020364117164060) (lf 3825606697) (lf 3825606697)) (node (lf 51132458639373) (lf 116555749425206) (lf 51132458639373) (lf 51132458639373)) (node (lf 974947) (lf 990879888347725836) (lf 974947) (lf 974947))) (node (node (lf 96216999387275) (lf 1144009971790233646) (lf 96216999387275) (lf 96216999387275)) (node (lf 105015105872015) (lf 837756399626174494) (lf 105015105872015) (lf 105015105872015)) (node (lf 102762974726246480931749908) (lf 963883575726948428) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1153055660596461752) (lf 720660612706942996) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 118207768879251) (lf 1135020364855738446) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015911276699) (lf 837764096207568940) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332555767885) (lf 1144040757645934694) (lf 53332555767885) (lf 53332555767885)) (node (lf 3359007) (lf 140747555454998) (lf 3359007) (lf 3359007))) (node (node (lf 105014166282383) (lf 94565516541980) (lf 105014166282383) (lf 105014166282383)) (node (lf 14161584323) (lf 9298086850338686091310) (lf 14161584323) (lf 14161584323)) (node (lf 62129454243913) (lf 1044959919126413348) (lf 62129454243913) (lf 62129454243913)) (node (lf 3473761) (lf 990906277968969808) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1253511) (lf 86870478913566) (lf 936856480941473860) (lf 1253511)) (node (lf 11745468587) (lf 126450683084828) (lf 11745468587) (lf 11745468587)) (node (lf 100949364644900102929465358) (lf 1144040757645852726) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389566549) (lf 936825694615896076) (lf 8389566549) (lf 8389566549))) (node (node (lf 3288473613) (lf 113258757996598) (lf 3288473613) (lf 3288473613)) (node (lf 97318457409704) (lf 963857188119035934) (lf 97318457409704) (lf 97318457409704)) (node (lf 9002984002601856041108) (lf 1144031961552699468) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 14093884496544902398014) (lf 1153018271562596372) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12416393367) (lf 1144031962157006934) (lf 12416393367) (lf 12416393367)) (node (lf 8389091357) (lf 9298086849239174463532) (lf 8389091357) (lf 8389091357)) (node (lf 53332689936415) (lf 1022435872064864268) (lf 53332689936415) (lf 53332689936415)) (node (lf 3457327) (lf 747687708834709540) (lf 3457327) (lf 3457327))) (node (node (lf 2617548835) (lf 98959670804508) (lf 2617548835) (lf 2617548835)) (node (lf 47834058006599) (lf 8412553066105004310580) (lf 47834058006599) (lf 47834058006599)) (node (lf 1941731) (lf 1044959919931719728) (lf 1941731) (lf 1941731)) (node (lf 3375473) (lf 7231952429390097743908) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1812045835) (lf 783720902222528556) (lf 8117540284307098763344) (lf 1812045835)) (node (lf 90673421184014633310388236) (lf 774706003769131038) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 62128917192781) (lf 8486430117691059191866) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523800663) (lf 855771899660582926) (lf 8523800663) (lf 8523800663))) (node (node (lf 1812111379) (lf 963872583899070522) (lf 1812111379) (lf 1812111379)) (node (lf 3825639461) (lf 6641611587432091074604) (lf 3825639461) (lf 3825639461)) (node (lf 118211661586583) (lf 1144027563506270286) (lf 118211661586583) (lf 118211661586583)) (node (lf 3547567) (lf 720660612841160726) (lf 3547567) (lf 3547567))) (node (node (lf 12550627475) (lf 1144040758250029158) (lf 12550627475) (lf 12550627475)) (node (lf 4228309039) (lf 9371972904725949218860) (lf 4228309039) (lf 4228309039)) (node (lf 827491) (lf 124805308399638) (lf 827491) (lf 827491)) (node (lf 3547567) (lf 936845490254381104) (lf 3547567) (lf 3547567))) (node (node (lf 125906229436579) (lf 117653515976732) (lf 125906229436579) (lf 125906229436579)) (node (lf 1646665) (lf 954862083492184116) (lf 1646665) (lf 1646665)) (node (lf 7315693645) (lf 1022438074980466758) (lf 7315693645) (lf 7315693645)) (node (lf 3391869) (lf 7969849220534656024624) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 155659) (lf 3539325) (lf 8117450194722365145136) (lf 155659)) (node (lf 6641602578041397330052) (lf 138546787041308) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5436416069) (lf 98963563479092) (lf 5436416069) (lf 5436416069)) (node (lf 15906676909) (lf 1044959922079203408) (lf 15906676909) (lf 15906676909))) (node (node (lf 13624254603) (lf 927836090298646572) (lf 1153042464845299792) (lf 13624254603)) (node (lf 130304007577765) (lf 6641611579735509680158) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027440328) (lf 954865382027067450) (lf 14027440328) (lf 14027440328)) (node (lf 2089207) (lf 1044923084010487822) (lf 2089207) (lf 2089207))) (node (node (lf 14161191059) (lf 102262098051077) (lf 14161191059) (lf 14161191059)) (node (lf 101716973740181) (lf 783720899605282860) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076770979996205891734) (lf 1144027563506401358) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3260681) (lf 828750302433181718) (lf 3260681) (lf 3260681))) (node (node (lf 51129237069845) (lf 1144052852877934716) (lf 51129237069845) (lf 51129237069845)) (node (lf 8523341855) (lf 9372080991117006307372) (lf 8523341855) (lf 8523341855)) (node (lf 1859747) (lf 1022425977131155478) (lf 1859747) (lf 1859747)) (node (lf 3211591) (lf 140749300826160) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335443) (lf 98959536390151) (lf 140749300285488) (lf 1335443)) (node (lf 1035920284480454790) (lf 125351037075484) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1663051) (lf 1135009369000722486) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 7674521151578461880332) (lf 16040911023) (lf 16040911023))) (node (node (lf 79174300680324) (lf 837765197128482862) (lf 79174300680324) (lf 79174300680324)) (node (lf 91277957943850287122169894) (lf 1026907583170396190) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1728659) (lf 8486529196882861523002) (lf 1728659) (lf 1728659)) (node (lf 16443580601) (lf 882783598598979598) (lf 16443580601) (lf 16443580601))) (node (node (lf 954846693886673028) (lf 139647037456460) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 93696104730989123407855638) (lf 1026915279751790636) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 977398781112287384) (lf 9372081014206750490710) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3277077) (lf 855766398881218582) (lf 3277077) (lf 3277077))) (node (node (lf 52228882882575) (lf 783720896249823260) (lf 52228882882575) (lf 52228882882575)) (node (lf 139650796044446) (lf 8486340039101441851438) (lf 139650796044446) (lf 139650796044446)) (node (lf 108203214782563297027211302) (lf 124808529707088) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3473749) (lf 972885282389688388) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1171591) (lf 125353251864604) (lf 140749837156408) (lf 1171591)) (node (lf 12416524455) (lf 1035944469373550620) (lf 12416524455) (lf 12416524455)) (node (lf 100344827939107644646129676) (lf 117655261069366) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2007251) (lf 7231916387398939181068) (lf 2007251) (lf 2007251))) (node (node (lf 113811198697611) (lf 954862085975212084) (lf 113811198697611) (lf 113811198697611)) (node (lf 8781505959783715618958) (lf 963857187447865374) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121510599237829) (lf 116554675683404) (lf 121510599237829) (lf 121510599237829)) (node (lf 14020088513050675347548) (lf 855771900063236116) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 963853893275631750) (lf 116557158940756) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 102816283967642) (lf 963864884029259820) (lf 102816283967642) (lf 102816283967642)) (node (lf 68725987057693) (lf 1022399588180606988) (lf 68725987057693) (lf 68725987057693)) (node (lf 3227941) (lf 972865490777735194) (lf 3227941) (lf 3227941))) (node (node (lf 720663361889681550) (lf 837765192095219740) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 46734412161093) (lf 1144009971320225838) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241481) (lf 1022424878693253158) (lf 15638241481) (lf 15638241481)) (node (lf 3457381) (lf 118757993988184) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1384581) (lf 86870344859678) (lf 990899676470018116) (lf 1384581)) (node (lf 12550791339) (lf 1135032458745249820) (lf 12550791339) (lf 12550791339)) (node (lf 131405666967695) (lf 954865381221695546) (lf 131405666967695) (lf 131405666967695)) (node (lf 2072821) (lf 1153049057351761932) (lf 2072821) (lf 2072821))) (node (node (lf 11879456911) (lf 125353251864630) (lf 11879456911) (lf 11879456911)) (node (lf 1466419) (lf 86868935573534) (lf 1466419) (lf 1466419)) (node (lf 52232775720983) (lf 138546787516492) (lf 52232775720983) (lf 52232775720983)) (node (lf 140754603131118) (lf 8560117993903508357140) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 12416458905) (lf 9060614240) (lf 12416458905) (lf 12416458905)) (node (lf 1024045) (lf 8412679162496524402732) (lf 1024045) (lf 1024045)) (node (lf 69825364353055) (lf 1022413881966198798) (lf 69825364353055) (lf 69825364353055)) (node (lf 3522871) (lf 1044925284241702948) (lf 3522871) (lf 3522871))) (node (node (lf 12013854883) (lf 963869282075574300) (lf 12013854883) (lf 12013854883)) (node (lf 118211393167559) (lf 927840484519936052) (lf 118211393167559) (lf 118211393167559)) (node (lf 1958059) (lf 1044959920468590648) (lf 1958059) (lf 1958059)) (node (lf 3506545) (lf 8560081975002093977638) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441023) (lf 891809489551409200) (lf 77978150488493595035746308)) (node (lf 8412526040113757855876) (lf 954865381221548060) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7047094345) (lf 9371972909123995729972) (lf 7047094345) (lf 7047094345)) (node (lf 7584211047) (lf 1022438076188426328) (lf 7584211047) (lf 7584211047))) (node (node (lf 11476885643) (lf 94566926254124) (lf 140752253075548) (lf 11476885643)) (node (lf 1062946280693907620) (lf 783713204097630238) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 114912791167120) (lf 9298113878533520130106) (lf 114912791167120) (lf 114912791167120)) (node (lf 17114783959) (lf 7674638246268285353998) (lf 17114783959) (lf 17114783959))) (node (node (lf 12013756563) (lf 1135009369605242938) (lf 12013756563) (lf 12013756563)) (node (lf 134702591025301) (lf 6862999537914772619308) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287348821) (lf 1144030862041153620) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195149) (lf 936836693490270230) (lf 3195149) (lf 3195149))) (node (node (lf 1946329101) (lf 86865042718748) (lf 1946329101) (lf 1946329101)) (node (lf 34638576082975) (lf 810743597954924590) (lf 34638576082975) (lf 34638576082975)) (node (lf 107598678076773038304280612) (lf 1044959918186889238) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3342663) (lf 990893083829436472) (lf 3342663) (lf 3342663)))) (node (node (node (lf 106501) (lf 102263507337244) (lf 1153025970560024632) (lf 106501)) (node (lf 2751782949) (lf 139646433067036) (lf 2751782949) (lf 2751782949)) (node (lf 13893197963) (lf 7516815414) (lf 13893197963) (lf 13893197963)) (node (lf 62129454063665) (lf 747685508469276684) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 43433863553039) (lf 963865986695086126) (lf 43433863553039) (lf 43433863553039)) (node (lf 105015240155307) (lf 837756397210255390) (lf 105015240155307) (lf 105015240155307)) (node (lf 46734814781461) (lf 1035930176393625658) (lf 46734814781461) (lf 46734814781461)) (node (lf 17248755897) (lf 936826794127523854) (lf 17248755897) (lf 17248755897))) (node (node (lf 1237015) (lf 113258758144078) (lf 1237015) (lf 1237015)) (node (lf 3825655849) (lf 837764093791649836) (lf 3825655849) (lf 3825655849)) (node (lf 14161633435) (lf 138546787516512) (lf 14161633435) (lf 14161633435)) (node (lf 3227927) (lf 8117504223624242528278) (lf 3227927) (lf 3227927))) (node (node (lf 10551960982613777399822) (lf 94563100622876) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 516145) (lf 927837185985052718) (lf 516145) (lf 516145)) (node (lf 9076870068535266394310) (lf 127558583844968) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178841) (lf 140750643003460) (lf 3178841) (lf 3178841)))) (node (node (node (lf 204817) (lf 8926396444) (lf 8560226103384309628990) (lf 204817)) (node (lf 15637749925) (lf 117654187327516) (lf 15637749925) (lf 15637749925)) (node (lf 52232238784583) (lf 139646433230902) (lf 52232238784583) (lf 52232238784583)) (node (lf 2023603) (lf 7674674273965792755724) (lf 2023603) (lf 2023603))) (node (node (lf 7600842263877932630150) (lf 1035926879268028468) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 62125695688749) (lf 1144001175227039774) (lf 62125695688749) (lf 62125695688749)) (node (lf 119311307415701) (lf 1135023662652096588) (lf 119311307415701) (lf 119311307415701)) (node (lf 1153060609204256988) (lf 990879888884596756) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 3825410071) (lf 117656804655190) (lf 3825410071) (lf 3825410071)) (node (lf 483357) (lf 94565516804140) (lf 483357) (lf 483357)) (node (lf 68725718491165) (lf 1022408384273760268) (lf 68725718491165) (lf 68725718491165)) (node (lf 3211559) (lf 140748227035162) (lf 3211559) (lf 3211559))) (node (node (lf 855771350710796430) (lf 963865983540641820) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 125908377182403) (lf 954862082686631988) (lf 125908377182403) (lf 125908377182403)) (node (lf 893003) (lf 140752723427366) (lf 893003) (lf 893003)) (node (lf 3424615) (lf 140752253616220) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1646737) (lf 86870344990750) (lf 8560226107782356140102) (lf 1646737)) (node (lf 1417261) (lf 1144040757645852700) (lf 1417261) (lf 1417261)) (node (lf 1071971074416656526) (lf 102262098198586) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16980549861) (lf 7010438366023221690382) (lf 16980549861) (lf 16980549861))) (node (node (lf 14026940557) (lf 138547391594550) (lf 14026940557) (lf 14026940557)) (node (lf 12550840499) (lf 9298185920734395400222) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038939215151126) (lf 8412679181188222074958) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204243271870) (lf 1153025968144105492) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 32437673631771) (lf 125353251962980) (lf 32437673631771) (lf 32437673631771)) (node (lf 8389042205) (lf 1026915279752134700) (lf 8389042205) (lf 8389042205)) (node (lf 53332690018385) (lf 124805308383252) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391803) (lf 855775199403425830) (lf 3391803) (lf 3391803))) (node (node (lf 55528894341157) (lf 98963563118620) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023044291) (lf 98963563315252) (lf 127008023044291) (lf 127008023044291)) (node (lf 1071986468854513834) (lf 1022431477776384068) (lf 1071986468854513834) (lf 1071986468854513834)) (node (lf 3473779) (lf 1153025969352065062) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 1597573) (lf 86870344319004) (lf 936845485825196080) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 1035930175722176540) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564270279) (lf 9372080995515052818484) (lf 14564270279) (lf 14564270279)) (node (lf 8523735143) (lf 1044959922884509788) (lf 8523735143) (lf 8523735143))) (node (node (lf 42333143965709) (lf 1035922481221517356) (lf 42333143965709) (lf 42333143965709)) (node (lf 1062946280693858444) (lf 6862999530218191224862) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430150867) (lf 963872582355566650) (lf 14430150867) (lf 14430150867)) (node (lf 17249001657) (lf 7674674275065304383502) (lf 17249001657) (lf 17249001657))) (node (node (lf 46731190509587) (lf 116557158711372) (lf 46731190509587) (lf 46731190509587)) (node (lf 9002839869819446395028) (lf 810742497369554988) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12691792317210438467608) (lf 1035945568885276758) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3162383) (lf 1044923084547358742) (lf 3162383) (lf 3162383))) (node (node (lf 1302559) (lf 954849988058529820) (lf 1302559) (lf 1302559)) (node (lf 69823216672799) (lf 1135002771930923054) (lf 69823216672799) (lf 69823216672799)) (node (lf 9003074085041039229124) (lf 1044959918455324698) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3359055) (lf 882809991307231294) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1155205) (lf 113258623778844) (lf 8560172056890246201400) (lf 1155205)) (node (lf 3288670245) (lf 1026933971449659420) (lf 3288670245) (lf 3288670245)) (node (lf 51132727140421) (lf 113257214492726) (lf 51132727140421) (lf 51132727140421)) (node (lf 974965) (lf 882793497290637324) (lf 974965) (lf 974965))) (node (node (lf 81605370651179753903570950) (lf 95666438012974) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 105015240155279) (lf 837756398552432670) (lf 105015240155279) (lf 105015240155279)) (node (lf 51132995510293) (lf 1144016568390123578) (lf 51132995510293) (lf 51132995510293)) (node (lf 1153056760913395896) (lf 140747018584078) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 84023517438318590189256710) (lf 113258624057422) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101716906541208) (lf 837764095133827116) (lf 101716906541208) (lf 101716906541208)) (node (lf 120960373571738) (lf 1135032458745348196) (lf 120960373571738) (lf 120960373571738)) (node (lf 3162395) (lf 1153040261929697302) (lf 3162395) (lf 3162395))) (node (node (lf 105014166282395) (lf 94564442800156) (lf 105014166282395) (lf 105014166282395)) (node (lf 4765294659) (lf 7896134300734210031662) (lf 4765294659) (lf 4765294659)) (node (lf 1908841) (lf 1022418281489170468) (lf 1908841) (lf 1908841)) (node (lf 3318163) (lf 108862389338182) (lf 3318163) (lf 3318163)))) (node (node (node (lf 598057) (lf 139646903238684) (lf 7674737355146901635140) (lf 598057)) (node (lf 1400875) (lf 1135024762163740700) (lf 1400875) (lf 1400875)) (node (lf 52232104501263) (lf 1144039658134208566) (lf 52232104501263) (lf 52232104501263)) (node (lf 1108019663920054450) (lf 1153025967607234572) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1140973581) (lf 1144013270459334708) (lf 1140973581) (lf 1140973581)) (node (lf 97318524526761) (lf 9371873817837565493278) (lf 97318524526761) (lf 97318524526761)) (node (lf 9003002018649834406084) (lf 1035945568885194828) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2089087) (lf 6789140490831622602772) (lf 2089087) (lf 2089087))) (node (node (lf 5973155865) (lf 117656804786262) (lf 5973155865) (lf 5973155865)) (node (lf 8389091381) (lf 927836087681400876) (lf 8389091381) (lf 8389091381)) (node (lf 69825498701911) (lf 1022424876948422668) (lf 69825498701911) (lf 69825498701911)) (node (lf 3457325) (lf 1153035864151556122) (lf 3457325) (lf 3457325))) (node (node (lf 10805821584) (lf 95665028186140) (lf 10805821584) (lf 10805821584)) (node (lf 1026937276495052932) (lf 7600896326860307644468) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 614443) (lf 1022431476434206768) (lf 614443) (lf 614443)) (node (lf 3391851) (lf 8560036937906308562980) (lf 3391851) (lf 3391851)))) (node (node (node (lf 7379454317793767374980) (lf 1144001175697211422) (lf 990900775981645894) (lf 7379454317793767374980)) (node (lf 26941055082509) (lf 6420241643651337650206) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750412365) (lf 7896134307331279798330) (lf 53331750412365) (lf 53331750412365)) (node (lf 16443547829) (lf 747685508603494414) (lf 16443547829) (lf 16443547829))) (node (node (lf 7674638256168252850316) (lf 102263641702458) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12550824083) (lf 1134993975838375966) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415303) (lf 9371909873022863589454) (lf 135804250415303) (lf 135804250415303)) (node (lf 3293443) (lf 936830092662407188) (lf 3293443) (lf 3293443))) (node (node (lf 102815008776331) (lf 126452897808486) (lf 102815008776331) (lf 102815008776331)) (node (lf 4228341807) (lf 8486529189186280128556) (lf 4228341807) (lf 4228341807)) (node (lf 1585320401457348688) (lf 1022424877485293588) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3375425) (lf 140748629737510) (lf 3375425) (lf 3375425))) (node (node (lf 88255274414894044227608580) (lf 5100716060) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8486466154191170060422) (lf 927840486801653812) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584194637) (lf 140752723673156) (lf 7584194637) (lf 7584194637)) (node (lf 3187075) (lf 7010591507102250238000) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597575) (lf 94567060045852) (lf 972874282844225584) (lf 1597575)) (node (lf 127005338443943) (lf 113254932774940) (lf 127005338443943) (lf 127005338443943)) (node (lf 15638012101) (lf 102261024309302) (lf 15638012101) (lf 15638012101)) (node (lf 8523735087) (lf 720654015100207116) (lf 8523735087) (lf 8523735087))) (node (node (lf 81000834017446539126980612) (lf 1144008872278605868) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941189316623) (lf 9297969747952281223198) (lf 26941189316623) (lf 26941189316623)) (node (lf 1761491) (lf 1035930175722487866) (lf 1761491) (lf 1761491)) (node (lf 17248985321) (lf 855762000834707470) (lf 17248985321) (lf 17248985321))) (node (node (lf 83418980732527781374738436) (lf 125353251864652) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 34638441930775) (lf 9371756731943835041836) (lf 34638441930775) (lf 34638441930775)) (node (lf 14564384969) (lf 8486529212276024311894) (lf 14564384969) (lf 14564384969)) (node (lf 3326223) (lf 7231916392896497319958) (lf 3326223) (lf 3326223))) (node (node (lf 34636696870927) (lf 1035914782559158300) (lf 34636696870927) (lf 34636696870927)) (node (lf 140200551866527) (lf 7822257252446690033710) (lf 140200551866527) (lf 140200551866527)) (node (lf 1892455) (lf 124806919094328) (lf 1892455) (lf 1892455)) (node (lf 3490127) (lf 990896382364319806) (lf 3490127) (lf 3490127)))) (node (node (node (lf 122887) (lf 117656670355484) (lf 936849883871707192) (lf 122887)) (node (lf 7046832169) (lf 1144027563506122780) (lf 7046832169) (lf 7046832169)) (node (lf 100344827939109294114947140) (lf 1144030862041055286) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 679987) (lf 87970326233100) (lf 679987) (lf 679987))) (node (node (lf 96217938927759) (lf 1144009971924451374) (lf 96217938927759) (lf 96217938927759)) (node (lf 7010555477762724118670) (lf 9297996769550045495326) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 121510599237843) (lf 113256140750924) (lf 121510599237843) (lf 121510599237843)) (node (lf 1024123) (lf 738678309751390228) (lf 1024123) (lf 1024123))) (node (node (lf 118208171548823) (lf 1144027563976278094) (lf 118208171548823) (lf 118208171548823)) (node (lf 105015911211163) (lf 9297996777246626889772) (lf 105015911211163) (lf 105015911211163)) (node (lf 68725987057749) (lf 9372081023002843512934) (lf 68725987057749) (lf 68725987057749)) (node (lf 3490079) (lf 792721505682587674) (lf 3490079) (lf 3490079))) (node (node (lf 87421577519247) (lf 1135001672419213340) (lf 87421577519247) (lf 87421577519247)) (node (lf 14161600707) (lf 9298113871936450363438) (lf 14161600707) (lf 14161600707)) (node (lf 62129454227529) (lf 140752723410980) (lf 62129454227529) (lf 62129454227529)) (node (lf 3490145) (lf 114359947477072) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1384583) (lf 927828393717252126) (lf 8560226106682844512324) (lf 1384583)) (node (lf 11611234467) (lf 7516979228) (lf 11611234467) (lf 11611234467)) (node (lf 100949364644900102929432590) (lf 138546787516470) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389566517) (lf 1153035863212032012) (lf 8389566517) (lf 8389566517))) (node (node (lf 5435957261) (lf 116557158711350) (lf 5435957261) (lf 5435957261)) (node (lf 797232803100295312) (lf 8486466131094915432478) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 9003002017000365523092) (lf 7516979276) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 14093884496544365527102) (lf 7231952420594004721684) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14563877015) (lf 125353251864672) (lf 14563877015) (lf 14563877015)) (node (lf 434221) (lf 954857685445673004) (lf 434221) (lf 434221)) (node (lf 69825498701855) (lf 124803965763596) (lf 69825498701855) (lf 69825498701855)) (node (lf 3522863) (lf 792723705108496420) (lf 3522863) (lf 3522863))) (node (node (lf 11208532131) (lf 837768490630152220) (lf 11208532131) (lf 11208532131)) (node (lf 56630687948871) (lf 8486340042399976734772) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941707) (lf 140752723509296) (lf 1941707) (lf 1941707)) (node (lf 3408241) (lf 7674674287159932289060) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1812062219) (lf 810742499852582956) (lf 972891875030270032) (lf 1812062219)) (node (lf 97318390292645) (lf 8412490003615593103390) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192777) (lf 927843785336537146) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523800631) (lf 936836692953399310) (lf 8523800631) (lf 8523800631))) (node (node (lf 1812127763) (lf 102263507648570) (lf 1812127763) (lf 1812127763)) (node (lf 3825639445) (lf 6862972516317008347180) (lf 3825639445) (lf 3825639445)) (node (lf 135804116066455) (lf 9298185947122674466894) (lf 135804116066455) (lf 135804116066455)) (node (lf 3383707) (lf 7010456384819777716246) (lf 3383707) (lf 3383707))) (node (node (lf 12550627467) (lf 138547391594608) (lf 12550627467) (lf 12550627467)) (node (lf 4228309023) (lf 1035922479812231212) (lf 4228309023) (lf 4228309023)) (node (lf 843875) (lf 1022408384944848918) (lf 843875) (lf 843875)) (node (lf 3195205) (lf 972874287273410608) (lf 3195205) (lf 3195205))) (node (node (lf 99517413531813) (lf 6442893340) (lf 99517413531813) (lf 99517413531813)) (node (lf 4899528773) (lf 954862084565925940) (lf 4899528773) (lf 4899528773)) (node (lf 7315693613) (lf 124807858077766) (lf 7315693613) (lf 7315693613)) (node (lf 3416479) (lf 8117423173124600873008) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 286731) (lf 3359103) (lf 8560172052492199690288) (lf 286731)) (node (lf 8412490009117514285188) (lf 139646432886812) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5973286981) (lf 1135006070466150452) (lf 5973286981) (lf 5973286981)) (node (lf 16980484269) (lf 140751447810128) (lf 16980484269) (lf 16980484269))) (node (node (lf 10403045515) (lf 954857687928700972) (lf 140751447769168) (lf 10403045515)) (node (lf 130304007577741) (lf 783713200205316126) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912791167120) (lf 8412670162993851039802) (lf 114912791167120) (lf 114912791167120)) (node (lf 2023655) (lf 140748226936846) (lf 2023655) (lf 2023655))) (node (node (lf 10403111059) (lf 102263507779642) (lf 10403111059) (lf 10403111059)) (node (lf 99517816152213) (lf 8412499018511429255212) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108004270018969750) (lf 963886874932985940) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3293449) (lf 855771900197453846) (lf 3293449) (lf 3293449))) (node (node (lf 1946378253) (lf 774706000279355420) (lf 1946378253) (lf 1946378253)) (node (lf 34638576148527) (lf 810743594062610478) (lf 34638576148527) (lf 34638576148527)) (node (lf 1876069) (lf 1022431474689376278) (lf 1876069) (lf 1876069)) (node (lf 3227975) (lf 855785095008075832) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597587) (lf 98965106622492) (lf 1153049059767681072) (lf 1597587)) (node (lf 1035923583082487942) (lf 126450682920988) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5302231115) (lf 1144016568389681206) (lf 5302231115) (lf 5302231115)) (node (lf 17114718415) (lf 675616916227932172) (lf 17114718415) (lf 17114718415))) (node (node (lf 94567463469188) (lf 95666437718062) (lf 94567463469188) (lf 94567463469188)) (node (lf 91277957943850287122169870) (lf 86868935229470) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1744981) (lf 1026922977138868282) (lf 1744981) (lf 1744981)) (node (lf 16443449529) (lf 891790797853736974) (lf 16443449529) (lf 16443449529))) (node (node (lf 7822230218758660702340) (lf 963883578881130574) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93696104730988573316399126) (lf 94565516623916) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14832787659) (lf 125351842578528) (lf 14832787659) (lf 14832787659)) (node (lf 3326229) (lf 1153025968278323222) (lf 3326229) (lf 3326229))) (node (node (lf 52231030431767) (lf 810742494416699420) (lf 52231030431767) (lf 52231030431767)) (node (lf 1144019321196232862) (lf 837765195719196718) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 135805324288167) (lf 124809066578008) (lf 135805324288167) (lf 135805324288167)) (node (lf 3490133) (lf 990899680899203140) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1237127) (lf 125353386082332) (lf 7674737351848366751806) (lf 1237127)) (node (lf 15637749927) (lf 116555749425180) (lf 15637749927) (lf 15637749927)) (node (lf 100344827939109294114897932) (lf 125351037239350) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2007219) (lf 7674638245168773726220) (lf 2007219) (lf 2007219))) (node (node (lf 113811198828687) (lf 963869285364187188) (lf 113811198828687) (lf 113811198828687)) (node (lf 8781505959233624260750) (lf 86867861667870) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134705007239381) (lf 1026937269984591948) (lf 134705007239381) (lf 134705007239381)) (node (lf 141304224719085) (lf 882793497827508244) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 963857191877664902) (lf 1135023663256404052) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 855786745484361882) (lf 94564443062316) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 68725718556749) (lf 1022401787203895308) (lf 68725718556749) (lf 68725718556749)) (node (lf 3260709) (lf 990879889287249946) (lf 3260709) (lf 3260709))) (node (node (lf 855771900802187414) (lf 95662612267036) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 55531042086981) (lf 9371972905825460846638) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638241449) (lf 1022431475763118118) (lf 15638241449) (lf 15638241449)) (node (lf 3506533) (lf 140751985180760) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1646725) (lf 86870479077406) (lf 1153042464039993412) (lf 1646725)) (node (lf 11745452171) (lf 1144039658134208540) (lf 11745452171) (lf 11745452171)) (node (lf 1071971074416656582) (lf 963872580610654266) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2007269) (lf 720657313769357326) (lf 2007269) (lf 2007269))) (node (node (lf 14026940559) (lf 126452897726518) (lf 14026940559) (lf 14026940559)) (node (lf 3691421747) (lf 1134993975838244894) (lf 3691421747) (lf 3691421747)) (node (lf 48934106488855) (lf 139646433361996) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153061708850118846) (lf 7674701299961603538964) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 14563942553) (lf 138547391594592) (lf 14563942553) (lf 14563942553)) (node (lf 1024029) (lf 963864885774172204) (lf 1024029) (lf 1024029)) (node (lf 12913153249393488019486) (lf 1022421578547707918) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3178809) (lf 140748495519780) (lf 3178809) (lf 3178809))) (node (node (lf 12013887651) (lf 98962489376796) (lf 12013887651) (lf 12013887651)) (node (lf 127007486189767) (lf 954862082686812212) (lf 127007486189767) (lf 127007486189767)) (node (lf 1859787) (lf 1022424880303865918) (lf 1859787) (lf 1859787)) (node (lf 3539313) (lf 1153018272770555942) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1138821) (lf 3473791) (lf 1153030368069730352) (lf 1138821)) (node (lf 1368103) (lf 963872580610506780) (lf 1368103) (lf 1368103)) (node (lf 7047159881) (lf 1035926877858742324) (lf 7047159881) (lf 7047159881)) (node (lf 8523751535) (lf 124809066037336) (lf 8523751535) (lf 8523751535))) (node (node (lf 13624369291) (lf 94567060471852) (lf 1153049062720471132) (lf 13624369291)) (node (lf 8707655931444491223180) (lf 9297942726354516951070) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027391120) (lf 9371900854828492554298) (lf 14027391120) (lf 14027391120)) (node (lf 16577781975) (lf 792711606051405838) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161240211) (lf 1135009369739460666) (lf 14161240211) (lf 14161240211)) (node (lf 828761849185206420) (lf 810742496027377708) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 53332287348761) (lf 1035944470044786772) (lf 53332287348761) (lf 53332287348761)) (node (lf 3244301) (lf 972865490509299734) (lf 3244301) (lf 3244301))) (node (node (lf 51129237020685) (lf 837756396002066460) (lf 51129237020685) (lf 51129237020685)) (node (lf 69823216705583) (lf 837765192095285294) (lf 69823216705583) (lf 69823216705583)) (node (lf 107598382910851810972958756) (lf 124805308432410) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3391821) (lf 101165807943736) (lf 3391821) (lf 3391821)))) (node (node (node (lf 172037) (lf 102263641554972) (lf 7674728341350577111096) (lf 172037)) (node (lf 3288670247) (lf 954876376337989660) (lf 3288670247) (lf 3288670247)) (node (lf 1663171) (lf 138546787221558) (lf 1663171) (lf 1663171)) (node (lf 13577312605488510992464) (lf 792721504743063564) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 43433863536651) (lf 963865986829303854) (lf 43433863536651) (lf 43433863536651)) (node (lf 97318524510351) (lf 7600896314765679738910) (lf 97318524510351) (lf 97318524510351)) (node (lf 51133264076869) (lf 9298194943326812946490) (lf 51133264076869) (lf 51133264076869)) (node (lf 15638143161) (lf 1153035863346249742) (lf 15638143161) (lf 15638143161))) (node (node (lf 47832447000599) (lf 1026933973798649934) (lf 47832447000599) (lf 47832447000599)) (node (lf 11511025036863824265240) (lf 7600896322462261133356) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14765670602) (lf 139646433362016) (lf 14765670602) (lf 14765670602)) (node (lf 3277079) (lf 936831192174034966) (lf 3277079) (lf 3277079))) (node (node (lf 86441664369572064459407374) (lf 927836086473162780) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228325425) (lf 954858784151928878) (lf 4228325425) (lf 4228325425)) (node (lf 9076870068535266394278) (lf 17181728928) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277145) (lf 936857584882286662) (lf 3277145) (lf 3277145)))) (node (node (node (lf 335889) (lf 9060614172) (lf 1153035866567475262) (lf 335889)) (node (lf 12416589993) (lf 1026938369496236060) (lf 12416589993) (lf 12416589993)) (node (lf 44535523106831) (lf 1035953265466703926) (lf 44535523106831) (lf 44535523106831)) (node (lf 1859795) (lf 7674701295563557027852) (lf 1859795) (lf 1859795))) (node (node (lf 7600842271574581174406) (lf 98964972896308) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 7583703087) (lf 7896134291938117009438) (lf 7583703087) (lf 7583703087)) (node (lf 134704738771093) (lf 1144030862041055308) (lf 134704738771093) (lf 134704738771093)) (node (lf 140754468897004) (lf 87970863104020) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 5972893719) (lf 1035945570965700694) (lf 5972893719) (lf 5972893719)) (node (lf 1024059) (lf 1135001672419475500) (lf 1024059) (lf 1024059)) (node (lf 16980353237) (lf 1022413881831981068) (lf 16980353237) (lf 16980353237)) (node (lf 3227943) (lf 1153018271965249562) (lf 3227943) (lf 3227943))) (node (node (lf 88521290481808) (lf 95663954444316) (lf 88521290481808) (lf 88521290481808)) (node (lf 954873085387358340) (lf 1035926877187260468) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 892971) (lf 1022421580829409328) (lf 892971) (lf 892971)) (node (lf 3457383) (lf 127554087092318) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1384601) (lf 86870479208478) (lf 1153035867104346182) (lf 1384601)) (node (lf 26941055131661) (lf 138546787516444) (lf 26941055131661) (lf 26941055131661)) (node (lf 1071971074416623758) (lf 1135009369000869946) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16980549845) (lf 675618015739559950) (lf 16980549845) (lf 16980549845))) (node (node (lf 11879587985) (lf 139646903238710) (lf 11879587985) (lf 11879587985)) (node (lf 12148170915) (lf 9371972897029367824414) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038389123694614) (lf 8486466157483194499150) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17249067261) (lf 8117450179329202356244) (lf 17249067261) (lf 17249067261))) (node (node (lf 10404098780955983101962) (lf 1135032459349426276) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 8388976669) (lf 94565516967980) (lf 8388976669) (lf 8388976669)) (node (lf 53332555800657) (lf 1022407285298987028) (lf 53332555800657) (lf 53332555800657)) (node (lf 3473723) (lf 936839992696242214) (lf 3473723) (lf 3473723))) (node (node (lf 88253503491431971867082756) (lf 1135006070465789980) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127008023109831) (lf 1135006070465986612) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941613) (lf 1022435875822960708) (lf 1941613) (lf 1941613)) (node (lf 3506547) (lf 891803991993270310) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1138823) (lf 86870478536732) (lf 8560226095687728234544) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 102262098051100) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012103) (lf 102259682132022) (lf 15638012103) (lf 15638012103)) (node (lf 7449927759) (lf 127558583386206) (lf 7449927759) (lf 7449927759))) (node (node (lf 42334217805837) (lf 94566926385196) (lf 42334217805837) (lf 42334217805837)) (node (lf 1433647) (lf 7600869293167915466782) (lf 1433647) (lf 1433647)) (node (lf 1745107) (lf 9298122885732774887482) (lf 1745107) (lf 1745107)) (node (lf 16577798361) (lf 828740403070435342) (lf 16577798361) (lf 16577798361))) (node (node (lf 46731190542357) (lf 117656670355532) (lf 46731190542357) (lf 46731190542357)) (node (lf 1098977826827436180) (lf 8412526040109193527340) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12691792317210304249880) (lf 117655261151318) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3211535) (lf 140748227002390) (lf 3211535) (lf 3211535))) (node (node (lf 17044242358287) (lf 963857187447488540) (lf 17044242358287) (lf 17044242358287)) (node (lf 69823216607263) (lf 1144009971319881774) (lf 69823216607263) (lf 69823216607263)) (node (lf 9003074085041039229092) (lf 124805576917028) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3408207) (lf 891817190561988670) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1220741) (lf 113258757996572) (lf 7674737348549831868472) (lf 1220741)) (node (lf 3825541157) (lf 1035941170838618140) (lf 3825541157) (lf 3825541157)) (node (lf 44535388872717) (lf 1135020364117164086) (lf 44535388872717) (lf 44535388872717)) (node (lf 958563) (lf 936836692819181580) (lf 958563) (lf 958563))) (node (node (lf 81605370723237347941498886) (lf 95666572230702) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 131404458762415) (lf 8412553054010376405022) (lf 131404458762415) (lf 131404458762415)) (node (lf 64327135043605) (lf 9372080998813587701818) (lf 64327135043605) (lf 64327135043605)) (node (lf 1108019664322756792) (lf 720658413683654676) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 84023517546404981246148614) (lf 113258758275150) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1531963) (lf 8412553061706957799468) (lf 1531963) (lf 1531963)) (node (lf 14094516378) (lf 1144039658134306916) (lf 14094516378) (lf 14094516378)) (node (lf 3244315) (lf 990874387702579222) (lf 3244315) (lf 3244315))) (node (node (lf 88521357582479) (lf 1026915279751708700) (lf 88521357582479) (lf 88521357582479)) (node (lf 13356277955) (lf 927837187193028654) (lf 13356277955) (lf 13356277955)) (node (lf 62129454243941) (lf 1022424878559035428) (lf 62129454243941) (lf 62129454243941)) (node (lf 3375457) (lf 140750777221190) (lf 3375457) (lf 3375457)))) (node (node (node (lf 79791760605869320014184452) (lf 139647037456412) (lf 891820484667686980) (lf 79791760605869320014184452)) (node (lf 3154485291) (lf 1144031961552699420) (lf 3154485291) (lf 3154485291)) (node (lf 100949364644900102929465414) (lf 126451354222646) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2007157) (lf 882782499087351820) (lf 2007157) (lf 2007157))) (node (node (lf 3288473615) (lf 102263507337270) (lf 3288473615) (lf 3288473615)) (node (lf 97318524526737) (lf 954849988864278558) (lf 97318524526737) (lf 97318524526737)) (node (lf 8117540287063797563540) (lf 117655261069388) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 14093884496544902529118) (lf 7674584206371291693076) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10268893333) (lf 1135024762768031830) (lf 10268893333) (lf 10268893333)) (node (lf 3959791645) (lf 8412643133699505373228) (lf 3959791645) (lf 3959791645)) (node (lf 53332690001951) (lf 1022425976460066828) (lf 53332690001951) (lf 53332690001951)) (node (lf 3359023) (lf 140747823890458) (lf 3359023) (lf 3359023))) (node (node (lf 88521290481808) (lf 1135002771930857500) (lf 88521290481808) (lf 88521290481808)) (node (lf 1026937276696404100) (lf 7896044232040197341236) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 109412288176133264657432618) (lf 1022435874480783408) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3457387) (lf 7010555471708161441828) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1138699) (lf 1144001175831429150) (lf 1153042464174211142) (lf 1138699)) (node (lf 3288702989) (lf 6862963501421172195358) (lf 3288702989) (lf 3288702989)) (node (lf 62127843434573) (lf 927843784262795322) (lf 62127843434573) (lf 62127843434573)) (node (lf 16443416757) (lf 792721504877281294) (lf 16443416757) (lf 16443416757))) (node (node (lf 1204243) (lf 927843786880041018) (lf 1204243) (lf 1204243)) (node (lf 837768498751226002) (lf 1144001175227334686) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 119311441649815) (lf 113257214640206) (lf 119311441649815) (lf 119311441649815)) (node (lf 3416479) (lf 1153035863748902932) (lf 3416479) (lf 3416479))) (node (node (lf 10671579275) (lf 1135033558861054054) (lf 10671579275) (lf 10671579275)) (node (lf 4228341791) (lf 1026915280557473836) (lf 4228341791) (lf 4228341791)) (node (lf 1585320401457315920) (lf 1022431474555158548) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3473729) (lf 828759099197292592) (lf 3473729) (lf 3473729))) (node (node (lf 99517413499043) (lf 113254932594716) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486466157489772093574) (lf 9298086853637220974644) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7584194605) (lf 1022431477910601798) (lf 7584194605) (lf 7584194605)) (node (lf 3219847) (lf 1153022671488221232) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204363) (lf 95666437472284) (lf 1153040263674527792) (lf 1204363)) (node (lf 127005338427555) (lf 116553870311452) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564335817) (lf 1026922976333217846) (lf 14564335817) (lf 14564335817)) (node (lf 7449731119) (lf 720657313635139596) (lf 7449731119) (lf 7449731119))) (node (node (lf 81000834017453136398098436) (lf 810743599364210734) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 34637904994319) (lf 9371756724247253647390) (lf 34637904994319) (lf 34637904994319)) (node (lf 14430134467) (lf 102262098362426) (lf 14430134467) (lf 14430134467)) (node (lf 17248985305) (lf 1153025967741452302) (lf 17248985305) (lf 17248985305))) (node (node (lf 83418980840614172431630340) (lf 9060614220) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772698647) (lf 837764092583657516) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384921) (lf 1035945569556414550) (lf 14564384921) (lf 14564384921)) (node (lf 3178773) (lf 7674638250666331865110) (lf 3178773) (lf 3178773))) (node (node (lf 52228882915343) (lf 86868935032860) (lf 52228882915343) (lf 52228882915343)) (node (lf 140200551768223) (lf 7896044228741662457902) (lf 140200551768223) (lf 140200551768223)) (node (lf 57731273252903) (lf 124807321747518) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178833) (lf 104464342827070) (lf 3178833) (lf 3178833)))) (node (node (node (lf 188423) (lf 117656804573212) (lf 8117540271112959230008) (lf 188423)) (node (lf 7046897705) (lf 963886874261880860) (lf 7046897705) (lf 7046897705)) (node (lf 100344237589254090412032012) (lf 117654187327542) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 111830139851395718072385586) (lf 1044923083876270092) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 113810124972175) (lf 98964972421172) (lf 113810124972175) (lf 113810124972175)) (node (lf 8781505959783715651750) (lf 9371783745845017919518) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311307530437) (lf 1135020364117164108) (lf 119311307530437) (lf 119311307530437)) (node (lf 1040507) (lf 747685509006147604) (lf 1040507) (lf 1040507))) (node (node (lf 118208171532435) (lf 1144027564110495822) (lf 118208171532435) (lf 118208171532435)) (node (lf 104466155454634) (lf 9371783753541599313964) (lf 104466155454634) (lf 104466155454634)) (node (lf 53332555767837) (lf 1144052852273938544) (lf 53332555767837) (lf 53332555767837)) (node (lf 3522847) (lf 855771900465889306) (lf 3522847) (lf 3522847))) (node (node (lf 105014032031895) (lf 1144008871808172060) (lf 105014032031895) (lf 105014032031895)) (node (lf 8338874188302428700867) (lf 963865985285799982) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15638257893) (lf 1022413883576811558) (lf 15638257893) (lf 15638257893)) (node (lf 3514795) (lf 1044949473497514064) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1646727) (lf 954849991347306526) (lf 1153035866970128452) (lf 1646727)) (node (lf 12550774955) (lf 138546787385372) (lf 12550774955) (lf 12550774955)) (node (lf 100949364644899552838074382) (lf 139646433361974) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7852564565) (lf 990868890144440332) (lf 7852564565) (lf 7852564565))) (node (node (lf 5436219409) (lf 117656670355510) (lf 5436219409) (lf 5436219409)) (node (lf 97318457409680) (lf 963857189192777758) (lf 97318457409680) (lf 97318457409680)) (node (lf 9003002018649834291348) (lf 138546787385420) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 115457101795695841518534718) (lf 7674674278363839266836) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10805780629) (lf 126452763508832) (lf 10805780629) (lf 10805780629)) (node (lf 434205) (lf 8412670155297269645356) (lf 434205) (lf 434205)) (node (lf 69825364418639) (lf 1044959917515800588) (lf 69825364418639) (lf 69825364418639)) (node (lf 3309873) (lf 828752502127525924) (lf 3309873) (lf 3309873))) (node (node (lf 11476967587) (lf 98961147199516) (lf 11476967587) (lf 11476967587)) (node (lf 98530627489893313900199942) (lf 837768494254080052) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941675) (lf 1022421581366280248) (lf 1941675) (lf 1941675)) (node (lf 3441009) (lf 1153035864822644772) (lf 3441009) (lf 3441009)))) (node (node (node (lf 9597722763) (lf 94566925910060) (lf 8560262142076933308496) (lf 9597722763)) (node (lf 97318390292621) (lf 774706004842872862) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192721) (lf 9298086856935755857978) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986798679) (lf 972865489972428814) (lf 7986798679) (lf 7986798679))) (node (node (lf 10134659219) (lf 102263641866298) (lf 10134659219) (lf 10134659219)) (node (lf 31339638464533) (lf 783720898263105580) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108004270019068102) (lf 1035941171509903438) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3178761) (lf 738678309885607958) (lf 3178761) (lf 3178761))) (node (node (lf 837756402512576650) (lf 139646903238768) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8523341879) (lf 9371981911925203976236) (lf 8523341879) (lf 8523341879)) (node (lf 1876195) (lf 1022413882503069718) (lf 1876195) (lf 1876195)) (node (lf 3227973) (lf 990888685782925360) (lf 3227973) (lf 3227973))) (node (node (lf 125905692598437) (lf 125351036895260) (lf 125905692598437) (lf 125905692598437)) (node (lf 5436416071) (lf 963869282746941492) (lf 5436416071) (lf 5436416071)) (node (lf 8389501005) (lf 140752723689542) (lf 8389501005) (lf 8389501005)) (node (lf 3441021) (lf 855780692532379696) (lf 3441021) (lf 3441021)))))))
set_option maxRecDepth 524288 in
private def p33525 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ea63f987a8a3831efc3ce51bf81e601d23b8c77b0ee11f3e3f187cea37b14dc8ddc64b0dd946e6079848f00e60b8a8dbc6cf0c8e0cfa8dad1590bd946ce2fb9140a3631ff43dc479590121e52899c57d226546be33c86150dad46b607280caa357179c3278534a35304c419351a787ba16828d2c5b70c6143662a18601012e43628d1c41d00e945a684b834521360bcc8b447358fea1cd28d0c70500ad425e2f5826904d6425a3b5c7b50ed51f5e30786d68baf1f5c2eb519f82623cea8cec68d0dc9466e35e867b0db5458e32982f305ea458c29b5199868e465e329919585e60bd48b3d1670a6d464e24b852e8def1bdc3fd519188ee18ca8c7c2650bd94636063846ca2f345e43d4518b84ca0e6c314833f2313193437650d782fa10c486b91868dbb1afc36e518784d605f41a2518580da01c40e851838c361b728c0c1d31fa1437e86f87948f7b19f436d46f98df21ef28bfc6290dd945f60838148a2f71434276449b830e394a24cc499093600aa16fc39d0dd90b6e16f806b05b5141e055846c8a03141c32585008db3187435f867d07261b628bcc7f3101945de2168429005545d635f86c50eba45c28b9c3ef0d1e16cc23884670576039c06451718d7e19e430a86d88b4b15f42d2516f8b02188c1f7868f0b6545b61cd86e6a2d7091c1208596a14b16042c282228fa7429436b46fd8dfa1f4c2eb516985ea459e2189162a2cb023c0bd9163885e00aa8b0c6070519457e15882e0a2bb0b44318515ba27220328acc5830b0a00aa827c479209d455e33d855f0dad455640087918fc61e428a9c5f708ee109c04b8442a2a305c40ba802aa29f18c48a6c7fb0ffa1f728a5d0a10fb545262fb91350c621d5c40487daa28f11cc23651458c1e450e35f86d8a2830b44319513f8afe19b43018596a27b079411451258afe18147b2480782f242a23aed125100d1bee37d875ca2770ec419147598eb244e63f987cca26f0964152513584ae0b3415247d58faa175a899c3dd0b4944c607582e0a25f173c2ea86330532116a896c25905d60ce284ac49721291b5e35f86d6a25714e429751298cde1b32893c259059e0a92892c8090ff11d6e3f1875aa2471d6c3f1880ea24308843128224a23f0124110862521a5447602b87690e0b1f64382511b876e0fca18cc03904820774104430f861e191c18c511981de076288bc49d0a61041608281030ca94456176833ea22700dc334866b0255443e326865309fd3ec68878fb107fe3ee2888d1111eee08fc7c15111847608f47c8510f8802102c7d7510d806e058403a510b8b52105c87b510983ba081a883c66b062544162bf858307a1440e121824105193eae8818fab080a3efa881c40d08123e8a7b2c25f0bd93d6e7ad8f73045a3d927adc23304723d6a87bc04921ed4406024824500e943fe0808122a1fb0e8431483a4a1f704040b08122a1f301b4035805921ef089401483f4a16f3dac86990b7046a3d7a87ac04b082e01d2879cfd30c5a3f02878c5810d161952877c33521db19ac18b50eb82020c2409150dd81d2073a051c03501451d0e3fb8742a18f012486350d38482434a86dc16503ad434e02481dd044942de7c38f771ed60ac485b50c7844a004c03a50b78092090c11347838fea1e0a859c25f05260a341a2808101d60292858c6030cda1b3a857c6bf0cfa0e5436f4d0f884201d2671c0690a49315e249850d09d52df653490b115e234ec5be837118ae19f46718d1f21a642dc65686bf0aaa1b6c40386fd06b634e486d87b7218e153c6878cff8a1a15ca671d0b115e229a44ba8ce319fe434c8724cff94d234ec5be849d18ae19f41b886bf19fe1b6c40386fd0f6e1a2427f850b21b615ca67fcd3b21622bc45be8a690ab242bc8598cff0746070486e90e98c5611c2671c49d19c61a2428e84fe99c70f942098cff1a761564038806d03b23ef423a8ce2a1cf05cc0bb802aa1cb1274855853721c710bc1f950b98d7e0bac33e833921721b62870d0c90ae1437e40487b6a1bb10ac2958ce319fe150c2ac84750917420c242c48500da122a86dc54319c5436623a84270885435e3298536a1ab09a413581d583aa14da869c17921a52df653490b115e22df4869c34d195943461f4802aa19f11d42ba4b7d82f20d8c8678b7d04be0d1a85bd0cf06c62df412f83448bfb15ec33085fd216d433e176835f181d43361768316a197071c15a81c4a18f14cc298842b092e12746718cff1a1e347c23a90c38a1a15c22cac57f0b2942ee2ef86d2a16715642aa8cff2156347a3bcc6fb0ef142c68588d390cca29a485990c70da542ce29c8a691a7642c469c855d032a0d3465690b306c62df486185732176432685087b6a18f181c1b18b7ca18b04c40d550c394d2199412f81d306be303c17683450a9e14a46878dab0a1a19543448d1ea183127485fc42b0a5d42f62158536a1771afc36d867d18ad42e6405876d8ffa1db285bc1ed0b2142d623a8570a1670e5462b50b186ce29a23cfc7150fea1e7a857c5590aaa33fc68f90ad82f242ae21590a9893a14da853c6bf0c3a095c36c90a58bae202c3eac7fd0fa9428e3ba90a19012201a84fc66f0da5427637c8810a13714d43298344a133127429750978a6a075625184a50055074e0e9806903a942562a7852ea127154c21383dd08ad4246034806f05c5) (ReplayFast.packedGroup 6 0x21c068525f820a048a8d3c5fb234d497639486f4a4b719cc2ca52598cda165292bc0872359495604380caa4a717743665251820e05fa927c629247d49362159094a49718a48ce52498a82491e2ff86c48fdb11d43f64c358aba155c2ad8c5f188a30d4922c6272339490e07881d0a47b1be42b850c38a7a430a918c249041948ae33286b2a3df09442e451ed8a0647960838140a3c3140427f84a10281469e1e3858aa2e7096419c51498d0a43aa89ac0e5019d44be12b85d688d3178c234512d876e0fd2875c6270dc943963119172a173187c8975093808a48f2404c2d724611ff62bf922a8fef005c8f047f5859a45223f9c67f234d1fc602590e48fdf0e2c85c47ed8c2e424a3f1c03f23c91f862be91ee8fb301248f647c982b60cd23e1c61322691f061c3912c8f7b1afc3de47bf82c243aa2c5c57b0b15046e017811a8b4315f42d041f1806207c20f9c03103e507be01881ee879300cc1e443cb80660f2a04ec02d013902660168098813700b404d409f805a027a09bc03f026d04d601f8134827300fc09c4133807e04ca08fc02f023d02ce01e80b2816f00f405b40b5807a02d205cc03d0171085e02082168433010410c4215808208520fac03103e9086e020821a823b00bc08e43e180860f821f1c04307c50f7e02183de8db71afc36d45a38afa168a3c7c7fd0f1d1ed63fe87c08f1320243e4473b90121cea3a8c7d90ea11d1e3ec87468e231f64388471b8fb21c6a3c3c7d90f111dfe3f8877e8e9f1fc43a7472d8fe21cb2391c7f10e451dee3f887868ecb1dec3b2473f8ef61cfa3d3c7bf0f4d1e4e3df87928e7b1efc39e45d78fc6175a3d8c7e30fc11e8e3f987a28f031fcc3e147738ee61e023c6c7730f611df63b9878c8ebf1ed43af47538f6a1d4a3a4c7b50e911bce3fb86f28e971fdc3be47098fea1d2a31fc7ef0c7d1c1e3f6863e80af1c2402b47018e0e015a37fc70100ad1bd637f8056801b1bd400646f38de60032222c3c70bf6197c2228093052607ac2c851838d7e460a19cc6c106711b1635e86c48dbf1afc36f458d8af616322c7c57b0b1d16462bd8590a1c7012c871522d808a48b290ec5832439478e02391e2a35b01148d644df8096137a89ec0492279447e120911ea2430124890516b8afe45aa88dc04b2235458612f9160a2fb011c8be51578c36455a884c241221143ee01b90faa217091c88550ff806e43fa110c0490441088e0248222844b01241124229809208a21fac04b07e90fe602583f887e7012c1f943f180960fc21fbc04b07ed089e0248226840f00e410340a7806a029a052c035014907a62c281e8877f160c1df4129806e04a2092c0370249048e01b8122819b011406640d1808a03422d9c5810b65050e0238142828b011c0a24149808e05220a3c047028d033e02280ce8193011406440cb808a032a054c0350151049e01b81268283011c0a0412b806e04aa2cbc57f0b2d16662bf85988b6316042d845af8b0216ba2d6c5810b59081601c8204841b00e4106420980720822105c03904150f4601d83d0879f00ec1e743d580760f521e9c03b07a50f5e01d83d68b3715fc2cd5233808a48ca90bc039242d429602490a4a20b00ec88252418bb248fa721c27704e6390a91fc6850dc948f60648089011617b291dd23b059e0b44584523b97920b2c5c0523987ea160c1de8654a46f388c75b81811df548d62f4826b04d2195484ec49f094200aa3ced09d0f3948ce0738461245948c612d80e701da0b04869828ea45f190c32486b0a45b022c065522b8b0a17a4104828ea453109c23a845aa44f3a7c14e8fec99e7489c2ac855519e5489e67c855f1a31489634485030c8a1ad2911c6890cd2146c35a4f639f4e16247b151e1804610b48f046bb892a136a35cc6b90c821aea910c42d0186024290fc16703b1487620a841b077d486e35886b302d20cd290cc669092e195290bc05d0036082290ace331d8a063c7ce52139d3a412c2279048a36315f430c868124251fee8d887faa427084c2d1521191e6151c47c520f8eb20a92906c37f06f2235a905c68522d91d563f18754a4130dfc43f52078302363a902c3dd1bf9480e01b8039240319ac86651ff9da639040c08f4c8f371f8c3cd51fd87060de44524f41806e00d401d8ec71c6a06047a044f189e219528fdc2f70ca947ce16591f2a3f30b9c19583228eaf20243ab4dcb845a372a8f3d1e700ad47de29d90c2a3eb00dc01d84db09ba142c29c8570a3e7095c15247cd8aa243023ccc7cd0fe61e628f8c51b09fd1f163f187c48e2b00f43fa8715016947be30a85a08e071fc43818056a3ab015c8ea81ee8fff1f0c3f987fea3db0ac411151eb89ee072a3d6c7ad0e531fd439447e98ffa1fa431f51e989ce24a2390c7f70e41479e3868700a3cb03e409a51e382ba05028f0c3f508e11d863f9876096370d7c1b18b1a8fd71fcc3f5863ea3bf1fd438a51dd86f20dfc61251db8f9e1dba386c7f70e1947660788074a3af015c0f891d58e861c02382c0570e0a1eba3a2c7f10e89474e4b8897300e947460738074a39f04b40d551cd82d201d226fc49d077a0fc226bc4d70c8a137a8e5c62708561bb4325852ea37714cc29885e3237547262a28574a38f03c40eb8071091945b6314916ca38b1b041c587bca3531a0c8d451298a9e44a28e1c0ef03ad)) (q (ReplayFast.packedGroup 6 0x3abc80c906f059e11545da855709d22a2c0dc8f309e6b487c9278f3505c2093c12886b89e6b3f7c34286e50bc61ba48a4870b27360b3c0e981b51e6a14da79dc16503b13cd69d0929d0c96128c37483f9037606e479d8f3521023cc48378eaf09ca11545da4f3588f215b45da8f3520e53cee843908b20f23cec23c84e717694e96320864b09b14e8e03681d8a74318a41cf86eaa737409480f93958ada40627efd1491fbd475e0da85369e6b13a479a4fdf81e2123403881d88e171c2c8ce85e30d1a1ba40e981b5215116ee01885bb0b6e475a385cfdf0e160b3c92592451f823fce23c847b17593f7e92284848fcf127427f471580e601ac246470ba48a121492593950e1611fc9cd470ba4961a34374939527420b6c1368371233a182c385847b0bea3f0431980ef0fce0b843bc806f0456092412183b303ae3f7c7f982fb032a06d40dd81db03de3d54757874100fa1c529d0c47927374e647e0470ba4964e5438593991fa23f042b58fcc8e174e647e88fc127320b6c136847d0ada3f1c9cd82e101d603947208e8700f2027438591df016a06540cf81a51e9a3c5c9cfc10723c54e6e037822b049e094412482431f263f4c7b38f750062076c020939b0dfe1bd43a18709273b07c40f785b7065608629cdc151029a3b4c78b80ff26b54e6607782e1272f01bc0ec5395a53a4914925919d0bc21a34374902520323e1423c856d0ad6407c9c6939381d2487a9c6c1672046392c9c681d3036a3d3c0c08edb272313249c7d32d024a19ac082538d82ce28dc0ec89c900d6089c4fb82131fcd453e2f9914ea71703cc246938980e60b829c3c5dd0bd60a329c2c6070ce21b4a265c4bf099619529c1c4c9098214ba9c0c10d0ca94dfe07c811ca6fb0784104537b860e048a9bcc24104414dde2668124a6eb1c3c04e53738236001404c53718cce165a9b7c06b0b914db634b8654a6d713842925369820204929b3c0fb030204729b2c0b726c74d7404e5361810202929afc079016a026c9aec70d0e2d02de03c80b6a6b71324092473580f602640b787350e154d6603f80e101954d5e07680a4a6ab42749a084ff027e43429a9c2490411453e8a786c4a6a345dc98e534f8496081a8d1c03b234519de33b849909b54d3606b8f7aa69701f405a534981b239da9a3c2bb07514d1606c87490e014d0e24e8502a6834274281533f8cf245c48ad87e0a25b1044896533d83b607ba99dc283040d4ce61a4835d06be26aa99bc6dd266b43242ba53318d124cc2999c2ed255f0d149578340a6630bb433583450bd21952997c25f26524c0a996c16302554cae12f8342a653191c1a2532785ea0d12992c0e901514c8e0ac8146a643038c067531f8e421caa98ec6230bd94c6e07080a8a633065c73d432586fa0c9298bc47519ad4c5611c91a08b2317ec2c853138e221c92988c06905c14c3e1328346a61b4684986432582621a0c192530d8f5e144a985c20f05514c260838142864b0cac1738324a5a30e0412b92d0a60f31f423a8c6ca60b0d3453753038c0e1b3a980c6770ca94bfe0348124a5fb188c34783ef0b594bee1ca87bca5f30e5c36d52f7872e4bd630e86dca5e719c436752f184b60a42977c25b05854bb612d85eca5d718a41cd86ec8b230f1c2c852e997da11d45fa523585da48d488a52e784920b82616c6e90dd6193461652e58d1e1952971c6750b294a463339290a5c31a1437452df82ae050296ec2ed06894b6e1018596a5b3084c15252d785da0d02897c61f225d4b561358342a5a716d42d752d18162187c15352cf829245f40848340a59b1c0c38c517b82621a0c249917aa4e317ac14851b582ba051a8b1c245044d30d6035806f03a130b62f2833e954f2a9c61a9271185a31242ae86ef18bd30ee0be817b067a46d2616ca03187649c4616854f1892074c2a18fc8988b01b41e84c3b987649c447588e9154e3124616853b259a317c1c28665256e311424e868903a636ac7cf8655074a435c19d9162a59b49c43778c34a59719a426c52c9892a1362963c069091d4b161768312a5871a3437652a18aca4a82960c15902814afe39086fea57b080c95dc6050b354ae631585eca56f19ec28692b58db643242b952b384be0cfa958c2ed0ca94abe13283a8a55b202c37b86c4a55717e432c86c4a553022406852a784be4452952c1f7051949c69388c5ca5470f6427f52918d0e4a422e5c65b0cf614342e58572986b2a9c6248c3523014a861c29182a25342542ee9128a53f0eec1e7529d8d1618843725179a2f213b294dc77b0f41172e3dc87b70dee428436285cb0dad4a662da83d90b594a462df916b8b5a16c42ec862522d64a441105297892e135294ac6250b594a4e0f08204a52307742cb528f876e0fc291ec541249211d491e88028f4b17ec286865f092614ec1e384b9087a1e443d2528d8c421a2c20a84230b594a2e24a84d48177099c05d82c2a513050400f80d0a50f091c110528582c20cd2941c105060a048a8f0c0710d1214741f291e08ee70f243b98056a503105420b86b0a4ff1fa4405527d84ca0b1a92cc60324b149ee04380c8a4f3199491584230d6949de083927582b60502939c2530b9149c61b38a02a4df4244936c24f066949ae3808753042949a616182c504c60892933c16102454996132833ea4c70bdc010817ea4c3) (ReplayFast.packedGroup 6 0x501e33e9142903f207c4ea54038cca4c0a980c71b0e71412624a93009713199436747f38afa1fca40fcb8913b241241ce8989103e12744e689c3026212940a49403280b074c78954038aae273a824c81f093a273425284a30c96194c5c489d90dda16f42f2862713a60fe41a389c907ba05e493089890ac2412475381a31e563ed40ac8142a803189c16f53ff8f6245729fcc50b09fd07c611c81f0a7eb3dec7cc83af1f11207e4e7881f139a2e244ec868527fe272423c855327f2178c29b817927e94fe64e789c908f22e249fc89d8a7ff1a144e6862708560b7c29b81d31312270c8be93fd8aae04c478953fb87b211cc23353f985be4fd28cac15b028d43963c487f8903f207c5c489d90d1a2084305860d0c221bb416f89d31392160421590ab02fa439240fd195103e14dc9fbc5eb06894f9640087b10c5d4ece0348140903f273c9f28b8913b21a348ca817d1042207c0bd91590caa4e6c9fb89c90c4e43ac21590c127661bb461d85390d9217bc4eb862f229a1b129fbc9cf02f22624224855b27eb12149f9c1d31f7946565c489d9103e20844e193f1139246540bc833b1312273c2ad8479090a0df482553f18d1a189c855833b0dd92e265c489cea7df07dc9de53ed87de1a3c27f53eb8c0a0a429f4c42708ad4f9e2da862ea76716d497e89d30b6e199c4e850ad900e05e42f5834697134ecc30790ad0dae202c37b8b8913ae199440886f9101e1ec44e3847b0bea18cc16889a50c0e1b4c29c8574a7cb11ec4e350ad8aaa42b44e653e381020d0a9f0c54f213d42b62ac855d139242b44c453df82f242f29eec66b05da0c429edc37f22854f662db860d22bb17dc8ae53d7a53e0f3c1db84fea7ab1e4c3e3539ba736273a9e9c41d07a14f3e2df86b6a7570f748ab855f101e1e6c22b539ba75627649e789d70cb6196432e89cb138227442bf868524320bb49cd53d1878210f29e7d3ab13b21bbc9e4c27f13a94f1e3779148a78b1e4c3f253aba78e275c4e393c913a2275423d93ab0c1e197c4e585fb101e1ec4319854f278a181c16889a4a7934f244e0866313964f1c4eb86030cae153c36953cd892e14c29e4d3c713ae180c4e386572756203c9e487b1134a080c2cb85b513aa4f2e30785f508f618ba9d5c63527554f2640787b1138e18044ea82d10c1e11ec31953c7a78e202c37b8b8913a94f1e32c89d10afe19744e0865b139618d49e387d713a94f1e40f88210aaa15742ac89cd13122724344851b215605dc90c82ef26a94eae4ea860f27554f1632b86d2a78716d41648630a757450c36b85550aba15644e68989139210ac40393aaa7830e5486253a785924e9a9dfc5b522860b449dbd3b7101d4ef617690cd0622058409253bb8406181414653b98f6a1f729d7c42109192e265c492490cba0d9c9cd93af13814ed6268830e97132e245cc835b138d2e262f993b527721b1432e8b88a7734ed42a283611381162e2db858aa76f1ec431853b586ce4eba9d9c67d13854ec632586b6a75f0bb436a8365134a097c88a8345275b05e41d453ab86f227129d4d14b0dad4e9e0f5828ca73b10ac8c9539b869e27129c6c16b06714db624e8654a5b7181496d53658a7a196c3624b7d96fa34a29b1c485091e039c238535f8d464db29a0c189032e4d7a09dc025003e04ec9a0531185fe07ba839c1451fbf042c08486549fa701fc07080a48e3b1df438e4fb784c6087c31282be9eaf13247984bb5976a1bd279ac2ef06693cc60af8124842f167c10b4bb58e521c240998215032a0a5c0644bad8842123a3afc6750b3511be3be873288d311a423745bd8c421bb2169c7010ebe0b4a2ddc38306ea0dec613427f976a09fc7e841f1808200c40ed85bb042e1c243a086f50b7a07c213fcbb504fe0b3c79a8fc108f211ec8a4924f17591c2e210841f00e601c419a866b0d6109fe5da827f249e3cc213fc27f08921c2c94e83f71eae123407980e7201e11547484f5784fe11e45da8fc084ff2ed413f847b1f823cd68a484849e6301b403982e11f09398e079848e84ff2ed4385827f1cc52b76076848c84ff3e14075827f1f8215b47e3924f05c201cc0378251049e3cd213fc0eb1b5e4a7413f8e871e6218a49d086eb05623dd424780710842104c20f81471fa63edc7e38f170b3e138c0d28adc9e6303ac1708073091d09fe79882db27160a1c13f8fde9cc72ed4731847f1f0a39047e080d51d0e3cc48a4938a9cc72ed43858e631eae39048398e86a11701bc98850818266002c10a507380f241cc05a87170e1a0274136924f05b541ce0ca819f034a3d348be8f169eaf2ed47ab8e409fbf118431385ec9eaf039479882e1049e090c124825104560b6c1368bb51fa63d9c7ba8f931eae1c3c04e807700f603340648f4d0c4e07043754f578e8a1d3c0ed939c9e6b149433486850d653cc631482b50dd5398e7c28bb58e164a747ef86852292493c37286e90bc23cd403680d301de03a407183f71e6211e423d8f571cc615ac8398bb50aae2a2a731ceb5204a398c16782d100f24d927abc70b1fbe452492786850dd23cd407780e3253a01b41fb8f3108f611e407480d3032a06d48408f57204a398c1688eb500fa4d8c9a550818d0a1ba43858fdf2292493c79a80ef01c64a7403683f71e6211e407486e50bc215ac7f99073859e4e349cd4f31a10e))) (q (q (ReplayFast.packedGroup 6 0x1e1287ac6270dd90eee1dd83d4855f0abc15c85eca14703ec17f811a8ea700a41f5822284331d4c10c4d7382c64d6a671c06d19c507ce11681db03e535be24a851b0cd2136a687d31f0239334e0798d0e981b0a341498c0b81d602923e5c58d0f6a1f2a3feca4d14b628cc1ee87fc97b7021c8ac4a43a89e29623feca6114b2296ca27933e842f17a410b47d99ade36d41808d72813f181c32185e90ca2027c3ec948f293e0c4a3ecc5e9295a1ff210bc29326a60a4204fc6070c861b3c2f494ad0da619442bf858304da027c14682931b2e03ac3ec8dad042e3684a4693611ada0c5c6c783010306515a10bc09f1b2e09b430386430d9e17a4a56828d052603ac3ec8dad04720b2437786510b0216142c48a43049e0b8414b8bdb05f207d49b082250e820d146cc91df0e12076c10b8da32892369405282970bc217a403b807f1ac20b1c06c80b3032a0e925edc32917b60c046b6947724cd2f6e2f486510afe1604a2b8c0b181a0d345ed833f06e20ecc8519170948736b46cb85890bd252b4328857f0c86367418882fb13d20d348598bda8fb3365c018857f0b02161435591ef0d5250ec12890f51b3a0fec2108da705c2368c17d82371b4a055402183ab1b3e1f6415a8d991ac24d1499e409f8c0e190c367809f0506366c5218dad0d564a6a521ca431b42027c1418d9b0c0e190c36785e9295a334c94dc3b11b3933563168da499a7102411e80330b0251ec35694bf05f20c246d390d31ada12cc3bf8d99030601046c780812972047c39291a101a60292521c09f0506366c30386430d9e1bbc2bf85810b060f4420e8419082236b46d28da321a618b46cc859f16f9027e30386430d9e1b4c2f4857f0b02160c13682911a924d4c12494c1013e0c2435586ad1ada36b46d390d3031a103c6cc877f1b420f4420c84111b4a52446d1859f14b611ec534477f8c9e190c1e084b309b6290a04fc6070bd20a441648d490c861b3c37794ad0da6192432786510afe160413683131b3a027c6d386b70b6a47bca218417083a10841fd8da31b4236941da843701ba4a6c6698d7b294203fc2539159079201dc3bf937499a704b4273850519aa336c6698cd70c1a4edc8d7409f8afe160c35494a90992058c6d68da129420494204823f1af6040401f8d8f030e528c387809f29263692a51c02d0e0652eca5154c18ca2190ca5f83131b3a05340aa8d7b1b4e1324a5054bf86121ab4a5ecd6d02a6369aa5dc0d301aa0b8415a8d60813f10dc06e809ea97303dc07c9159008e35eaa5bc2fd02a2046aa5ac0f90265524e20f8e629b97524c6f984051c0936c66d88dcb1b7552ce180933ca9634684392811ca95f038403f80c8a95b00e401a8292a94b17a4328857f0b0a190c148828d287a5292a55c07b01314d4e2bf858526a54e8e03893a2a953106c1e854a783b23672a52c3130411528e1d58d9ea943055c07f8124a93f52640af9119052152760af81d8a9370e7c3764d6f85fa0bec6b7549982be03a40ec54979b3a0ec46cd4db1847208cc6d85495806600c46db5493881a10246f651d583b64752a48cdad1a9235b46d28d991b4e00b40c680dd013e0104119815323cd4dce3909372a91f05940ec80ef01d20a42a46c4d107a9522e15a82e0a913005c02c80a499d3192432784ff0bc2179c2338d6d1b4a368c6d3946919d236aaa43c30928f5512602585e90b02160c20983f5289a0a4c1488039049603cca24947100e9358e020803d1ac551963169464a90b369c6d5856d1b49520e397813499d311342718ce8a9030564a3fc1b9039d4a6e271929aa8fb0404094542782ae509a9dbc5f1276d51ee2bf8585288951e66f18de1086e3542a3bc01f014951d623183f2a8e716246d0547182b651be324864f0a0551b62c08585044951766d4945d1b4d51ae2bf8585049a0822a34cda10966369aa33c57f0b0613141e95465853a0b4aa31c0a5010214da411c823104e01d2a30c41907a1517e18f8d7aa8bb15bc6d2543d806e50f2a2dc1610255290e2bf8581148e29142db8a42a8b328542db8a12a8af15fc2c089ed13d616dc4f4545388325132a21c57f0b02017c02e85c88ffb510c32486430ffa514c0ec9455a8761adaa29c7fd243d51466d48d490312063c6c794151ad9513e52d85b714b9510ea21816500c20762a26c0ed091d51260b48075049e5122a25c319057d5126125828ea50319243219280a88f157c5684e0f82ee383a902c56519d5258632485e10bce193c2c08047008a012c4b0850908e22534902892ca88b092c1044e0f82e645626c5cdfd1c1e139c6c554438ffa3ceaa20c16b287f179c3278536a87b04040409158a87715fc2c0943980e201bc2e454378bce193c29747fd80d603bc07487fca86b01ac0ec543389924cb2902c55f240950c6210942f81e6123296dc66d0da51c1633a92da8a231c14288529b881615b422683df25361202a16c5d90bbe0b0aa15c1e505ed50a63028594a84f03fc0915425885611b2a11c4fb09fa1952a10c245044916ae07f8157028916a62d485ab0d61507e07580a2a83b082418c824d0b5d506e1798269067d50660af8122a50f16cc94385aca82f05f496a541582c643faa09c6950d421952a08c0e324f5503e02380450399502e0bc91972815503686a8344a81705e41a390d58bd64352a04c0ef243d) (ReplayFast.packedGroup 6 0x3b742578ee0ab6f3e3c78281a51cf156d6ad8818d2b673adc76781a51ccd56c671e8e1d034a388aad7c16126d156b61af8a9ca5bb097c96e51918c224642ad5cf811e06069473b55a986c62a02ad1c2650685435686a95a2ab4f14c4299865327ed56961a183410bca46228dec3470bca17ac8de530f87364c3aad1d19706895686539835f1829567e3448502ab3b422c8e1559ba8860292acccc0d01020a4a772c4b51dc9565e9dc8630ab2b03ac05443b987720f52ac3d58706c60d7c58e4bcb97963dfaac9c6130c6156462df958f8d0e16baac6c1fb0055562e1cc955cab133cf40c38e2eab0f27c41ae89beab0b535c2cc4bcb9d82061479e4b0b97962c2c5c1412782c6049aac1c04b07da00aaac0c64d0ca61bb42f18536aaff03b4a7d557d849255c23c4c7890fb5550e12882e297970b441658bcaa07f550c2974ee3a07e3b8c2599032aaf70a447e992eeaaf3011c02281caaaef03cc1714b0b859e2c2aabad10f2ae7478c2844b95972a0dec1be8a8e972b2aa41c08b94aae303941715199a1aa4662ab7c7cf0b49466e1c2856323354636315918caadb0dfca03556b84ca0e641a355698102029a37ed15d0dfa1f6aab3c34b069a26c2ab2c2ed2aca0404866934f0625559617693bd040e01bc12581250625558e12c82eb0426558619182a5254b1d6c3b14c3d84ba4a9260ccc1906f20dcc61e4c19991e0dfc60c555f8c4a0afc9e185aeaabb099488a520f8c320b3c907555b817e11a2a06c1792819022693080d101120d12aacc0ff0285555e8ca814702ae0c4aaaac5f90cb216328b3c65305e2459aaa9c42b18755546176918702f612748ac92b0aa13184ca84554f8a6214cc252954d886200aaaa5c4a3085e14baaa4c02b009654baaa3c029077a54baaa2c1f703d1550e32785ecaa83097c146520f8426483ca9c553f86be0d744d8553d882e0fc28d2c2cf234954ee2fd85f119954f8e010825d1819020e053808327c546de303825f236d1f2e2f885b70f9654e62db91b08eff142c3bf53518b024d42956c5f3255954de03694908a27054c289548f87fa523a398c14d0e6152962ed94a4a56f155495b5239809648e2a84c5f32a114d0606c9340a6ef01f49bb473f8ac61cfa09dc06302754b7e07f92dea757186c9d547f58c261fd2a97c6212a5d501e30794068a2f103c28b51d9808e4762851c15121454ede06c93b6813b036404e54ff885e53faa59c22d29654c4611b9310aa57157497d428381d60a0a33bc15d2a5504860908676a89f092ca27533f82c64cfaa9ac68d25d54cf6116933c842f176c10b47f38c2e1fca05bc0d5016d4cee124933aa69b03649a6534981be4d223f1c14b0fc51f8633c87e08f831b043e047bf806e1efa4e2c81f138954ce0af9368a8cf106ca3345bd8d1616f295ec67525794a3e208928ea23f077488f511b8822446a884c039221154c631580c7058d54be3459286a55b4ab4a03550f85e2543aa96cc5d19660e1c5e451cd849e4732141c24905060b8aa95c4f902890c360b0812b061a52eaa94c0ed0151549e3398598aa4b18ac93d52e3807e053c3814205840a4b8c10355238bba11b228bc1550a2d5486072927aaa3f17942f58470aa3b03c40ec551b81da4d82a8cc5d90bca0a32a8bc6890a115456078921e99a709446695513811e02342f6551181e2123aa87c2ef00554de60ee9378a3b305648ec46e78c520e7c373550d85de0bc48bb550b884e10f2a84c2cf0c61541e20983f2858b057c0e742bd858a179415e55058c260a9a9e0c6650da14b6e30192daa177445433890ba8e7f4f0439f8813215d54062b1950087a7160c2bf83d28b1717c42c555038fae43242bb5501a5f64f0439e8810a9ff008c01384a302fe14d2a7ec0e929f7020405154f99ca6063c77554f784c20242a7accc51482151c5114cc58a9a152c662507184b21fba679ccf31a613ac6758907d089e41c2a79c7b72142455a687c0f91a1d53c60da8532a98b10141da844d29894dfe0a5937e8e630cbc3988132a7030fc4a2483f4821f043c9c054ef8872063c04dc079013550d603794348137035404d4281850217b22b3c56b0acd53b620a8074a76f01f49db534188724d02a75c69b0d4e0412a74c0e32981144e289811ca9cf1a1c2d654e5857649eaa71c69f0d263f7aa70c19702dd0a5620e83ce85170a2c2ef82948cef007c00c8011004a19daa6fc6990ca911be09b846f07c5537617c811e8e4f059c94d45138e4e1e3428954d38302534aa6dc20528520822a6cc0e90149535e1db8411079d535620d8524a9a701ec04d54d18d1a43d2a67c25300e952d607181d68e631dac3984d0f8296343ca5a530983624c22a66c07901aa02d2a65cfdf0285532620a83f0a98f041c0a254c589d20f7a43bc87710ea01d2375c6270dd5530e0808d72a983004400c8074a97f078417b549fa93e0492a5dc10502490c2e18583030ca94dce3869372a97310ec04d54b1883e03c424354a38246527e8898104a9231a2434383f4a91f010c1da8772a8af424412d908aa89f0c0c10454498c4616baa21c083010a17b29dbc44f01694dde0cb829d01654dd60cb934aa6b700bca585345838249ea99fc10126ed027603c843701394c7e0ae9308a53700d4074807488c3118423285eca3bf107c24743c987fa0ed41ef83c90e96)) (q (ReplayFast.packedGroup 6 0x5c361a6970b869626fa9adc0f926b559de3289676ab8b0d3cae2537781ae4dda09dc05b02753bc633d8ef08ceb15fc33a45918cbe16422d2c6790b4959d632d9674a34f197c8d3544f83c2513a5dac04117695c263cb8456a13f181c84f570786a60d5c58e5705883e121a2d6c68b0b595c0e2da96f09e6704c479957018dca43f43745585a6f25612b7fd0992182438ab7ec6032c2d5bce1e396f2adf720043c896f2adf301a424356f7aad2029c21890a8adeb031c87456f388ea542ab78c61108f218bab77c60d0c5d5bb634686550a12443c0ae8fdf02815bae1e085b524b146462fa9190add30d341a78a72ad6f1a3cb5b56e7a12a177484f425d84ba0882b72c34d069227bab71c3b707a15b863399428adbf577485e84970aa15b7623c8632adb711ec2fa8632adb3183c31756d788f23392867c559219d4fa623a93e883e732e48608cc2801b00c400681f2abef010401f8326a78718bcafb8440a7771c149e193baadab3f4c23656d3851a0a440fb802b2cd6020429a56d187a21372368c6c10c3a09642eb46718ce21b429dac203276a4af2b67c47b2d9b150c2ba4f9d9f3a064c71956cb82d642f2b64c53b0a7e28a25f2c47b17c95b1e216846caaf7096cabd56c586520c8ab61c3c109b95b0630392f2ad7718acb5d56bf8a061a3c88d56bda236136ab5dc0c705815ae62a793cca16b156485a56b787de1422b5ac55908f215c2929c5310a6619149294ef18c36157c36f44ab837e1422254c4ab09523bc2b59c25b05815ac67e982c0ad5f570c1f9427d84fa0a142f644b98af60f1c25c56a386525a8a838c61d20e14fae12f93eaad5b05e440385eb068559a6b34919cad57192c37256a98c564bb2972c58125c95a9e1e0950aad4b04240a456a3841e0c8ab50c5472d215a7e2f986c488670bb418b8101277909ee2fa82cd086609eab4ec3e9077d5a6e307861b19ed45ae2ca94d722d54b9624e92e4ad3300940bf5299884e18bc94c8456ad2f1274b4490aaaadf3f7c0a447abaade1eaab4ac551222d5a4e2a59690a3b71f048ed91b0ad23183c956568f84b64eeab46d47d02520bd41a0568ba22a177c97956898d1e0fbc9f6939f0a1142b60bc919721595a1e30d86d6a46b19c491a54d981025362b42d51302fd5a0e1668630ad0317dc2fa8b46acff46342f582c2acfb4b0c2f19098acf71794148554daa96553429745a58c2a1692b3cc5f10bad59de321857f22120c4266fccdf19f211dc6965667acce2faab3ac547248d59ce0f08654ace3593cb37ca112cdb0d3c52f566b8bd610bc21894ad005559a62f190a8accf301423b8bf2accb1a3432a56639446591e1e38a58ac835904b238ca2acc300ec01b8ee0852b585c14a565f8832119a96cc25705964b629fbc17927ee201ab2eccdf0a92297ab2dc9e72cb30d744da5657893a140c0df960bac1642a2b2ad5292849594e01c8037062d55660ab9558aca30fbc3478623250d59361c1920496e359345b852d185964b425b8cb7106ce26d2582cb0516de0b2c5e0564f86ce0d346505635ac6a301c1af8a5eac9b0d941b18a5eac9705e4ab5544784261692902c61d22852b6e56d8563288d2b6e9028adaac930d9c5085647ac820e1455a564587062e82b21c087019959061bc837715d158fe20b8500ac7b140c280849f07e52f161ba8bc4a31f18a48c7563b82fa05ec8ac5639aa265762b1bc68d0dd14e260369388ac6b0d9cb19c36113cd46f61ce8179237958c634682deac5f0f1c64d4b0585a20b3c582562d831a38a2b15d583250d58a61ce92a6ac4f0d34b12c34b1369588e0b381d6a4cb0e6c9325621859256322d6c6210b594bb6303809f25d9564e1679592ac3f106c1eb561d8d1a526ab0dc7b10f75586616786130c65585e01d80390b3556361be83b2852b563414a561587365572b09c68d09fd526e314949aac233f4ca12560f893a177429b560d86c20d9c4f8560ba2ce58262f38654ac0f0d9c538516785de459ab02d50f0ca9580e3449342ac0316d419486b6a76319149d855ff881a1c0aafec1811c7557ee1e3950aabf318ac23645938b261822afbc5b507821652afac3a9254d57ce1328399068557c6176956aabdf2dec2db8b7eabdb191c32686b6a23b447419755eb8092012c2d94751842a1d443974a7f94fe0b2c5464b19971a0b2c58c46758cea4ac23e1c2130f8557a634687e6abcf0d9c4d455e58c524b0a985c6210d1616f42d783712615578e1b38a14abc301a4a3b55df820a04a2aeec42b0a6547ee013802923f5576e23b950aabb3043c0bf55d7885646323d3c65f0bea565c8d3463f89663f0a25cc4b90f4e18faae8c6112ba15756315842b0bd9574e0da81ceaba311dc31755cfa77218ba3acc2032b82008c60645a3854a1d642d152d3825a14223a4c75b0f620a94318820f25a500363a4800caa8b0bbcaa255cd8c421a2c2d7503188e65092771c41b079d3b868188ee11dc5572e7e78e85034a3c52aa2c25d2a89572623695c78bba17ac1494597807200d41454433886618ca14ac75f052a165aae2c34d069626f2ae1c023004e05faae0d2bd052a1c128b2cabd06962a0261dd59903ee459461d4f3d9f023cf40cd8f02ab7f093c16c4e7f9e1e069473f50319dc612c425a9030ab7b2bd41678a8eab770b3c4eb55b99d023c440d28fc89dc3) (q (ReplayFast.packedGroup 6 0x19acaa8960a84471ba48de958129a21a34bb682230ab624dc49a8a3915d6340c91a8f9786be2fd2575c2232eda560496194d10ab657945dc926115d65dbcbb84aebab02534424295812eda088cb3e81a90d86154428d81d31f362a362b68f988447560496195e5044519d6955836d15d619d454d4223951a5344111837b154d088e5468ad324c216f4bb8845508a2074c7cb8f9908261c549c583f31ef200a414e82231ed95dc60e98e7aaedb2b94ac092c329a257949308cf7178202c40e9976caedf0e44553576d870239eaac0d5812ed65db42b08d16aedb5604572976b8ab6154c56f5581ab0253b4569855719e1560667b94ed8c4e5c8a8dec6e9157646f464a8557193d46f63748abb29a231f42ad8c9e8dd31f443428a170dd21bbc89dc367196544de28585788fa305e4ac091bc8ecb012ca7646fb8c3e0bac1b98683042644cc3e886fb0eca44ec89b56978c0e1b4a952c4490aa611d4242907c855746a495282aaa58742a42f192c2abd31a3424e95e90a1206fc9cf45d3893a10acb5b96968553121423a93f285470aa42e982a2a653181c12f93290da55da6064927b25a95d9e3138470aecb104c1fa46df8cf6158c36f51338cfe44cab02c66b0bce10c4b025609ac1214dab05c66b093a1a34b0542a587620a92bb1c42d018611c2b3cc57b2cf11bf607282e08b9b17dc37e444781da2eb221fc4470b9a10fa3ffd6750ffe1642a03c38b280d5d861268206aebf0f3426e51338c2e44cabaec42f077d4c9e094947d264d5d6e040802aaeb35ba450d8367196d5d5e3358039006e0c5218bc66b06220c3418b433d8cd60bb4b29833c94eb0b4453a57558bea5862ac2c68b0c4216b4ac285aea2071ec4ac94227a206089a840c04121014e3612c938c867b0cf496e5753882e0fca9eac5fb234e14ec9ea433d867a4a9a3fdc7fb0ae95d4609e85028ff71fec95556b78c460fbcb5b81bd08e15d3e1c99690ae9b14e4955574b8ff24284af157498a7e14ec5155747870a0dfc4c65745872e0e4c4c6573387d2119a9ffd3ff101d5bce1b38a1eabc70dfc3de52f587064bd29ead3d52de555ce0759360a5ef203c97b54cf8bd63032969c6450c8255cc27f4327864e0f6496947ab8f5613ba657c5f10a8e0f1c6579674a56b183c36e51558b6e1fca861c47926ca1fec8614cb1a99e491a657d1552bb532b62a890be993b16dcb774c9388f25862644c17925b930ee2f99364867b0cf461d4c7b87d21422635c7cf0b412ae62ae8ab8984319a435a47a588ea109c3d2448b8916327255cc3852569285623d90e0891731ac63d8cb11926122c55c8c21142a322429d8c9310221be42ba847b195931eeaf18caf0dde3274245868518d643ac63d847503a612147e04c93abc632bc64997330dde32c2b99c48b1572157464e4c93993a122c55c855b0aae157463d973319255d0e3138466a4a3021c9284c21a5f63082ba0c4672e7f10541fa4cff8aae33fab9ec2cf23214366043817e942b285486c573b8d121ada50acc6b195a153c2458c9d142a150c23d939d090a5ce60e98fbaae4f4614a88570981de0b8a989d31326fd533e8a69618a5471084a67448b891632723cec42b2de9122e2458c7b21b21e746498cad2e121edc8508bdd25455c266358cad08f6122c63d90d90f3a324c9268c890a1a14ec2b8855525474f1c65851f785a24642652c4750aa647da245cc6b08ea1e7464985530892436424585390a9e322428685710f6e42848ab8cb10dde1214843448b98d611d43ce8c930aa6112450a854309152f762aa8ba58cf61f5a59cc4790be615c43fd86c48f3b327459c9727194a32c42ac8ba519121e742858c6b0a7642d45ee87b68f3b12743448b39194a32c42ac972709fe31ac61083d9084e11d433e84570f3a1b5a5d2cb39174a32bc224851b092a1994344854f09fe446c26a4ba5974a31aa5eed0a10dae19f46104ba5974a32946584ba5967212742ac8475084e17fcb938689174a32249b2865b100248f43cd850b2546115a5d2c689167212742ac8475084e17fcb93851b142a13fc5ee83d92e112ce66108c7b2e4e10ac86c8c6b193a3294658867d06fe450c40787b1195a11ec2fa96190c662e9416896a916715cde20c9362ae6b098caea47e985ce198c3f4567f818e18ac07880ef2cfd5cce9228cb0ae6316d48d353db8cfa4f6ab96c25b27754366af18cae994b3294656972d193a31ac657868d21ea31ec2fa84792c3a2e9450a8bdd0fba58625eec5410f1e1bdca8590d906da4aac1e08bdcae5b1a3437786e8994b5874b938ca5037e31ac5d28cad2e5a32bc64e972f8dde09fab96c5f5059e1a3464e847b0c661f7437b936519125cae24a97298a36140a652cc9d18d632b413f961d174a0b3cb9385f508f618cc3ee878f0dee42a488b84250a7210f41e08ca50dde32ba652c36525560d845eecb39194a4af45ee5727995a183c3098cb12c3a2e92b92c0c70856439c1f490e8ae471a14376445f8f36117a8eac3851435420611691d48e9f1cb43a79080ae4301e4059571f8a521952b8ec14702821a247ef46cd8cca1b32b8dc41b0076011407291ccae33407c76d84b320113eb67d68fc709663b4ab8bc15f21fd5c5627a8468ae2703ac171426b814e55a41358344a573099495c5711aaaa1ffc955570f8a9e4e12b58d6b10521) (ReplayFast.packedGroup 6 0x37d46de8dcd0b1248bc6998c5502d2084c2cf90b7178e37fc577928112e646341f94809a0f236b2385d2070c9217842f4857f0bb616042c18e1b1bea36f46ee858912e234dc699862d05a20b3c9178e0916f62f1c0b4870b101244046e682c10b3e51d46ff54f382e205d48ac547386ce215a689c09f1a253f3e7e78dd6a8e306ccb0453ab82b6530493a51518376436a548cb9706fa2a4245dc5e90ca216142c188bb172e22f41b98bab22a20d1a9b7c0f11e75481e3558daf240e01b479d52078afe160493951ed8afe16146534d4b9b72352c21b8db6a3c335246cd82751b2d47469038d6ca37b090c85242d980ca018416c50d18782136a27bc5810b0613dc1fa4eaf899a3aba85bc195238636ba4b9c57f12e625c4079824f0c9219442c086430826474c8e69471247141e6a398d96a0eb26fc0f68a66a0df15fc2c08a6d0b6e299a7e7cd71096637427cbc1d91b353dc62bf858100da4dba75ac5810b065d4a759c57f0b0257ba757c41b07a5348e3168ddc9a3f19243218cd58de21aca653c249040d32566d68cd51b35322e327857f0b06190c20d84d907a92f6e0838bda9677108c2e44af19e9a0624720491192223b4a50ac0ef2b7d259620f91d09223063c720490f87060b3c800490b8bb2548a45ac2cb05a222d247fc51b0d61098e1318f7091f7420c759844f20e9182e30588fe91eb3abc22a906e90db421c83c844f1d69182e305886d1221182e305890f00b6017c48288fb0a4a1554894869311ea01640258049008a017c354890b091e16c423d8469091641ac1ee88f6920b012c02389048c17012c023860b120b1274a8b460b90da244428588fb0cf6155447a8541120a23dc215860a920b53cc85a486d80b2012c022805f07ca122c48586f311ee123423c875f11f6154c1ee906a8ebf1a3424e89348de710acbb3460b91fe0164025804500be23d42a0860b091e11aa305c60b0dae28544854675884e4eaa1f2c6210d1657aa1e1cfb3089e3eea193c415083e119a14ad18d2eca5bd2131cfcf0b3e3ed2108d54b21ce553a057c67d06fe47e2056c0ad015e084414a83c304c605e43794263864e155413143c3852a348c1e183e515ed0a5614a898112fe34fc33a86650d122bdc4bf8981093a34bc2ad8d05215605ec0be9159120a195214ac49d052a10ac855880702f605f44b2855d15ea1a242158807215605ec436817d10de456424e86650ebd25964b189651a5a456433286890ebf1d7c32a429595e205e414a8559064d0a560bc829495e32bc4572855915a52bc62ae856519ed1ba630281f927c519d60bc90d4842302bc05682110cea1ba249ac04700961422484c937126a00aa3afc3ed0096241233ac49d2c0e1d7c572855915a642ac33a968915e119d6b03875f15ca1564569899f218214e4553849d0d1219d43fc90a106fe45c2482c2f321a20fb23afd6070aba159467b90ab14ba25940be896302f645643af836d18091d7e24e866b0d124ac2379c6f315be157468b46f38aaa158c57246e9842202b47cb96070ac655421f6c64d2ae90f962ab8d2e878b1a249b64211815e02b410883c3930205e44bf90d4865b0d9c4264211815e05e4108832792c65daa108c1790aaa15641088295926e24d486a426392a6255486a4223892e42f2108c179217a194c855895312aa5032057c0af1a3d045e0fb8316815f02b465a8c9f0aaa15742ac8abb015e325424e8c7d085642acb5b848b120e242c70786650d1219541728117174e04546114117a1565c94063862b04c6079416341158cf2084c36c8393101e20343e78761064e1692057c0ad196a327c2ac8c7d0856285c1b18b3b2d520e8a056c22307ca0e743748c7d193e154c64a91bd196631b42428475015a178c377919c815b0e7464a8c6d142e1a3424e890b1212241c482839f174e308c0ca8371213242a484a8e0f036a05cc0bb81c1037e57a46458e7d0a063c34a6b80ad015e530c7d18ec9078e0f0c1e28119022a045c3f18ca717be1cac397866d0c061d7c14a86f32342195418183ed04220cb485b51bd84460f941ce8c9f0dd231f42a98c950d1a1b0c24e91bd213242a40df97290aa146f64858907085e58148de46e984461ba41f251bd86c22f7a89dd5910c0a16fc9bc93708dd30e7450b93c722750f9611186e91576327c2ab855b192a31f48de83e50c4e1a341d091e123da43049e395818a3615428f6c49d2156140c083848f21b250928f0c62721561a3424e8069018250942398c6d23da430429c8c9f0a1615e43dc86f7278e32ccb3a851b191546f6af490aa9a3f32cc575c367142d1ba611186e915d64f1caa88af495d710ac553839b237a155cbb69095092e14dc19d81d32b021b8457585850b0208a46cc8d1f23c2146c882850325be35ba68fcbbf0426347aac0c627233a5602bb6d3c70f9a56067cb8d20a37b4f1c54d4aeb8dc2486254dcaeb1a591ba611186e9237a2a6c2ad856112c6345cac0976b92ca4352ac0c17d02f60cec34695e92b02199469655818096127432a92e50b06456403383f295371ba4437886d15ca074c4cf976b0d1a2b2424284751b4a435419d936d06be19ac54d51bda37a55429f7d1590cd61954251849727de00aaaa8c367133d46f6374855b15d53e5e1b38a5295d70d9c52e46e9947224d449b8ad319ee155c678868d1f2e))))) (q (q (q (ReplayFast.packedGroup 6 0x37406c8da11aaa35a40db90dc996f08cc2018df298b713842c0858309ca13a46f7973f1bd52cae86d8da08e83010411986fe88071aac6fa40539aea36346e286510b02190c19480530e12084c6db831505fe27aa10ac1b9036e379c3858d68817302e419486490c86502435b40b981de014c14b825105c1014e02981551b4250246f740538e8202e40298231008215fc2c2821526764d4c6aa82f9005a447210ac0411b6e52540ed926a8173085418f8d8301fe316c6d04053846215fc2c083fb117a360c18f91ef117a360c029805107f637cc6e5840301e637ac246844908c637c46b481a501721d3c38c4215842a368245ec57f0b020fec3b391ef1be51d9e1fd8d37080613de27b8dea842b0ca438482150636379c18f8d8301de5202384c6510c860c4c9a942159aea05441188db703b60bfc10a87090ece0cba3a0c23101a62cac6db81db17a637443a08da10e1222f410a8d8306360564a3f8de697a7035c1d78da11ad22e0e6f381bb03a51d063a08767165636dc02682311b422e0c6b480d51aaa2f4ca0f801f18b60cbc17c82ff283235d262dc31f0636360c6f38159037205025e9c26d05f64cf25c1cda101a62e0c1d58de69707193c0dd82b5226a49ec85e4b2b96562dfe1d88dd096570ca4328857f0b0a190c99d93531aaa0c4c1d580d51b42379c6b4815f0376470a548c07f283d25ee91c8dea917b08c418f821491770dfc5c7470b8b02161414b82a1045237121b5c04500920b1a0f6c36b117a22ec38581ed06e62f8c1b08cb691770dac1b885e90ca20cfa385c8bd06d60dec385836b06e222ec548470b8e161944bab81ed06d60dc42f085e90afe16042c2897b21a60afc16391ed05aa0b5c99d8045254e347ca1d8cd3234622f41b5870b06e631c41d5947892f71c2c3288643062123c61be8373157d07b604f8b83117a0dac1b8870b0bd219442bf8585067e32ac59f837b175623c410581ed17c523c62f085e90ca2190cb3b831123da0afa45ec8bd0de225ea45ec8bd013e2dfc478836b0e160eac6f248f18b02316c2bf8db518a922f62f0858106d616141b885e9117a2e5c15f822500de01ac7cb870b06d616042f083710bd222f45cb82bf0b0a0894037806b075e529a45ec8ef11e20dac1b885e90ca216ec1c0834729e62aaa1b5c36b117a25ee2ed86430d9e2caa1b5cbd3117a15fc38586510b0a190c6df836b18c2027cbb0831112f50dae2da858118b615fc62a86592e2207ac1b582c918be18348a74dbf917a281c45e85db0c8614e43698c610a9a30c25e9c581117a316c2bf8c5517a636d62db8c5e96572cac6304bd3917a2f4c630809f0e163794328864312f60ec4837831097a71b0c3784b2b86ce281a1b5c70b0bd219442ed8643051a0c44595836b17a536362c085851b03090c1124d1f8e16347a6beceaf0d6d359e07182c49a7b00dc2c28583010e04040154b7f9ee2550a577c5810b0a091c11248bd917a25ee4bd809f2b0d25eeb0695a092f335f46c6859f1b0922f6321870b0ca20c442bf8585117a0174103809f12f522f63288979117a17a4577834516fe1b0cbac4b7f8ca217a445e897915de0d142c086430e160c4486985e117062eac65b809f23da525c16082bf03760e92577caef16fe2e0eb86809f2dd12dfe38586512eae17a45bf8bab067e53cc1d44b7f8e161944bab8643062604048ac80870b020c4486985e10bd20b0416391ed05ae027c65b839925be0b146ce945f1b312bbe38586512eae190c189810122b2021c2c0831121a607ac2f085e90afe0d9c4ec8a67058217e41648a7117061834acb955492f316045778581013e2dfc2c0836314d922f62c08585052e08a445e83a31b86084c759834f069634f404f8b7e83db0cac0f68db4917b50fc2c08585052e08a445e8dc3075206d46cc48bd9ace0a5c3858581117a084c4bc94f30752377c18f8d9f1b0205648e14d67852e16046df88bd042625e4a1f94f30752367c6e79411053a359a6dfc5810b0a0a5c1148dbf0e160ec46e0506fa3da376a759c48b04262eaa6ffc6810c320e1cab14d3b80e201cc19a470b8e1634ec20891049a771c2c69d91049af3059419a806b1e7534ee6bc809f0e1634cc903858100da01cc20c82e31e76365464a8d3a9b2b36546d14ddd8afe160ca544d798e1615fc2c18d791b9b10441e84d799af216045774d799af21c2c8828d33240e4e8c6ca4dbd8afe160ca304dbb82ca44626cacd990b3e36b26bcc70b220a01b479d8da2930b261470d4d378812103c6f74d338b021614a104d1387e637aa5e3cd551ab612cc6a149859b9a167c6ff497ba8e6261245ec8f112f6084c45e470b8b0a15fc385824b040e027c2c090d30072481c2f486510de2386c6e69759068a2bbc2cf8dff009653cc0e98dae970741bc5384aef9a7a0d9c5364973849e55da385c70b12e62bbc83786f1013e0d8c7594b61a8d235b2577c70b240e37cc5778b83178e0d8c1b38d1316c12f1e2ed93e10de21c2a5c1c70b240e37cc5778a4b10aa19442ed8b8314e65d641b290b3137d2e0e2ed93e095df481c6dd85e90ca215fc2c28643094e2bbc378809f20ea5c344f88a1b2aca0d12577d207094e1ab470884b31af256bc6ca8dad030e52646af49738e161bc404f8b8306c629c2385c70b0b0216141278225240e179c2bf85831c36) (ReplayFast.packedGroup 6 0x13a467540b79bda37c40008d750c92193c32886430ada37bca61960880a737b46f880011aea00dc2f085e7008e2f6c0d88d6908da11445684003836e52d2000cda100a6374405b8de1017200046aa80e900a6374405b8de102a216042c281d3032a06d40dc81bb1b26360c6b48df101f6316c09a872f03b21c6c037822526ee3712000c003000206046c98da103ea08560da81d283eb02dc0298dd11bc202e61d78de680a702dc6f085810b0a368405c8d811b89000e05b8de1022608ec11b8dd10e1236da000c0031bda02dc6f081510002360c07c897b02361c9402987470805014e07c803f1bda02dc6f08151005e16042c1871f0e4a1ca48d083fb1b960ffc6f583f509c204dc18f8aef1b8900060018ded016e37840a88113005e011c0fa82150ed21c942dc80011ad200f437f87430e2e36dc17f90a30236364c07b800b03de20946aa82751ba2014c19748258b0a160c01a975a8e2f000c6f685b9005e07d405b8de102a200046b4803d0dfe1c3410a8725008e044c2f085e90afe16142c180390e12374438b82f9023603dc00280fb0056364c0408d55013209b4bb091091be63714160862d053a275238bc0b702261c246e8803d1bc20544017857f0b0a0c64a35820b1b8a37cc1369464800308543928047016e37840a880011b6e00e45ed8d9301f60bf408d4001842a1c9438b8dd1000637b42dc81f5008e02dc6f08151005e0bfc851811b1b2600040058bdb0dfe00d43a18d5504ea07ba38bc047016e37840a881130e1236dc17f90a30236364c07b871717b516e605b8de101a6037c06c80dd1ba235a46aa8da1017201fc0db8dc50566032210ac0031bda1d1c10a840381be03642018dd11ad2371427bc24306270acc8524215805e000c6f681f5016e37840a891a10082371405b8de10afe085418c8db705fe209210ac1130ca2160432190d3062907d61fd840b07fe13dc6f74003816e37840a88113005e194432188bd0626364c07d800305f20c5408d87090e4a37440fa8d69007a035c8d08da101e207640b38159042907d605b81130ca2190c00183150e1237446f083af17063682001cda1016e378400180b91b1a3712001cb2b1b6e0c4c6c980fb016e37840a8897b02361c943888dd10006355413a8a90800754a46e88b2b1b6e0c4c6c980fb016e37840a8897b02361c943a38721117a160413681f5267a4c446e2800313d616e45778df28b7302dc6f08151005e16e45e986fe965702dc6f081130e122dfa548c07b01b602624bdc0b705fa3782189c0b71bc215fc2c28da101e20c4c17c82ff1b6e4e5c1044313816e044c328864306260c54a8d8de112f6014c4ed497b9b6e35542f485db1ba20a3c13a89a686273684a8d8d5512f602dc6f088bd02a200bc2bf85810b0a0c4ca35820b063237cc1368dc526e6010437f89eb0b7227a2189c0b70ca2044c321831292f702dc6f080db01aa37446b480b9036637141599410917b15fc2c0822b047e37cc3a6c4210b9102de6d0936f016d1c5e03181bd02811c2e15a93448437027c2a840b79b423cec3858dd11a66371410d8de7053617842f482bf016e1d0c201870d00c2016407480e31aaa35a438b8079013206046c98e0f1ad237b42f085e71be211b40d484511515086e3a6821b01d206346aa421b82ca34cc6e2870b1ba208bc05b87430806010410d802f2ba6073c6c981b90376360c6b4814b259a4dda3a6c1650e16374405b87431a663714201870d0e9a35540748dd11b8a37b42f085e70bd2073c0dd8d69058237c4236829d08a227223b3c1652ba51d3638b8099295601e46c98d69036a038c86d47178afe16141368275269e36da385cdbb1b41100e6f6857f0b0a037c06c80dd1ba235a46aa933b152236dc13694b2816f34cc05b421587f6192432885810c861c2c6f740b79b8a02dc6c1814b196e0104017840304291c2e200946f12f5100e06986ff043603c46d0421b8e1637b210ac0b71b06052c07c872b042a06545954215826a316c6f840b78e2e056c10d8de7042a100c6e880b70ece35543a68d6903860ad4064801f02811d9e2018dd1049e056c08986510afe161499d90ee8e9b1c5c10d8de7042a100c6e8876707f6056c6e28041005e0354b908195028e14746f781530e991d9e05b824f275606e46d040b78b02160c03680e501e603ac6b48ded1aaa02dc224844f1a25100e2f085e90592100c16088bd1b42056c10d8de70bd2178416484030582070c0eb44038436379c20180d301b6035c6aa8da11ad201fc0dc80c88807371410d8de702b600bc2f084031be61d9c3a081531b4237bc0dc86ad028e46741d442158436379c0ad8dc5052e08546e8829d1ad2070c0a0801f019222f60718da08e17102c6e586af1bdd085614b821b1bce08541278dc5005e19242f086e50d5622f435682e11be637bc06981530e81085614b83a9042a368210dcdc504361c2c14d8d691ba20394127829705c1086e1b886490bc217a410d8dd1057e334c6f68df51a3e1bb40f6837f1725347e31686ab1be5334e9b78da084370dc432485e104361bb40f6421b843637d23a6ccb70dfd086e127837102b63714020874d005e160435588bd1be60cd435682331bde054c37f80d319a637b44b982e11a3e4a9c6f5859f04360e2c2454d1f8bd216042c1841329820fcca98814099a7)) (q (ReplayFast.packedGroup 6 0x2c10c4729890648bc86d824f0c9225cc170809f29361bc238fc50509060c4ca3780b70b0225e445e8c428a2f1414241831317251416189811101b6035406e80d300020f0432786510c8636946c38d6b1baa380427b8dc70a2e378c18f850502be136c6bb8709062a12cc6dc82ff179914167008d870c92178432785e90ca2075c0dd81b31c06140c37685051bd1145e27b8dc71c02361c32485e10c9e17a4328816522a2075c6f481b30642380c28186ed0a0b0d1c2728c1b06f207b2189c111062603746d280db28123752189c0d3243e044406d80d51ac2366c282848309ee36546d68da3008a35ec20f80d300020f04324864f0afe16046d5850909d234744a79079239a0924384816312c904de21d84af1985044618981371aae35146a486490c9e16042c1871f0a06145c20a83f30222350406b94091a9d04460258d490c9217842f486510b0a160c0dd81b30222030c0638d53068e1bb401591fd03d91c7e6ae86490bc2179c32885810b06190c05b83f924723564236918d00e610540dd90a51ab6354c6a684e50ada0c8461f45179a92057c06981d8862704dc6ab8d4901a6192432783132c46140a189c6490ca216043219185247104de6a28001076a145c6a180f91aba13a438f943f026e35040d28455062504de2748001076a3524026805101a6504492a844906260f7c0d3877d1aa61ccc15d81371a9a0c7c86d8d508e3f13a400083b507b23524324864f0ca2190c0ca83130e5251c46a045179a8a145c00083b51a8a1c7c6ac80d91a8202e46a380fd1aba11340cd83128e3f1c7c6a080d71a9e35742418d5f1a820f6432485e10bce193c2bf858108aa14242388ced152233ba38fc6490c9e1944321870b8172582228bc4e91ab90c4e02680510625141623185810b06541a241c42115dd0c4e189813488d70ed41ef43d38ea204ca189c72f0f0e0f7a07bc0e50e15026e2bf85810b91014e21c809a80030004235800107a635842bf858327a636f46d683131b2e08e40188045007616042c28da5081a1c7c7578da701ee366c64a874101be120c3a292e31af603fc8ac807f23c250846cc80532679120e06f87a10a0a120c6d445058afe160ca4644839d5e369c2b7848308723f4c6a440f78e3e3abc32486430d6e1c7c02285830b0a00ec6d280f701ba352403f802b01fe35ec7578da70afe52346d4856f09ee0394324864f0b02093c88684111b46365428284e71a2903de1898d9709ee36640ed80e50e3e3abc6d380b91b5a369420682390062011401d85850b06145c6a4807f005603dc07f8d7b029e2ed4190831f1b3e367415a824f05c1145e6cc80411d5e369c6d68da5081a365c11c80310afe160c59591a10f5e22646ce83d5094e134428b856f1b512cae7578da702aa367444cc24f221a10446ca8d8f0afe16042c183d509a236a421c8189144d1c7e6d68da5081a35b47e98d4901ba1c7c44c815102a63674b8d8da691330c4c6cb84f71b32076c0208dad047200c401d857f0b061bfc39088991b1e2f4c9b3489989ee366407280450b0a160c0438bdb005635ec07b8bb506421c2c6cf471f9b4a3f4c6a480dd1ada36b420683131b2e08e4022803b0bd2176c64a91e1051e226438f8bdb1af606342bf858317a62e0a38fcd4923a226ea189c71f06262caa3a0c6490c86142c35b4313862619243218d7c8e3f0c4c324864328ce1ada189cdad1b7a36942bf8585049651eca43820705f235b46ee8da702a63f4c017826d081a17a42ed8d49052203740c693730e820c4c6cc41118c9e19440db81b302210f4e1e980010e3e1604224911b0e2d311618f8d0e8e53355c22a8d5c8e3f36f400043d380020f4c38f872896ff17842f3846c8e5315fc2c18dcd1b451c7e000846b8afe160c9d183d087a70f4c05580010bc2179c2bf858107b21c7c5bf8dbd08d6381451b872914692f4e25383d49727192432186b69707052c9ad4b7f8afe160c9e94aef8afe16048f7471f87b20f4c05585e10bce11cc235871f000215fc2c193d30b0228dc2bf8a351b5a1ca62db8a388e3f00041e9871f0bce0f642f080ab08e611aca1f872928ce192432784ff11462bba394cb2b0e52384a595c64f0afe160c32183d507a2106c26c4aef917a28c24bdce1b1a463822412c05b03b10f4ea1f83d3104a00042bf858312f6322c1e8497b815600042f085e70b0236f4236911b12f61c5e38b8e03089e37f24bdc00128ce160488d864f0c9213fc45188bd0afe33b46778ceb12f62a462db8cf092f70004a33857f1b7a160c9e98e171c0a15b470848bd9b1622f427184e51b0922f66fc84e91b11228e0ac9308904b0f4c0008d6d104a06346a448258afe160c0408c4501491d1e023810710490f4e000810107a61344a1b47298bce04041e984d1015617842c0846d22361c5c39443d387a601c409247299d5e193c3248581223613fc2bf85850b0638346fd84e319de0f44039841d1c2a167c1128dc88e3f179c327912a8e2f114422a8df68b734d7404c4403a60205ba11dc6490c9e011c0258504846f0c84451405385f2509a000c5e70c9e14bc0008d7500a636840fac15f2a3902e60228d3c816f16042c1976480a7368405b8ded1be200046ba86490bc2179c32785810b06057c0e981d9032a01b407194411ad211b46c9845107e6014c6f585091b06) (q (ReplayFast.packedGroup 6 0xcac1e3847b205d161e1b48587001e018c030803700ca019c2e4885f119a212408c8b2b12bd217e3a8885f10fa21863a088d290bf1d441b4800f00c600dc01d8065066a21843a088ef10be21fa430c037007625f4476885f8b6e0cac8208ee520691d461ae826d06d2018403282e3119e0b4446088cf001e018401d8067078e2324247847b2005198e344852486d3198c465874506d2234c1b2887c8cc70d74331889106c21d044b74663801e198c0a1803900761d1433385990b7e0da446e8883112a226c2a392090ea11e86307915c86d300e401d8970801f003c1b4885f10e21e8242fc669007600dc6b781430072239444488df2a4e16d446c88e910be183c49e880f0f6218bc23d88e28f430da4334800f0f4223741b2897c8f4319a401c803b10c21e844b792bb11351e863d083611196480c1a7890090c3050c1b285f70c1e19f401c803b12de549c1bf93be8f43050c334803b006e35bc36a80392a4e166c2df86051106125c43087a1111a204423d86f923e9237601c803b12da166c3028896910f00fc5c140118a9a20e2007c00f006e00ec1b48669129e004429c92ab10e223b2008c01109ba14e4955887112cd137601d80370cd2253a008c143007600dc6b788870022204437c8669006e00ec26e4011828600ec01b8d6f0022221e2aa8899092e21c485f974d12ad21a632c924886d30da444388dd10d223e246ec7412406251c1b088c490d30d2c443834f0e82251a008d5e30285003e46e8143128a19f4491826d007600dc6b787f92142161c0308011001e019c430858110d2183c36b8899092e21c42158609091e14dcaea95d704ca05fa434c1430cfa1fe4850895312c615544ac48618286018c030801500ca019c86383f510d222643ce88651296157443048658aaa158c4324869828619f436b91af10d2186c4984869828619f48e292fb0db646bc434837112060994a9848fd91fa125c9ef495986fe1b6a4a2c669007600dc6b788030df2050c46f88e30aaa137624b84dd09b614e42858572924700ec01b8d6f0ff242840a1892311be23a449ecbdd11c5248e3fc90a10286248ca0388970e820d3c4be4923828619f43fc90a106fe1b6c8a280ac91bb1fe4850814311ba19f44a2837f22890da61b4834b118a480c47c436986d220e2477c741112d21d62e990aa902b125c26d416d88f64f920a1c16d102a00ec01b8669092e1374491854f130617fc29c84db0a1625a40a18d6f12b2018c030803900ca019c4bf848f08f6575c49e8553167218448fa86590f76474c3d893e72a4d050e031806103a205b440a803b006e35bc4ac887512d20044031814327fa23ba438c037007619bc24b854f09b9217e2f785f90be6585c4b648158d0a19a442f80370076125ca4d84dd0a9e20541b3887098b7067c0cb8f12987f3a0c0cd8e6897a70c047af4bcd8ca613724a7c49709b925261a796e49283190432584dc90bf1a14975924f007600dc3428669092e136c356885e92573cfc98c8f0690bf003c008819502fe00dc00980392c120c3c17b416d82da2522422c3c71f4505b6342949b0d0a0044007894f02da018c030883910be073c3428037006a004449586ef17a62112495c85f0c52018c01b803500224674422c941028623740989236907b17cc495463f806e00ec31f48359d9a57f47a3416d8d0a18a4031806702da14948ce86ef17a505b60b688410d0a20f437787450cca43ac42286b1106220d42da93d4907b2104a4d881500c601840e88bd3107a14342ab8fc482db018c3428067179a2f4c292816c97a7526c008800f2d2a253e975817e82db2f34342949b25d605b231fcfa70c7e3b320b6c06300c2074401b80350022003c0bf816d0a7e3d044a78bd30aa23b325e9c181096638e20b6c03711fa21940b6894f1e812f3603180610c521a14a4d81d1006e00ec03386ef233a14947d64b2b83b22a4629f8ecc92e3199c95d4949929225c4548898292e3018c030874512e207645954bb5806e00d401d8e35031a3b1a595c97f12d2018401d80671246123c1e3847b1f452bbe335965295230d9c42a49798d1a4d0a4a7cf4509663aea495c5532185249e480874512192226472874511d916e603c80d50b725c823d0c7a11111226644c89270aaa24aa44cc5590abe252a3d7c3f30a111e8644e855511191e2e63588008ea317cc8ba47458cda5bf23a0c25b0c0e52b2394c049008a17ac2f182c68e3f1c7c431855f10b91c7e2b185651251015e1da8057291e1df4253936b07bd1c2e20896e28a2f05c417a956a8a0b4484977822089ef0e141bb8baa88df1304267865487c719f44f9431386c2277210cc66b13ba1994088c3611431036e06d905b089e415a06dc45508a24152027c04f01a6179c327946280a3027ca94404f8222036c189850528de02dc0278dd31afe036c6eb84e701aa3594324864f0ca2190c38580db01aa35946cd80d300020f04327864309b635c47e78a3f030202546c883c90366112492a404f8a0a0c4ca3780b7022203540698001078215fc2c084830a2e013c6c687291af635846d38dad1b3236546d1832109ce367c68e82b520f24d14a4391d114a1013e28b811101aa034c02784f71e763582027c5170a0a120c189946f016e0134028804f01a6000438f87291b4e36646ca8da3076a139c1f1846f0f16) (ReplayFast.packedGroup 6 0x12c0228fbd1d06113c7da48658ade3ef2430c04b008a23ea3aecc3b0eba2f7242fc1632721215608393b324f521460c194b6862b19ac18a47e5a3821f92169c00f254507c6117803f029e103c0f882d288df058c237938e909b0d841b289a690931c6c3c380b500120f7a1e5c3b507fa0f2a231c4630195210624a868923e11e662d0879908ad20e6063862b073249f2418c00f0c561a3c1f785b32dea5d8c10f9177213a04fc284482d8ab25a1a414c55d266a4ad240dc02f005a387a3f4c16309824e3a3e8c00f2c764db22cbc6110f621e6c23b9298865b109c308845686230c44698854314e50c462a0854d14c10b66344866911fd099e32986470a5e177436940918cd60c42033cfa1075e3e4a032c00f0c9a194c49a969d0055018e0ad87c90cd65c72030c1bf24ed00ee01893148073053c09a403784ce0314048403588f611dc63b4015801e01d48e682510d65004e0a984e5034a14543d687e2802317642f28292801f003c1a78010801f003c030806505c200540098597110100561b280108027480c031401180c619ac01b8039219a0cb44868011006a00e41a5828b113500460318013065a00ec95e801112f9004e00782d880230cb400788b9059e003c030806505c20cb400889830d0a25bc007801300ca019c3e885c90c424a1c1968011130600543f486ab22911fa6031803700720c3a00ac32d00c200dc00a803b00ce24e41f88d6f128e12344b3847920063b6480c84b30d5240423e8c32d11da01940078013044222e400889832b9a25dc2db82131fc91d1622a900a8e830b3c80146d98cba5a7a26ec39d0fa10da60a095b6865b003c030806505c2003c1b488b5065a00d401c836d9c9609e47ec4369806a00e41458897006a00e4145800f10f20cb401b82cf1db61d04725432d8dde0db4008885506c6227206dc0db1d463a942268ea08023003c030806505c2165c008833706d21fa41678383001e018403282e109ba1d1436a803900760e8c7eb8ff9065a1f6c36c834b11211b662f885892b250cb600890a106960cb2008c3690fd20b3c1c1800f00c20194170861d00221b5401c803b00c6480c1b6892711020e8c46b8fd71ff21b642c493fe80c7003c030806505c2165c031887d06be206a031c06100ca018c033836306ba208a3f4c00f00c2019417084dd00721fa4483920322c2233c1ae88968fd30db41a588968ea317c41c1861d234a452c8b84741831a206a31fc1811e9d18c621c900289bb00444288011001e018403282e1006a00e4145836311350da626e866b001e018401b803900ca4334452834b06d221e226ec00f113e0db41ae887886db003c030806506d30b842cb432d801e0da443c40118e820e0c31892030ea21374196854700210cb63a8863f0cba0cb4b48836d10511d4626e832d122a236432d969310611d06196800f114e137445596750ff24284ab688a08c631374196800f0e82229c45588a52cea1fe485086308e831374196874111f2484446b865b2e9d1d061c7835b1062137441c832d0c1e196c2a392ad105118fe26e832d117e231432d96a08c63501c45044dd801e18c426e87f92142229c36c88d889bb18c426e8539065a17cc307969f2556197431f880f0f62003c01c803b114e24744609527257a16d4b4188828c7f00ec01b8631065a35bc31f8bdd122d18c63a0832d0c1e1d445ee800f006e00ec6b786308ea311ec2f9800f007200ec407880b0f621bdc317863310d216d416495270b2e22cc16688908e83137429c8037007635bc420863f10161bdc1b692ab119225741b792bd111918fe4a5867b001e22c419687d7228a2264432838f11f918c645686d911bd0da636c887e85ff084c05741438fae04663ae969e801f050c01b803902320bfc9018369241a003c476897d2ada204c3bc8597061e0b24254c3290765003e08c9203001e0d3c483400f8232050c901800f09521fe4850956d069e235a254d675069e23ca1b4c74105ff0bfc08c836905da0d8c1a5882c86d32bbc08c42ff85fe226c1b3881a85ff1d14448800f00c60184441881b03b20f1c5da4119801e0da43a882ff10fa018c03080370076220c40d81d9078e046476342ff85fe0da40318065066a18fc318880f10161ec42548861028619f4007857b0d7e00e401d832b0fd2212425683011fb521262f88037007200ec76a8edd0b12161c16485968c7f1d044be4631828655b4254c74111d90bfe17f853906d2050c95587f9214212a4ab68361117d12a61b088ce85ff12a431884a906d2003c01b803b078e151c77782ff119e046442642ff801e12a4b3a87f9214200dc01d8369078e151c77787ff0286018c032956d066a22fc17f90328c630d8446045878c1e18c2254c75106d2003c0318061007200ec0328067095221f4469860710461b3446481d90a7e3d8c7e586a90c7d12a62c38369095225f447686870c4a003c0a1867d06fe4514407880d0f8a1d84057820f0b5e5cc449044a9801e018c03080370076212425486070d9a1aa435581d91dc20cac41488e302322a42254c8490ea2225c3a8800f06d2197c2bd81430d7e018c01b803b00ca0cd443f867d06fe0b9c19591452cc2203435487eb0952410a424c6650b0e1a1c3a88369001e129c03180610076019403383350d6e149497e848d0e8223bc43f8883111a)))) (q (q (ReplayFast.packedGroup 6 0x2a4e2ac9086950b3d3c7aa862d1eb10e4e344963f0d610dae2ef85d906d50e3e1c78b87072e2a4a1c7c393072a2a121c5c38b178a328a1c5d645071e0e2c5c84b378cfa0c8a592c1e10b352b6e2ad855719e92b3e56d855d0ab215545674a7d804e00a417b49b780e601bc2924893983e084c5d1434186822db222ec45d166e224c491434196f226dc6898340921f204437c90ce8683117459b8893121e2d7c2a7834106e233b45bd88dd169205e453e8b770aba2c1c58bc47b2669243e5a4853b08ba2cdc1a0837119da2dec95b8b65121e204437c90cf16ae10ac4038a7d19a62dda583c55d2569243e6768b7b22e234745ba855910ea2d5a38ac2ef040d0d065bb8341166e11761a689b6868311745bc82ed0682506c62f81da88bb33b45bd8b250cfa0dfc8a2880d0ec22c5c057832b121e117458382db059e3fd222ec20f16da33b45bd867d06fe45144098779101e1e6c30782651a7a2d5c23c855920521c54abb82bd08ba039c9d7902a921f2c946768b7b0cfa0dfc8a2880d0ec22c5c057820f06562db44098779101e1e6c307890f0d5634dc1328d3d16ae322c23c8559209a49bc22ec20f057a0afc055862508ba167c5ba4d3799da2dec1bf867d228a0cac4098779160e0b3c1d9490f964a33b45bd867d06fe45144068761162e02bc107832b10261de469b8d3d160e0b6c4874d3d84ca54c43158a7d2c420afa69bcb6d19da2dec592837f16ae322c8274d23893a599268fc0d1019e0084035822099db33b45b64d1da56a2dda68ac17911b9344e2a18b489a1f15747e84cef885e2512676cb7704fe1bbc5bccb7906ce26da669ccd30aba33b42ba87b721424bec5924ced8a7e26da669c47b169132de32a84d507820002658c6852935325618b866b00de092ca5d9106991734ec38a848d18d701a419a4c5f8a9e42ea0b8c2f502e20d02618c619288d30b662f8c3108f631325edca6114e211ec5164925924a260423d896a976b06347184bb380e24b1a5d2c5f508f65bba300c6012281046608c8bdc970715548508ba484bb096c12e4b39849e092c1454b2b81220bbc1104aef81da566a3d6c14f0a2a1eb401c49718c2211e44b8474f81fa53821e9c2d105962eca059c57f0cce1952003c60526e10016117874f0e3202cc002800707a52a460b184cd29a9260e1ce8c2c92ff10aca8d96d492fb092404849778e160eecb0f84fe8b4f169c86949718ae2586c31740f38cce03cc2478073084210641718599050a16524b7c0a70152007c97f41278d26049a4b6c693118125a60b5822292cf1a1435a4965810205fa4b1c24b0669257e23b88c2888300b401984270bea11dc220495da1a64dc2093c105024d25661ee85611d4d23361c988cc92af1a243f347cb8cbe1f2a4a9c60504be4b741019598801f003c4b2494f801e2f6a4a5c00f2c15251e00793ee928b003cb024765801e1d9249ec00f2331084600782109273003cb924931801e5b4a493c00f2c55248e00790d49243003c873491d801e553248bc00f215924560079234921b003cb2b4907801e560a481c00f28152406007916691ff003caa948fd801e552247dc00f281923e600791d891e7003ca8648f1801e543a477c00f1c1d23b6007919691d3003c9a848e5801e4d52471c00f2139237e007909691bb003c8b448d9801e45da24cc00f0931075600781d48057003c0154075801e01d2318c8d90c62404c21b90048c6310ec31848d99c92391c21a8e44919b084c46648d7aec21ae2469c29104c2097c0bf48cf8c9e5b0c00048cda266456c77848cb8c9e192c322956e9193186c33d85530dae432465248c5801e107c8df479f9d0e068c78b4133829a04ca240c4510ad60694240879f2999230e2ff8cb08027102c00948c182c64e3a1f6c65307d922fe01890808bf717ecafd400d80820032456c5f111591dfe3bf8000865b11dc196409b8842026a45cc37f11e122d629e97488b9715542e5489d82962272428c0fb10a1118e073846288d70ff42354037885a00da24fc49f2d3922ce33592c4916319ac958427b8baa09ea25cc65f0971076e3359564801b076c00647598c0a1d62456c60d234922ae33595568eff044c3bf44338cd610ca453c5dd2cd522961bd920e914319ac9de45cb8a7a172a44fc5f52bb5227607c811a909306940a580f909d22124a4140138ada004a44dd165069e0d9453b484d86ce213244cc689209122263788fd08787011402584690785220e33286d2878b125428d92ca87870f14492893f12d611d41e1854310ad0f1644188890789225e19d817e9123068c78643c3808a0f0a1e2c3c51106007402f83d11226016c02c81d1106e52242a1888d9c763eec430c4371f4d0f164418891078a218442e88c30cba223440586f72492244a446c55d25f6236a430c891112e220c430854510652186430888287873aac02d80590096075c1e143c5878a224444688f706b620da1e2c8831122016c02c804b008a0f1448981d11066151444c8fb3089e3a021e2c2ed110622442bf80470a82225c42e855d078a24a479b813111b50f1633583c49133016c02c81d11f75225e44888830a8221862ac8860912b012c02385009123220c44492db1275223644188898ab22202441c92d10ce1594440c87910e121fe2738eb090fb3cac2278f2e90f3016c02c81d690e3) (ReplayFast.packedGroup 6 0x1bbc538861f101a1ea433e884f05de0bc432682e511b25aa44ea82590c3a0a941098a692ca2188c9438a5307b21434249855509d508ae1ec87e6825f0454079405781e6097402b8115869626ea02bc25d01e6099c19188110df220343d48761101e1ec43e787c5022a183c12e864d0ca2194c18581eb01e60e3417782e50c8e19f4afb85072ec2442410386b700e601bc115850b069620641a089b50be204bc4d7944900ae26e2097c55908f215da02bc5b70b425b649e5858d0b1e2db41e4847f08fa18e402b8555025e13b2283c323022a203c12e80f30ca64b6c29c860f069626b44da847b1a7a175421387ef2d9626ba191c25d022a03cca03826684bb04541c683231056280c4fe825d10164ad45ee91710ab227ec50089010ba627da12ec3231406080c4ff85f10c8e0e340f5811513fa4e1429c864d0ca2194c18587b504ba18d433c867b0b1a28044fd85b525fa1adc4fb850b0ab211e45e2425d8f6a080c19189ff140604541c69145101e20443d886f904b90c8e1c680f303d60454101860706462974531861f1016141c514461f909e19f48e2952b240a45c42aa8559133e27545348a53106228e2283c7b50b224f845234323822a191c0798203270a14e432686510ca60c2c17782f1280e203c40887c50f621be412e8a59108e28942fa93cb08f616d4b0c86b713a2142cb5a8a3511b25aa212ec64703d604549c2853903fa181c32686510ca60c2c17782f10a0e20cc51183230b6a16dc35b8a270a165ad450e88e90c4609742d74323906617c42c695932de24e6c1918a1c8a0f04540f5860705de0bc42c893e10be2290441d93cb08f6229c2db9619148a117c4e543cd8dde5b02191c8f32d51099e1a589a8822b19343288653061603cc08a970b0dde42c45b2411583d60bbc17893852d82080c29c86ef14e2215c53385f1145a2f6c2a788a7149616441e387c70f021e4c3ef889f2c3228f4b5489d881e70bb40798a1913e60e3417786530ca219341728647142204543778a1b142e19f41e6880f101a1ec43b082670a0e16d435b832906160c8c89f820f142617c42db848b0b5e189431189c51926282a283c65305da0bbc1c689f3079a203c3d893cb1411099e32982ed05de0e344f98a1101e6286408a86ef14360f3440886f9101e1ec450b850b04ce283450485f508f614ec4148d1d2c3215c44c78a0f1aa22712133c1150ca60bb4177838d13e628440798a190dde286c1e6880f0f62285c307970f135617dc168863308f24934505411585da03cc50c8a1113e620bc1c682ef0ca619343238a090a0e286c1e6880d10221ea437c822904ce44a429c8a0d0c3e283c08a8a0b0ab242d4829850b12190456176882f120227cc17786530c9a0b942e98939091604544e2461f93e6286c33e855518ae329482983d914161e741d1422983a60e947d040f385da284432982ed05de0e344f980f314360f3440586f7101e1ec41788d5704510a964068761101e1d6c152832284530d9495589ab14261c142da8a170c1e542411489c4879b19f490287bd2a5627142aa898f1aa2283a114c5f306ca4aac4d5972d142503ce17782f105da194c1148a11079a282c6ab80f3073e271450b85f308f258643ee878f0dee0d9495589ab14264af41e0950b141103ce176865305e20bbc1148a11079a282c6ab898f0742074c2ad8a11142e11e43fd8fbd14260d94079968f1355141e508827f142d0f361768a1705da0f341b289aa879b189c176882f11e6141c32c865b1426283495e8763079a098447845078be6194c17682f105de28441148d570c4e20bc47989f30a0e5a7c4e2880110060e7c12d87cf0f621be44c78a090ec611ec50985790ff6187c285855709164fb45074d57905e14e448e4507859e184c2f98627229e5a7c2da88010e0a1d6c3e787b11426187cb0c848b08e6141c9854d55852e0e82155c2130ac20f7415542298c9a45fc1144d5383a63c1a114c9c505da193487a8a0b13e60e3417785bd091608a41098a1714220b3c23c8fe127163fa26a8d61d143620bc2ac8a0b127242f21c6c2ed071a27cc6a8864d06f60dfc4e2949b14350e366a8864d071a526c1b9837513850e361b9838c93131064247438d86f2281a1c4c989071a0e244e1498993120e1c4c64d519aa20ddc1b9898c9aa30bb44c7837d13e53536bae802a9a8f0c1487d4d459f9a064c7204d439f9a06147694d41884e34f62fa87b10f2210f4b75862e85a7059407882d28f5b096c3b1c57f0c0a17b230fc60d0d0216dc31793fb0b41117e31292ec855702c430f91a905561d8c2ea845e801f0114007471381aa21221fec4191cc50f8607e840b0f590236043808d058502761fe83b5089e02741f0877d0e2534de27380f90a252cae0b38524848f4de41238b2a9a3b14345ee855521c1322e0108c8a844b07941124d139f4610ec71b4a7da47229f41fa4cf588ea2d625aac47b16a933b60c08ec499a7039403a4c8b803e0bda62fc70b2cbe0f5a1c9c39324492f1687092b4976f07841054b91831a3b3a5c3cd6f0e1621021c9c6890a020e4c35883ef24e52dee719818d1d892de65e08477176d2dde23d847514712dd652e8a2308ee28ca5b6c65f0b192d9632682ef2ec248aa5aac47716a92d7e13c858906812d5e344972a969300d49838c9e806b00d4634847918c5)) (q (ReplayFast.packedGroup 6 0x36a40c58d8e80f3264423d899880a71aa46de800703f2014c90f81d300b20842029c0530d5236f44e5800703fe07e4349857f0996133429185211bba522403a80a100f204349e64ddd890a1ab46e9cdc71b7e24aa61fcf8907563e62029c6a91b7a272c2669409000e0a0c24281ff0a42148c6c18cd30afe1ab433484a704da373c61f80529b7b377434986691ba636f490f80e9179536f66ee86ad292e1a4c3348ddd1ba637249c3919297970a2c6e58dc8976f36fc5e5862d1b7911fe5db90151db23a34723900b08fe3c7a112c24304493776a0485230d261484354866904da374c2608ddd0a6214bc04785dd299d3776a1782491b920a0c669946d0b060fc404e483788f220da6edc5db0bd20a4a6ebce371bab061c7a14dd38a4219a46e8c4972a965b426e7d7231b9b178c8c9459b8ce615fc2668dc90b35372e2ed85e9052137260b1810526f611ba6c5ce3f03263f2a6a8c5dd24e130de2ec967a80f3126461b40539b8e362c0298d5105fa01e26e3cdc71c3e064c7664dc78322063471d4dc5873a072a6e1ced1031a38fa6e0c15d20e536fe5ba8b7708f228726deced11c7e06047a54db99b723b221fbc41507ed36e67a181811c6d36de0ae8c3e9b4b058c92f409d800236546b08da51b4602746a44db5a98e072a555c8b915420de45554c378ce65d7c0154afb8c520b0248dc2d1059e2bea1e8cc4b08f230da144c01d12260f44318891a85030a241404db3859e2de26d0cbe506922d223b4c02b09320efa14cd61b0c6509be13782990b710bee3b48ebd05f63b0a6cfc15d298d366e1c08f789b273ef473e84551f5d0c0618082fd05f63b5a180cfdd06023b7a6c8c02f006600b47104d6ba9b64df46b5415182a23adc0a68ec29b1b2b045634be5acce11e45f2423f87ea5d0a029c053047d362e11f8ec89b133de47c081a71e05361e19d86549b0b5734a1590f09aff11a420a881a9ae320248f083409a9f00041458d4f1bb62d7c6d94d5d863a0c847b5400d9f4639f47868f891e863efc7b08faf1ede01f407e82fb0b120ed40064bcd8c8e2f32649cd711cf903362c191fa80ff038403f80cd26b131167bf862d1f952f4e7bb8f031ed23114760403d807e00f253ac2cf14e924ae7bd83b11f11206e313846d08d210a41fa4041807e010214ec455206d068e495829d1ce2068c77d477390363b2218dc31b1e011c0e3818d5c8e1f534434685bd22361422381c0df1925002601987030e1e10eca5c80090ee52ede5e98d7e84172edc1058d6b8b0a19525e9c405081a401a40dcec10c5a3b42020c04300823c6201ec041007a39aa3e3d353049259cca6d47818092090c03a432f9c4638c41978e2c8ed30bf45e9423f847e3b3440d8e671d6e387c7618d6b1da100ee11f8eb71d863b4475e8ebf0f8e0534206803b0ed20cba11fc0d91ccd014e2398d770f024dfc39287111b0a08fc7c68e3100a639e26c2cfcb1d0a014c71f478188e635dc3c08e68858f09941cd82c69ad33c7421b8f1e922711ec23c89128f3f1e7c7d045939582219a142c2850b251ef67d587c70f6a1bfa0a8c15102963c123dac7bd0f6901e67648e371ad201e47864cd3808a334a6c1c0d31aee011403a4d81809201d26bfd0170812400a443d4ed0de10cbe18f832e847f103411f88869afb0924127830e91b323648744d779afa35da560c47b08f22b02448c8911cf935f606e80d91c3935de71b80d51cf935d67a68e87032e3c5a6b8cf0d034a3ef23c0c03d005e388c78a8f111e0a53bc0a88780912322447cc4d6b80a6103401f814d047e479a6b4c02f1cf239f47348e8502a200fc44e823f081a4afa6b2c39f0395357e27483c89abb4d349a48e8c9ab710741db870b0b7e0fca483c2ef05e223c448383be96030b441678b009ab30b3c57f4d5796aa2d1c23c8b408183030407a4d519dbe393474a80791e452ec631295ea91fb0ec47c945058c42544c47e40bd817a0e7c2824b799fe62de45d84c9381ae39f222ec2d108b91046025841100e9316e13b8e2498af089486990ec987f05143708fde896b012461f40cda936033203cc079096930fe478802b03ba43b25edc15302963c3a43dc2d1059e21ea5b2d4e3028929a6073898894c705740a24a45a89a514c20f84da944b1adc291851b0289272e30289a98cce16523c0c7810e1d23a615883a28e3b113c9db871d08d521261d88f7c907706fc96f48199c72061c7a247ef83724b7a183c66b060e19523e3c041007a39d23dec233047e3daa3dacf7304623e423c9c15d0ec91e0611f95fe8ec7090c1104713a5aa00aa31fc093087d18e6311833f11d21934af545d5a67227741a589a68ba7060c0c38e1e853b24ac0ce81991cd1001614e80048b1f115442445078a0e316c61f45079ce23bec0d28f4889db338c90f44eb83764c821ffc3ff089a212225ad313013112be25a843b031e287a09bc43b026d11fe22a8712826f12bc09b8ac3026230a223ec47d08fe398421a8e5888ff10dc21c906688fb417c72e843b21090db64368451089a3aa2191c6ef0cca48fc2ec86ce854b390c1b6425d8c7e392a097c12f04ba5c3c52342678c4e5cca12ec0f3025e5b0452e8a03270a14e41c6864d0dde29c430f880f10221e6c37c825d1472186c2ac8a29216a23249f4850b0456294a12ec38d01e604bcb608a5d1406) (q (ReplayFast.packedGroup 6 0x28a216d31b0c4e11b421680a68ed7149421583268e2b16dc4dc459b8b361bbc2a895dd0019166e111800c814753ec051801f0b350036006871502c64da400687010e2a058c349876a8ee70534002476ba93e04943a2c5850bce1d0e00f81d48e4b06fc98f47158016003437786ad19c626dc1719705243e02a4389c5511ba509ae176826a8b37298c0e244ed8316064c714447f869a0d9c1b18b3c860316cca9781e521e10a263a28e8c839b07348834217909a26f41ae89ee82e3506c0b88712839b1c54187400d80160034053801f2b2a4c9498d9569090a148c3568145038a141c2e9892a801b121429186930d5a1484354800b001a130426481cd21fe085c10a8289232610bc4a2805d00b20b8c4954289899213042428dbf1b1618b48c9842f0bba25142cd805d00b20b8c14442178992373a0e6c00d09821324298400d890a1bbc29186930d5a1aa4334800b001a073410a94c7042e12f4180847f23160e7c2768485125513b607b8c93113511fe16d892a86b30b6c1df847f247621ec478884c860336fc180918b06310c0616d8b79059e0c0419d8319869a2d22180d1070caa02cc1058d4e842f148433488cf1b8e043c24b91931ba248642ee93710676078448e881d0c160d6442941cd801a121434986ad0d5219a400597230b7a178c2f0862907ee373c25e84c5077e19540e68c3f05b612145bc8dbf059e1dcc0c68e2e839b002c16d85bd07ee121490f80e303a6228c02c84dd02ee248447881e11b420c0448d847e801b121437786930d5a1aa4334800b039a4f3425e84c50a6e10bcb0485dd0bce532492d8db7063202646df892b05b60ac415a800d042e48c218cc485243e038c0e9940900b2526c1ce89011b4211fc426923a839b5c8c2f1805300165c8c31482db090a1ab435481cd176e30fa0e6d7230bc2148c3498669243e038c0e9907303990a0e0c18f4683af23c4883400b83ae002c35486ad0d261a7c67189b723be1c0418c816315224da43b2921f09da1b8c392807f0e861dacaac828322be141c2e9800c8e4b058c3b2869f0d26119c23485dd0bce0214214948b024e041461e802a89db1bbc2a8936923750c660058ce303ae4d8400581d70d5a1a4c67191df0e4a13b467186e31fa60c62276c00b03ae1ab434986ef19c6477c34f872509da26dc03f87430ed60a0c898830f231646d428385d306022a741a78a948ed7525c4958db70a0e174a3a1c1c5293636dc89894968e4b26dc671972321ea178c314913109da4fd49b0932b0a6e2d243298349220e2f92386cd9f03951c0602f805b0a4909f60fb802a83af09f40b1800b19c61a4c4db870105c2526c0eb85932e46457ca4587650a4a107c354826d013a25b2380c27d0d3e1a4c5e545d39582363423b8ad084fb002c67191df04f9001618f800485f73dfc1d88f8c84fb002c67189b70b265c8c377869f0d261ab4354827d05f636da13ecce3243e15446e389b70b265c8caa58701085650942e985332e7e070413e47019b7e24ac170948b2936324c11245d388d25d0ca458d508b2718a41708c36865f16046d58d9d1b4635ec6cc8d9509d20c7c62142fb8bc2179c2f485db0aa240fa140c16326d109f631085ad2b9a16f4a6494e508d90986021803f1e1509062f18532844b264c4ca8997133220f44d04151988a3eea029c4bd0a6d002e00581510102014c26286930d5a131c26484bd148a52247e9936129b201ac075852b294a195408782250dc60ceca128281061e368449542258b7a5c8c87a83f72a3207843b4415180a6002c26384bd098a1aa434989cb291214dcb0485dd0bd602144808c0d014a01ac6b540bd9d92063471b40998ba658b475d400b80a612f4263800b21e24a3435485232b9a079404c878104860b5c110409980a612f4263800b21e21aa4ae681e5098a272c37785230d5a18841f2868b251a1604264828b283a09045b288b300ea4de405e81d30b7a0aec01d807701e60d3c4d04077869a0d9c55e403bab6e0ec4ad5400b80a6131c264800b0d521a4c356910705e2289401d830f0e12089429185211afa334c45982f928121bbc262826d2926360c40d82170a5609f431486e3039605fc03b8151007a36447d587bd0f6a1c04386876b065e02645bd83671729085e8838901038a141c40b85931b71002e02984c7042e12f426286930d5200ec3e380112e4636dcae3865528121ab426484a704da524c29b80f71aee364411282fb001500ee02984c71b9630dcb918db7051612f434986551aa21bbc35684c50d525b8426484a70a6e0cec0878215007607f462b8261032a526c39280f317a60d3cadd4725869a0d9c2458ba9195216dc1678f8284c305fc1d08261010e2bea01dc33b297d002e0a88f5b0f7a1c843a1800b00763b220f7d1a10dfe1c943a1800b823e002c07c81ef1dfd08fe2c185e7047d2506896894086335b1c05240538632014c290944d0c4e584218cc0530632379626090be9bc7160c2c085e707ea377a6f0ce3b030e3d1a5e6c9c708f6273a25fc9dd069e27ba18cc5230d261ab429086a90cd2014c31384bf1bc2524c6f1870b179a441c91c944904860c6466995c89bc75d0c23495c70492334a6f0c28b1aa2377c3858bcd220e48e418c94489bbf189c6ee44bf8d525b8425f90be9bbb4d8cba14dbd9342132e1b0898a83f3) (ReplayFast.packedGroup 6 0xe0427b47cb86ee47523ded0011e420c747fb406780ce3e123a7c46916fe13c23a1d06914c6402239cc07d0e9d1cde33486b28e6b4d84105454b8a962b2c2a48ad8875f414c82283af20491c96ae7858c85af0b5c8418e5f086e419238ac3b11f1d1c4e8a2914b0b0d10ee2c185810bce1784ba042d585aa223216bc2d71cae10d472d42d7887210ec82d42bf8bb2177c15f42d5967a344a141c2cf05a22c0a0c8c2d705aa01d20c5c1911d9a062c75d419183220a0a388c30f00ae441a139c27304ee38aa0ffc7bd1f75079ea5f82f703ce0a320c7c33b074906260c78b3d0311063e0c7837906fe305a0c7cc2d06e631c20c4c8611c75061641a81851c52063c75d41858312061470f400783fe001a351d3a90c65164e2f885f70681083638a8340839b073410644eb9e8e3c440cd8fc887ef3d3478b819b1fa10906073927a82372bc47e640a3a10a3ce4846907720ce11346af404da8ee3cc2005c04d001648fc2f0868510be002c91f804d0bc6058c120919326d10136026815d008e002c970923f028a1c942f180250e850136005923f0bc6176402680a3023603ac9b08b8906db154411fc4970a6d046e0059149009a1a1491f85e125c208fc08d80a3090a0db400686a3021e259419d852926bd0db60059149009a1a1403f823f253a0fdc927811b1aea0db454582cf1f090db61b68fc086a31abc3e340a3801648fc2ec86cd0bc64524026868500fe08fc08d919319c64d841a880a2847f013407481670236073a0b7c36d11ea21b206fc1911da5036606c80df1d21046e0268fd3009a05bc08d8ce326c207120b7c00b009a4a743429149247e19a4290807f07ee17642f185e102360714040810f02de4d8426284bd29125c7c0358769077e23c490d8b250b9105be0058b6482374e4c02640db9e2e3f440d28e8680f743ac32590be80a756ac40b404d8d0a08fc335800b247e1784389804d2e0217941768345249e4524044920103d622c435785d91b82014c94e83f717a626a42c982db0a5201ec47e881f059e56ac4ce8995131a1f2c4cd407ba962166c2638225095e2a4406d847d143901360059149090a002c38986af249e164c16d800d0d0a002c91f85d90bc2014c11f871317a6493c2c982db032a1abc33592e11b820be494e914907ee52c427581b50b36131c54280fb030201ec16d816f0e6e1ce43918711113a046c026873529a635a45808c5a97a71abc20d929f2c3e0c2c9b84593801648fc11f87130662014c67185928e27002c8a48053247e176411f866b0d9e0c3c88386850d664a74211824d0b92178c32992e11166493c1d0820305b6475c2428712976f17cc2fa8a2a96030db45804b958382498247ec9412b6a29d211fc00b047e014c9279389211614922a5c54d0a962b0a11fc00b247e17645c480530aa2002c91f85e50bb20a4411f887b9b8e085a11fc00b047e0854970423f80a608fc1918550847f002c120923e80a7002c91f85e125c2493c342823f00a62d9425e88b10741014e11f86850cd2002c91f85e100a6043c8a484850bc64a741fb924f25c206d424b81772432464c17784c51a9a017402c82e10b2621ec4a08dbf203108fe0058053047e1a14334923f0bc2043c9708b65097a19541acc33b24c508fe029800b25c206d40e0839d0d0a19a491f85e1021e1c948a484850bc617942ec929d07ee493c5b284bd098a1954a5f8c8b2252566416d88fd0d5e08fc1ac48fd890a23f44954b659b9a48fa029c00b247e178c02993cc967b10e421a8e34961b23c4876439185e600aa155c39105552bee035936095a301ac19a4a91831e131a53ecf931e2e0c7c7ba4a638c5a417a4d5d5c513560d9450c41e383c608824a2cd431e99244699c8363161923f61ce8da0919f0eac800489b8c52033a44bc2b522691f1e47e8f848f7b064c71b476b84964a4a2cdce4b1cca18b472e44c79db63be43168ef6844b4214811862d211d028e24291b51f763b247a180a3030a08921a8c5d31b7e082c9ac8506847f00d45f283511aad00560728014841724447e640a39e1a39f40cb8f42801b43cc7c2400b801a002c0b187bc801b002c3e3800c807722c46d2400b847e107c53186ef0146074c3b584c5097a131c11f841f289a166c98f800d0c4e002c35486ad0d265c8c105848f1cc6039c01d889a84174bac19d88b305b61954059820b1ae11dae11f841f119e298a11fc0a30b360034313800b112e1bbc671876b0d5201c4349869f2e462514a12808724f60aecae6823f2bb125169758a7c912f028c2cd800d0c4e1a4c33485212e464e7425e8945010e2a44086889695231954878823e94fb189c6f19425212629f4ac2860894fb189c6bf90930192177401183272e7e377a3ded3690b35028e05186ef0aa2028c3de841f14c7338c24747bd8f7a00342cd81c1128b189ca1247bda3960032051c00d0f8e028a3c0ce2f03263dfa051c6ef119e12f426387bd083e0034313859b0f02002c05188870d521b841cf839d0382123c6f18059021e19543798177128a0fac4788d84928b29f44a295c501e5251616d894106ce48ea4a0ce2f031a3b02467d39d00191ef600687bd0f8f13246f247bd801a166c3e3854f0f791f1e006859b0856189c233846d038216f44a086ec8f7b189c44381c128491e060da972281474c6c216951501da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d4c6ce42c3a43e0794671924d110d07960f2800b06462a6a112c3671a59079690f80e300b250246e782c31146240c67180d300b207941d740bba24202ea0f2c225092e23bc9af819503ca0af46ce41e5892e442c0f28d4c844b44a45788da50e6e089432694c3220e58d2161cdcf243e0164481921f19c6038c9c99409075e2c8c9e6823f099217ac2f18a8b05860e2a6e7d21f0de2338c6e6c54f2dcd3706025816f12592bc66798b2315e21534668855f197936e633591070c9a1aca6dbc55f18ed1d168398745028936966978d170abe33da6a6c17702e608442628d4c9b43191432586b29b3b0e2c3b9d0011e4e3a7c81687731fd9298e2638a630b3536562ee85e32b3506660cc8f9e9b1b13942718f0a96df2dbc79f81a71df5362e7bf85691f01360e5ed8eca9aff19acab74a878c86193c8688000906b20d45448373150d346e6e58307051532de32186510c9e32da568cd3b17662b442474973aaee25cc12886b69a0b3bcc17e903a9593568cbb44ac195822b225bbcb771f8d33ee3d6825b2895065e74e8f51032e3c9227bc4f715553386233952508d1330644186f08d4b1a94a6f4bbd9c6e09dc7bd4b779fa215b47e04b6f833606847834b558d2a1a840ad94ca8e731ce4980937482670c740994b2396462982593c901220d2c8e526855f146523765678d1b15d2158467d4865ad361b5a424cb4716aa2dba3d2d4f519c105560a781551e0906667a481991e2518c66df8b7681bf037c7e6438987122c9c4e245fd8cf617be33e89fa8a6b10ac24245138c561eb21f8c5450a7e2ef21ddc69d0d22195214fc497259508d614f82348583053478741e3848a078a0c4c5df058101ce0398cc10312237468a817b2dce35f496d88830cca17642f795690776371c5308a4d14ba29645208a23136a266435f84930cf6183c168857b0cbe0f1c2b183850dae1c4c407880d0b6a290c3e287eb0d0e16bc2fe82e50d6e44244f38333066243ba1ddd56902d64b6c0928071176642441eb83f107762dca1f8c36314ba288c168863087772d8c53d9501164506260398cc125b65b9c6be88830bba062429a84a507760d040c5896f024a2ecc84882d50f022d1c1688cdc8313144c66092db00e65b9c6be88830bba17641a095691b8e0404ad7812500e22ecc84883d703fe1e040c481772a9614bc478864b27620244a1c91090b660fc4aeb8b0483130e940c48f9c8a27330403996e71afa220c2ee83410a2614d40c584a50251144ea3e95691b8d0d06b128a1085f7219468241378e165cda039c849068223740bd8d1519824b6c44186072ad201cc0ed802907aa45f43d282fb1b8e04dc7888ecd1f4e3f2407c84070966139428941378ad23ea471e81371e250bee09295af05f51e96ab4817b1afe0494ad790910f4901ce44186072ad251f46e380731b0614344f2835d1365360ea9f89e280e7220c303956928fa01ca6bfce391f863b2c2578fa480e7220c30392db1c723b2c7e184af1f4a0f5c03680731a760b8c3d24b2787060e044d14849adce330217dcbb3212224ac2b782fa8f4b21247c5434199824b6c1a08b2719325b9c647850d195631c43d2853b078e320483083bb217d2c9e1a08d7d2e190d066be83412dce2c9c5998363141d2c9e2aa8b270a1a422429d853f14112c9e598836314190d06b7392db069a0d2c4d9834b068215ec1bc86bf0cf6155436d880d2ace124c32f87eb05d62c9c6b88b209afb1994b4b4d7188f614ec68e4ab795622adc1e38aac998333046b888dd02d605e46be836714c229344cc950113f935f668c8d3115ce54046254d71998259c26b5cc8b2c9135a614f8d2e99831bc46604d5f8a863362660ccc11f993386b2e8d0a95e30c4467049ab86662bc223fc47f1355355eaf680909a0b3f0c7e4856d1f751c5638a8f8090cb34144324d4f80e25be26a1cba906ce2712689cd13075a0eac7bb4d139f0e0ec47bc486590ca3f12660ccc11fa134162b4856b1f71339e845926c998315a47e34c8b869e0d3452f4c5b86ce0d3c5084c4593ce0d245084c4398fe11d463749078cd6127448349178732245a61ed31b2ca900167569015207a3fc40028f2e96ef2ddc51441819d9e38f40c08f48846b339c23a8d04845f08f411a822f1fa91d3eb8a874e985b179c47790a8982f0bac6244bd3808a012c2344b65870a3e7a59ec17f03452c961ce963696071afc33c927f235d2c06b178c6895e30cc403a4ad380425a62564cac908ea2b4a56dc551213100560228014913b0fa401547af8b5e1eba15cc2b922690a7e14f889d08f23302156c2ad056e17b2550d0912d52422a548c19f1cf50a7e23d889c8537489c14d829f1d112a2e7768e5503023d4a12ec25d1db5241e48392e4950b039c8ef4a6383022a124bfc19503a5253e9b080a5010a42a2436c993147a1574519454b8a9621b2414c385105124e649c90aa8487090c8af494b8aba2b6a493c97f215524362f996f0809b03a402642678852099a42ac1bd10a91fa632587e88f331d7c4a540078b8e001a3a4c045129d127e214849e8ba317d49e141f18c261d22018c03103e109ee2e8827a8c2f185c3cc48fd8d1e249a47ac66b1219227667d847719c122365068a110a7a2862436c9a1133214f44ca486188d21d3c236804b11e5217e1679012906b0dec1ba8aa089ef) (ReplayFast.packedGroup 6 0x1d6c12c82cf2c321b4422595048e87196c32c8c86802b005408987430f2613745084793a78e322a3a1c01509ba1d0a3a2c6ef25c11d0e08987431422005434281131466293452d949b139e1bec4fe47438226284400a966d253a1bbc00a4113802a0c8c08944bb8fbe564a089c01509ba593a00ac015022605e442189228227005425d8a11002a2984526867b022629741bc9145101e1ec43ad860f2c4e027c3038a230bea27f43a189cf04b613149dd95d50ff91d0e52e8a230bea449cb0c95930426083c5ba85b514b61cd6311958e8e1b28cc5ba86748dd70d244f3411382260054b3746178c9a1ad225dcc45002b12ec30b80148d9b0d8c5b9462da3ee4f148a9461782f225ac491452386c62d8a25dc015097605e496e836302f2223c49144bb89760d7c5ff44bb89760d7c60244bb802a19ec25d85230b2f0e640c04523802a05e43078b050b2e0dc48a2880f0f625a042918633217a11cc3298bd311f5165e0c080148a475a043078b050c660d8c42444bb82f219ec12f932b2be60d141b88653228a42f440787b106be2fac5c5973d17e506060bc940f1205044e0bc8180802b0d346518015190a327c3078c91092619ec35f835f06c62f6459a8c690bea152460e956d101e20343e287b102261c149dd85b504b6564c5d041138f4631a464d8b010af6197c2c887eb097607ac172811321d913169c2868708be2ec42938cee897b1a1c31284b98bea165a1a8c3dd0c2d00561a6964f249a19bc00a854f252e4a3c6488c69194631dc64f8b490bea19d48ab848b101e1ec4b0c96d9174216d4174c62529cd0b0e3248cb6855f1bc435842258aa214c20f2c6870cce4f3a0c2c8870dd50606b1a92dd16e1005600a800b14ba345c112868529362f0437793c725c24a7467b839d1a52312437d8c9e82bb3cfc6768e3280cf1f240e2401580ce0794285801514c2293433d815d19c626dc52082e109260604865812d0f261e74591917910c906060bc82811422206cb36415d802a019c2908e6302ba5ae41118af10de22e420aec0151b9a131200ac06703ca00540c2870119c626dc17082e3219652840c0815d280615420aec15d0d261a7c3a24185802a0794b5c822311120d9c679401580ce079447782af002a338c4db82e105c60b0c30381850d990b0e67182810e690056157806703ca2a2c6a280670a42398c15791290cd2148c0bc81e529863f4453195d705861a6c00a94c706a10b0e03391290cd21484291817903ca0b0c1a88cd3002a092432683152c690b0e29194c6855f23bc03381e50de21a7c6e68ce3136e0b8417186072d2e061629582ad055e1c320c0d1ab0309019e25e82c319c61c040f2862d0cca12440c08a4114ba477c51185f505d2019c0b486af0a4a106c3a192592c8d019e5308a4d0cf63f440338b2306e242f4aeb91451b42273c40785b522050ba635686a912da2984526867b1482124c35f8ce30e02142c8ef8a231262128c771925914b20ba4aee85331646365416b42e98a7212e4388892313ce0ba450849318a6e248c6ca8d51068112463278649071506061618ce30c5a079438089b7097a24c48ef818102c61fa4a4f90bd0d2e25847e841818c5a12f40f282c30e02338c4db893124a614e48ef850b1ad6124432584a31dc63674357800d24b2345c6978d0919ba349c33d86bf0972305c0568c9f03024cbc0544d9da4f214940ae81c51fa647fa6b5c2c319c618b40f28701136e12f449885371b2a47fa498c6650d2635ac4b68931030b06146ca85329263199436589309ad7193c1c549318d521ab44b68099015202946ca959b0046008429b95191dc6194c88394da8c5b12f416187010c5a297c1a78923142118b637884bd058607942a889451b5e1fa429844bd85860a04498862d097a206e1a489e7069626d4b6086ad0e2118b631682c30502338c0f29361153518b616181e50c5a338c8ef81791036353400686af2bae05e41d1806690370d3440d462d85861ab4354828119c607949b091df1b862504495862d1a9b0d340564931898a1bc4161828119c6079439ac5510e690b0e16196b912612e465ba908692631bc41618223090a24c40f288891246298a498c0451b81131652f81791ad512f60bc8a1086a30e8c0e542c3972244a45b88179058605cc24b954b232617742f58d51291224c4b1a42c383ca2e44a618889098a12f4b1a8d4d06a219a46dc869b058535366cf852b03ca546c7e981cb074646345314961801a3692477c1ed12c223ba5c8cdcd0de12bc61118b2295372e4471e4a8b81d60212531cb2319e60d6c40dcc911b6e328a39bcdb503910ebe13482f303d10b0e6e596e10516513c32a4085a6c20294042823e83cb079435786ad2812487c671805900d64e4c353869b092e44a41c582c324310e2e32888ef2c110b0e90d830305162dc20f2c1e50716487c6718059272654541ce9409036a06ec1b888ed092e08fc16185e726bd0e2ea04838b001629741a68c9e8717487c671805903ca06d41c58697092e08fcb5c8cef2c690e2e0f2921f19c64e4ca8a81b503760dc4161c223047e4f34b5c85dd0bc610bc26484c50de253244d494e702de1ff45318cf683cb545490f80e300da079416185bd10350b0e90f805912060b0c90f80e303ca556cb3f8ce301a601aca04822311460654a1286232e7e)) (q (ReplayFast.packedGroup 6 0x1442a84bf1a91250f25f7c14f1af52fb67b880a497c3363c0c18d6c97b735240c38d8e9583192432182812b5e1ad253fc05f00b2123a53acbd70da5253e733818d1c392516a1a82068df7009409246a794ea29fa0bacac102e919062688550841330dc1458d51224a08222e9cd49031a35b22e1cf87063e3db2204cbdb1da50b060aa82c11f150b662c0842b263905d62e98ae482e304044b2411b8c82170a033cbe11af2019a066c17102ea00aa033c6a7019a019c08d86fb17c2019c066840905b11a9e37d80cd17c2019c16c840928662c6a204cb630d4e4d844a742d9819a1bec09d80df0df65604033c0cd0df604ec0338b1a84a735bc6ad884080cf2f840338b6326c1019e7e986fb17c2102434480cd00ce094c35882d90cca25125f5c4cf00752f865f58be1019a1bec5c485dd100e24425f5c0cd28062f865f0804717d92f8637d80cd17d6488c09d922528122f842a895731b8d2fae5f5882517db082c4b549458aa225125f5c0cd0f8d2f96a8d8b1a97c315440c54bdb83063d3258dce41031a3b4a4a7d60f0d9d1c7638e9018814350b4050429b853640047f382a11d21021603480848e3b403c74890090e3a3d3a49cc6890a52140a288c0eb2b3504fe09f8510881304ec37d438b9c46061c77d413b8d12509c5ab813a85ef30b4b9a8938827f125409d40cd8df604fc84c85dd019a330209fc6fb093a033409f82f707161bc42a786c90d122e3404c80ef28125d440ec438b8df60bdc854813f071620941058d5112210e2e17b813f019a1bec378854f0d922f6c04c42f782f205cc37d84090d961b2434489050df612741c5936d05ee52fc9f189108fe32c6c05e4409819a1bc20f3c40f08123e9209fc6fb027e03a44a7413f9fa61bec4828c2d0d121fc434f936d04162f8485481c50bba3654b7b813f03cd231e1af88c697c31bec48287f1185a1a2434f936d019a05cc10582f7297e1bc436593e32ded1fc637d8905185a1a2424e850309fe04fc5f090a90bba17ac2f1842f08623654b7b8c0d005601b410594bf03ba1fc41dd958e97c31bec06686f102f212743448503027e241461686cb0d925bdc9b0936d03cf03ac0f34bdf8056238c63d489d97a6227423441b98ada06e2147c6410c8a140a050c25b01420a3a5edc689171913b62768de097af181cab444f189ea13c25e8d25d0fc52ed60c38e3c8dd315b47be441197b6360c0a78eb6876f0edc5da907f08124162206c40d1f72101c7d1440d881610147d243b788161032050d2ef223e0af2003c3b70e16522400386e9082202840154bc188a21134745440d880a10348314bb5880e103c82e4b1b953615b471c818d1d9521364268b1a86370c6c7824bb1976a3b0a5c8ccfd08f234d25c6d45b02564cb4a2a95de96e7027c5b947eb86f21faa11ac2351ad12d9e7a181831d9125ae1af896a819b1bec06681bf8dde534485581bf093a2d5c6564b19892a5af4b0940cd8dde0332288d4272866140a0dcc40b0a2104ee0958129265a04ea066c6fb16322d9c06681bf2cfa2c642a840cd963206e45b3947d0df61a340668b8d073a127484c817312f2142420a869f0d5236148714b8d8d1a072c03f8dc6819b1a3429484dd02e625e428484150d3e1aa40668d8507e52d9eb4a86fa96331bec24a8b57108219a409f9427170635bc31096311ab6361248dc91b1631231e5b3966683731bbc46381b9036a1bec5ab9694918f1bbc4634911869a2442463c6fb118e06c496148c7918e1bea5c1cd6f22362102463cb570aa259f237dcb83118e137400a827f27424a741af8bdf171a30045e88c0f0df645245fa4b8386be231c26e86ef12d52dce12f8607186e35442f644d9892e13625b3cbe525d12d8e0358c6a96a705648394b0f82d21492481c48516463f02463c8c712060d7c1b38c149207231c00a8b0f06be240c1b38c02920705e4b6f836717de240c5fb4b0f86be231c4b5c34d06ce2f821e8c3d118b9243e2a28d5e9207150c46a48c7918e044a412c05910492356487915691a305640a2429988f60a62463c8d112d60d7c463820a91a325ac468817906be235449148d1961e0d7c4688bed0a862d4c926890316c62ff25a9cb5317e92d8e1b892b6961f15543078bdd101e20443d886f906be2c3c58b85730aea14345f2924d17cd2c3e0bc85390a864ca4aee8b0f17ca46ca4b5c96b06be0d345eb4b5b9766547258ec37f183525ae1af896b163a0d345f14b1d8c0e2c449f08b1c962314e44414299853215d24b5c35f162249344b58b1d2e0e2f8a58ec555163a143495b857306f21edc5c18bde963b2ff45f38b178aaa2c5c5ee4b1186be2d6c58e8bd506962c425adcdcd12d52c765a98c13163a18b45f84b538aa6455c40886f90aea433c5f28bec96472c8c65d847b19e12c8e23c9316960711e468e4b018b6a50a2578c4750ce92a2e23a96d694c7192c85e47d38d7e187412b87d292d714fc2a18be692c32ecc4854931a9f24142490c3d3169923ee1658b6691df05e4aee48bb8706481489191f2911f0d8c5ad420b82f223b447d411b8416505408d488986962d4a443c57d160517060bb881a87cf188c1f385c129cd21969b08b7a903724840ea45c38c96136a10ec21d0b86563a1dcc3b918bd056e0ad90728fd70e0c45d47a38b6a26a23c9c625043e16ca368c3790f62) (q (ReplayFast.packedGroup 6 0x94a30fc60f0c2a34e230bc5fd0dad17be36b91af0cf629422f4c34f1419179e36b85e18c6a5a7a2edd5710f3d17560a48147003e01a406545d380021b846c342499fa60922217c023005210bc0ea40bb81762dea04ec63d01390336a0d80cc8b270d9cad442498492068a09fc6470c9a04fc35d45858002058494186a48b070004458925e8b03388c78684371e1112d625a95448aff45b440f452186fa4312248d4a1025604a4a3e8069003e129485e80cb0a0d068673f8fc48177068454d40a98152565403580ba890f10acafc448386f227ca240d5ed220d10ee8a286df0bdd108e39a8a50880f0ec44a0431580ce0c521fcc00105da504c459419996de06621f9c5bd25865344b5743cba29a57420d0c1a9129d02ee7e980a701520af401080ba833b0f2c0ce81a1035239c20cec3cb1e92067474143cb9f3e2a4479f426ba5ba09aa032c42b21ae0bcc0324393a28645c433e8a0086f7191c30b431586ce56b2143c2872b290b0e1a78a0a84eb3f4c2838249828e57840a4423b8c3a22ea119c55d16c908761bd92d8813710e404d421bad4a22aa102c9110ba900ce309803283f3155c8bd41238c4a087206ed4070c3d0356176894681730a3c1c940b7a83618e204fc6691449027633f87aa813703742404051880234da019c375224d002603b89a1069e263a000c0330012016490f80008067002411d804b008e00cc02840098002190c5fa40018012026ca49809b013e194406a809123da09b42bf8585267600246d786a90002012402580450139000604d809f0ca2035404891ed04da00240008163049223142bf8585267602dc6d786a90b02160c8d580b926d22dfc29083f3032246f404e40d58136176c05b8883001200040b19353024607e400f8c0a816f0024000809f0136132432894330122086c8f64001813e026c0048daf0d5200cc38487d90ca20c5400083c10afe20244f4409f80121ab46d7409b801236bc3569496801300cc0048b93287e0354102809b016e027a102c65100de2fba05bc0d5287e00245c98bfd0a7216d4019857f040a521405b81eb046503560048b930ca2441ca3587d90b6a00cc2f485db084611cc2418447051a2a1c00083c10afe16044f489eb13c627b44d3865f1f9e2f1c2c9860d04ea1c9205bca592e22297a004c009287e02dca43951b1b5e1aac06a42339bb600041e08033144626d46a582791a910816a1e9485108503566ed80010afe301205bc009290e00cc00083c10afe36bc3558809290a296204fc2c328ba0fe2027ca65069e284a004c033000252f4211809f040a36bc3558da71ada013c6d48dad080e02dc3a38d330e9235246cc8d611ac608cc06a8008816f00046d38407006651bc6bd80b71a6e368a102c2050d5636b46d38d6d00661dfa102c5db171210ea04fd1ab084600cc32485e90ca2176c321843b013e0d1436786ab12e608141e5443b950e1542211d485150e00cc1fcc0010afe598c520420580020f042ed8585049608121e5c5e90ca2176c876828d0ba907e66ed85e90ca243fc1a2847e81c3283c1a78a5480a322f441f404f80020f045b0403380660144a8a8051006619442bf8585009e1ab4a0481f9012203846e58944809f0144019940900a200cc32485e10b0216142c181f9009e1abca10897b2746487c37280e316fa2dfc1f98984809f00cc32486510afe1604321804f0d6507e602881ed80ce074a070c051272600ca028c03300020f0432485e10c9e19442ed85810b0a160c070841f03da01441fc8bdb0502040405c851b03f21ab435494930122346c102805d00d600ac3fb848683f300cc0f6805117b6530c6a2405183da00cc07080512a3607e2028c4c900a10cbe37f874b079507b607085d32a362f82070c0e10066179c0f68bdb0502530c8c941ed81c2192432786510c862fc4b0440e1884600cc32485e10c9e19442c085850b06190c38b806703da24d428e85d317c2441c4d587472842038443087ae83db1c5c21180330b02160c321973f03da1ab4248804700920cba0f6cdab006610ec38b81130bc248fc0f6855512051c5e01986490c9e16042c187170a3a174c5f087470a120fcc5bf80e126c11c5e2e980330b02160cb9f84230e2e1ab4a1f874715f651b419747178066178491f871703d9108e01985e70d5e108c354874d02c62b049c185249583192432786510c86488c56096088e9b174c5f0808117d91c5e21d8acf1c310fe6a199450809f02441268b3a806700cc3218bf680670fe4a1f80b900662e4c027809b084201ac247404f8c92193ca428b7f1d6a13fc0899559117a33ac38b8d6080670fe4a1f80b90b02161432194872b5e129c6d394211ac630043a68db10066011c24892de8067000420386490c9e140c0278033016e22f23a6cc010b020fe4a1f90fb066215fc3a64c0187f2000460094871bb615fca428c03180b365c6a48b5f1b59300e2ed86ab17122dc2600c3f90c9217842f3864f287e02e4a1e874700be012c49a88bd08e2253456e948497df09345f74bfd8ca215fc2c2809f2ec250ec5f7c09121fd00ce000803317de4c321fcc64307f22fde0e9882509212fd624881d287f3179c327852f07f2174a259c5550ab224a21fcd43f150e192432785810b0601443a3850309660fe47e98b7e89672a1c00083c119d1047e259811e80a3) (ReplayFast.packedGroup 6 0x1d9403a90192002403c20d84e9201253143bd877d0f661ccc08f81330fc60154811403f80723d3c009901f02ce01f4790811d007e1384274900f009610543b287271656034c0788015203215ac2a990230e72132412e403f815600e4009901f032a00fc20f841b082a1c7201fc07d1e4200e47a780fd0026407c0b3811d032a00fc03a87272a2a034c725901908a24d2c9a0871920461cb409a87e3029a015676d8ff70e123d5a01fc03900fa3c847a780fd032a012c02c900f08aa00fc39781531e763fda01fc71b0f0e53349db846b01f6392a01cc013203e059c03e8f21023a06cc74880392032114401f8edb298654cc811933f094e10e42b59009002a1014270851901360f24725900f00964a6a01fc1b31d2200e480c845101b206d48008013203e059c03e8f21023a06540a580f907fe403c02584150eca1c9c72594cd0e321c8c3968135026613847fb8ce316c6129ca6e4039836a40040d98e910026407c0b3807d1e420474078841f1b0201d47f382bd054208da009c07d1e42065427280391e9e06cc748803f02be3b6c3f180130e5e406438d805516ba392a02ac195299a11246a7403fa746209401c8f4f00fa3c84272814f007e047405a805503b24a6ca9981f501a6392c2539019005a06e201cc07d1e4213940ca8139203201f479080fd00721cac39080f11e7607d47fb88511db504e6272856d07c1015602a81b500fa3c84272814f032a02d411687bd02721ccc3c681f5272a1452116c0b52a6601f43df8fd9047208b48138fe700920b4c80c856d16ae005205ac1b5200206cc748807d1e421394285811d1db603e4009901901e202d403a8d81112a3f9c15e82a1115d0ed6aee84de82a701f4790814d032a04d42749024823f06542b3900f089a409208ed4351f0903ee80c9453201102d676d83fb083e1064209901f20125c648078153076a115427183df0f0a1c8408e811f05f2019a03ec15903a6076405a8edb03623d3c07d902501d203c412e807d2031000e0ac8002836f0a2c61b8d5119f502d605a8ff70fde233a05ac0b52942509c1828808816b03fc468407d832a06dc74880d900fa114420180b4887310e433b4b6d804e524233bd4d91c9513ce33b84f30c912d76038944c853b0a7474b903d089e40e214ec29d1d26113474a429d88a20a7243ec87d1cdd2d1612b82cd03e12cb65028a7314aa28ec4668a6a89bf137c29845a38c32084c2d1431f9e5e40f418f8ff095af178c91f45118d76478a143c2870a212b1628d876b8d1219a44d286398d76166631c92752bd902ce05986670b3250a4af6830b0ed529a635d814893ab19343779700887b0f04a6b843d084a119e2388a6908cd24561ce8067122a044a4e9c9d50fa234344e18a4106ce342a3e8c9d3190a1f4456b80151482288603382ed27ed1f4652081950daa1f444e98c8506be0d8c5fd95f516b9276622d879b25ed1f463e88a4106be2fea3e8c7d113ab2d741b18a409287274c8c58c848fa3274c6428c3905da4994686958b15ae4b740b5866b1286540468386890fa1274e1a68a4093a31a243ec49158d1a24524e6c5f10cf216dc38993a716d9271e24e8cef215127061a68b2c9233156c8e4490f921e271c66d490f9232243c4e0820b18cd243e510890f06c62d12487c1d3121e14e45628cd10daa288466b882916460d9c66c8607069a319c12f835f17d24a9c3a583a8921f2884487866506c65a5c5a2490f958a33442ae8a21121e3f224e4c1b525b9271e1918cd906ce28824e2c6ef2781270e37794028bdb4aa42f680d093830d3451049a58d1219a424a864881bb03744e1481f83a608ca06ec0dd138a2d644ec837913aa207c1d18bcd20962d6c7cf40dd938a2d644ec8379139e03741a589a5101e1ec44ea85550ab227344e4887513a6271c5d283490b6a16dc4e0870513a12d665ac93c9139d2d665ac89c496cb4e247314b598dde0d3c4eb49219b662c14490847516b20b2c5dc4a9185de2a425b0c3051583130c48847d38ca6130c88345bb8b762b0213dc27b0fa52d560c995b096a7203497d4ac18fd62b0259dc06b24f52bee0cc928903392bbea1284690c465cfa560cb9706e62eaa548c1f701212a1e33385bf0c0a45aa2f6c08b0bd90f4e1e98d59124128965f28408930b0d944c3467f8d0a5c021a8c67f06a125eeae1842e92e7109c3c893d089e3039c92a4001800213c2288c0010a2125b60008bea929f00045a9415b8002056a01dc00100751a9600086a4928f00045aa430780020c1a4a2c0011afd24d60009734877700041dd41178002045a488c0012825240e0009684855b000415648c5800258e2460c0011b9114160008504917b000469148bb80023252458c00115dd22ae000896c824f000409340638002018a44cc001257120fe00096648fd300043f4446f800211ba404c00111311fde00088c08fb300049b6431780020c5a3d7c0012e391eae000971e8f3f0004b76477f8002544a3a6c001231d1d2e00095d4861b00041864749800222c23a3c0012885118600084608e4b0004a51410f8002043a38bc00129750c2e000830a8e130004a7546ff8002527a372c00128451b3e00090488d7700047ef46b380024d7a32ac001212519460009218820b0004082464f80023d922f6c0010bd9192600086548c8717ccb6c4639a5be)))) (q (q (ReplayFast.packedGroup 6 0x26ea180c68b06010fee47d8bbe87c30b3c06e42f5a0260bd480a43df8ada15bc81043c39b163df217ac56920210a3e896846684fb0d8c06e41e5a78e06120e1c067140506160c281c309ba4c1465941c3830a13741a78aea830b06141a781c2830b070c313831300160a3c13e827f030a0dc4370866705ea184c12c82cf069a0f0c17583c914d62954ac881e50d06083c194956087930b3c16996011bfd0f0e1e181c285eb06141cf828f0626070c31383c900ce0bd489d8705257a1714896842b1bb90f260c2839f01b90a3e0e1828f07870d34502428f8786189cb9183710d0a526c18981c30d821374175834d009e29244eb8a550af617c432f82a3092609641678683051e29aa1e1c6272e460dc4342949b03860d344eb8a0514ca096416785f1114a29ac0f8876f12d21f021a0c66b11e2192218bca7f17a50c4e31381bf23390bd61a58b0885430fbc94841c38d0a09f40c2839f06e2137431381c300ce19ac17a848b07ca0c4c30982cf06ce0c5c3bb83b308fe0ca489d82a1195216d412385b32a8a0fac63787a7191a10ac2e08222862f0b3c30987b12db631ba189c4dd06250bd60e18067030a0e7c1b884dd05ea0c4e1b38ba885eb0d9c61282a319520b4c2da870508fd0b4e34082cf2362168c89c85cf0975070e26e81c314310a8ea9c878911590a8634292fd00161ada147c1f10e0d070e26e83130d0a0b4c0e181d781e61b3a0e1c2d304fa0a3c2f98685030a0e7c1b884dd01ba070c5069365100220143d887790541070e33591490d0a1aa4356860b0546070c013801f020a075a151c65b0e861c141b28b308387452435492fd0916182c35682cf0c2619ac2f98685073e0dc4313969f229e20042db875b0f625864239826710c202ac0e180c305462f7c478889303f60242169c27d0be61a140c2839f06e213740058299141a4d9440088050f621de406e82a18cd60b3ca8485b509521ada14cc0f30ca10a3e26e8539273a223213ed149037e0052134c26903d109ee23880450ed109764a48239846e25ac50c423792d60d841a789dc845b1844213847708b507d62b2861b016227620ddc5f50c260b3c14c41b98a020a3c24a96bf251506beb5487b102a7586406e414f870a309a09cc47b105100de3a38036816f02dc09c4033816e00ccb608340816f02dc00a815313ce086c0a741538066500cb2c414f816e01d45268033029e482c5308563233e27f20a7c0b7002a00cc0a7968b25e649041d4414f8066500cb2d414d85b6003a05bc665006612743449303016d04e6019813882971994b1b88bd2cd20cec4ea413994220d2ca0189b4816f26d41a0835d0e92279a019c6ef14c200cc00a80b701ba2974421820b1422288c0a689fc816f00cc00a8843122e04e45198a5d0dde298405b8a5b0cf21854508866506f2451440787c5069626d4303969704b614e46e689d3139a29645118b751a8104e6019801510860334508834b136a181c17b40cd818e0e6428b941b019a0fa446c40b78c4a00cc00a868f1086245c6e68a110cca048c4e8834b136a181c12d92ed098a10c46068a8726f900ce3778a61013629741c28a230c1e052c52685630dbe203c408879b0f621cf409c8033142202dc0a789fd255e04c40b581af0156054c52d868708be189425c89b5146640c43004153806628440a782650dde298404d814b149a158c52e860f070a1b7c407879b0f6204e4511870d2d521d2c4da860327b229620a7c09b0dde298452e860f070a052c52686df101a1d840a789e7064a27f20a7ca5d144617d404d86ef14c2183c1c2814b149a1b7c40787b1139e564c2da973d146600cc50880b7230e210c0a786870c46563ca7386510e9222ec5a28753062e129413e89b4829f297451185f501361bbc530860f070a052c52686df101e1ec4ac985b50eaa158c33d8a5b148615f4301870526e226d40f5827a8067026c3778a6114ba183c1c2814b149a1b7c40787b10eb6288c2fa834b136a0d244f3814f139e5cf4ac98033146616d410787050e6a290a0a7c6ef14c2052c526809b14ba183c1c286df069626d430393e10692279c2b1880f0f361ec409c825b098a5aa43ac87fc82971994511809b0dde29841c28a5d13a202dc1a589b50c0e4f844e9814b13fa55b440787c5029a273c12d84c50eb2296c4e68a58829b55b440787b120e25cf40b590ab1465052e37580b794ba288c2fa809b0dde29841c28843142203cc17a82f313ce27f41ae867d2ada26d4407880d0c0e229c3cd87b10ec247e405b96a908be28cc52d85652ba2167c19640b794c227f4ab6880d0ec2203c3d8835d136a097c4e783a92e7a0bfc51980b714b504e652e85e3085628cc5118b750bea574419686750b6a0f64a738a5a826b35cc2814133a5824c8c08fc68d0d75047694e9245163103ee28884f9236903e628d800a816b1bbc56b92ec813702d455180f914f603ec12f8ae51332219c303809b124656644e98ac703d6270c574956d101e1f142c8835f1532254c57140fb956a0d344cc40f986c6266206cc39b2e4502d657383671331026e2a7909e80fb4af4382841d0d524f5a03ac0151331015691d800e807f016402f848f078500e6170800f9f0a074c7c2800f2049004e03380dc801f01f4790811d032a004c80f816700723d3c07e803f1d220114071800f0376) (ReplayFast.packedGroup 6 0x10be00b89c687ff005c48a43e5802e25ea1e6c017085d0f2600b8b2685ef005c17b439f802e2f7a1c3c0171035082e00b820a86df005c68a436b802e245a1adc017120d0cf600b89aa80e7005c0394191802e0642190c01716190c7e00b883081ab005c06a431b802e33ba18bc0171279084600b821085bb005c19e42cd802e248a163c01712390a4e00b88f484c7005c48041d5802e23fa0e8c01711e5073e00b88f08287005c94d405f802e23b202ec01711c9016e00b88e280b3005c46f404b802e1262024c01703a900ae00b802a808f011c6ae85c2808f0c6c78340458cd622f201fc01722de4bf41f782bb043e1aa427f84a111b1007626e86ef030a007201cc6510aa100761b3834d18fd006e1a68363165d00667c086e91ef5005e02d80170dde005c02d8045009629fc234803f0072006442e806713065b0447b835711090066482803f0072044c00b89050032154c0e8800b0285006600b83e500b6241453f803f00720164024805d10c6255403393a108f25b0416e88af079a222c1668fe2802f00fc4828017008a012c53f846912b612cc4828045009629fc2348929104a21c200bc045009629fc2348047127e00fc022804b14fe11a400e801b002e0064484805f120a12cc1318905039d098e022804b14fe11a402486a90d2616c441282631265017e022804b14fe11a4482803f0072044c2598913210d011e53f804b008a05bc02389810072241401f811306b6017a023c05b120a29fc01f8039009601142af861b22ae203c3cd82930226011c7588dcd0e01011e022804b008e29fc43e84e727d2247a149c55f00bf241453f803f0072012c0248047022611e40a1906b0d5a1aa434983dd063e16c4473405b920a00fc01c8113062e016c02f8045009629fc2348905052624a423c88251b250a4e022804b14fe11a401c890507ca019c335800b0526154c46d893309ba32c434288f7070e0f244544293920a002c0e7c045009629fc234882509bd050e53f804b008a011c23c81cf10f9017e02d8045009629fc234803f0526217202dc317120a00fc01c805b00b2017402f814300ce2164431887310ee1974163811882870d6c022804b14fe11a40a1832111b50d6e022804b14fe11a4482803f0966256c2a9893e82870c5c022804b14fe11a44828039064224a449f893b0d0615140a1865906de0d6c497888512a623da190ca7f00960114378816e862f01140258a7f08d224144aa893702de0c5c2a986f103a301140258a7f08d224dc023887d007e21bc482804907ca07444ba88eb1fde0c841099213073e22da18bc03f10de241400a42c7807e124a0e8c955058e24da01fc3170096011c01f8501032a016c02c805f03a212341ff836b091211c44a644898ac2155c49643ff80b2017c246805b032a07440258047007e140426f436b832a138a01fc317032a011c02288790a0e241400c801702fe016c02f8525007e0f9407c836b12ea255445b83ff126d00fe02f80590912011c0228017014a065400c803f1ae6324c25d84d71249138e38f893f0ac2256a237c46f220d137e02580471f6a3c4c7e2887123d112ce01c84b30225135e2ae8565125912ee54d8038892700e42a6885a8227044c04d4471832a012c02286f3008e0a4c46d93fd1251119e30786a2889f17c464e4439a1c21b5a1b5c39b06d50ffe058804b008a25621b5c72906d61d321c3c8db11520e1c47b43cd91c222bc109895085270f94025829310d61d7c431855307ba41ac23c886e858f0f744ba42938ab622020e7c87f20d5014e1ff900c8073016c02c81d900a6214c01c9403109e00e441581cf00a6214c02d80590096017402f86ef10ae55b440688130ec21de41e6882306560a4c90b929110960bfc41082c7059256341a48817073220ba163c843058e014c42980390c0e0124022805f25e25acca26862b106e24aa149c60700b2017414383a305c24582143c25b051a0a4c15b8286879b0b1c01c805310a6016c00c87112e1e0492163c0391056014c429805b0096012402e8335079a5b0434a88570d56213c42187050b6255b4423884b101e16dc3d893cb106500e6415803910ae19f440e81cf06e2213cab682d10bee0d744098713104e1de42da834b01e612a4335805310a6016c00c801b00ba1c440488125040e4b6c30184d10b2900e602988530d0a1bbc01c884e839f016c02c81d9039e006400b8045008e55e459e8816839f073c0c08816839f0114023819510f2068c427819500b60164022804700ba017c0e782c7104620ac19a832b2b6d0b1e02c819500b6073c025804500ba017c95391152ad22074171951f091e36fc5de405380a60b1c40b805900b6073c3618045008e1bc406d42c7904a011402381c5069e05e44174053909e016c02c81d9058e0374167844f00b2017402d81d9058e0b84022804708720e74029443980b601640ec8045008e36246e28816858f01240228629058e006400b8045008e10e40bf8507102d00e600c8017008a011c01c88210afe1b9c0bf8d75102d113e1a7882e8073016402e8297059e00e221cc045008e359220ed19524ea047c1d2441b8bfe5bec9b2432d921a1f9419644198d1a146c33486510c722d5a20ac6112db910169d292c909ae13fc339870a88071a046184391821a0e440bf43ff9d1e113c80a42cb8596)) (q (ReplayFast.packedGroup 6 0x200c3d886f90af2142c85580ad12f21f345d2810724ea16d404f441b8d0a1b0c20d855b18ea0d8424e841909262f5220dc5410bfe2acc55d8aaf08322ac4b3a841b10020d941e08ab70f6229dcb8189ca887b1a1421e8b49090a526c9f9443d8d0a11143148367142e0d9c1b285410bfe1b0c23d85750ff61eec3dc87910dee59d411c843d03ae283a21ecc83087a321c598849f2b8111161b38a1718b61b0c2388a0b03ca01e42ab85410c5211ec3fd847f088a284a238cc5b0d861a1450b883d141a1944079825c888b10ac3d6442988ea1fb486f8570837f153c047405d974e11140098471037e2eac5d08429173e1a24222866b085e11dc3ec8b8f02ee0bbc33e914510221be45cc847b0af2433c285805d173511de0df87eb175511c62148b9f0d12111429c849d2132037418d806688532e8422281bf17560374033842917522e9c5ee880f0f6211dc29c853f270a2e7457e939d08e111de0df8bab17422e9c5ee88110df210a45d485550aea15cc23c850d173649345ce447185a217dc20a8b9a888b06fc1d38bab1512207c5d041bf974e06fcb978d42837f06fc00a8a89037e2e7c2228685174e0e8487a8b9b1742158423c904b238e3e7a0dfc68508e22e6c87a9245037e0e82238cba108ee11c45ce8ba70d0a11e406e853f2e5e2ea461d88030df224645448067226e0a4a244c49d2cd21bbc112447788e22e745d385bd0e8a2e842458ba908f217cc61d836510022bf43d8890d193a16d45d18705047111c62248ba7088a1a1407c841916ae2e6406e847700ce1e6414981b1090a3e62222c3710e8a350a214c36701b9103e1b8874483073cfc0c18ec484cf043c4b2405b8c4e016c1a082670852127c1f4973686a71ec43c885f5088618cc04982c925e10bfe7c58f890ada3e3a16cc5b9245109662f286e3222907c61c081f083e7332c12c8baf059e07cc66782d9168617dc1c1860f13a60d4c407875b0f6247cc3d08415041e16d465c87350912332216cc1f3199e332c30784bb081e3194b798ccd04be181c0f98ccf04b22ebc66582cf101e1ec417f8cc72a761d4466489d3082a0b6465c42ff901a1d842078c6512a62f9c12c8baf03e6333c61482ff19921a1c543425988e2332c22282590bee2d0c0f98ccf185255b440886f90995111666581f3088a333a12cc35310221be412c84cb16860d8c50f44cb83e6333c4e984cb0aaa15742ac890f1586033465c44cbade633343038ccb110614e42658cb908f215d2265c2650e9509660f98ccf2de633346658c6504b20d2cb6c8b430c0e096c4e984790e9632e21a9cccb03e60d4c66744bba7b630a2259c2ed094319ac4e841f383e60c8c66641f393a612cc56181f31986155c3618a1f03a615442a28fc883e7274c0f98ac309423334259c34f09ba3192250d72f199507ce66581f31972121423c855b12fe3ef20f9c4e108924f1c2a881f289331274249c31b15b5122610e8c2888e3103c63244458fb642841a9d56d185109662da82591992332c2db8cc706962d0c382835284b3332c12c834f199909662228cc70be215ec34385b506f209645d786250b5e30a4107867d280e20343b091f906962f9c2628b4284b31a1c1bc8259059e30a4a03880f03e21b443118cb8888b1a1c2da8667088a3334301916a888b1a1c1b28a8716850d4e5f38353143d103e1a68a1e88170f64a6b87a30fc108062e3820126e10cae205840f20d90a1e2f285df01ce195203cc98d00f226841c889a3050e5d2c2384287850e26741c889a30656264c2ac809a86570e444d18875132e155404d428780f2268423887f921420e444d1974722e101e61c882871346026c06e807913261564ba29183101e1ec430e899f059e1282173c3a9265501e61c889a3050e037430e82e72e8a1b7440787b1133e264403c975485cf026c1c889a30aaa265c43a83911346267414380dd088a262cba29171101a1d8417f898c850f0a1c222898b0692263a143c09b0722268c2448987131a074cba3828725b642c429c899f2ada203c3c882e70bc618ac4c9855908f20cac242892b0d56272c1e0889f13210cae30382ad090a412a173c489130e2634222898b05ce0cac1c889a32e8e267cab6880d0ec22cdc107880f0f62183c04d82650926181cb5842879336267c222898b0cc212244c3898d06560e444d1974705ce181c2f8956d101e20343e28761166e083c24c828703d616342da85b7133a1894ac744998912261c4c6844513160b9c195839113465d1cab6880d0ec22cdc107880f0f6217c404d860f0c0e099495984990c9a264caaf8479193a2672222c09b0722268c4cf860f088a0374167898d2ada203c3d884a1adb62642222c3911346267c4c6956d088a203a24cc3911346183c315957b0927264416496da888b1e443e28489130e096c9c285390c0e5c3c3a589950eb226444c9899b084e1112244c09b0722268c4c8899f0c1e0b44b6d87db214255b44c644718996261436180091322254c4cd88690135023eaa593cd2326125c324808f002d0e4623889a106ca36f4004898712a64a9c1cd899b01ba17e44cf8391091211c46de89a106ca261c00492a7133e026c33592dd0ba630ec24b89948913267c13f809a88e3267cb97809a872320043d880792c31052e377814a802f005c1c84341802e0d02066c0170199) (q (ReplayFast.packedGroup 6 0x11ec03c834b04162822066c0c70c1e0e140668775214210ea066c0c7019a08741b28a54843b0d941c2860f0dbe08741a5835d10221cf42b180cd032a1b544f78a1901e64abc0b58520843b137c066c21d01c216d406692590d860e140ca80c705a2183c2298b0705be0ecc40783290f624b6c38896db0a72134495b81f2843b1b0c1c282d10c1e114c583880f06ba1ec4b6d89de819b0654168826d0daa033406e81f185b60ea424f40cd86960d7406680f30d860e140ca80c701c216d4168826d0c1e1b540f8945926660e4c0b588110e7a114c2ae84050a4228042db89fe83e31894ac7910909520242066c385018e03842da860f13ca27a433d85630dbe16dc40689eb0ec21ea434380cd01ba189494a89db2b1e0f64098820f09de18f48d440cd870a183c06389e50dbe203c2fb82d104ae13e40f8862313c1031e36a82d101c216d40638079070a03342db917110261de41b2821d0cf21a2433280b707660d7419486b72456142c28d88ab15721c4429c92db13d1087653286670952138a066c2a701c216d422580e10b6a033497e80c700f20e14168860f016e2c1c40787b12db6289a066c34b054e0332063c2a701c216d406392fd06960336505835d09662782063c0c70696122c1ae84b313d5031e066880f0f621f3c1a580e10b6e183c8d984730eb60a9c238835d043a0374063836b1415031e063846912160f642d2820f1072284c4ee840b01e62022238c0cd101e1ec41a5867901c216dc2be859d08e2183c8d98473054e16d42fb89f70996037485384250696201c4f944cb818e27cc4ff890b12ba20e2238c60f019a203c3d891b308e60a9c1bf838301ba575c4fb40cd854e55b426580dd08e20de44fb80cd13e5112e1b2844a88e345c430786dd09960374ab682a709c211c44fe44cb8c1e03842da82a7070655b41c992fd13ed112e51d92fd14d50a9e26580dd09d20e0c13682db0c1e1afc05b82a7101e55b426f42a784ae17dc168875b0f620a9c8d9844b08a2376489744f9a542448c96844e98bee0b442ac841522964bd2265c4cb00f24a8440787b105a217dc20a9191016e0d9451544e38d12335226fc3651409132e1b584cb069627ca265c5f705a2183c9ed880f0f6210541a58a1081c317dc168858706961f6c850956d01c2132c950807909be0dac4f944dfa2ae27ea265c5f705a2161c3ed90a12ada0d2c26584d786e20e1403c818113e5132e07085f705a2161c3ed90a12ada1c4c95a91710cf60d9422984718aba10f403c89f7063e2802229c0b714bd03862fb82d10b0e11c43ed90a101ba0e0cb2687f5041e1d5c3078257054e4bd435f863b0b9a114cab680e1072511c63ed90a101ba593433d843c81c345bc4fb40b581c211c452b8a0f0dde294c2658629069602d44d944cb81ba053616789c3029912ee252802a88e311c4529422d845a111225cc1d31a1d0966b60860704b20b7224fc07903a6366a06ad18701a911de23892a708ee0e6416f8a4c892705f4015447788e24b7495386d5275911c6070860f149a11143d8822d08e2037223ac9e5087a203c1b08a55045a03743d8860f08e30b3cb6d890e888b203c21ed56d13f508b648787b10c1e11ec8d989b30c0e096c11686250e9628c42ac8687097108b64d986070f624f2c2da847b0bea1e6c3c8829705be06543078a51193a293c3369429225a1e745188559084e08b42dc85d085bf1b5422282df101e1ec448785f508f6586406e8405880a10f2222c0790aba1b543789180887b295c30780790aba17bc40787b1088a26cc3038b11087911168d9847b121d101652b82df101e1ec403c855d0c1e074c1198665080a26ccb4b8539087b04e448744058c4a457416885b51f020ac4ac742df80f2157430786168473150423d87b70ae906e65298479037201e42ad93f28373294c342827f0dde29541a78361141e279412c82de818b12540dc9427080900fe01f80c5087a30942228239192e32cc23d84710a1a32343428669293629a455e81311e265c9c79744719966002c23d8c97184a4a9483e8c7f176606140a38f33157908e611c84852c3a10f401f80c5088a08e462193f2847310f401f961d157a031434686290dda0dc4222823908f642ac860816b0a7215d43db85510e76473c5ab4239807e08e49274445887a00fc0628445192e587455e855b18fe4304855868d0c5215445ab86690d7605049288961120511162ab8553157a079463f443d8dde493a20ec2d11ef9106e85590c10d921b2c46241bf8cde06fa11cc6ef1965075e4ee8a0f03ae2832062d24f007e016e3778ca0807f08e42228c912c3a327c01f8c7706ca2cd402d8943158a2d5a02dc5ff2cea151c657880119361e443d88667113e57441e08b00807f493c11c84451922016c3468c9f0c521bb460e961d0d8600fc245860d0d0203144e9967510021f3c24e8c1d09161a0420d851d0d3e1e7c2a896fe88371a3464f860d2c260f64a6b85a10b6a16dc0598c9a818b12545ab851b0cd2210496f841d07b24b2c35b85390b6a1e2c923405b8d1a5874314865d0cb62f644a1880905e20bbc5ab8141158a2ecc02d80c5284908e621e823908f602b211cc44504720d9c5074239887a493c22286c30d0a526c3149723083615042ff803f091611c4362865706ce08e407989d088e31a142a086c31002) (ReplayFast.packedGroup 6 0x31653083d907ba29b4062880110d24a4453340c58d0e19a430885f50f6218bc2da82ae8087023c25380af084e18446df80c509c2157c8ab8675101e1e6c3d884570c860f642da804300ea296c0fa8687252a0372021c5f50abe19ec2339157101e1ec4321823d084e18443cd845b01ae115c1ed80430f22110440586f70a8210e4434889f0a1e0cba062c08f015e03145268559087a428411c40c5811e1af433480af084e18446df85f50d12125406287d90a72033408e856510820f644fe81230f221e6c3d8889f088611643218633078216d413780b32cf22962091c801101e1b64a0380f313cd0476308811d1002203c2f3411d8d12184408e40cd8d1218442ac80cd023b1e6c1158456819b200440785e10fad031624b868921320c6c062408f9b7e02bc070804f090a29cc3788a9308a5013e02781bb01f219a434280e1015e18446df85f5019a1adc04787970f2a1e3c3ed862f0c0258644de8b590c52047453285b714d6539c091870b102a4a141828650823b19a435b89cb0e0a0f04a858539053e0414933408f809e06ec06684530d0a03e433486b701c202bc3088dbf011e29ac3f68a55134a2e0c182813a811f1a1433484530d6e109c31094e72b1e0f6412284570ab6023c5ab85bd00f20a4c3e440cd8bea02bc2da95d1009e06ec07c86690d0a03843088dbf023a12545ab8253090a04ec96f8585019a0a4c61f411d8fb61e543ef91390b6a29543f98a6b011f188452a8669084e12142298553092e115c9f983d919620c02027c1bb01f219a434280af1b7e17d4242821d092e023c02785b52ba21f743c7889f0782136c2d5811d03724a942a9832d09ce3cba08eca4d00ea00542b093f2809f06ec3428669015e03e410e80e1011e125c08e804f0fb9023e29c8541002a023a027c6f70f1e013c44f92ab0db21d241e080b313d1047634281bb01f219a435b821d1b7e02bc242811d092e194412b8079128e074c138918b00be49842e9889084e302d42b08fbc84af32c4b9e80dc843b02bc0dd80f90d0a038424a821d0a72106465884dd01ba095c02787dd2e79013e3c786f7113e4aac1e080b3009d095e05781bb083232c406e89a505ca17d42da82532ba204ec3ee8799071a03cc3b6938c823b19a43428c210d624a7484385b504ae12542c2811c84af109c12b85530371095e526807514b615841a8409d855604c42b083dd013908362fa83cb2ce906ee070855101c236fc0dd8a490d0a121422988b5210a083435688ab0016341424c89ee841b114cb9c907b0a1a2954b0e82fb01ba4e6442f41bb815e36fc24281bb14821504b9c84dd0bd106ee2a3865b12be5ce46588b58829b031c4d840e1829a199407086d2829b0c8c29c80e10d8602bc21386111b7e114c0a6850b041a06ec2b880dd0f761edc3d890a10c0200cc1a989be841b053436184530646038405785530ab2156c52b80790a9e1a243fb8b8904161ab450d8711069227c20a6c3230d86114c24280af1b7e05342a985590ab6295c03c8689093a140c10681b1085e0b344f8823b8692286a106ca070416286c1b9834913e20a4c7cc414d8d86114c1918539015e109c3088dbf0bea06ec0a680c7006604e440787910f360b64221414d8d86114c29c814d0f2208320a6c5390bea542c11d814d14cd08ee29c84270d86114c3088d3d041b1eec2ba41bb8d86114c29c81ba829b0f1c2a78a4a826742e406e40e18646038436586030c0e176436180af084e18446df85f5090a114c7058e0702660b448fb800f0fba56543ea82711cb904ce4df85590c2226fc019880f0f361ec422b96d907b216d4a73820c81c3181c36180af1b7e121422980e10d86114c4e285dd1f7614ec7de8559212a292a070c4850bba02bc0e993a3264a4264297836f092e4a7c05a855305ad02be0708a3b015e28f43778133052e0532099c0e1147602bc51e86ef249e2d62057c0e1147636fc2fa860f018e00cc4d7880f101a181c3d887612c3218bc06e85b5026628dc312845f2b1e27dc212820f015e27849c2853906a504ce6df85f50c1e038451d8033101e1ec431785b50c660b24b0c80dd0f22031c4d786070cca327451a85950782181c44192f10a7218fa070c0e1147a1b0c6df8485146604cc51885550de2421a099c6c30266154428d89a516ae04242cc82c3045b05e402f4133890a28cc2a080e1147a36fc84185550aba28c488b954b093a01e4344817902ee282c1a0835513c103866df8133090a28cc2a080e1043a28bc32d88c316b25874b9c421d8cd203e44d2884125160f140628d5b060a5cea070c6c30aa2038420c4133946236fc2428a330266155c070807882674fcc070c4dd058503363358799036204ca019d56d0c1e03844f983790dba450c2fe834f069228144ed80330ab203344fb40e1aada0cdc070822d043a0372116d56d066e03843078383059e0e4c11689f705424bf41f789ff0b6a21044fa87a713f108b697a956d0ab227f210ec21d0cf228041b58079254221d44fb421d8c1e450c1b881812e8d038630785fd09ae450a066d56d090621d43078392818f0d94063821d019a1f6c850843c819b031c0668079002a031c10e8a5501c216d42fb82d1045a111420a80dd0bfa27ec3ad8a31070608ec3e1820f0845087606380cd00ea17dc168867b0aaa119c06380cd00ea))))) (q (q (q (ReplayFast.packedGroup 6 0x6dc19d86b304de2a1487941eb8172082c16681d503a6530c5b982a70de22c6a0eac28b27d635445b981eb0a5d02e605c825f27d60a2c10a944f03aa0cfa05cc25f27d60a2c10a944f068a02e41538b730de22ddc3df8b1b011d08561268215054e2dcc37887c6849b0a2ca0d92a72566082412695ec85670d7c03c4215854e097c5b986f106f6075610a834481730a9c5b982b301721bc435c40b985164fac12f80b901e2513c0ea833e81730acc05c86b9054e2dcc378411b8d0e434a05cc11b05164fac12f82a7289e2dcc1a2833f00c21bc424280b900e5046e12f93eb0516513c1a2833f00c22ce41538b731aa230dc09b8485289e1bc405c8039032e046a159c2a716e6354461b93eb0516093421085c90d0e0acc378848526c60fbc03982c3289e00e2161c37b00710ace210951083eb0edc38581f48237046c2a88072854f1a1415342af96aa56e2028cef51e5e41f4028906a83d7125c0f542a7986e0a2c9f58d5116e60a9c155865103d50aae19d82cc854f462495941eb83d60b340bd90d704161544aa5852f0056191432581f7171a0a9c0e98dc6854f12741538a3f14aa293c3ff890e854f023c10580790aae12742a8954b07aa01e446582a702623cdc7138eb9095e3ca2153c9ff140a27e43ff89f48543388c7848f1516be3bfa14fd41b15a50a167cd8a8d1f3d0a0e57b809b0aaa2b7a137c1d3015a3f4211fd41b2a9600aa10ec36f03a63c420dbd2a7283606dc59d820882e304040b888d283ab1d9c1a241af83aa27c40d7821d13de19944f680c72d2e269a10ec1af04e210ac36189ed011e08fc8c989e2835f06bc4f68539011e08fc4f189df043a09bc03c421d892e27bc13893df043909be0ea813913e108fe4f7827103aa27c43ae826f13c906be138842b03aa27c44ef808f13da00cc06385f508f6203c0d789a683ab27b40d281d513c6125c14186ef13de19a4342842b21ea08fc2e9821c83ab0a0c04781d513ca1bbc4f689ef107a14f461d89e11006061437c8cff00f10a0e4f69149034907560ea827193be010c4f641d593be075413892450c4e1a34189841a84e312fc0eac87513d61274855924529a2189c346940103aa54d42e9817b0d8e03744ed865725a627bc04783d924924394201426f894e1f3212bca2b008629ba02ac2db00a909162d9953d0b5d08f616d800f047303741f082ca82475904091423789460efa115c28307f5066e322819a806f1dfc01b421d8d8608da106c7e912d900ee3f4803a80b3016484d40b3816600520fac401065506f60de925083771a2428f8071027a58f2093c69f024d06e6a5092230b55069602189de833f39540c68eec823f050408f81468337192c24a8716832f0c24942415d85e2024209dc41f0a4904d67cf8f071c6606947e98e7a82670acca904123813604cc09181d30339048e04d8123011e3f4c0ae8c35230a0564a7492c08267074c0cc4123a5be066416280e3032e048c0cf819b1cd9048e73981a51df9035e06b809a823b47fc04740d7870a0df462640cd80d22bea05bc49509a64b7c082813480b7033434680b72182016c9f8803880b702cc06680b729a2355402d40cd8166052a05bc49d0d1a023c05b8749018b0d7c1b38c06816f02cc02d8297093a1a3405b85030a1214741d083f2816f02cc20c848915a612740838551058d016e05980af018a02dc346924b25d6016a062c0af018a462c01f8c68818b02bc24e868d00ba1d241b08b8a816f052c5e140b3ac3a02cc05784dd00b902ce059808f06ce0d3405b83ff193d02ce0478067015e02cc1b386ef016f023c0338ca12c522dc2059c2cf2c3a4a745929637001e122c60e837105b60b4c15185b50e0a326a057c34d011f023c05780b716e102be22980af08a658cc0598a6114ba183c4fe867d06e2450c40586f7101e1ec43e284530be6254c52c86592556031452d8c9d0b1610d451140c585da114c343865129e902ce4fe8a5d016e114c34280b307360e7406e839103a60d8416789e712a64b743a48a590546296c31080c5019a16bc35596aa819b0bb49bc86510865031634287490736551c33592dd021e0bb41ce93dd08de22cc0fb93b125be00ac2828285010e56aa059c453015f4a9cb19408f98b6114a027c379266d010e0278043011e00cc06280e1015e36fc407880b10221e443e786f70df259d406680b3116a114a059c49d0d1217d42fd950b14ca0f0406b87e701660f642da85bf0fc229aa06bc50b2d6a114a066c8110df2202c37b80c501c202bcb3a8a55194a114a062c04301c202bc5248033018a15643e840c5a14208e43e8408f81c236fc05785f514e6292c6579675041a151c1b28a67100216d44df87912d4e272a03ac7490749010e02780e1015e109c3088dbf011e010c285851b018a033452680750abe455c33a81f5101e296c25e80dc819b15642a084390c6a48f2062c6bd084e18442fa8a610622295c2a98429019a48f42b8897114da0f6431b87bb0b6a1a1c94a85d70f361ec40994043811e1214334804f01c202bc6df804314c203142ad855300f2295c4d2868916ae035c1318293071a06c47cc40c58622298406683d9018a255c52b40d7862217d44f894270db220544b98800819b109c30885f508ae0cb43cb87950b6a1e3c37b87db113e110c43486330782299c13b89cb137d) (ReplayFast.packedGroup 6 0xde0f881af067a1c42018c6650006074c03480f50f5e024c0e98285026a026a001d3c700b2153c0f8842b0586082c03d8145002a030c036806b017e00c48c6955b08da16ec1d18623050a0fd400180e901de009c1ee8c371e620ee40c683da8063030c05f806900da07c402c82c300f60514105866b278e153c2158b5b1cc61cdc1d1879d0c5600f43658031126a00dc9b48048807b2e240c485a921f100c602c854f278e082c0618069017e07c4161807b028a2d6c39b83a30f3a535c315842b2d520a5c1b8806d1cc603b4069806b002a06543658935006e0d543a5804921ee09540b58529298e05640188711080e2ec2018c2e50d560c0c92c8031016a04bc07983390ede1dc43d8881317ba26fc53693d914cd00c692c8411007a36446e18a9b128208bc01882a103ce38e470f84e517a100c66e1818d1d7e09cc1508ecb00623af20acc911220d030e02c81f1058601ec0a2820b278e153c215815916b6123c5d9898908261e7411b85bb07463e8439b86cb08c2030c0e78387004a077c195415983e20b0c03d8145002a082c9e3842b231a16ec1d1828503b2057c1428f3b07b61c441e49361031a0f720a2c68907a901ee10581f100b20b0c9e3854f085601ec1b586ad1156098c388814526c2487c8ef918d02b105160f88059058601ec1b5826302ee1ab42a788ab0e220bc4365820b278e02fc671814505ee546c5ad815880f707c402c82c30a9e10ac5c485d9064e01ec8ef8bb326c6338c33183c480f710ac5c485d9064e01640f882c32d8230f410593c70a9e463448585bb074602fc90f833d00f61a5c3fb8b7b0e2101ee6d08db9298642f202cc1f1085601ec02c823329fe4254299852f15a612940158965010e0a54b54862b090e46e41d2808c852b074c1d384f71f3e0a549c282db1ef21a9c582855d16150a560d7947d2429053e45c8aab06ee053a119d0bf094a07c416193852a96430400a82112bba493402c807b085608cc45194f1274650d479894fd16565c241c08fb705290e062dd83b912620e047fe85691ff50ee605a82391ff63c6c2728ffe846701ec0f882c3217e194c86082330ce10e065858555045501664778d7d00b10da61b4867080b310ac84a81d300f643040f893c106d201640d7436985da08ce1b5807280b307c40e9866500b208cc1b18b1480b310ac132805914ea4c9c6e3423385b6246c7bf853f06c62c4a09cc53b1ae204e455941f1a78e0d7c0f8866506d2074c03c808f14e20e041dc8a532156274419d82328773023c5388079070a157433d86db101a1d841fd438183e208ea1b4c1f105f2019c105823b8692285a0f8c42b03e208ecb548597267108ee9e382f903e2019c06e820b0476184c167808f0066203c3d896db069228220f8c35f03a64f1c17c842b00f242542488415083207c4b5482e701ba05ec16783810752127c762908b2a4249b417e836883e3074c0f8842b212a226431586030d960fa461e83b9218201cc16a8ce3064e123a20cd3c7011e074c21584192d524ce220cc079074e0d241198a1a83e3037411c81f0882b4f1c04781d305f2500c1f4847b1f8246e456887c680f71bbc03d428985122a7c1bb8be284df484c1378e9b08aa411a205c363018d10162db91a72772113a1ffc6ef0cfd0fee1928a0287e7291c02181f287df031c4d943eb80860fa20a6c14d148d0fa651680c713590a261bc83851529014e144805287c3009400f810f00910a265e0828887973cf45ca95aa83a3051c0a4806f004e00941108244839b18a4973801083631a2418d4159874616ec5bd41458cd62274177874e827b081c37d81cc800719ac00188f908d204f40ac894f16da051209ec46907d219ac27d813d0dca13f40d88341028607441e543dd9ca6393c2b68e5087b73ba4773856d1dd50f563f383c587d20f121e5c46d0bca48821e2c49d215605dc1a043c18d1210ba1dbc03f00b907a68b181e88387070c55341a99ef23e040d48e7687230b6c11c95aa81ff03fc1c8439385f6026a1c8c4f30b550e36294874886e70c1456095ae86a30dcc1a890fd05090d461b9839106a23f4c1b8819d155618a441a43738bca0dcc1c6834286e70dcc166439186e60e3614283839b9a0eac1d682ff2b5e1fc4ab9801886e70bec5bb86c9056f2ddc37182fb0752063c15b87ab0d2a0bfc1d8801886a320646eb856d06a10dae34986ad08dd0d7610581d286ab188c21589350f3a00dc1f5838681c3038451c41d5881255a40ea4353a64a55a4a94896f16cd0d465da8f48865f11ec67a432d8c62023a195c12521d90c4e24d8f5086233144623830918aa09fc18886ef18a50c264ff8309188d0c461b389fe86130c448508bdd06123104552831306e20de4b568c1e86272f7462092b522e21564627887518650c461898311154a04e461543138a8630aa188c7db00ce183c188834d183d0c460bc92dd08ba5b6c6154309870a2c1a180cecf0ada3b2a16fc08708c61402127c24f12f90b66a22951885af26f42a089ac85a7130c2c242cb8b2601e2163c079062a1d2400442c58e920f941a042c380ce06ba137c451089a3a62126c623284907ae42680b912d506262ec818883ab131c0c6859a836f506c104416582ca258a05cc0b904160b349cf80b904160b340ea81d30a522dcc15386f1066e07ac03c800f01b6)) (q (ReplayFast.packedGroup 6 0x536479d83c880b350d49d1800300ce4e640c894091b76515c262815f0eb21724240403d86c60d3459f40318416000e03a8031007a000402c80030ab615740a58a3d06be2fe2001c059006219944e881d300063e7c03d82cd07fe0e9203dc10d06b1016603a81d3006200f40008059090a3ef4463832c80b301642ab855b0dde09fc678407580f60004242808f03a600c401e8323118e01d203dc001090a199404781d30062000c344807b01065ae45c688c716cd020e33289d100b6063a03dc485118e3e6203ac0591f7900c6018803d03a60ffc335800105da585412c82cd117a0b6c044917d090a56ac4908c92806319ac01882ed13a200040188485059a0bb40e9803d000601641b48f9f1f7a14a4295832d06c601b430396c112220ea41568714806300f41d283e503a6000c0008f9f00b200c4344826305e2005c0df896507da021c7198e7b090a535c7cc8f95046a114421b855d197901b6424832f168211e45a640658ab621b202cc94b11b9015e293831a807b0c8c000803d15aa01e40e9809b0006199457b8acd090a05d42a18fc11f323eec316834d06be1b2c5418abf153e4b7416e82ed06d60ada01ec07903a6026c0018001090a05d47cc834d06be3ef42ac8acf155e2a5c24e803106764cc201bc543266d00c633289d08007000c207814e80070dc43a282cd06e2074c00084851b9a000c06b80312e8e0e140ba8c3f0d5a0e0a018c0011b9a0b340018485046a035c0e982cd02fa0dc400083ad187e3dec93b86ad235a0e0c64980788007074c1b8968b236e5a34ab48b1b00f20fac1be8a02800301642a780010006074c9e3842b006251f4095812928b62a8408192af00ad00c602c854f00025284001842b0062580c01e9369020201c40348bb319c200dcae1817f07ea021c126403780b2000c0008031007a153cad7842b26d22a84034936100ca2ecc67094d700e2040429482ed071a2284a488029006e076c1dd925880cb181c10a8170807b01642a78001294200c4b01800303a64f1c215803d2d520b9c1d381230106000c9e380590a9e01e41a68abb157e2ac409c8aac807b016401e80010a9e298c186403d80b2153c000803d024a000c0e9842b15424f1c9998057874a344a01ec0590006074c018854f278e009c01284a505e2057499983a5006e1b2c1dd803d040249641e7806d05c6344a01ec00303a6329c6894037a162235a018c00100b2153c6b988ab0502058c384815d2d8242c485589b7027900060008031007a018c01b80590006074c9e3842b013214a40328057074a2dec27b862b058a021c04691b9090d018e326869b220d015e1c6869b116500f633280370062016400181d3278e153c0f8842b0002026429480570c920f840c78b7b0512435c01e40578cca1a24349869b136e338c98182e30f8d00f60e9809901f619240c782f3002e0e7c90e8525161e2a8468940018cca000c01880fb00b2153c7e9803d21ae0b340bd9357014e02945eb957308d2097c671828d000213d40f0839e807b01640018fd30cca153c21583e5007a007c1f093570d122bba01ec3e512ca42ac67191df15dd00de0f881af0cd61c4400180790062074c35683310d3603ecb60803d047a176c01b403d80064f1c02c8075007a0e9201bc03103e206bc388816906621a6c35696c11712176402b800303a602a415f80c118ae0f9c01b405783e201640d7866b000603ec03c81d3278e153c542813b093a21d403a9269072100c602c800303a64f1c2a7853903e210ac018866500f606bc03c87110662018cb0180c32d524c0c1d4869516ca015ca8d824880af181c03c81d305220a2c14380570f56068a061c08f237202fc0618a4b137e29c4286841c818705342fe850d157102fe52983ef14ad01ee01880591766199400181d3278e10ac03d87af017e2a6c04c85292b3e01948dc89410186026c36685630a45030e00193c701860a0c1688a830aaa29e2061c55d0aae0d8c5b540658cca5aa498183a907f2019205fc1d32a52546c13596a9074a13dc0c1407b817e00c403d80590d9610aca94951b28a64d5c223944d11625aa485e925900424ec49c482d880f700c400181d3278e07c421580c32d5201ec5b28b7280f70a2403d40c380b2000c0e980bf0d9607c4018842b2372250448d8899040902fe018800303a6289203dc3a716f5019627b8b7a806300c4855849d00b2000c0e993c70a9e10ac332868913a2567c1f087e729ae01940de8965074a121c27b828516f6023a018c00303a64f1c0f880311fa602fc54d807b0136030c604856317fd030e02c800303a63f4c04c80870a522a6c162864d02b243b488396c1216255f41258699040e07545698337015902fe332803100b2000c0e993c703e210ac0d78079011e1c4410d8b770d2a0f840418087071a05fa041c2cd074a066203dc00303a61fc2018c487006100f629482cc8063000c0e993c70752020c018806d007a13dc1c49417014a01ea01ec03d0185020e00193c7075219940e9842b05b62a843d78083017e030e142808e817f060cab98b7a8107181c00193c70752074c0f8842b09ee0e24a0d92a70c9e1d8c1c7926d06a2011c626403180064f1c1d481d3006213dc1c4941700f6020c05292a716c6344a03dc00303a62dcc4a080bb0d4d00c600181d3006200dc01ec8650305) (q (ReplayFast.packedGroup 6 0x7c60008ae083d3000454741e780022aa20f0c0011a59077e0008c9683bb00044de41db800228120eac00114a906fe0008a18837b000452441bb800229aa0d8c001145506960008a6e83470004608419180022b620c7c001189506360008d2a830b000457c4183800229ca0bac00118c105c60008ca082d3000468c416580022bca0b1c00119f105760008bc282b30004680414f80022bd20a6c0011775052e0008d20828b000462e413d8002340a09dc001179104e60008d3e826b0004659412f800234e2094c0011539048e0008550822f000465f411580023392088c0011595040e0008c2e81eb000463740ed80022d3a070c0011611035e0008a80819b00045c040cb80021822061c00115d903060008a64817f000465440af80023442056c0012dbd02a61088531076a14cc32985ad0bd607a2052c18b04ce371a01ec00104ba0b3400080a50de22d8c01e824b0a5224448c581e12526339c9b08208814b1a84ad38695021e435c11f95a7007a059469d8b630d421ab434a810f21ae1aac15589110fb2128c01581dd27020294000836f2b4e49ec1d486f3091a0becb1a40a580020e6c378403d8d2a1a845b1803d2b4e043c05480ad0556090c0528910815b435c11f40a9800200f4ad390fb06de2d8c86d9361051621ea01ec2cd00022d8c37884dd21b634ec86b86950d421ab429485d324ee43ec87a97232316123406585d919ce55049b0803d01760e4201ec03d0135029632984a50946461c134802a811b000410b408980020972032c19d0332065404480650cd6086c08f868d29a201a444d86ec80cb06740ca8fd300ca022496b819925be02643e58f9e80cb02240ca819900ca42ac10d4065811a06740ca8fd303324b7c04c82cd00ca048a046c19d032a3f4c0cc92df013202341a195a3259e5344954408d833a0654052808d0c520334067408d8dda1a3404640a5a9a2023605a8557011d02260ce81951fa6066496f8099000206bc4a4821726560442032c19500c901f69ac82b9186d01ee00095e7165101d6283819d0dc22512021ca1d008628e2036c00100da34c42ab8d2480db00042ae85631a310176000825b0cd60c7c30f8379030a017462c82eb0cfa4f6c407880d0f621d8431786330b6a0b2427196a32d750176000825b0cd60c7c30f81850cf245c4407880d0f621d84227862f0c6616d416487052d760c2410782eb2d8a138a02cc00108fd0156176853900aa592c999405585da194434389a525ba01541d4831680ab0054111800100aa0374596836500b226cc4df89b915e226ba02ac36300aa01664878b4115fe2d2c59088cd16a1015602c836700a90166000836716d223545c240558002223a027c0010de2015201ec6a7003100de30791470c5d00c68458724803747bc2e481fd2a31000e177811680030004001803d00b200dc03a80670cd6017424e8485006201b42a7801b2d82274434483c105ca0c6c03e817712ee0d6c0dd86ff063214e430786d500f61564027933720b63bd42458c19096e12b4443407b869a318c639848b080a31e2036c05d093a000c03a80670362426200dc001006201b429c801a80db01b41a58b48803701d4018800100b200f401b860f06c60d3400d8b1f0ab20dfc99b405d8062022403a803d006e183c02c805d0002243c591854300f618b42ac804f16650226001807500ce322402e800100b24e14591803d0a7200dc30780890ab20d3463a4089809e2c7499b4075806e017402c803d0daa01d423a8477017d01ee4448c7480eb016401e8037000600042428dbf0112010c2ac866513a208b4504837900ea19ac4e882ef042214e4344904b178a142c149403780f60d34056805900f600f40008031184631f46368b4906fe186c01b407b8006082c50b807b011a19bc2a796971375023602e8059007a0de404685590c36460c40788110f361be4529849d14524fa41ec8689148e5b249fc90b4811b000451c407b84da045202ec07b0062029402e89bb0696285a02ec0a50062023403d8059007a455c40886f900ba31b41ab8b4c814b00f404680a522ae204437c803100f601641a6805d18d90296046807b00b200f405289ed2e1e291c4648a28814b01ec018823a811b01ec000808d006231f2046c00100f6020e1a68a3880f7020c044807b007a01642aa867b0fae204437c800100622d24b668c628107000401e80590aaa19ec3eb88110df2020c23c85770a1a37340f9408380ba010a03dc03d00b2155436a8001011a0d341f5807b01062c0c1a48539270a069203dc001069a00f436a83eb2e1e01ea046c34d011300040708a1c8107183c0f983f30a8611ec027407b800600040338075869209c202ec543219d016602e80af18d2000463b8427007a186c0478c1d1b9a327c5a489d32ada15244078d3d0f2217ec64d403d800600f4059803d00ba0164651405d8006023c510801480b302bc01ec03d06460004516804314e1013602682f4807b0c8c01e404d87be406c2b5901c807b000c0008dcd090a08d4026805906a600f471b81791ba9016600180672d8200042428235009a0d346e680311f7a32046388c8f0aa63264344807d12ee2114655404d8006019c0008235090a37349d1835d007a181c02c804d05164bc41a68203196a31c46478cab00ba0f5c1e38740809b000c03380e9009a) (ReplayFast.packedGroup 6 0x92c0cb411381b2061207fcf5d04f20772079c0611a260eb400795890f0203cc4a040f58006003a030cf791c6609dc07a80011a2603fc0ee806100b903fe7bc8e3304ee03d400081dd254e017207acfa11c66344c5bd8f9d030e3cfc079d5af16c243ea06cc0d9042a03cc3d8814f03d2184c04d96db022103ce04d814f01e611ec08840f38d0a03cc11981910f7615e428681f1093a09ca079c685092e09ca06cc62901b20022078c205210d020e0418c7c8183469c088407b80aa4f3201bd18b2b7213aca57952101710006060836106ce0d3c0d780f300024b749598c8902d605ec1b8807901aa1a14078807b2336203c40887cf0f621cf434383a901ea17e401b9501140100de96e816b191201e42b19501035a02ac07f89f7085618ac50185b7006d03fe8aa8aa681eb00041b080c106ce06bc96e834f01e603c4644807900f605ac4a99501062103c625092dd02f603543428a57191201e4503917d0262074c1028f1680f700041b08367035e0d3c07984a108ee294a000c367069e0d8406081af01e60d94078807b06de01e40e9800101fe26ca000c23d06ca0d9c4df84e10cf601cc2858001157101ee1b2836701820d840d7834f01e603c44df80f5136203fc4d9805500f605ac0bc950100f103fe1b38361035e0d3c07984a081eb0d941b38361035e0d3c079866b01ea27444d940f5847a0d941b380c106c206bc1a780f301e2172c4df40f18cd61a1426e88bd0e9201e410d807b1366125c09882cd136214a410e853d047903061b3805c807f00fc02640b58a8614fc0f9405d80ba081408980b501ea069407880ff0b7a579496181bb01ba05ac1a581dd03b6476c060826881ff01743718113016a127434280f501e2095c85f81e5217a00e409180b7021a2e1c481860501fd044e07a81a50d0a023c270800b022601e40e985571f8a14340de86512d4a4ff40ed411383ca095a02ec08f01ea017413f81a480bb03c413480f101ea060c1bc805d0cf6023c2aa86db101e1ec402c81130d0e06ec0d28119018316d42db8705018104665d281b0822703d4047818301e20de402e81a50cf6155436d880f0f6219ac0d8847b279616d4358850b2a05017604780f5030601640788379016a0694019880f0f6208a40d8825704b611ec02e815281ff0d2c0ee40f5869e03c60478a1701e2286c07a81bf009a11ec2a088c3076d03d60788a1b037e197432d81af141a1a1414c40f1942e183c0df85f301ea129c10c8a0901fe02d428d86890086075c2da865d01e103fe0df8541162d03d650680f5016a06fc32d82350232285a07ac3e301ea1fe48508123218220b450540f5941a06fcb3a804c81e305b492440ef84d614ca074c66b01f5028e2ae9336813b073461b4061967206da02bc14b154e053c09d813d00a204ba017c02f24c20d1a028c2130c320272026c0f506ce2822021c6b700061ac2020c9c9254d00f6a4e803d19c61a4c26484c1279a14bc18d9716807b00f4264949d01d203c426684cf01de0104106847d1796230415289c113590106a4e864d007a133c07f84c9099a03c407484a701c6552ca9b846902de11f408b8043197a1514051403d99c65272017c2652551004609a82eb0289000e34a86a1007a1ab4026822b040a000c02b833104120c2c29b802f12f20184b9195e5002244c4a8c402f8d5a00f410286950d561a84026822b0006015c1f0828301aa056c09184a70e0a0cc410484db0e160c2c14380510b5a315c02084110a6e09b417c81df022655cc9b08fd312ca034c059801d051200647588ecf045e07d401781ee8227077c008828b15365c8c07b8289022636340d042898aae154c00e800880a3014405a4287948a004409b4051811e5d0c19680430aa601420efc367069a077a104c6530071000e19982090005082e24282fa80071bfcaa580030422082c3d7843121ae14cc052808700f256e4ad981a1046a12c41a781bc81ab0bb406a4283807a0ccc5b08124845700f434a822b092e1d2402c422b824608aa11cc2fb047908ae026803d06620ccc34a86a10d5a081411587af0dfe0a0c02c918b1b8e0b6c047823907850a0e102971326360a0c087957f12ca0bec216918b01362c141e581a8850714cc2838535072508ae26e8058841712ec1a040218042009425a40c7818e0772104c651060a1362026c04d03a502a6b9181b500910136105804d0a6605e402c820b04221a5401e833306623cd43288002809b1a8434a803d06660cc410582111e6a1f640ad954b00420d0435686ab085614b41028cb10a6a01340fb93a30151013650a8015009a08ac1e9820912421504796907b09ca420a105c695007a082c198828705060c2c79d80e905160162143c0ef040a32c417042838d2a00f402b852904d5000600082d684e700041634039800200e2138c001059507ae00081ea84af000412b40c580020312135c00106d909a6000894884cf000430f42638002164a12ec0010629096e0008bb684b3000432040098002002212ac001109909360008b9084930004545424380020f42112c001044908fe00087a4847b00045b8423b80020fc211bc00119bd08d6000888c846700042a54077800201da116c0012eb1085e0009694842b0004ade420f800254b2104c0012475081e00091dc840b00043784201800231620fec0011849)))) (q (q (ReplayFast.packedGroup 6 0xe740e980dd06761a1401c817b02fa07fc053936101aa2d8c495402d80320e6c06e833b073a1a1400881d3007242fc328849d02a600b400580612b7200dc1208238805b08ec662815c804f02d411f401f80f6065434290f5005a5c8c03e862903a64acc95392e10006344c00f8031004d00b68c580190002009613e80e080330a5c00c82db004a097c02f8344804b137400c8297005a4e6484580112a4200bc19d91e500a22d94012809b011e0abc062824f2261009617d8025001501463428038804b1a14012402f80320a5c845868505b64a9c392952104be0cfc8f28ce7004f4e6416d80110036002caf6825100c244c402880bb035d006600882cf003100964e8869f00720bea00fc065003645f200cc07b032a074c00f807b032a00b414b86851e7a56aca579261048243d419d82a700ae08f41b58018803f01ec0ca802d052e1a140e98027005e007c012805b0032014c1e14025832a00bc8be80750049014e29a826b067600e200fc855003e016c00c83c3246609aa017c69f01f5009e0ca802f0351009614b8a69028e052434e807100de009c012822127022ecc234801900a62fcc1b08162805f007ca68802f019e191c034811e803f051c0a48069003d01ee26e8060805b4a748a492e1073a004413f80010136063c02d802c80af09540464043832a09d2011c6890cd2094c0214011800201ec02b8023093a020c09e81e1002214dc29a824901e100460b580570272020c09e861b0022053c55390af10221cf41ca81ad035602ac096820503a6036a041c0830276015c09c802310ea099c8608539215605ac008814f154e0e5485781e110221cf40d680ab090e11cc0514083804642ac0b58011029e015c09c8875025e19e497c88110e7a203c3e7839704ce430429c8aa7080607841ec81ad015611a4239933680af0784011868d0022015c09e94d1215643042158627022a249c0d281d3024600e471e80b7170e0cec04b83a10a26033202bc11508920aa4008c1a500ce004409c8057069a04d2008c023093a19ac03d84dd0d1a58743cc883f026a0044087813b041e05ac0bb82ef22e61dbc3e780830c4223f2041c13b028a008c097913d0426100c7f583d9095501ee6a681a4804705140418023029e01ec26e813880f7020c011814f00ae019c0d2405782f21b5464495f1009d008e041819500f604e40a5813100460e6c02b819506fa354a02bd6a522fa4c3a011c14b032a07842ab81310046021c02b4023829604c403d8139004606540f08557010f054ca0240238c4204ec342814b032a07842ab813d03a202c473780d11a3e008c122407b8296158c0ca807b16a61ea4043407b81161b540a5849701061d2434382670e7e05ac03d408b8296068c19285630ec22d4a043c14f154e02bc0a581f903c1020e09a834d0349006e3469637010e53443768077003601848f586a90d5a18a42de80011a264e2c61f824301164a9c3828095049a027404180f50546053204ec26f07560a7204ac16302ba05c41ba826e8117018412e806d8302017200dd637010e1aa4356868d29a21bb403b801b032a18a42f285d900da16f43828227273e572c0238311154e16dc000820080370654b1b80870d521ab434694d10dda01dc2de806d003618a42f285d9024e022419f8227273e194cae580510e1e26a40238311038616dc5e7407780fe01da043d4d100b6082c2de806d0d1a5344376812300372d5c24a89a51082146c3348b83020e446c26a813f1a8e4ed404f8417003501e61808ec880db4b0c0364077813a039461b406d80da07940e481c72b4a1a1403f85ab00f101b603280618daa00040894051ab6e0bf4ad9402d82d2058c028818c802f4b7c7e98d67002e00b4079819901ca2b2403b402d80da005c01680e5056a0324045826a805b3f4c00b806d059a0164015cd5104d5005e0368fd3010e04040bf852b0a5200b412084f108c609641328461077e005c015833f01ee0aec0f580b9075e07ec065402d810e04040bf806d2986359c0168fd3012a039c14280ed0172098c0f581a72aba0182076d4c316ee495ca76820481cf021c080817f01ce5484aae80c481cf021c080815902fd02566b38fd301ee021c080817f017201b4a6181eb047a2ddc00c837307620bfa036cd671fa613b4aa58087020200ac0bf829f01ee02e40368239267e0b541b1800101d901b66b38fd309da021c080954b00560a7c07b817f048248cc23182bb0a5e464c0f583af0c961fa49b495af276207ec3c99438805b359c96f8fd31c463f4c96f838b010e04040bf8f1303263c44a61852b0a523c3c01690fb0f7e351cad782c51dfe1344342827900da3c342c0856d168e4acc07b80b880db021c0bf824109e2118c232955d04f64d1c1d7402da5be3f4c1c581931e22530c7878087005a3c4c160806d01ce13c4231825905be11241308f0b1b1a3c24200890f08d62eb404a878302661bd2036c38b03263c447898f0d29863c3c2b6809b010e04040bf893902b649ec8c5800100d9056e0728159817208f2099cfd30716444409987b480f3026402e4061a95e01e4bb480e500c101e6a57815900ca20d4189807882b352bca908060803f007c0644153a2fa232c85e40ff8ca2338a07ac00102b101860308d13075a03d2079c0f300c2344c08c828b00020eb407f8e2e8233) (ReplayFast.packedGroup 6 0x3e844748a7c8017002c0038005040a06e400680672b164f749bc82f9032a081478b8f9314fa3dd4118873101fa05e47a6400b800e001410281b9001a3c5c7c9805714fa0c747d083a905621f1a002c00d000e006434280890cd6002c00786b7000a4b7c00c808900a6004c1a6803e80270e841238046800b1a1400c80890cd6001c005800f0d6e0be400681e501660014a188251002a526c00e805905f644c4845824708f209b40098d770dfe130c268830700363d0c7b7840d1ec23ee441d8155117d006e0c38e36802b1a1400c80890cd6001c005800f0d6e00141288cb10df900163428019000e002c007800d000a005402c81e500fe006404480771a361bb43e981c109d900560f28019011219ac082812500d2353c059949b00fe016417d96430055003e07c88aa80170064044866b0d0a259c01687f6800b1a14a4d80b303ca06540038019011219ac006801d08f2003c0e2801500161adc123848505821c0c002855303bd00565ab828126d224e46a782fa801f001c006800f0d0a079400c80890cd604142d594a102ae027c0cd88411a36105c56e892a8027072c00d85aa801f06540128d13001b001c0af911903a64e8ca1a81ed03b2050c0718013001a006434286ff001e01640af93a3286a050c88c8c370dd9003e0ca81b5004a2a4401c804b1a350036009800d000e057c0ec80e301a64e8ca1a814303a606540f69119040a06e40078025006201040c483a2801f003c1d6877280270034003815f03b2038c9d194350286074c0ca9119023200541458205004a016414d82bd002500369d1800702be50d40a181d3032a07b488c800d02320a2c0128059222a562c0f14015800e07b418286850ca20c32006c00702be07b40e99113002a1a1437f80f9001a526c1234015800e057c0f69113040a005401e851b0d121bfa00ac37b0d6a1ae42d38090801b1adc08d8d56800f001c0e9819500ce003402280670042001c00693a3286a00540ec91190286038c01c8d51009100560338333004500360338007036a05e402c800d02ce0ccc883830f06f657b410182050b7a50e2006c06702f2001c02c8021286a4e8c0bb800d0a5606d40d99119028630dc05080a90b7608140cf400daa96084419081f700b1001e02e80070246371cab4800d00ce0084108400d800e048c013805d1b8e546c9b080eb02a2037c02886910051001e334805d001a007c05e93612ad23f4c03480d3005e205401a8173000e2104a63801500f23ef473e8f0d1f5e3ec42c74035817a00240278c92805f0174006801f017a3f4c24b851b1b3e03e401781790012014406d402f80ba02f4040808900c600bc00a80f1045a15540ef401f80ba546c00f80f900b5007e02e80352a3619a4006805f0a562054030801f00b5018605c828b186e0224101813680bf55cc05e83fd2926205201ac66909b203e410280de801b017401a8473040a016cab9805f001a4d840358069066a55a404084970cd21abc3528699102a2ddc08682c5000e443c00a405f806a081402e805b2ae61f1a02ec18b0132048c3348497148a2d9c01a82050811016e1028b1a808b009496b80588053022433580a4804300a40104017802e036a011c03300460f240334037a5ba4ccc0ca8024806b0064239803503ca189ca1280370856022409180ad0cd614bc86c864b07c100de21586270022079400c84970446022486c866b021a0114878800b051e048201ac011006a11ec23c8001022d00d60088019006a0d3c11b40338022000402e8019030600cc40787b1006e016c1cc80dd059e184c12d81b10c6611ec047405b80da00de01b805d003200040c18033101a1d8400481d500b600dc02e80190002060c063800903aa158c01988110e7a4b740b5852100ad00de00080370306023c02f805d04ae12749ef84b90011017e01b820480b706bc19281da80af002400081db00a605d41c2818f0aba4ad440886f92d9e040a029c001003207f41a681da805f0b14044402381de014c011849d2b3e008c10b805308561daa011c1d3004610ac004802f059a1754044819d00ea0e92017c1d30856178c2ee8009005e141c7e988970bda0b34978805880a710c41e680570112073c029405780be014e0e9842b00a6015c00480230a0e1a4c07f922c80af014c5ab82168047008c0218053859a03a4044404387ee0022011c00907ee008c08582250212014c96f800900ae2694021405796ee0472029c42b2466014a011d2df085605248f18023042d014e0048d4f2486141c0a08d4f0012490c2838147042e04244d2405180320812027c08523c900e66a894f6806f006402e403181724bc41d1402f8332071c004402d8d0a03e4610402580020024012839900b10096027801f80320162004c0010022007c08981e70cfa0dfc8a2880f0f620094061800905da00b4328868702ca113c088847b013500b608981e70cfa0dfc8a2880f0f8a00940618191005e059401685b5018100be2db80c0805b00bc00482ed01b200b4957402f8012036408983a9254e102c06b402d8d0e19ac08782ed0c921894174958f077a087c249402584e200244a9801f856604a2009c001002632240124019a3160b34016801f21161374ace80192a424e240088e6316f201848f28c92805b1a1401690f4803f0b3400f802d073600640088b79090a)) (q (ReplayFast.packedGroup 2 0x58488980030d121a6c03940038076160c0cd8072800300140018005000e0464194800d00020d340b8827f069a3d9c00081fd00b2022411682072ada3e84407881307461e443d8877907660b24b47828b017e024c026854308f64f2c2c4843e800b00340038005040a06e40058f9300021f1c1a683ab03fa) (q (ReplayFast.packedGroup 1 0x2401d830d05a61ac2004c007001a001400080190006081434485ab0016003c0bc80170011003e021805500cd002e00c81612b5e04ac01b92d68007) (ReplayFast.packedGroup 0 0x198011001a001c00281612226000400c82050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33525 : (runProg 6 (evenMask 217) (s33525,get4 s33525 0) p33525).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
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
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h16 h30 h32 h64 h78 h91 h96 h102 h109 h111 h112 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u94 := (R u30 Z1500 30)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s33525 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3877,(R Z7659 u64 64),(R u1 Z9 1)⟩,⟨Z905,(R (R Z4808 u78 78) u91 91),Z905,Z905⟩,⟨(R u4 Z1827 4),(R Z5386 u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2763 53),Z6654,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z206 65),Z4134,(R Z7836 u64 64),(R u65 Z206 65)⟩,⟨Z1108,Z4919,Z1108,Z1108⟩,⟨Z2052,Z5541,Z2052,Z2052⟩,⟨(R u57 Z3014 57),(R Z6942 u16 16),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4398,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u30 Z1305 30),Z5062,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2237 u111 111),Z5745,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3352,(R Z7189 u16 16),Z3352,Z3352⟩⟩,⟨⟨Z657,(R Z4720 u120 120),Z657,Z657⟩,⟨(R u32 Z1561 32),(R Z5188 u120 120),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6198,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3641,(R (R Z7431 u16 16) u111 111),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3984 u78 78),(R Z7682 u111 111),(R u65 Z29 65)⟩,⟨(R Z964 u91 91),(R (R Z4840 u78 78) u102 102),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1863 68),(R Z5426 u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2843 117),Z6740,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z257,(R Z4194 u91 91),Z257,Z257⟩,⟨Z1146,(R Z4952 u91 91),Z1146,Z1146⟩,⟨(R u121 Z2125 121),(R Z5570 u112 112),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u124 Z3091 124),Z7009,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z476,(R Z4506 u102 102),Z476,Z476⟩,⟨Z1358,(R (R Z5090 u91 91) u102 102),Z1358,Z1358⟩,⟨(R u124 Z2282 124),(R Z5812 u120 120),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3413,(R Z7237 u64 64),Z3413,Z3413⟩⟩,⟨⟨Z721,(R Z4749 u78 78),Z721,Z721⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5228 u112 112),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2634,(R Z6318 u16 16),Z2634,Z2634⟩,⟨Z3691,(R (R Z7460 u16 16) u64 64),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4022 u78 78) u112 112),Z7728,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z4861 u78 78) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1947,(R Z5475 u91 91),Z1947,Z1947⟩,⟨(R u121 Z2930 121),(R (R Z6792 u16 16) u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z317,(R Z4266 u102 102),Z317,Z317⟩,⟨Z1178,(R Z4991 u102 102),Z1178,Z1178⟩,⟨Z2166,(R Z5662 u102 102),Z2166,Z2166⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7070 u16 16),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z540 u91 91),Z4554,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5127 u102 102),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2362,Z5954,Z2362,Z2362⟩,⟨Z3488,(R Z7299 u16 16),Z3488,Z3488⟩⟩,⟨⟨Z745,(R Z4768 u78 78),Z745,Z745⟩,⟨Z1712,(R (R Z5294 u112 112) u120 120),Z1712,Z1712⟩,⟨(R u124 Z2700 124),Z6406,(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3776,(R (R Z7478 u16 16) u64 64),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4086,Z7808,(R u68 Z164 68)⟩,⟨(R u117 Z1059 117),(R (R Z4888 u78 78) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2007,(R Z5508 u91 91),Z2007,Z2007⟩,⟨(R u57 Z2955 57),(R Z6880 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4336 u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R Z1233 u96 96) u120 120),Z5027,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2189,(R (R Z5692 u102 102) u112 112),Z2189,Z2189⟩,⟨Z3244,Z7123,Z3244,Z3244⟩⟩,⟨⟨(R u68 Z586 68),(R Z4656 u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 (R u30 Z1513 30) 32),Z5156,(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨Z2419,(R Z6042 u16 16),Z2419,Z2419⟩,⟨Z3575,(R Z7405 u16 16),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z845 65),(R Z4788 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1788,Z5338,Z1788,Z1788⟩,⟨(R u117 Z2742 117),Z6502,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3829,Z7569,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3881,(R Z7666 u64 64),(R u1 Z14 1)⟩,⟨Z914,(R (R Z4814 u78 78) u102 102),Z914,Z914⟩,⟨(R u4 Z1834 4),(R Z5402 u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R (R Z2805 u102 102) u120 120),(R Z6670 u64 64),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z213 65),Z4154,(R Z7843 u111 111),(R u65 Z213 65)⟩,⟨Z1121,Z4923,Z1121,Z1121⟩,⟨(R (R Z2079 u102 102) u120 120),Z5546,(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z6970 u64 64),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4407 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1328,Z5071,Z1328,Z1328⟩,⟨(R Z2241 u111 111),(R (R Z5770 u112 112) u120 120),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3359,(R Z7194 u16 16),Z3359,Z3359⟩⟩,⟨⟨Z661,(R Z4734 u78 78),Z661,Z661⟩,⟨Z1565,(R Z5196 u102 102),Z1565,Z1565⟩,⟨Z2576,Z6214,Z2576,Z2576⟩,⟨Z3647,(R Z7438 u16 16),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3990 u78 78) u91 91),Z7699,(R u65 Z33 65)⟩,⟨(R Z969 u91 91),(R (R (R Z4845 u78 78) u102 102) u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 Z1909 117),(R (R Z5444 u91 91) u102 102),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2847 117),(R Z6764 u16 16),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),Z4212,(R (R Z280 u78 78) u102 102),(R (R Z280 u78 78) u102 102)⟩,⟨Z1154,(R Z4964 u91 91),Z1154,Z1154⟩,⟨Z2141,Z5575,Z2141,Z2141⟩,⟨(R u124 Z3095 124),(R Z7021 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R Z491 u78 78),Z4520,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1394,(R Z5100 u91 91),Z1394,Z1394⟩,⟨(R u109 Z2328 109),(R (R Z5843 u112 112) u120 120),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3422,(R Z7269 u111 111),Z3422,Z3422⟩⟩,⟨⟨Z725,(R (R Z4753 u78 78) u91 91),Z725,Z725⟩,⟨(R (R Z1604 u91 91) u96 96),Z5233,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2649,(R Z6334 u16 16),Z2649,Z2649⟩,⟨Z3719,(R (R Z7465 u16 16) u111 111),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4030 u78 78),(R Z7779 u111 111),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1008 68),(R Z4866 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1977,(R (R (R Z5490 u91 91) u112 112) u120 120),Z1977,Z1977⟩,⟨(R u121 Z2936 121),Z6825,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z328,(R Z4286 u112 112),Z328,Z328⟩,⟨Z1182,(R (R Z4998 u102 102) u120 120),Z1182,Z1182⟩,⟨Z2175,(R Z5667 u102 102),Z2175,Z2175⟩,⟨Z3196,(R Z7076 u16 16),Z3196,Z3196⟩⟩,⟨⟨(R Z545 u91 91),Z4586,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u32 (R u30 Z1501 30) 32),(R Z5132 u102 102),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨Z2366,(R Z5970 u16 16),Z2366,Z2366⟩,⟨Z3495,(R (R Z7304 u16 16) u111 111),Z3495,Z3495⟩⟩,⟨⟨(R Z755 u111 111),(R Z4773 u78 78),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1734,(R Z5308 u120 120),Z1734,Z1734⟩,⟨(R Z2715 u120 120),Z6434,(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3784,(R (R Z7483 u16 16) u111 111),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4102,(R Z7817 u64 64),(R u68 Z168 68)⟩,⟨(R u117 Z1067 117),(R (R Z4894 u78 78) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2025 u111 111),(R (R Z5525 u102 102) u112 112),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u124 (R u121 Z2975 121) 124),(R Z6902 u16 16),(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4354 u91 91) u120 120),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u57 Z1242 57),(R Z5041 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2207,Z5708,Z2207,Z2207⟩,⟨(R (R Z3260 u111 111) u125 125),Z7140,(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4670 u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u30 Z1517 30),Z5163,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2455,Z6070,Z2455,Z2455⟩,⟨Z3585,(R Z7411 u16 16),Z3585,Z3585⟩⟩,⟨⟨Z859,(R Z4793 u78 78),Z859,Z859⟩,⟨Z1802,(R Z5354 u102 102),Z1802,Z1802⟩,⟨(R u117 Z2748 117),Z6578,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3835,Z7599,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,Z7673,(R u65 Z21 65)⟩,⟨Z928,(R (R Z4819 u78 78) u112 112),Z928,Z928⟩,⟨(R u68 Z1848 68),(R Z5413 u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2809 53),Z6682,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z225,Z4166,Z225,Z225⟩,⟨(R Z1126 u94 94),Z4936,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2083,(R Z5552 u112 112),Z2083,Z2083⟩,⟨(R u124 Z3083 124),(R Z6981 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z436,Z4420,Z436,Z436⟩,⟨(R Z1336 u94 94),Z5077,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2264,(R Z5784 u120 120),Z2264,Z2264⟩,⟨Z3376,(R Z7198 u16 16),Z3376,Z3376⟩⟩,⟨⟨(R u30 Z671 30),(R (R Z4739 u78 78) u102 102),(R u30 Z671 30),(R u30 Z671 30)⟩,⟨Z1570,(R (R Z5215 u91 91) u112 112),Z1570,Z1570⟩,⟨Z2585,Z6246,Z2585,Z2585⟩,⟨Z3675,(R Z7442 u16 16),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4002 u78 78) u102 102),Z7707,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z978 4),(R Z4850 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R (R Z5453 u91 91) u102 102),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R Z2881 u64 64),(R Z6782 u16 16),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z301,(R Z4226 u112 112),Z301,Z301⟩,⟨Z1160,Z4969,Z1160,Z1160⟩,⟨Z2149,Z5580,Z2149,Z2149⟩,⟨(R u124 Z3099 124),(R Z7028 u111 111),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z512,Z4534,Z512,Z512⟩,⟨(R u124 Z1435 124),Z5105,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),(R Z5852 u112 112),(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,⟨Z3428,(R Z7282 u64 64),Z3428,Z3428⟩⟩,⟨⟨Z732,(R Z4758 u78 78),Z732,Z732⟩,⟨(R u32 (R u30 Z1617 30) 32),(R (R Z5251 u102 102) u112 112),(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨Z2663,Z6350,Z2663,Z2663⟩,⟨Z3732,(R Z7469 u16 16),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4042 u78 78),(R Z7791 u111 111),(R u4 Z154 4)⟩,⟨(R u68 Z1015 68),(R Z4871 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1986,(R (R Z5495 u91 91) u120 120),Z1986,Z1986⟩,⟨(R u121 Z2943 121),Z6851,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z333,(R Z4300 u120 120),Z333,Z333⟩,⟨(R u32 Z1197 32),(R Z5005 u112 112),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2180,(R (R Z5673 u102 102) u112 112),Z2180,Z2180⟩,⟨(R (R Z3207 u94 94) u125 125),(R Z7080 u16 16),(R (R Z3207 u94 94) u125 125),(R (R Z3207 u94 94) u125 125)⟩⟩,⟨⟨(R u4 Z560 4),Z4604,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u30 Z1505 30),(R Z5137 u102 102),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R (R (R Z2400 u78 78) u102 102) u112 112),Z5986,(R (R (R Z2400 u78 78) u102 102) u112 112),(R (R (R Z2400 u78 78) u102 102) u112 112)⟩,⟨Z3503,(R Z7367 u111 111),Z3503,Z3503⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R Z4778 u78 78),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R Z1761 u102 102),(R (R Z5323 u91 91) u120 120),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u53 Z2728 53),Z6462,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3792,(R (R (R Z7487 u16 16) u64 64) u111 111),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4114,(R Z7824 u111 111),(R u68 Z172 68)⟩,⟨(R u30 Z1084 30),(R (R Z4900 u78 78) u120 120),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R Z2029 u111 111),(R Z5531 u102 102),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2979 121),(R Z6917 u16 16),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4368 u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1271 121),(R Z5047 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2217,(R Z5721 u120 120),Z2217,Z2217⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z7151 u64 64),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z637,Z4690,Z637,Z637⟩,⟨Z1553,(R Z5176 u112 112),Z1553,Z1553⟩,⟨(R Z2475 u64 64),Z6122,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3596,(R (R Z7420 u16 16) u111 111),Z3596,Z3596⟩⟩,⟨⟨Z887,(R Z4798 u78 78),Z887,Z887⟩,⟨Z1813,(R Z5362 u102 102),Z1813,Z1813⟩,⟨(R u53 Z2754 53),(R Z6618 u111 111),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3854,(R Z7620 u111 111),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3977 u78 78),(R Z7677 u64 64),(R u65 Z25 65)⟩,⟨Z941,(R Z4824 u78 78),Z941,Z941⟩,⟨(R u68 Z1857 68),(R Z5421 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2819 53),(R (R Z6706 u64 64) u111 111),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z249,(R Z4175 u120 120),Z249,Z249⟩,⟨Z1132,(R Z4945 u112 112),Z1132,Z1132⟩,⟨(R u121 Z2117 121),Z5558,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u124 Z3087 124),Z7002,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z459,(R Z4480 u102 102),Z459,Z459⟩,⟨(R Z1340 u94 94),(R Z5084 u120 120),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2270,(R Z5800 u112 112),Z2270,Z2270⟩,⟨Z3385,Z7220,Z3385,Z3385⟩⟩,⟨⟨Z717,(R (R Z4744 u78 78) u112 112),Z717,Z717⟩,⟨Z1593,(R Z5223 u102 102),Z1593,Z1593⟩,⟨Z2610,(R Z6298 u16 16),Z2610,Z2610⟩,⟨Z3683,(R Z7455 u16 16),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4010 u78 78),(R Z7715 u111 111),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z986 4),(R (R Z4855 u78 78) u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1939,(R (R Z5466 u91 91) u112 112),Z1939,Z1939⟩,⟨(R u57 Z2917 57),(R Z6788 u16 16),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z306,Z4246,Z306,Z306⟩,⟨Z1165,Z4974,Z1165,Z1165⟩,⟨Z2157,(R Z5653 u102 102),Z2157,Z2157⟩,⟨(R u124 Z3103 124),(R Z7050 u111 111),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z518,Z4546,Z518,Z518⟩,⟨Z1473,Z5110,Z1473,Z1473⟩,⟨Z2348,(R Z5864 u120 120),Z2348,Z2348⟩,⟨Z3446,(R Z7289 u64 64),Z3446,Z3446⟩⟩,⟨⟨Z737,(R Z4763 u78 78),Z737,Z737⟩,⟨(R u65 Z1692 65),(R Z5264 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2669,Z6378,Z2669,Z2669⟩,⟨Z3759,(R Z7474 u16 16),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4060,Z7803,(R u68 Z160 68)⟩,⟨(R u53 Z1038 53),(R (R Z4883 u78 78) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2000,(R Z5501 u91 91),Z2000,Z2000⟩,⟨(R u57 Z2951 57),(R Z6862 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4322 u91 91) u102 102),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1229 u96 96),Z5019,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2185,(R Z5678 u102 102),Z2185,Z2185⟩,⟨(R Z3233 u64 64),Z7112,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),Z4618,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u30 Z1509 30),(R Z5144 u120 120),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2409,Z6006,Z2409,Z2409⟩,⟨Z3539,(R Z7397 u64 64),Z3539,Z3539⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z4783 u78 78),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1765,(R Z5333 u112 112),Z1765,Z1765⟩,⟨(R u117 Z2737 117),(R Z6481 u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3823,(R Z7511 u64 64),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4122,(R (R Z7831 u64 64) u111 111),(R u1 Z176 1)⟩,⟨(R u30 Z1093 30),Z4912,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2038,Z5536,Z2038,Z2038⟩,⟨(R u57 Z3010 57),(R Z6935 u16 16),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4382,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1288,Z5056,Z1288,Z1288⟩,⟨Z2225,(R Z5736 u112 112),Z2225,Z2225⟩,⟨Z3337,(R Z7172 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u109 Z641 109),Z4706,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u32 Z1557 32),Z5181,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R Z2480 u16 16) u64 64),Z6162,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3619,(R Z7425 u16 16),Z3619,Z3619⟩⟩,⟨⟨Z897,(R (R Z4803 u78 78) u91 91),Z897,Z897⟩,⟨Z1817,Z5372,Z1817,Z1817⟩,⟨(R u53 Z2758 53),Z6634,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3873,Z7652,Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3878,Z7661,(R u1 Z10 1)⟩,⟨Z908,(R (R (R Z4809 u78 78) u91 91) u120 120),Z908,Z908⟩,⟨(R u4 Z1828 4),Z5388,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2784 117),(R Z6662 u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4142 u102 102),(R Z7837 u111 111),(R u65 Z207 65)⟩,⟨Z1114,Z4920,Z1114,Z1114⟩,⟨Z2056,Z5542,Z2056,Z2056⟩,⟨(R u57 Z3015 57),(R (R Z6943 u16 16) u111 111),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4402,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1316,Z5064,Z1316,Z1316⟩,⟨(R Z2238 u111 111),(R Z5748 u120 120),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3353,(R Z7190 u16 16),Z3353,Z3353⟩⟩,⟨⟨(R u30 Z658 30),Z4730,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u32 Z1562 32),(R Z5189 u120 120),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6202,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3642,(R Z7432 u16 16),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3986 u78 78),(R Z7684 u64 64),(R u65 Z30 65)⟩,⟨Z966,(R (R (R Z4842 u78 78) u102 102) u112 112),Z966,Z966⟩,⟨(R u68 Z1864 68),(R (R Z5427 u91 91) u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2844 117),(R Z6749 u16 16),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4196 u91 91),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1150,(R (R Z4959 u91 91) u112 112),Z1150,Z1150⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5571 u112 112),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u124 Z3092 124),Z7010,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4510 u102 102),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1363,(R (R Z5095 u91 91) u112 112),Z1363,Z1363⟩,⟨(R u124 Z2284 124),(R Z5813 u120 120),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3415,Z7242,Z3415,Z3415⟩⟩,⟨⟨Z722,(R Z4750 u78 78),Z722,Z722⟩,⟨(R (R Z1601 u91 91) u96 96),Z5229,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2635,(R Z6322 u16 16),Z2635,Z2635⟩,⟨Z3710,(R Z7462 u16 16),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4024 u78 78) u112 112),(R Z7729 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1002 68),(R Z4862 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1948,(R Z5476 u91 91),Z1948,Z1948⟩,⟨(R u121 Z2932 121),(R Z6805 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z322,Z4272,Z322,Z322⟩,⟨Z1179,(R Z4992 u102 102),Z1179,Z1179⟩,⟨Z2169,(R Z5663 u102 102),Z2169,Z2169⟩,⟨Z3158,(R Z7071 u16 16),Z3158,Z3158⟩⟩,⟨⟨Z541,(R Z4564 u112 112),Z541,Z541⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5128 u102 102),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2363,Z5958,Z2363,Z2363⟩,⟨Z3489,(R Z7301 u16 16),Z3489,Z3489⟩⟩,⟨⟨Z748,(R (R Z4769 u78 78) u91 91),Z748,Z748⟩,⟨Z1717,(R Z5296 u112 112),Z1717,Z1717⟩,⟨(R u124 Z2701 124),Z6414,(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3778,(R Z7479 u16 16),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4088,Z7810,(R u68 Z165 68)⟩,⟨(R u117 Z1062 117),(R (R Z4890 u78 78) u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2010,(R Z5521 u102 102),Z2010,Z2010⟩,⟨(R u57 Z2956 57),(R (R Z6882 u64 64) u111 111),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4342 u91 91) u112 112),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5036 u112 112),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2194,(R (R Z5698 u102 102) u120 120),Z2194,Z2194⟩,⟨Z3246,Z7124,Z3246,Z3246⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4658 u112 112) u120 120),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 (R u30 Z1514 30) 32),(R Z5158 u112 112),(R u32 (R u30 Z1514 30) 32),(R u32 (R u30 Z1514 30) 32)⟩,⟨Z2420,Z6050,Z2420,Z2420⟩,⟨Z3577,(R Z7407 u16 16),Z3577,Z3577⟩⟩,⟨⟨(R u65 Z849 65),(R Z4789 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1789,Z5339,Z1789,Z1789⟩,⟨(R u117 Z2744 117),Z6510,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3830,Z7572,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3882,Z7667,(R u1 Z15 1)⟩,⟨Z915,(R Z4815 u78 78),Z915,Z915⟩,⟨(R u4 Z1836 4),Z5403,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2806,(R Z6671 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z214 65),Z4156,(R (R Z7847 u64 64) u111 111),(R u65 Z214 65)⟩,⟨(R Z1123 u94 94),Z4926,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R (R Z2080 u102 102) u112 112) u120 120),(R Z5547 u120 120),(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R (R Z2080 u102 102) u112 112) u120 120)⟩,⟨(R u121 Z3036 121),Z6975,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4408 u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1329,Z5072,Z1329,Z1329⟩,⟨Z2242,(R Z5772 u112 112),Z2242,Z2242⟩,⟨Z3372,(R Z7195 u16 16),Z3372,Z3372⟩⟩,⟨⟨(R u30 Z662 30),(R Z4735 u78 78),(R u30 Z662 30),(R u30 Z662 30)⟩,⟨Z1566,(R Z5201 u112 112),Z1566,Z1566⟩,⟨Z2581,(R Z6222 u111 111),Z2581,Z2581⟩,⟨Z3649,(R Z7439 u16 16),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3992 u78 78) u91 91),Z7703,(R u65 Z34 65)⟩,⟨Z970,(R (R Z4847 u78 78) u102 102),Z970,Z970⟩,⟨(R u117 (R u109 Z1911 109) 117),(R (R Z5448 u91 91) u102 102),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u117 Z2848 117),(R Z6779 u16 16),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z281,Z4214,Z281,Z281⟩,⟨Z1155,(R Z4965 u91 91),Z1155,Z1155⟩,⟨Z2143,Z5576,Z2143,Z2143⟩,⟨(R u124 Z3096 124),Z7023,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4526 u112 112),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u32 Z1395 32),(R Z5101 u91 91),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u109 Z2330 109),(R Z5845 u112 112),(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3424,(R Z7275 u111 111),Z3424,Z3424⟩⟩,⟨⟨(R Z728 u16 16),(R Z4754 u78 78),(R Z728 u16 16),(R Z728 u16 16)⟩,⟨(R u32 (R u30 Z1607 30) 32),Z5234,(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨Z2659,(R (R Z6338 u16 16) u111 111),Z2659,Z2659⟩,⟨Z3721,(R Z7466 u16 16),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4032 u78 78),(R Z7784 u111 111),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1010 68),(R Z4867 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1981,(R (R Z5492 u91 91) u112 112),Z1981,Z1981⟩,⟨(R u121 Z2937 121),(R Z6828 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z329,Z4290,Z329,Z329⟩,⟨(R u32 Z1184 32),(R Z5000 u102 102),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2176,(R (R Z5668 u102 102) u120 120),Z2176,Z2176⟩,⟨Z3198,(R Z7077 u16 16),Z3198,Z3198⟩⟩,⟨⟨(R u4 Z548 4),(R Z4594 u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 (R u30 Z1502 30) 32),(R Z5133 u102 102),(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨Z2367,Z5974,Z2367,Z2367⟩,⟨Z3498,(R Z7305 u16 16),Z3498,Z3498⟩⟩,⟨⟨(R Z756 u111 111),(R Z4774 u78 78),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1736,(R Z5309 u120 120),Z1736,Z1736⟩,⟨(R u53 Z2721 53),Z6442,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3786,(R Z7484 u16 16),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4104,(R Z7820 u111 111),(R u68 Z169 68)⟩,⟨(R u117 Z1069 117),(R Z4896 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2026,(R Z5527 u102 102),Z2026,Z2026⟩,⟨(R u124 (R u121 Z2976 121) 124),Z6904,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4356 u91 91) u120 120),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 Z1248 57),(R Z5043 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2210,(R Z5718 u112 112),Z2210,Z2210⟩,⟨(R (R Z3261 u111 111) u125 125),(R Z7142 u111 111),(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨Z599,(R Z4672 u112 112),Z599,Z599⟩,⟨(R u30 Z1518 30),Z5164,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2456,Z6078,Z2456,Z2456⟩,⟨Z3586,(R Z7412 u16 16),Z3586,Z3586⟩⟩,⟨⟨Z864,(R Z4794 u78 78),Z864,Z864⟩,⟨Z1803,(R (R Z5356 u102 102) u112 112),Z1803,Z1803⟩,⟨(R u117 Z2751 117),Z6602,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3837,(R Z7602 u111 111),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,Z7674,(R u65 Z22 65)⟩,⟨Z935,(R Z4820 u78 78),Z935,Z935⟩,⟨(R u68 Z1851 68),(R Z5414 u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2810 53),(R Z6690 u111 111),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z228,Z4168,Z228,Z228⟩,⟨(R Z1127 u94 94),(R Z4937 u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2086 57),Z5554,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u124 Z3084 124),Z6985,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z440,(R Z4472 u102 102),Z440,Z440⟩,⟨(R Z1337 u94 94),Z5078,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2266 u60 60),Z5788,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3380,(R (R Z7199 u16 16) u111 111),Z3380,Z3380⟩⟩,⟨⟨(R u30 Z672 30),(R Z4740 u78 78),(R u30 Z672 30),(R u30 Z672 30)⟩,⟨Z1571,(R (R Z5218 u91 91) u120 120),Z1571,Z1571⟩,⟨Z2599,Z6262,Z2599,Z2599⟩,⟨Z3677,(R (R Z7443 u16 16) u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4004 u78 78) u102 102),Z7708,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z980 4),(R (R Z4852 u78 78) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1928,(R Z5458 u91 91),Z1928,Z1928⟩,⟨(R Z2883 u64 64),(R Z6784 u16 16),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z302,Z4230,Z302,Z302⟩,⟨Z1161,Z4970,Z1161,Z1161⟩,⟨Z2151,(R Z5582 u120 120),Z2151,Z2151⟩,⟨(R u124 Z3100 124),(R Z7031 u111 111),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z514,Z4536,Z514,Z514⟩,⟨(R u124 Z1436 124),Z5106,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),Z5856,(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,⟨Z3430,(R Z7284 u111 111),Z3430,Z3430⟩⟩,⟨⟨Z733,(R Z4759 u78 78),Z733,Z733⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R Z5254 u102 102) u120 120),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨Z2665,Z6354,Z2665,Z2665⟩,⟨Z3753,(R Z7470 u16 16),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4044 u78 78),(R (R Z7795 u64 64) u111 111),(R u4 Z156 4)⟩,⟨(R u68 Z1016 68),(R (R Z4872 u78 78) u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1992,(R Z5497 u91 91),Z1992,Z1992⟩,⟨(R u121 Z2944 121),(R Z6853 u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z334,Z4306,Z334,Z334⟩,⟨Z1205,(R Z5008 u120 120),Z1205,Z1205⟩,⟨Z2181,(R Z5674 u102 102),Z2181,Z2181⟩,⟨(R (R Z3209 u94 94) u125 125),(R (R Z7081 u16 16) u64 64),(R (R Z3209 u94 94) u125 125),(R (R Z3209 u94 94) u125 125)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4606 u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u30 Z1506 30),Z5139,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2406,Z5994,Z2406,Z2406⟩,⟨Z3505,(R Z7369 u64 64),Z3505,Z3505⟩⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R Z4779 u78 78),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨Z1762,(R Z5326 u91 91),Z1762,Z1762⟩,⟨(R u53 Z2729 53),Z6466,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3801,(R (R Z7488 u16 16) u64 64),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4116,(R Z7826 u64 64),(R u68 Z173 68)⟩,⟨(R u30 Z1087 30),(R Z4903 u78 78),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2030,Z5532,Z2030,Z2030⟩,⟨(R u121 Z2980 121),Z6923,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4374 u102 102),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1279 121),Z5049,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2219,Z5723,Z2219,Z2219⟩,⟨Z3319,Z7159,Z3319,Z3319⟩⟩,⟨⟨(R u109 Z638 109),Z4692,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u32 Z1554 32),(R Z5177 u112 112),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R Z2477 u16 16) u64 64),Z6126,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3613,(R Z7421 u16 16),Z3613,Z3613⟩⟩,⟨⟨Z888,(R (R Z4799 u78 78) u91 91),Z888,Z888⟩,⟨Z1814,(R Z5366 u112 112),Z1814,Z1814⟩,⟨(R u53 Z2755 53),Z6622,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3861,(R Z7622 u64 64),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3978 u78 78),Z7678,(R u65 Z26 65)⟩,⟨Z942,(R Z4825 u78 78),Z942,Z942⟩,⟨(R u68 Z1859 68),(R Z5422 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2820 53),(R Z6710 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z250,Z4182,Z250,Z250⟩,⟨Z1134,(R Z4948 u120 120),Z1134,Z1134⟩,⟨(R u121 Z2119 121),(R Z5566 u112 112),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u124 Z3088 124),Z7003,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z461,(R (R Z4488 u102 102) u112 112),Z461,Z461⟩,⟨Z1346,Z5086,Z1346,Z1346⟩,⟨(R u124 Z2271 124),(R Z5801 u112 112),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3386,Z7229,Z3386,Z3386⟩⟩,⟨⟨Z718,(R Z4745 u78 78),Z718,Z718⟩,⟨Z1594,Z5224,Z1594,Z1594⟩,⟨Z2611,(R Z6302 u16 16),Z2611,Z2611⟩,⟨Z3684,(R Z7456 u16 16),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4012 u78 78),Z7719,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z987 4),(R Z4857 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1942,(R (R Z5469 u91 91) u120 120),Z1942,Z1942⟩,⟨(R u57 Z2920 57),(R Z6789 u16 16),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z310,Z4250,Z310,Z310⟩,⟨Z1172,(R Z4975 u120 120),Z1172,Z1172⟩,⟨Z2161,(R Z5654 u102 102),Z2161,Z2161⟩,⟨(R u124 Z3104 124),(R Z7053 u16 16),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z523,Z4548,Z523,Z523⟩,⟨Z1485,(R Z5111 u120 120),Z1485,Z1485⟩,⟨Z2359,(R Z5865 u120 120),Z2359,Z2359⟩,⟨Z3460,(R (R Z7291 u64 64) u111 111),Z3460,Z3460⟩⟩,⟨⟨Z739,(R (R Z4764 u78 78) u120 120),Z739,Z739⟩,⟨(R u65 Z1694 65),Z5266,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2672,Z6394,Z2672,Z2672⟩,⟨Z3761,(R Z7475 u16 16),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4076 u102 102),(R Z7805 u111 111),(R u68 Z161 68)⟩,⟨(R u117 Z1053 117),(R (R Z4884 u78 78) u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2001,(R Z5502 u91 91),Z2001,Z2001⟩,⟨(R u57 Z2952 57),(R Z6871 u111 111),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4328 u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5022 u112 112),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2186,(R Z5679 u102 102),Z2186,Z2186⟩,⟨(R Z3234 u64 64),(R Z7117 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),Z4620,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u30 Z1510 30),Z5146,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2410,Z6010,Z2410,Z2410⟩,⟨Z3540,(R Z7398 u16 16),Z3540,Z3540⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4784 u78 78) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1770,Z5334,Z1770,Z1770⟩,⟨(R u117 Z2738 117),Z6486,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3826,Z7514,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4124,Z7833,(R u1 Z180 1)⟩,⟨Z1099,(R Z4914 u112 112),Z1099,Z1099⟩,⟨Z2044,Z5537,Z2044,Z2044⟩,⟨(R u57 Z3011 57),(R Z6937 u16 16),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4388,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u30 Z1299 30),Z5057,(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2230,(R Z5737 u112 112),Z2230,Z2230⟩,⟨Z3339,(R Z7173 u16 16),Z3339,Z3339⟩⟩,⟨⟨(R u109 Z644 109),Z4708,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u32 Z1558 32),Z5182,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6174 u16 16),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3620,(R Z7428 u16 16),Z3620,Z3620⟩⟩,⟨⟨Z899,(R (R Z4804 u78 78) u91 91),Z899,Z899⟩,⟨Z1818,(R Z5375 u112 112),Z1818,Z1818⟩,⟨(R u53 Z2759 53),Z6638,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3874,Z7655,Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3879,Z7663,(R u1 Z12 1)⟩,⟨Z911,(R (R Z4811 u78 78) u91 91),Z911,Z911⟩,⟨(R u4 Z1831 4),(R (R Z5399 u112 112) u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2786 117),Z6666,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z208 65),Z4148,(R Z7839 u64 64),(R u65 Z208 65)⟩,⟨Z1115,Z4921,Z1115,Z1115⟩,⟨(R (R (R Z2077 u102 102) u112 112) u120 120),(R Z5544 u112 112),(R (R (R Z2077 u102 102) u112 112) u120 120),(R (R (R Z2077 u102 102) u112 112) u120 120)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z6944 u16 16),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4405 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1317,(R Z5066 u112 112),Z1317,Z1317⟩,⟨Z2239,(R Z5749 u120 120),Z2239,Z2239⟩,⟨Z3355,(R Z7191 u16 16),Z3355,Z3355⟩⟩,⟨⟨Z659,Z4732,Z659,Z659⟩,⟨(R u32 Z1563 32),Z5192,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6206,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3644,(R (R Z7433 u16 16) u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3987 u78 78),(R (R Z7686 u64 64) u111 111),(R u65 Z31 65)⟩,⟨(R Z967 u91 91),(R (R Z4843 u78 78) u102 102),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1871,(R Z5429 u91 91),Z1871,Z1871⟩,⟨(R u117 Z2845 117),Z6758,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),Z4198,(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨Z1151,(R Z4960 u91 91),Z1151,Z1151⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5572,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u124 Z3093 124),(R Z7013 u111 111),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4512 u102 102),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1364,(R Z5096 u91 91),Z1364,Z1364⟩,⟨(R Z2290 u112 112),Z5816,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3417,(R Z7262 u111 111),Z3417,Z3417⟩⟩,⟨⟨Z723,(R Z4751 u78 78),Z723,Z723⟩,⟨(R (R Z1602 u91 91) u96 96),Z5230,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2639,(R Z6326 u16 16),Z2639,Z2639⟩,⟨Z3712,(R Z7463 u16 16),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4026 u78 78),(R (R Z7731 u64 64) u111 111),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1004 68),(R Z4863 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1949,(R (R Z5477 u91 91) u120 120),Z1949,Z1949⟩,⟨(R u121 Z2933 121),Z6821,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z323,Z4274,Z323,Z323⟩,⟨Z1180,(R Z4993 u102 102),Z1180,Z1180⟩,⟨Z2173,(R (R Z5665 u102 102) u112 112),Z2173,Z2173⟩,⟨(R Z3179 u64 64),(R Z7073 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4574 u120 120),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5129 u102 102),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2364,Z5962,Z2364,Z2364⟩,⟨Z3491,(R Z7302 u16 16),Z3491,Z3491⟩⟩,⟨⟨(R Z753 u111 111),(R Z4770 u78 78),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1723,(R Z5297 u112 112),Z1723,Z1723⟩,⟨(R u124 Z2706 124),Z6418,(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3780,(R (R Z7480 u16 16) u111 111),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4094 u112 112),(R Z7812 u111 111),(R u68 Z166 68)⟩,⟨(R u117 Z1064 117),(R Z4892 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2013,(R Z5522 u102 102),Z2013,Z2013⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z6883 u64 64),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4346 u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1235,(R (R Z5038 u112 112) u120 120),Z1235,Z1235⟩,⟨Z2196,(R (R Z5703 u102 102) u120 120),Z2196,Z2196⟩,⟨(R (R Z3258 u111 111) u125 125),Z7126,(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4660 u112 112) u120 120),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 (R u30 Z1515 30) 32),Z5159,(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨Z2421,Z6054,Z2421,Z2421⟩,⟨Z3579,(R Z7409 u16 16),Z3579,Z3579⟩⟩,⟨⟨(R u65 Z851 65),(R Z4790 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1796,(R Z5352 u102 102),Z1796,Z1796⟩,⟨(R u117 Z2745 117),Z6526,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3831,Z7576,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3883,(R Z7670 u111 111),(R u1 Z18 1)⟩,⟨Z916,(R Z4816 u78 78),Z916,Z916⟩,⟨(R u4 Z1837 4),Z5407,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2807 53),Z6674,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4162 u112 112),(R (R Z7850 u64 64) u111 111),(R u65 Z218 65)⟩,⟨(R Z1124 u94 94),(R Z4933 u120 120),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2081 u112 112) u120 120),Z5549,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u121 Z3037 121),Z6976,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4414,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1330,Z5074,Z1330,Z1330⟩,⟨Z2243,(R Z5773 u112 112),Z2243,Z2243⟩,⟨Z3373,(R Z7196 u16 16),Z3373,Z3373⟩⟩,⟨⟨(R u30 Z669 30),(R (R Z4736 u78 78) u91 91),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1567,(R Z5204 u120 120),Z1567,Z1567⟩,⟨Z2582,Z6226,Z2582,Z2582⟩,⟨Z3651,(R Z7440 u16 16),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z3994 u78 78),(R Z7704 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z973 4),(R (R Z4848 u78 78) u102 102),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1913 117),(R (R (R Z5450 u91 91) u102 102) u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2878,(R Z6780 u16 16),Z2878,Z2878⟩⟩,⟨⟨Z291,Z4218,Z291,Z291⟩,⟨Z1157,(R Z4967 u102 102),Z1157,Z1157⟩,⟨Z2145,(R Z5577 u120 120),Z2145,Z2145⟩,⟨(R u124 Z3097 124),(R Z7024 u111 111),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z493,(R Z4528 u112 112),Z493,Z493⟩,⟨(R u32 Z1399 32),(R Z5103 u102 102),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u109 Z2339 109),(R (R Z5848 u112 112) u120 120),(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3425,Z7279,Z3425,Z3425⟩⟩,⟨⟨(R Z729 u16 16),(R (R Z4756 u78 78) u102 102),(R Z729 u16 16),(R Z729 u16 16)⟩,⟨(R u32 (R u30 Z1608 30) 32),(R Z5247 u102 102),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨Z2660,(R Z6342 u16 16),Z2660,Z2660⟩,⟨Z3725,(R (R Z7467 u16 16) u64 64),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4034 u78 78) u120 120),Z7785,(R u4 Z152 4)⟩,⟨(R u68 Z1012 68),(R (R Z4869 u78 78) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1982,(R (R Z5493 u91 91) u112 112),Z1982,Z1982⟩,⟨(R u121 Z2938 121),Z6833,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z330,Z4294,Z330,Z330⟩,⟨Z1186,(R Z5001 u102 102),Z1186,Z1186⟩,⟨Z2177,(R Z5670 u102 102),Z2177,Z2177⟩,⟨(R Z3205 u125 125),(R Z7078 u16 16),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4596 u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 (R u30 Z1503 30) 32),(R (R Z5134 u102 102) u120 120),(R u32 (R u30 Z1503 30) 32),(R u32 (R u30 Z1503 30) 32)⟩,⟨Z2368,Z5978,Z2368,Z2368⟩,⟨Z3500,(R (R Z7306 u16 16) u64 64),Z3500,Z3500⟩⟩,⟨⟨(R Z757 u111 111),(R Z4775 u78 78),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1746,(R Z5317 u91 91),Z1746,Z1746⟩,⟨(R u53 Z2724 53),(R Z6446 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3787,(R (R Z7485 u16 16) u64 64),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4106 u120 120),Z7821,(R u68 Z170 68)⟩,⟨Z1076,(R Z4897 u78 78),Z1076,Z1076⟩,⟨(R Z2027 u111 111),(R (R Z5528 u102 102) u120 120),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 Z2977 121),Z6908,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4362 u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1268 121),Z5045,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2212,Z5719,Z2212,Z2212⟩,⟨(R (R Z3263 u111 111) u125 125),(R Z7144 u64 64),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨Z602,(R Z4678 u120 120),Z602,Z602⟩,⟨(R u30 Z1519 30),(R Z5172 u112 112),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2459,(R Z6110 u16 16),Z2459,Z2459⟩,⟨Z3591,(R Z7414 u16 16),Z3591,Z3591⟩⟩,⟨⟨Z882,(R (R Z4795 u78 78) u120 120),Z882,Z882⟩,⟨Z1805,(R (R Z5359 u102 102) u120 120),Z1805,Z1805⟩,⟨(R (R u117 Z2752 117) u125 125),Z6606,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,⟨Z3839,(R Z7604 u64 64),Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3974 u78 78),(R Z7675 u111 111),(R u65 Z23 65)⟩,⟨Z938,(R Z4821 u78 78),Z938,Z938⟩,⟨(R u68 Z1853 68),Z5417,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2817 53),Z6694,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z243,Z4170,Z243,Z243⟩,⟨(R Z1128 u94 94),Z4938,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2112 121),(R Z5555 u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u124 Z3085 124),Z6986,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z447,(R Z4474 u102 102),Z447,Z447⟩,⟨Z1338,(R Z5081 u112 112),Z1338,Z1338⟩,⟨(R Z2267 u60 60),(R Z5797 u112 112),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3382,(R Z7200 u16 16),Z3382,Z3382⟩⟩,⟨⟨Z705,(R Z4741 u78 78),Z705,Z705⟩,⟨Z1572,(R Z5220 u91 91),Z1572,Z1572⟩,⟨Z2607,Z6286,Z2607,Z2607⟩,⟨Z3680,(R Z7453 u16 16),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4006 u78 78),Z7710,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z982 4),(R Z4853 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1935,(R (R Z5460 u91 91) u120 120),Z1935,Z1935⟩,⟨(R u57 Z2914 57),(R Z6785 u16 16),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z303,(R Z4238 u120 120),Z303,Z303⟩,⟨Z1163,(R Z4972 u112 112),Z1163,Z1163⟩,⟨Z2154,(R Z5583 u120 120),Z2154,Z2154⟩,⟨(R u124 Z3101 124),(R (R Z7035 u64 64) u111 111),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z515,(R Z4538 u120 120),Z515,Z515⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5108 u112 112),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z5858 u120 120),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3441,(R Z7286 u64 64),Z3441,Z3441⟩⟩,⟨⟨Z734,(R (R Z4761 u78 78) u112 112),Z734,Z734⟩,⟨(R u1 Z1663 1),Z5259,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2666,Z6358,Z2666,Z2666⟩,⟨Z3756,(R (R Z7471 u16 16) u111 111),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4046 u78 78),Z7797,(R u4 Z157 4)⟩,⟨Z1023,(R Z4874 u78 78),Z1023,Z1023⟩,⟨Z1995,(R Z5498 u91 91),Z1995,Z1995⟩,⟨(R (R u121 Z2945 121) u125 125),(R Z6855 u64 64),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u4 Z335 4),Z4312,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1209,Z5011,Z1209,Z1209⟩,⟨Z2183,(R Z5675 u102 102),Z2183,Z2183⟩,⟨Z3211,Z7084,Z3211,Z3211⟩⟩,⟨⟨(R u4 Z566 4),(R Z4608 u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u30 Z1507 30),(R Z5141 u112 112),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2407,Z5998,Z2407,Z2407⟩,⟨Z3531,(R Z7387 u64 64),Z3531,Z3531⟩⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R (R Z4780 u78 78) u120 120),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R Z1763 u102 102),Z5329,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u53 Z2735 53),Z6470,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3803,Z7499,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4118,(R Z7827 u111 111),(R u68 Z174 68)⟩,⟨Z1088,Z4904,Z1088,Z1088⟩,⟨Z2032,Z5533,Z2032,Z2032⟩,⟨(R u121 Z2981 121),(R Z6933 u16 16),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z384,(R Z4376 u102 102),Z384,Z384⟩,⟨(R u121 Z1280 121),(R Z5052 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2223,Z5724,Z2223,Z2223⟩,⟨Z3325,(R Z7160 u111 111),Z3325,Z3325⟩⟩,⟨⟨Z639,(R Z4696 u120 120),Z639,Z639⟩,⟨(R u32 Z1555 32),Z5178,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R Z2478 u16 16) u64 64),Z6138,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3614,(R (R Z7422 u16 16) u64 64),Z3614,Z3614⟩⟩,⟨⟨Z890,(R (R (R Z4801 u78 78) u91 91) u102 102),Z890,Z890⟩,⟨Z1815,(R Z5369 u120 120),Z1815,Z1815⟩,⟨(R u53 Z2756 53),(R Z6626 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3866,Z7634,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3980 u78 78),(R Z7679 u111 111),(R u65 Z27 65)⟩,⟨Z950,(R (R Z4838 u78 78) u102 102),Z950,Z950⟩,⟨(R u68 Z1860 68),(R (R Z5424 u91 91) u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2821 53),(R Z6716 u16 16),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z251,Z4186,Z251,Z251⟩,⟨Z1135,Z4950,Z1135,Z1135⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z5567 u112 112),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u124 Z3089 124),(R Z7006 u111 111),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z462,(R Z4490 u102 102),Z462,Z462⟩,⟨Z1347,Z5087,Z1347,Z1347⟩,⟨(R u124 Z2276 124),Z5802,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3390,Z7230,Z3390,Z3390⟩⟩,⟨⟨Z719,(R Z4746 u78 78),Z719,Z719⟩,⟨Z1595,Z5225,Z1595,Z1595⟩,⟨Z2613,(R Z6306 u16 16),Z2613,Z2613⟩,⟨Z3686,(R Z7457 u16 16),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4014 u78 78),(R Z7720 u111 111),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z989 4),(R Z4858 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1945,(R Z5472 u91 91),Z1945,Z1945⟩,⟨(R u57 Z2928 57),(R (R Z6790 u16 16) u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z315,Z4252,Z315,Z315⟩,⟨Z1176,Z4977,Z1176,Z1176⟩,⟨Z2163,(R (R Z5656 u102 102) u112 112),Z2163,Z2163⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7068 u16 16),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z526,Z4550,Z526,Z526⟩,⟨Z1487,Z5113,Z1487,Z1487⟩,⟨Z2360,Z5868,Z2360,Z2360⟩,⟨Z3465,(R Z7295 u16 16),Z3465,Z3465⟩⟩,⟨⟨Z742,(R Z4766 u78 78),Z742,Z742⟩,⟨(R u65 Z1700 65),Z5275,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2678,(R Z6398 u64 64),Z2678,Z2678⟩,⟨Z3762,(R (R Z7476 u16 16) u111 111),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4080,Z7806,(R u68 Z162 68)⟩,⟨(R u117 Z1056 117),(R (R (R Z4885 u78 78) u112 112) u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2002,(R (R Z5504 u91 91) u120 120),Z2002,Z2002⟩,⟨(R u57 Z2953 57),(R Z6873 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4330 u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1231 u120 120),Z5024,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2187,(R (R (R Z5689 u102 102) u112 112) u120 120),Z2187,Z2187⟩,⟨(R Z3235 u64 64),Z7120,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4650 u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 (R u30 Z1511 30) 32),(R Z5150 u112 112),(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨Z2411,(R Z6018 u111 111),Z2411,Z2411⟩,⟨Z3543,(R Z7399 u16 16),Z3543,Z3543⟩⟩,⟨⟨(R u65 Z840 65),(R Z4785 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1782,Z5335,Z1782,Z1782⟩,⟨(R u117 Z2740 117),(R Z6490 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3827,Z7516,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4126,(R Z7834 u111 111),(R u1 Z186 1)⟩,⟨Z1103,Z4915,Z1103,Z1103⟩,⟨Z2047,(R Z5538 u120 120),Z2047,Z2047⟩,⟨(R u57 Z3012 57),(R Z6940 u16 16),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4394 u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u30 Z1300 30),Z5059,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2235,Z5741,Z2235,Z2235⟩,⟨Z3341,Z7179,Z3341,Z3341⟩⟩,⟨⟨(R u109 Z645 109),(R Z4714 u120 120),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R u32 Z1559 32),(R Z5183 u120 120),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6182,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3633,(R Z7429 u16 16),Z3633,Z3633⟩⟩,⟨⟨Z901,(R (R (R Z4806 u78 78) u91 91) u112 112),Z901,Z901⟩,⟨(R u4 Z1822 4),(R Z5378 u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2760 53),(R Z6642 u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3875,Z7656,Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3880,Z7665,(R u1 Z13 1)⟩,⟨Z913,(R (R Z4812 u78 78) u91 91),Z913,Z913⟩,⟨(R u4 Z1833 4),(R Z5401 u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2788 117),(R Z6669 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4150,(R (R Z7841 u64 64) u111 111),(R u65 Z212 65)⟩,⟨Z1118,(R Z4922 u91 91),Z1118,Z1118⟩,⟨(R (R Z2078 u102 102) u112 112),Z5545,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R (R Z6945 u16 16) u64 64),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4406 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1322,Z5067,Z1322,Z1322⟩,⟨(R Z2240 u111 111),(R Z5754 u112 112),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3357,(R Z7193 u16 16),Z3357,Z3357⟩⟩,⟨⟨(R u30 Z660 30),(R Z4733 u78 78),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1564,(R Z5193 u91 91),Z1564,Z1564⟩,⟨Z2560,Z6210,Z2560,Z2560⟩,⟨Z3645,(R Z7435 u16 16),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3988 u78 78),(R Z7687 u64 64),(R u65 Z32 65)⟩,⟨(R Z968 u91 91),(R (R Z4844 u78 78) u102 102),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u53 Z1874 53),(R Z5430 u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2846 117),(R Z6761 u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),(R Z4206 u102 102),(R (R Z279 u78 78) u102 102),(R (R Z279 u78 78) u102 102)⟩,⟨Z1153,(R (R Z4962 u91 91) u120 120),Z1153,Z1153⟩,⟨Z2136,(R Z5573 u120 120),Z2136,Z2136⟩,⟨(R u124 Z3094 124),(R Z7019 u111 111),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z490,Z4518,Z490,Z490⟩,⟨Z1367,(R (R Z5098 u91 91) u120 120),Z1367,Z1367⟩,⟨(R u109 Z2326 109),(R (R Z5839 u112 112) u120 120),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3420,(R Z7264 u64 64),Z3420,Z3420⟩⟩,⟨⟨Z724,(R Z4752 u78 78),Z724,Z724⟩,⟨(R Z1603 u96 96),(R Z5231 u120 120),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2648,(R Z6330 u16 16),Z2648,Z2648⟩,⟨Z3713,(R Z7464 u16 16),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4028 u78 78),Z7776,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1006 68),(R (R Z4864 u78 78) u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1950,(R (R Z5488 u91 91) u112 112),Z1950,Z1950⟩,⟨(R u121 Z2934 121),Z6823,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z327,Z4280,Z327,Z327⟩,⟨Z1181,(R (R Z4995 u102 102) u112 112),Z1181,Z1181⟩,⟨Z2174,(R Z5666 u102 102),Z2174,Z2174⟩,⟨Z3195,(R Z7074 u16 16),Z3195,Z3195⟩⟩,⟨⟨(R Z544 u91 91),Z4582,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R Z1499 u125 125),(R (R Z5131 u102 102) u112 112),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2365,Z5966,Z2365,Z2365⟩,⟨Z3493,(R Z7303 u16 16),Z3493,Z3493⟩⟩,⟨⟨(R Z754 u111 111),(R (R Z4772 u78 78) u102 102),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1729,Z5302,Z1729,Z1729⟩,⟨(R u124 Z2707 124),Z6426,(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3782,(R (R Z7482 u16 16) u64 64),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4096 u112 112),(R Z7814 u64 64),(R u68 Z167 68)⟩,⟨(R u117 Z1065 117),(R Z4893 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z2024 u111 111),(R Z5523 u102 102),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z6886 u16 16),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4352 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u57 Z1239 57),(R Z5040 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2198,(R (R Z5704 u102 102) u120 120),Z2198,Z2198⟩,⟨(R Z3259 u125 125),Z7139,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4666 u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 (R u30 Z1516 30) 32),(R Z5161 u120 120),(R u32 (R u30 Z1516 30) 32),(R u32 (R u30 Z1516 30) 32)⟩,⟨(R Z2423 u45 45),Z6066,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3581,(R (R Z7410 u16 16) u64 64),Z3581,Z3581⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4792 u78 78) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1797,(R Z5353 u102 102),Z1797,Z1797⟩,⟨(R u117 Z2747 117),Z6570,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3832,(R Z7577 u64 64),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3884,(R Z7672 u64 64),(R u65 Z20 65)⟩,⟨Z917,(R Z4817 u78 78),Z917,Z917⟩,⟨(R u4 Z1838 4),(R Z5408 u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2808 53),(R Z6678 u111 111),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4164 u112 112),(R Z7851 u64 64),(R u65 Z219 65)⟩,⟨Z1125,Z4935,Z1125,Z1125⟩,⟨(R (R (R Z2082 u102 102) u112 112) u120 120),Z5550,(R (R (R Z2082 u102 102) u112 112) u120 120),(R (R (R Z2082 u102 102) u112 112) u120 120)⟩,⟨(R u121 Z3039 121),(R Z6979 u111 111),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4416,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1335 u94 94),(R Z5076 u102 102),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2249,(R Z5779 u120 120),Z2249,Z2249⟩,⟨Z3375,(R Z7197 u16 16),Z3375,Z3375⟩⟩,⟨⟨Z670,(R Z4737 u78 78),Z670,Z670⟩,⟨Z1568,(R Z5208 u91 91),Z1568,Z1568⟩,⟨Z2583,(R Z6234 u16 16),Z2583,Z2583⟩,⟨Z3672,(R (R Z7441 u16 16) u111 111),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z3996 u78 78),Z7706,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z976 4),(R Z4849 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R (R Z5452 u91 91) u102 102),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R Z2880 u64 64),(R Z6781 u16 16),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z297,Z4220,Z297,Z297⟩,⟨Z1158,Z4968,Z1158,Z1158⟩,⟨Z2147,Z5579,Z2147,Z2147⟩,⟨(R u124 Z3098 124),(R Z7026 u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z503,Z4532,Z503,Z503⟩,⟨(R Z1418 u60 60),Z5104,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R Z5849 u112 112) u120 120),(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨Z3427,(R Z7280 u111 111),Z3427,Z3427⟩⟩,⟨⟨Z731,(R Z4757 u78 78),Z731,Z731⟩,⟨(R u32 Z1611 32),(R Z5248 u102 102),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2661,(R (R Z6346 u16 16) u64 64),Z2661,Z2661⟩,⟨Z3729,(R Z7468 u16 16),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4036 u78 78) u120 120),(R Z7786 u64 64),(R u4 Z153 4)⟩,⟨(R u68 Z1013 68),(R Z4870 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1984,(R Z5494 u91 91),Z1984,Z1984⟩,⟨(R u121 Z2942 121),Z6850,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z332,(R Z4298 u120 120),Z332,Z332⟩,⟨(R u32 Z1191 32),Z5003,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2178,(R Z5671 u102 102),Z2178,Z2178⟩,⟨(R (R Z3206 u94 94) u125 125),(R (R Z7079 u16 16) u111 111),(R (R Z3206 u94 94) u125 125),(R (R Z3206 u94 94) u125 125)⟩⟩,⟨⟨(R u4 Z555 4),Z4602,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 (R u30 Z1504 30) 32),(R Z5136 u102 102),(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨(R u109 Z2380 109),Z5982,(R u109 Z2380 109),(R u109 Z2380 109)⟩,⟨Z3501,(R Z7342 u64 64),Z3501,Z3501⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z4777 u78 78) u112 112),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R Z1760 u102 102),(R Z5322 u91 91),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u53 Z2725 53),Z6458,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3789,(R (R Z7486 u16 16) u111 111),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4108 u120 120),(R Z7822 u64 64),(R u68 Z171 68)⟩,⟨Z1079,(R (R Z4899 u78 78) u120 120),Z1079,Z1079⟩,⟨(R Z2028 u111 111),(R Z5530 u102 102),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u121 Z2978 121),(R Z6914 u111 111),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4366 u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1270 121),Z5046,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2215,Z5720,Z2215,Z2215⟩,⟨(R u124 Z3291 124),Z7148,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R Z621 u45 45),Z4686,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u30 Z1520 30),(R (R Z5174 u112 112) u120 120),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2465,Z6114,Z2465,Z2465⟩,⟨Z3594,(R Z7417 u16 16),Z3594,Z3594⟩⟩,⟨⟨Z885,(R Z4797 u78 78),Z885,Z885⟩,⟨Z1808,(R Z5361 u102 102),Z1808,Z1808⟩,⟨Z2753,Z6610,Z2753,Z2753⟩,⟨Z3840,(R Z7615 u111 111),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3976 u78 78),Z7676,(R u65 Z24 65)⟩,⟨Z940,(R (R Z4822 u78 78) u120 120),Z940,Z940⟩,⟨(R u68 Z1854 68),(R (R Z5419 u91 91) u102 102),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2818 53),(R Z6702 u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z248,(R Z4174 u120 120),Z248,Z248⟩,⟨Z1129,Z4941,Z1129,Z1129⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5557,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u124 Z3086 124),(R Z6989 u111 111),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z453,(R Z4478 u102 102),Z453,Z453⟩,⟨(R Z1339 u94 94),Z5082,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2268 u60 60),(R (R Z5798 u112 112) u120 120),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3384,(R (R Z7201 u16 16) u64 64),Z3384,Z3384⟩⟩,⟨⟨Z716,(R Z4742 u78 78),Z716,Z716⟩,⟨Z1573,(R Z5221 u91 91),Z1573,Z1573⟩,⟨Z2608,(R Z6294 u16 16),Z2608,Z2608⟩,⟨Z3682,(R Z7454 u16 16),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4008 u78 78),Z7712,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z984 4),(R Z4854 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1937,(R Z5462 u91 91),Z1937,Z1937⟩,⟨(R u57 Z2916 57),(R Z6787 u16 16),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z304,(R Z4240 u120 120),Z304,Z304⟩,⟨Z1164,Z4973,Z1164,Z1164⟩,⟨Z2156,Z5586,Z2156,Z2156⟩,⟨(R u124 Z3102 124),(R Z7038 u16 16),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z517,(R Z4540 u120 120),Z517,Z517⟩,⟨Z1447,Z5109,Z1447,Z1447⟩,⟨(R (R (R u109 Z2347 109) u111 111) u125 125),(R Z5859 u120 120),(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R u109 Z2347 109) u111 111) u125 125)⟩,⟨Z3445,(R Z7287 u111 111),Z3445,Z3445⟩⟩,⟨⟨Z736,(R Z4762 u78 78),Z736,Z736⟩,⟨(R u65 Z1689 65),(R Z5261 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2667,Z6370,Z2667,Z2667⟩,⟨Z3758,(R (R Z7473 u16 16) u64 64),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4048 u78 78),(R Z7800 u111 111),(R u4 Z158 4)⟩,⟨(R u53 Z1027 53),(R Z4875 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1998,(R (R Z5499 u91 91) u120 120),Z1998,Z1998⟩,⟨Z2946,(R Z6860 u111 111),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z340 4),(R Z4314 u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1211,(R Z5014 u112 112),Z1211,Z1211⟩,⟨Z2184,(R (R Z5676 u102 102) u120 120),Z2184,Z2184⟩,⟨(R Z3232 u64 64),Z7089,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),Z4614,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u30 Z1508 30),Z5142,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2408,Z6002,Z2408,Z2408⟩,⟨Z3536,(R (R Z7396 u64 64) u111 111),Z3536,Z3536⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z4782 u78 78),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R Z1764 u102 102),Z5331,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u53 Z2736 53),Z6474,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3806,Z7503,Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z175,Z4120,(R Z7829 u64 64),Z175⟩,⟨(R u30 Z1090 30),Z4907,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2033,(R Z5535 u112 112),Z2033,Z2033⟩,⟨(R u121 Z2982 121),(R Z6934 u16 16),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z387,Z4380,Z387,Z387⟩,⟨(R Z1282 u91 91),(R Z5053 u120 120),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2224,(R (R Z5734 u112 112) u120 120),Z2224,Z2224⟩,⟨Z3331,(R Z7162 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u109 Z640 109),Z4702,(R u109 Z640 109),(R u109 Z640 109)⟩,⟨(R u32 Z1556 32),(R Z5179 u120 120),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R (R Z2479 u16 16) u64 64),Z6146,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3617,(R Z7423 u16 16),Z3617,Z3617⟩⟩,⟨⟨Z895,(R (R Z4802 u78 78) u91 91),Z895,Z895⟩,⟨Z1816,Z5371,Z1816,Z1816⟩,⟨(R u53 Z2757 53),Z6630,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3868,(R Z7642 u64 64),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3982 u78 78),(R Z7681 u64 64),(R u65 Z28 65)⟩,⟨Z956,(R (R Z4839 u78 78) u102 102),Z956,Z956⟩,⟨(R u68 Z1862 68),(R Z5425 u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2822 53),(R Z6733 u16 16),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z254,Z4190,Z254,Z254⟩,⟨Z1137,Z4951,Z1137,Z1137⟩,⟨(R u121 Z2123 121),(R (R Z5568 u112 112) u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u124 Z3090 124),(R Z7008 u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z464,(R (R Z4500 u102 102) u120 120),Z464,Z464⟩,⟨Z1349,(R Z5088 u91 91),Z1349,Z1349⟩,⟨(R u124 Z2278 124),(R Z5807 u120 120),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3412,Z7232,Z3412,Z3412⟩⟩,⟨⟨Z720,(R (R Z4747 u78 78) u120 120),Z720,Z720⟩,⟨Z1599,Z5226,Z1599,Z1599⟩,⟨Z2623,(R Z6314 u16 16),Z2623,Z2623⟩,⟨Z3689,(R (R Z7458 u16 16) u111 111),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4016 u78 78),Z7723,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z990 4),(R Z4859 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1946,(R (R Z5474 u91 91) u112 112),Z1946,Z1946⟩,⟨(R u57 Z2929 57),(R Z6791 u16 16),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z316,(R Z4254 u91 91),Z316,Z316⟩,⟨Z1177,Z4978,Z1177,Z1177⟩,⟨Z2164,(R Z5661 u102 102),Z2164,Z2164⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7069 u16 16),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z532,Z4552,Z532,Z532⟩,⟨(R (R Z1495 u94 94) u125 125),Z5114,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2361,(R Z5871 u120 120),Z2361,Z2361⟩,⟨Z3467,(R Z7298 u16 16),Z3467,Z3467⟩⟩,⟨⟨Z743,(R Z4767 u78 78),Z743,Z743⟩,⟨Z1706,(R Z5281 u120 120),Z1706,Z1706⟩,⟨(R u124 Z2694 124),Z6402,(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3763,(R Z7477 u16 16),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4082,(R Z7807 u64 64),(R u68 Z163 68)⟩,⟨(R u117 Z1058 117),(R (R Z4887 u78 78) u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2003,(R (R Z5505 u91 91) u120 120),Z2003,Z2003⟩,⟨(R u57 Z2954 57),(R Z6878 u111 111),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4334 u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5025 u120 120),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2188,(R (R Z5691 u102 102) u112 112),Z2188,Z2188⟩,⟨Z3237,Z7122,Z3237,Z3237⟩⟩,⟨⟨(R u68 Z583 68),(R Z4654 u112 112),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 (R u30 Z1512 30) 32),Z5151,(R u32 (R u30 Z1512 30) 32),(R u32 (R u30 Z1512 30) 32)⟩,⟨Z2418,Z6022,Z2418,Z2418⟩,⟨Z3550,(R Z7400 u16 16),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4787 u78 78) u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1787,(R Z5336 u120 120),Z1787,Z1787⟩,⟨(R u117 Z2741 117),Z6498,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3828,(R Z7556 u64 64),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4130 u91 91),Z7835,(R u65 Z202 65)⟩,⟨Z1105,(R Z4917 u120 120),Z1105,Z1105⟩,⟨Z2050,Z5540,Z2050,Z2050⟩,⟨(R u57 Z3013 57),(R Z6941 u16 16),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4396 u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1302,(R Z5061 u102 102),Z1302,Z1302⟩,⟨(R Z2236 u111 111),(R Z5743 u120 120),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3351,(R Z7188 u16 16),Z3351,Z3351⟩⟩,⟨⟨(R Z646 u78 78),(R Z4718 u120 120),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u32 Z1560 32),Z5186,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6186,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3635,(R Z7430 u16 16),Z3635,Z3635⟩⟩,⟨⟨Z903,(R (R Z4807 u78 78) u91 91),Z903,Z903⟩,⟨(R u4 Z1825 4),(R Z5383 u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2761 53),(R Z6650 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3876,(R Z7657 u111 111),Z3876,Z3876⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33525 ok33525)

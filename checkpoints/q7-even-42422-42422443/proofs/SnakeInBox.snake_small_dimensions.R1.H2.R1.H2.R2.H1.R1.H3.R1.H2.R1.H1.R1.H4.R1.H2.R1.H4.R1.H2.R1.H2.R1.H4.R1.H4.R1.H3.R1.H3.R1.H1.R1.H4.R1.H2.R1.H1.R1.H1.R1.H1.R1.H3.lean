import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s20791 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 113262180548666) (lf 155659) (lf 155659)) (node (lf 16174686377) (lf 990896381156114446) (lf 16174686377) (lf 16174686377)) (lf 680003) (lf 16712114357)) (node (node (lf 401425) (lf 124804099391502) (lf 401425) (lf 401425)) (node (lf 12416622745) (lf 846773490995822614) (lf 12416622745) (lf 12416622745)) (lf 9224371956382669815962) (lf 3514795)) (node (node (lf 158336117047312) (lf 1044959919931719728) (lf 158336117047312) (lf 158336117047312)) (node (lf 125907840344261) (lf 7674674293757002055728) (lf 125907840344261) (lf 125907840344261)) (lf 9076870067985174806694) (lf 3178841)) (node (node (lf 12550791339) (lf 6493947545257412608012) (lf 12550791339) (lf 12550791339)) (lf 121510062301381) (lf 8523751535) (lf 125358150811726))) (node (node (node (lf 598057) (lf 9150621000632472748108) (lf 598057) (lf 598057)) (node (lf 12550824083) (lf 7674539170375017906196) (lf 12550824083) (lf 12550824083)) (lf 12618104419557713788950) (lf 2023655)) (node (node (lf 14161191059) (lf 1022424877485293588) (lf 14161191059) (lf 14161191059)) (node (lf 103916399583387) (lf 6936768489915630878746) (lf 103916399583387) (lf 103916399583387)) (lf 1008928926708973774) (lf 3293463)) (node (node (lf 99517413531813) (lf 1022424880303865918) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035941177416278210) (lf 8560136028093227171896) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 136904835899561) (lf 3424615)) (node (node (lf 97318390243469) (lf 7969786150348663422988) (lf 97318390243469) (lf 97318390243469)) (lf 12322920481182758551566) (lf 17114718383) (lf 136354743648356))) (node (node (node (lf 13624254603) (lf 136354072559706) (lf 13624254603) (lf 13624254603)) (node (lf 101716973625493) (lf 7969786154746709934100) (lf 101716973625493) (lf 101716973625493)) (lf 8120901719) (lf 136905641238713)) (node (node (lf 152837887819799) (lf 1022413882771505178) (lf 152837887819799) (lf 152837887819799)) (node (lf 103916332548268) (lf 990906277566218266) (lf 103916332548268) (lf 103916332548268)) (lf 827491) (lf 3244337)) (node (node (lf 2751782949) (lf 138003474939984) (lf 2751782949) (lf 2751782949)) (node (lf 14027399367) (lf 7674737355146901635140) (lf 14027399367) (lf 14027399367)) (lf 811051) (lf 3408249)) (node (node (lf 26941189316623) (lf 8560145011103226118156) (lf 26941189316623) (lf 26941189316623)) (lf 8781650092566125265038) (lf 16175145169) (lf 125355869110316))) (node (node (node (lf 1216014781417381898) (lf 124803965173772) (lf 1216014781417381898) (lf 1216014781417381898)) (node (lf 135252279705766) (lf 990896381558767636) (lf 135252279705766) (lf 135252279705766)) (lf 1558312547387064394) (lf 1720444884832075838)) (node (node (lf 6107389979) (lf 1022431475628900388) (lf 6107389979) (lf 6107389979)) (node (lf 1564849) (lf 7674692301558441803812) (lf 1564849) (lf 1564849)) (lf 9003074085041039229092) (lf 3309887)) (node (node (lf 15637749925) (lf 7010402336126691033100) (lf 15637749925) (lf 15637749925)) (lf 13758980291) (lf 9224444023323630321834) (lf 113261375242286)) (node (node (lf 8781505959233624260750) (lf 6125012664882062114830) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 123709085573325) (lf 2023635) (lf 113261777895476)))) (node (node (node (node (lf 548883) (lf 125356808634426) (lf 548883) (lf 548883)) (node (lf 3959857203) (lf 990906276760911886) (lf 3959857203) (lf 3959857203)) (lf 14430134467) (lf 8121147495)) (node (node (lf 11879456911) (lf 1022425976594284558) (lf 11879456911) (lf 11879456911)) (node (lf 1531963) (lf 120958896013334) (lf 1531963) (lf 1531963)) (lf 15034196186) (lf 3227913)) (node (node (lf 11476967587) (lf 1022435875017654328) (lf 11476967587) (lf 11476967587)) (node (lf 125358017388738) (lf 7231970450385677025328) (lf 125358017388738) (lf 125358017388738)) (lf 66528037642343) (lf 3440987)) (node (node (lf 6862972516324592599178) (lf 7674539165976971395084) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 130306155323533) (lf 7449927759) (lf 139651802185806))) (node (node (node (lf 1646737) (lf 136353267253326) (lf 1646737) (lf 1646737)) (node (lf 33538930286629) (lf 8559982885914686996500) (lf 33538930286629) (lf 33538930286629)) (lf 135804653084887) (lf 66527500640313)) (node (node (lf 1220629) (lf 1022435872601735188) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029082) (lf 7010591495007622332442) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1843297) (lf 3277089)) (node (node (lf 1026915284316102818) (lf 1022425980218163268) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1646665) (lf 7969876248729490063420) (lf 1646665) (lf 1646665)) (lf 9150634525732254580904) (lf 3285391)) (node (node (lf 130304812884133) (lf 7010591487311040937996) (lf 130304812884133) (lf 130304812884133)) (lf 131405666967751) (lf 13577312605488510992464) (lf 1884262))) (node (node (node (lf 11476885643) (lf 8855473106447699329120) (lf 11476885643) (lf 11476885643)) (node (lf 134702322458773) (lf 7674674278363839266836) (lf 134702322458773) (lf 134702322458773)) (lf 8120901657) (lf 136904835801273)) (node (node (lf 3825410071) (lf 1022425977399590938) (lf 3825410071) (lf 3825410071)) (node (lf 174830805049402) (lf 1044956070164627482) (lf 174830805049402) (lf 174830805049402)) (lf 1859779) (lf 3227955)) (node (node (lf 3288670245) (lf 138003475005528) (lf 3288670245) (lf 3288670245)) (node (lf 14564270277) (lf 8560262135479863541828) (lf 14564270277) (lf 14564270277)) (lf 1958125) (lf 3187075)) (node (node (lf 91277957880799342247591950) (lf 990910674673270796) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 53331750412361) (lf 8892402629997261095088) (lf 8855401021365870575662))) (node (node (node (lf 95667176464522) (lf 1022413881831981068) (lf 95667176464522) (lf 95667176464522)) (node (lf 66524279119897) (lf 990900779605344276) (lf 66524279119897) (lf 66524279119897)) (lf 122610379350227) (lf 17114587327)) (node (node (lf 119857170497674) (lf 1022418281623388198) (lf 119857170497674) (lf 119857170497674)) (node (lf 104466222612656) (lf 990906278237306916) (lf 104466222612656) (lf 104466222612656)) (lf 57731273252903) (lf 3227975)) (node (node (lf 8560118009301034123428) (lf 6493920523659648335884) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 14698537163) (lf 7315693645) (lf 139650057355316)) (node (node (lf 62125695688721) (lf 999889286759481358) (lf 62125695688721) (lf 62125695688721)) (lf 132506252353743) (lf 2056371) (lf 123157382692916)))) (node (node (node (node (lf 1597579) (lf 139650460008506) (lf 1597579) (lf 1597579)) (node (lf 1482931) (lf 972858889278242836) (lf 1482931) (lf 1482931)) (lf 5973368901) (lf 7986798679)) (node (node (lf 14027202705) (lf 138003474399246) (lf 14027202705) (lf 14027202705)) (node (lf 32439015923739) (lf 120960775290902) (lf 32439015923739) (lf 32439015923739)) (lf 123710025195735) (lf 3162383)) (node (node (lf 8338730055520019054755) (lf 1044959920468590648) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027664488512367419458) (lf 990895283926171696) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 66527500738633) (lf 3318163)) (node (node (lf 33538393350157) (lf 8559982881516640485388) (lf 33538393350157) (lf 33538393350157)) (lf 8117504253868195217548) (lf 16175194343) (lf 136353804124246))) (node (node (node (lf 109962438312080) (lf 9150611998930776129622) (lf 109962438312080) (lf 109962438312080)) (node (lf 93091568025198314593337364) (lf 7674584206371291693076) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 9076798002144061571270) (lf 13872496542763149099064)) (node (node (lf 98966248267922) (lf 1044959918052671508) (lf 98966248267922) (lf 98966248267922)) (node (lf 1548349) (lf 7674692296060883664922) (lf 1548349) (lf 1548349)) (lf 15101321437) (lf 3227943)) (node (node (lf 1368103) (lf 124809469526084) (lf 1368103) (lf 1368103)) (node (lf 7047028807) (lf 999913479102660668) (lf 7047028807) (lf 7047028807)) (lf 893027) (lf 3482023)) (node (node (lf 8707709976289488486564) (lf 7010609501709550452748) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 122609439695047) (lf 13577312604388730732592) (lf 2031736))) (node (node (node (lf 112711552835723) (lf 131956831289446) (lf 112711552835723) (lf 112711552835723)) (node (lf 9002839869819446395028) (lf 8560117993903508357140) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 136903762043081) (lf 1007675)) (node (node (lf 466969) (lf 138003474497562) (lf 466969) (lf 466969)) (node (lf 1564847) (lf 7674638258362913259556) (lf 1564847) (lf 1564847)) (lf 107598678076773038304280644) (lf 3227961)) (node (node (lf 7046832169) (lf 15235530972) (lf 7046832169) (lf 7046832169)) (node (lf 15638143177) (lf 122060556337232) (lf 15638143177) (lf 15638143177)) (lf 1958115) (lf 3383707)) (node (node (lf 105015240155279) (lf 6124985643284297842702) (lf 105015240155279) (lf 105015240155279)) (lf 53331750395977) (lf 679987) (lf 131953073193006))) (node (node (node (lf 113261375774858) (lf 1022425976460066828) (lf 113261375774858) (lf 113261375774858)) (node (lf 11511308765289616048152) (lf 8560226080294565445652) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 121510733439131) (lf 2089185)) (node (node (lf 221197) (lf 1044959919260631078) (lf 221197) (lf 221197)) (node (lf 14161584323) (lf 990888686185218086) (lf 14161584323) (lf 14161584323)) (lf 131407277777063) (lf 3457359)) (node (node (lf 3959808043) (lf 7674512144379207122956) (lf 3959808043) (lf 3959808043)) (lf 8043708269824413548682) (lf 16175177933) (lf 1523770)) (node (node (lf 97318524526761) (lf 6936768483318561112078) (lf 97318524526761) (lf 97318524526761)) (lf 8855446076609906966728) (lf 9224480056518695862450) (lf 8855473082258443518004)))) (node (node (node (node (lf 106663500726410) (lf 8855464088253328293964) (lf 106663500726410) (lf 106663500726410)) (node (lf 1532083) (lf 6789095454835348815892) (lf 1532083) (lf 1532083)) (lf 1761367) (lf 17114783975)) (node (node (lf 1812127763) (lf 1022407285298987028) (lf 1812127763) (lf 1812127763)) (node (lf 94905178115550791936065562) (lf 6936723453919357091866) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 122610245099727) (lf 3162391)) (node (node (lf 10773348923201055662114) (lf 124809335242812) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 127007486173379) (lf 990906279042613296) (lf 127007486173379) (lf 127007486173379)) (lf 136904835916005) (lf 3514795)) (node (node (lf 103915460059301) (lf 6789194529629104635916) (lf 103915460059301) (lf 103915460059301)) (lf 8707854109071898083468) (lf 17114718439) (lf 1785946))) (node (node (node (lf 2885902347) (lf 136353804124246) (lf 2885902347) (lf 2885902347)) (node (lf 103915996995733) (lf 6789194534027151147028) (lf 103915996995733) (lf 103915996995733)) (lf 1108007568621101254) (lf 136905775325369)) (node (node (lf 12080840853) (lf 15235514390) (lf 12080840853) (lf 12080840853)) (node (lf 4094074925) (lf 990896381961420826) (lf 4094074925) (lf 4094074925)) (lf 15101305049) (lf 3457325)) (node (node (lf 11745419427) (lf 124809469542470) (lf 11745419427) (lf 11745419427)) (node (lf 5973352521) (lf 1044956072446328892) (lf 5973352521) (lf 5973352521)) (lf 909411) (lf 3506547)) (node (node (lf 8707709976289488437388) (lf 999902480764993548) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 8781650092566125297862) (lf 16175177961) (lf 98967589650476))) (node (node (node (lf 112161729912970) (lf 139654083887216) (lf 112161729912970) (lf 112161729912970)) (node (lf 16577405095) (lf 990895282047123476) (lf 16577405095) (lf 16577405095)) (lf 1117015867454570648) (lf 2089087)) (node (node (lf 14563877013) (lf 1022413883442593828) (lf 14563877013) (lf 14563877013)) (node (lf 17114325179) (lf 7674674287159932289060) (lf 17114325179) (lf 17114325179)) (lf 134705812644005) (lf 3440955)) (node (node (lf 12416524455) (lf 127558584352872) (lf 12416524455) (lf 12416524455)) (lf 6107553867) (lf 1859787) (lf 3506559)) (node (node (lf 7010555477762724118670) (lf 999880490666328078) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 101553901283135817486237712) (lf 2007251) (lf 8265060178308352278580))) (node (node (node (lf 3288473615) (lf 138003474382860) (lf 3288473615) (lf 3288473615)) (node (lf 1515673) (lf 1044956069761974292) (lf 1515673) (lf 1515673)) (lf 9224371956933029675210) (lf 139654621692128)) (node (node (lf 172045) (lf 1022424879364341808) (lf 172045) (lf 172045)) (node (lf 1613893) (lf 990896382766727206) (lf 1613893) (lf 1613893)) (lf 135805189808295) (lf 3391829)) (node (node (lf 11611234467) (lf 8559955859918876213260) (lf 11611234467) (lf 11611234467)) (lf 121510062301387) (lf 15906480301) (lf 126457528238156)) (node (node (lf 16174686383) (lf 7305739393590442262542) (lf 16174686383) (lf 16174686383)) (lf 8855446076609772716176) (lf 8121131061) (lf 131953475846196))))) (node (node (node (node (node (lf 286731) (lf 117660227125306) (lf 286731) (lf 286731)) (node (lf 16174686353) (lf 7305793436785970806798) (lf 16174686353) (lf 16174686353)) (lf 679955) (lf 16443547829)) (node (node (lf 663569) (lf 1022407284896333838) (lf 663569) (lf 663569)) (node (lf 16711622837) (lf 936845484885409814) (lf 16711622837) (lf 16711622837)) (lf 123709890977997) (lf 3383707)) (node (node (lf 2617548835) (lf 1022420481854636088) (lf 2617548835) (lf 2617548835)) (node (lf 112163609419970) (lf 990893084902883376) (lf 112163609419970) (lf 112163609419970)) (lf 1908841) (lf 3277145)) (node (node (lf 11745452171) (lf 6789095450437302304780) (lf 11745452171) (lf 11745452171)) (lf 114912724033677) (lf 7584211023) (lf 131955220676686))) (node (node (node (lf 1188989886728962064) (lf 9150666036628746534988) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 1482805) (lf 7969687075554907602964) (lf 1482805) (lf 1482805)) (lf 122610110882003) (lf 2023639)) (node (node (lf 12013756563) (lf 1022425976996937748) (lf 12013756563) (lf 12013756563)) (node (lf 105015911276699) (lf 7969786158045244817434) (lf 105015911276699) (lf 105015911276699)) (lf 1144037465621479638) (lf 3326231)) (node (node (lf 125905692598437) (lf 124809335259198) (lf 125905692598437) (lf 125905692598437)) (node (lf 1035945575462789314) (lf 990906279579484216) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 9150666052579048063176) (lf 3457383)) (node (node (lf 103915728511117) (lf 990888684440387596) (lf 103915728511117) (lf 103915728511117)) (lf 122609573945547) (lf 16040714415) (lf 1867876))) (node (node (node (lf 10403045515) (lf 139652607492186) (lf 10403045515) (lf 10403045515)) (node (lf 134702591025317) (lf 990888684977258516) (lf 134702591025317) (lf 134702591025317)) (lf 66526963769431) (lf 136905641107641)) (node (node (lf 1253401) (lf 1022418280818081818) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 8560226083593100328986) (lf 1564735) (lf 1564735)) (lf 843875) (lf 3260721)) (node (node (lf 3288670247) (lf 124809469624400) (lf 3288670247) (lf 3288670247)) (node (lf 14564270279) (lf 7969885260326791331908) (lf 14564270279) (lf 14564270279)) (lf 1007659) (lf 3424633)) (node (node (lf 34637904994319) (lf 990900779068473356) (lf 34637904994319) (lf 34637904994319)) (lf 1712209) (lf 16175145137) (lf 139649520484396))) (node (node (node (lf 9961593105863934074890) (lf 1022401787203895308) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 135252682408102) (lf 999903580813508628) (lf 135252682408102) (lf 135252682408102)) (lf 1558312547387064346) (lf 14093884496544902529086)) (node (node (lf 120409073868947) (lf 124809335046180) (lf 120409073868947) (lf 120409073868947)) (node (lf 1548473) (lf 7969840206738331500580) (lf 1548473) (lf 1548473)) (lf 8707908163813707907236) (lf 3350935)) (node (node (lf 12416589993) (lf 990869992742436876) (lf 12416589993) (lf 12416589993)) (lf 14698520779) (lf 7584194661) (lf 123156980039726)) (node (node (lf 1450033) (lf 6936669404126758780942) (lf 1450033) (lf 1450033)) (lf 132505178595533) (lf 2023603) (lf 117659824472116)))) (node (node (node (node (lf 1161964990027153418) (lf 126456320278586) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 3959840803) (lf 990910674807488526) (lf 3959840803) (lf 3959840803)) (lf 14430134419) (lf 8121147479)) (node (node (lf 14026940559) (lf 1022431474152505358) (lf 14026940559) (lf 14026940559)) (node (lf 34638710399027) (lf 120959030247446) (lf 34638710399027) (lf 34638710399027)) (lf 123160135155916) (lf 3260681)) (node (node (lf 12013838499) (lf 124809335210040) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 7305757426680649449520) (lf 1630279) (lf 1630279)) (lf 62129454243913) (lf 3473755)) (node (node (lf 1417261) (lf 7969687071156861091852) (lf 1417261) (lf 1417261)) (lf 121509793800333) (lf 8523735119) (lf 119861129461846))) (node (node (node (lf 1384601) (lf 119861129461846) (lf 1384601) (lf 1384601)) (node (lf 33538930286613) (lf 6493992585651732906004) (lf 33538930286613) (lf 33538930286613)) (lf 135804250415303) (lf 13872496543863466164312)) (node (node (lf 204821) (lf 124809334915092) (lf 204821) (lf 204821)) (node (lf 9224227824150619963546) (lf 7969822186842263846938) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 6510288977) (lf 3195173)) (node (node (lf 1026919682362613922) (lf 1022431477776384068) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 4899528773) (lf 8560172059089269456956) (lf 4899528773) (lf 4899528773)) (lf 9150666052579047833768) (lf 3375473)) (node (node (lf 130303739076749) (lf 7674674273965792755724) (lf 130303739076749) (lf 130303739076749)) (lf 114912858267791) (lf 13577312605488510992432) (lf 139653412798566))) (node (node (node (lf 13624369291) (lf 136354475212896) (lf 13624369291) (lf 13624369291)) (node (lf 6936804533563976614036) (lf 7969822183543728963604) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 103972048137830297584074776) (lf 9187586568371679461560)) (node (node (lf 5972893719) (lf 1022431474957811738) (lf 5972893719) (lf 5972893719)) (node (lf 1564859) (lf 6936723459416915230756) (lf 1564859) (lf 1564859)) (lf 1859747) (lf 3424565)) (node (node (lf 3825541157) (lf 122060287008856) (lf 3825541157) (lf 3825541157)) (node (lf 15638012101) (lf 990910678565584966) (lf 15638012101) (lf 15638012101)) (lf 1941731) (lf 3219847)) (node (node (lf 105015240155303) (lf 122060555780108) (lf 105015240155303) (lf 105015240155303)) (lf 62127843434569) (lf 974947) (lf 9150548926545760272430))) (node (node (node (lf 113259362508938) (lf 1022418279878557708) (lf 113259362508938) (lf 113259362508938)) (node (lf 1405154423310975000) (lf 7969930269934786052116) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 122610379350219) (lf 9408965512754617893054)) (node (node (lf 119859250946194) (lf 1022420480646676518) (lf 119859250946194) (lf 119859250946194)) (node (lf 4765294659) (lf 990910676283883556) (lf 4765294659) (lf 4765294659)) (lf 108203214782563847118798918) (lf 3260743)) (node (node (lf 1400875) (lf 6789068428839538032652) (lf 1400875) (lf 1400875)) (lf 13893197963) (lf 7315693613) (lf 113262180548666)) (node (node (lf 11215841098488869093392) (lf 6936723447322287325198) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 132505178595473) (lf 1859795) (lf 8486529193584326639668)))) (node (node (node (node (lf 1335443) (lf 9150512914241415659596) (lf 1335443) (lf 1335443)) (node (lf 12550840499) (lf 120956211347476) (lf 12550840499) (lf 12550840499)) (lf 5973254165) (lf 16712130791)) (node (node (lf 936845489248256140) (lf 124809469083662) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 94905178124558541550665770) (lf 6789140494130157486106) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 123710025195727) (lf 3244303)) (node (node (lf 1351717) (lf 1022424880169648188) (lf 1351717) (lf 1351717)) (node (lf 12027736546106405347394) (lf 999902483180912688) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 66527500738601) (lf 3375457)) (node (node (lf 33538124849165) (lf 990882087370522636) (lf 33538124849165) (lf 33538124849165)) (lf 8707800064226900869260) (lf 17114734831) (lf 1753174))) (node (node (node (lf 1138699) (lf 8855473100950141190230) (lf 1138699) (lf 1138699)) (node (lf 93091568025196665124454420) (lf 990882087907393556) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 999917878962176198) (lf 16712130793)) (node (node (lf 10201768082) (lf 124806918242326) (lf 10201768082) (lf 10201768082)) (node (lf 33539064504365) (lf 7969840201240773361690) (lf 33539064504365) (lf 33539064504365)) (lf 123710025179345) (lf 3260711)) (node (node (lf 1324083581899038754) (lf 1044959921273897028) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 5436416069) (lf 990910677894496316) (lf 5436416069) (lf 5436416069)) (lf 1007725) (lf 3359091)) (node (node (lf 8707655931444491223180) (lf 7674692288364302270476) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 122609439694991) (lf 16175194345) (lf 139654620758136))) (node (node (node (lf 112711552868493) (lf 136354877866086) (lf 112711552868493) (lf 112711552868493)) (node (lf 9002857884217955877012) (lf 7010609506107596963860) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 136903762043033) (lf 2089211)) (node (node (lf 729113) (lf 124809469181978) (lf 729113) (lf 729113)) (node (lf 2089151) (lf 990888686051000356) (lf 2089151) (lf 2089151)) (lf 107598678076773038304280612) (lf 3277113)) (node (node (lf 7046897705) (lf 16846143708) (lf 7046897705) (lf 7046897705)) (node (lf 8560262142083443769540) (lf 122060556402776) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 2056431) (lf 3408255)) (node (node (lf 96218744414351) (lf 6936642382528994508814) (lf 96218744414351) (lf 96218744414351)) (lf 62128917192781) (lf 111830139851395718072385586) (lf 136351119769646))) (node (node (node (lf 1187857) (lf 1022431474018287628) (lf 1187857) (lf 1187857)) (node (lf 1515701) (lf 990910675210141716) (lf 1515701) (lf 1515701)) (lf 121510733373595) (lf 2040049)) (node (node (lf 499739) (lf 1022418282294476848) (lf 499739) (lf 499739)) (node (lf 13624729795) (lf 999895885439959078) (lf 13624729795) (lf 13624729795)) (lf 135805324288199) (lf 3244369)) (node (node (lf 3959775267) (lf 7969660049559096819724) (lf 3959775267) (lf 3959775267)) (lf 1679437) (lf 16175177901) (lf 139650460008506)) (node (node (lf 11879702701) (lf 7674638246268285353998) (lf 11879702701) (lf 11879702701)) (lf 8265082710607389065360) (lf 2007157) (lf 9150620987438333214772)))) (node (node (node (node (lf 335889) (lf 9150611993433217990732) (lf 335889) (lf 335889)) (node (lf 1466531) (lf 6936669407425293664276) (lf 1466531) (lf 1466531)) (lf 48934106587207) (lf 17114783959)) (node (node (lf 3422773267) (lf 1022413882368851988) (lf 3422773267) (lf 3422773267)) (node (lf 94905178124557991190806554) (lf 7010510430214329516058) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 140202699612375) (lf 3211543)) (node (node (lf 99517413499043) (lf 138003474776124) (lf 99517413499043) (lf 99517413499043)) (node (lf 127008023044291) (lf 990910677089189936) (lf 127008023044291) (lf 127008023044291)) (lf 132506789404873) (lf 3391845)) (node (node (lf 95119232770189) (lf 6936768482219049484300) (lf 95119232770189) (lf 95119232770189)) (lf 1695823) (lf 16040911055) (lf 126458870415456))) (node (node (node (lf 9597722763) (lf 139652339056726) (lf 9597722763) (lf 9597722763)) (node (lf 99517816152213) (lf 6936768486617095995412) (lf 99517816152213) (lf 99517816152213)) (lf 1108007568553951430) (lf 16712114409)) (node (node (lf 152833727062034) (lf 16846127126) (lf 152833727062034) (lf 152833727062034)) (node (lf 12685107381) (lf 990899680496353306) (lf 12685107381) (lf 12685107381)) (lf 15101305041) (lf 3359023)) (node (node (lf 15503581351) (lf 1044959921408114758) (lf 15503581351) (lf 15503581351)) (node (lf 7047094345) (lf 1044957171957956668) (lf 7047094345) (lf 7047094345)) (lf 909387) (lf 3539315)) (node (node (lf 1433647) (lf 7674701295563557027852) (lf 1433647) (lf 1433647)) (lf 8191291231262545068174) (lf 16175177937) (lf 102266124582956))) (node (node (node (lf 112161729937549) (lf 139654620758136) (lf 112161729937549) (lf 112161729937549)) (node (lf 104465954128038) (lf 999902481301864468) (lf 104465954128038) (lf 104465954128038)) (lf 1117012018962432152) (lf 1720444884832141422)) (node (node (lf 14564139161) (lf 1022418281489170468) (lf 14564139161) (lf 14564139161)) (node (lf 17114325167) (lf 7969822192339821985828) (lf 17114325167) (lf 17114325167)) (lf 128108474179749) (lf 3522875)) (node (node (lf 15637749927) (lf 6051171644292049518604) (lf 15637749927) (lf 15637749927)) (lf 6107521091) (lf 1859755) (lf 3539327)) (node (node (lf 8781505959783715651750) (lf 828740400520019982) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 101553901350691461298454544) (lf 2007219) (lf 8855355988668131672116))) (node (node (node (lf 5435957263) (lf 124809469067276) (lf 5435957263) (lf 5435957263)) (node (lf 2039993) (lf 1044957169273602068) (lf 2039993) (lf 2039993)) (lf 9224371956933029675162) (lf 3195139)) (node (node (lf 499733) (lf 1022431476434206768) (lf 499733) (lf 499733)) (node (lf 6778626117) (lf 990906278371524646) (lf 6778626117) (lf 6778626117)) (lf 9076870068535266394310) (lf 3424597)) (node (node (lf 12550774955) (lf 693631310174011404) (lf 12550774955) (lf 12550774955)) (lf 114912724082829) (lf 1080994217999302828) (lf 1671244)) (node (node (lf 11879686313) (lf 7969822180245194080270) (lf 11879686313) (lf 11879686313)) (lf 1728595) (lf 7852564533) (lf 9372062981116543303732))))) (node (node (node (node (node (lf 548875) (lf 119859250413626) (lf 548875) (lf 548875)) (node (lf 8855234388183685070992) (lf 8560172033800502018062) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 6107619411) (lf 136355885383860)) (node (node (lf 5436219409) (lf 1022413881966198798) (lf 5436219409) (lf 5436219409)) (node (lf 16711622825) (lf 120958090608662) (lf 16711622825) (lf 16711622825)) (lf 123160135155916) (lf 3178761)) (node (node (lf 3422855203) (lf 1022424879901212728) (lf 3422855203) (lf 3422855203)) (node (lf 1026932878649893058) (lf 999900284157624368) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 62129454243941) (lf 3359067)) (node (node (lf 12550758563) (lf 6936669403027247153164) (lf 12550758563) (lf 12550758563)) (lf 130306960662733) (lf 7584210991) (lf 136353267253326))) (node (node (node (lf 1253521) (lf 139651667968076) (lf 1253521) (lf 1253521)) (node (lf 33538930286643) (lf 990876590349172756) (lf 33538930286643) (lf 33538930286643)) (lf 119311441748167) (lf 2039929)) (node (node (lf 14161240211) (lf 1022431474555158548) (lf 14161240211) (lf 14161240211)) (node (lf 105015911211163) (lf 990888685379911706) (lf 105015911211163) (lf 105015911211163)) (lf 1144037465621479630) (lf 3178785)) (node (node (lf 125906229502117) (lf 138003474792510) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035945575865450695) (lf 990910677626060856) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 9150666052579048063144) (lf 3309929)) (node (node (lf 130304007577741) (lf 999895883695128588) (lf 130304007577741) (lf 130304007577741)) (lf 114912858300559) (lf 1974385) (lf 131956831289446))) (node (node (node (lf 11476787339) (lf 8486529217773582450784) (lf 11476787339) (lf 11476787339)) (node (lf 134702591025301) (lf 999895884231999508) (lf 134702591025301) (lf 134702591025301)) (lf 8120967257) (lf 16712016089)) (node (node (lf 1677910037) (lf 1022420479841370138) (lf 1677910037) (lf 1677910037)) (node (lf 69823216705583) (lf 990910675612794906) (lf 69823216705583) (lf 69823216705583)) (lf 1876195) (lf 3309873)) (node (node (lf 3825541159) (lf 1044959922079203408) (lf 3825541159) (lf 3825541159)) (node (lf 15638012103) (lf 7969930296323065118788) (lf 15638012103) (lf 15638012103)) (lf 614443) (lf 3449251)) (node (node (lf 34637770711055) (lf 990906276626694156) (lf 34637770711055) (lf 34637770711055)) (lf 53331750412365) (lf 132506789224625) (lf 98967723868206))) (node (node (node (lf 1216014783430656015) (lf 1022407284762116108) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 135252682358950) (lf 8560145015501272629268) (lf 135252682358950) (lf 135252682358950)) (lf 1558312547386998810) (lf 17114783967)) (node (node (lf 120409073868939) (lf 124809469263908) (lf 120409073868939) (lf 120409073868939)) (node (lf 1548465) (lf 990895283120865316) (lf 1548465) (lf 1548465)) (lf 9003074083391570215076) (lf 3547567)) (node (node (lf 15637815465) (lf 5682263784414951669772) (lf 15637815465) (lf 15637815465)) (lf 13758980235) (lf 7584194637) (lf 1425454)) (node (node (lf 62125695688749) (lf 7010456380421731205134) (lf 62125695688749) (lf 62125695688749)) (lf 114912858316945) (lf 2056419) (lf 119858847760436)))) (node (node (node (node (lf 1204363) (lf 131953878499386) (lf 1204363) (lf 1204363)) (node (lf 3959840787) (lf 828743699054903316) (lf 3959840787) (lf 3959840787)) (lf 14698569923) (lf 8523800679)) (node (node (lf 11879456909) (lf 1022435872199081998) (lf 11879456909) (lf 11879456909)) (node (lf 33539064422427) (lf 891820483057057814) (lf 33539064422427) (lf 33539064422427)) (lf 14832845004) (lf 3293449)) (node (node (lf 11476983971) (lf 138003474743352) (lf 11476983971) (lf 11476983971)) (node (lf 47834058006599) (lf 7674692308155511570480) (lf 47834058006599) (lf 47834058006599)) (lf 66528037642341) (lf 3490139)) (node (node (lf 33538393350181) (lf 990876589812301836) (lf 33538393350181) (lf 33538393350181)) (lf 130306960629901) (lf 8523735087) (lf 125358687682646))) (node (node (node (lf 1646745) (lf 8486529212276024311894) (lf 1646745) (lf 1646745)) (node (lf 31339638464533) (lf 6789140490831622602772) (lf 31339638464533) (lf 31339638464533)) (lf 122609976631495) (lf 13872496543863466164280)) (node (node (lf 434197) (lf 138003474448404) (lf 434197) (lf 434197)) (node (lf 9224218816401005428890) (lf 990893083426488346) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 193520556769360) (lf 3309861)) (node (node (lf 1026919682631049378) (lf 1022435875822960708) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 5436416071) (lf 990900782289698876) (lf 5436416071) (lf 5436416071)) (lf 9150666052578913616040) (lf 3441009)) (node (node (lf 130304812884109) (lf 990893082486964236) (lf 130304812884109) (lf 130304812884109)) (lf 131406606508239) (lf 13577312605488510795824) (lf 1966192))) (node (node (node (lf 7453250302387237781643) (lf 136354743648356) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002857885867424759972) (lf 990893083023835156) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 136904298930391) (lf 1040507)) (node (node (lf 204821) (lf 1022435873004388378) (lf 204821) (lf 204821)) (node (lf 12819325103) (lf 6789194542823244169252) (lf 12819325103) (lf 12819325103)) (lf 1876069) (lf 3178809)) (node (node (lf 7046766629) (lf 124809469689944) (lf 7046766629) (lf 7046766629)) (node (lf 14564335817) (lf 990910679236673616) (lf 14564335817) (lf 14564335817)) (lf 1941707) (lf 3416479)) (node (node (lf 97318524477583) (lf 1044956069225103372) (lf 97318524477583) (lf 97318524477583)) (lf 62128917192783) (lf 974931) (lf 8855446057362144362542))) (node (node (node (lf 927837190414786698) (lf 1022420478901846028) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 11511308765289616048152) (lf 990906277163565076) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 122610379350171) (lf 2089209)) (node (node (lf 119859250946186) (lf 1022431475763118118) (lf 119859250946186) (lf 119859250946186)) (node (lf 13356277955) (lf 6789194543922755797030) (lf 13356277955) (lf 13356277955)) (lf 108203214782563847118798886) (lf 3342663)) (node (node (lf 3154485291) (lf 6936642381429482881036) (lf 3154485291) (lf 3154485291)) (lf 14698504387) (lf 7315497005) (lf 117660227125306)) (node (node (lf 11216124826914795094032) (lf 990883187016384526) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 132505178579145) (lf 1859763) (lf 8855464075059188760628)))) (node (node (node (node (lf 1597587) (lf 9150548943038434689100) (lf 1597587) (lf 1597587)) (node (lf 12148170915) (lf 6125012668180596998164) (lf 12148170915) (lf 12148170915)) (lf 1531287650886631492) (lf 16712130775)) (node (node (lf 1204243) (lf 1044959917650018318) (lf 1204243) (lf 1204243)) (node (lf 94905178124558541550665754) (lf 7969732114849716273178) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 123710025162959) (lf 3260687)) (node (node (lf 55528894341157) (lf 1022431477239513148) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027736550504451858498) (lf 8560136023695180660784) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 108807751488355205353373736) (lf 3473761)) (node (node (lf 90673421238057828838834188) (lf 999889286625263628) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 8707854109071898132620) (lf 16175194319) (lf 139652339056726))) (node (node (node (lf 1006739467) (lf 9150621006130030886998) (lf 1006739467) (lf 1006739467)) (node (lf 101716973740197) (lf 6936723450620822208532) (lf 101716973740197) (lf 101716973740197)) (lf 1108007568621101266) (lf 16712130777)) (node (node (lf 98966248267922) (lf 124807723646998) (lf 98966248267922) (lf 98966248267922)) (node (lf 4094124085) (lf 990895282449776666) (lf 4094124085) (lf 4094124085)) (lf 15101321433) (lf 3309863)) (node (node (lf 11745435815) (lf 1022435875957178438) (lf 11745435815) (lf 11745435815)) (node (lf 5973286981) (lf 999917877149237308) (lf 5973286981) (lf 5973286981)) (lf 893003) (lf 3391859)) (node (node (lf 8707709976289488486540) (lf 7969840193544191967244) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 122609439662223) (lf 16175194321) (lf 2080894))) (node (node (node (lf 94567664820362) (lf 139653412798566) (lf 94567664820362) (lf 94567664820362)) (node (lf 12416606375) (lf 7674692292762348781588) (lf 12416606375) (lf 12416606375)) (lf 1117015867454570696) (lf 2056411)) (node (node (lf 5973155865) (lf 1044959918455324698) (lf 5973155865) (lf 5973155865)) (node (lf 17114325167) (lf 999895885305741348) (lf 17114325167) (lf 17114325167)) (lf 130307766132901) (lf 3309881)) (node (node (lf 11342766245) (lf 127558584336488) (lf 11342766245) (lf 11342766245)) (lf 5302231115) (lf 1958091) (lf 3441023)) (node (node (lf 105015105872015) (lf 7010429358823966933006) (lf 105015105872015) (lf 105015105872015)) (lf 62128917192777) (lf 2023669) (lf 102266661453876))) (node (node (node (lf 1140973581) (lf 1022435872064864268) (lf 1140973581) (lf 1140973581)) (node (lf 16711622837) (lf 8560262109091584475156) (lf 16711622837) (lf 16711622837)) (lf 122610245066907) (lf 2040033)) (node (node (lf 1812111373) (lf 1022420481317765168) (lf 1812111373) (lf 1812111373)) (node (lf 14161600707) (lf 8560081975002093977638) (lf 14161600707) (lf 14161600707)) (lf 135805324288167) (lf 3342673)) (node (node (lf 3959775243) (lf 990873291277369356) (lf 3959775243) (lf 3959775243)) (lf 44535388872717) (lf 15906676941) (lf 113263388508236)) (node (node (lf 132503030849709) (lf 990888684574605326) (lf 132503030849709) (lf 132503030849709)) (lf 8855446076609906966672) (lf 8121131109) (lf 126455917625396)))) (node (node (node (node (lf 598033) (lf 125358016593996) (lf 598033) (lf 598033)) (node (lf 1466515) (lf 7010456383720266088468) (lf 1466515) (lf 1466515)) (lf 48934106488855) (lf 2089207)) (node (node (lf 10403094675) (lf 1022418280415428628) (lf 10403094675) (lf 10403094675)) (node (lf 105016045559963) (lf 990883187821690906) (lf 105016045559963) (lf 105016045559963)) (lf 140202699612367) (lf 3227927)) (node (node (lf 125905692565667) (lf 124809469460540) (lf 125905692565667) (lf 125905692565667)) (node (lf 127008023109831) (lf 7674692312553558081592) (lf 127008023109831) (lf 127008023109831)) (lf 132506789404841) (lf 3457381)) (node (node (lf 103915460059277) (lf 7010555458514021908492) (lf 103915460059277) (lf 103915460059277)) (lf 44535523106831) (lf 16040911023) (lf 1835104))) (node (node (node (lf 10403029131) (lf 125358956118106) (lf 10403029131) (lf 10403029131)) (node (lf 103916265447589) (lf 7010555462912068419604) (lf 103916265447589) (lf 103916265447589)) (lf 1777753) (lf 16712114393)) (node (node (lf 1252047977019793426) (lf 15235530774) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 12685107373) (lf 990900780007997466) (lf 12685107373) (lf 12685107373)) (lf 15101272273) (lf 3457327)) (node (node (lf 1035923583082487970) (lf 1022435876628267088) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 7047159881) (lf 990906279982137406) (lf 7047159881) (lf 7047159881)) (lf 909355) (lf 3252619)) (node (node (lf 26941189349391) (lf 990896381021896716) (lf 26941189349391) (lf 26941189349391)) (lf 8781587041621250719886) (lf 16175177905) (lf 112161729380396))) (node (node (node (lf 43433863553039) (lf 1022395190134030348) (lf 43433863553039) (lf 43433863553039)) (node (lf 1107989974287270054) (lf 8560136008302017871892) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 9150593986187843141784) (lf 14093884496544902529086)) (node (node (lf 118759605084308) (lf 1022420480512458788) (lf 118759605084308) (lf 118759605084308)) (node (lf 1564861) (lf 990893084097576996) (lf 1564861) (lf 1564861)) (lf 134705543946405) (lf 3162431)) (node (node (lf 11879653541) (lf 6124958620587021942796) (lf 11879653541) (lf 11879653541)) (lf 6107521035) (lf 2056363) (lf 117659287601196)) (node (node (lf 8781505959783715651726) (lf 882783596853772302) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 101553901350691461164236816) (lf 2056439) (lf 8265069185507607035956))) (node (node (node (lf 139277) (lf 1044959917515800588) (lf 139277) (lf 139277)) (node (lf 16711622825) (lf 846761396367736854) (lf 16711622825) (lf 16711622825)) (lf 9224371956933029609626) (lf 3293443)) (node (node (lf 499725) (lf 124809335144496) (lf 499725) (lf 499725)) (node (lf 11953940561512800755778) (lf 990910676418101286) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 9076870068535266394278) (lf 3490133)) (node (node (lf 11611234443) (lf 120955674476556) (lf 11611234443) (lf 11611234443)) (lf 112713566560397) (lf 1957999) (lf 139651667968076)) (node (node (lf 11879686289) (lf 999900281875922958) (lf 11879686289) (lf 11879686289)) (lf 712787) (lf 958517) (lf 139650057355316))))) (node (node (node (node (node (lf 286739) (lf 123157785346106) (lf 286739) (lf 286739)) (node (lf 1466419) (lf 8560181040999756775438) (lf 1466419) (lf 1466419)) (lf 14698602707) (lf 8523817079)) (node (node (lf 9731956877) (lf 1022424877082640398) (lf 9731956877) (lf 9731956877)) (node (lf 16711622809) (lf 120958627545110) (lf 16711622809) (lf 16711622809)) (lf 123160135155916) (lf 3211529)) (node (node (lf 11208532131) (lf 1022431476971077688) (lf 11208532131) (lf 11208532131)) (node (lf 125357748953282) (lf 8560118009296671146032) (lf 125357748953282) (lf 125357748953282)) (lf 66527500755045) (lf 3391835)) (node (node (lf 12550758539) (lf 7010456379322219577356) (lf 12550758539) (lf 12550758539)) (lf 121510062301325) (lf 8523735143) (lf 1687630))) (node (node (node (lf 1384593) (lf 8265105228598277226574) (lf 1384593) (lf 1384593)) (node (lf 31339638579221) (lf 999883789603913748) (lf 31339638579221) (lf 31339638579221)) (lf 122610110881991) (lf 66528440164409)) (node (node (lf 945853788618653843) (lf 972858890016981012) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 9224227824150620029098) (lf 6936804518712649908250) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1144037465621446862) (lf 3244321)) (node (node (lf 810742502202319010) (lf 1044959920871243838) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1035945575865442498) (lf 990896384243122236) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 8855486620552901755048) (lf 3457387)) (node (node (lf 103915460010125) (lf 6936804511016068513804) (lf 103915460010125) (lf 103915460010125)) (lf 122609573945543) (lf 62129454063665) (lf 136354877866086))) (node (node (node (lf 13624270987) (lf 8855464099248444571744) (lf 13624270987) (lf 13624270987)) (node (lf 103915996881045) (lf 6936804515414115024916) (lf 103915996881045) (lf 103915996881045)) (lf 8120901705) (lf 16711884985)) (node (node (lf 204823) (lf 1022424877887946778) (lf 204823) (lf 204823)) (node (lf 174826577149998) (lf 122060555894810) (lf 174826577149998) (lf 174826577149998)) (lf 1892579) (lf 3326257)) (node (node (lf 7046766631) (lf 124809335472216) (lf 7046766631) (lf 7046766631)) (node (lf 14027399365) (lf 8560226106682844512324) (lf 14027399365) (lf 14027399365)) (lf 109412288176133264657432618) (lf 3506553)) (node (node (lf 91277957943850287122169894) (lf 999913475881435148) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 62127843434573) (lf 16174948529) (lf 102266258800686))) (node (node (node (lf 113811198713999) (lf 1022408384273760268) (lf 113811198713999) (lf 113811198713999)) (node (lf 1515577) (lf 7305793440084505690132) (lf 1515577) (lf 1515577)) (lf 12765696388194831515674) (lf 17114718431)) (node (node (lf 102264984453258) (lf 1044959919126413348) (lf 102264984453258) (lf 102264984453258)) (node (lf 1515697) (lf 999902482375606308) (lf 1515697) (lf 1515697)) (lf 1892455) (lf 3195205)) (node (node (lf 15637881001) (lf 6124985642184786214924) (lf 15637881001) (lf 15637881001)) (lf 13893198019) (lf 7584194605) (lf 1474612)) (node (node (lf 62125695688745) (lf 990876589946519566) (lf 62125695688745) (lf 62125695688745)) (lf 132505178595529) (lf 2056403) (lf 8855446060660679245876)))) (node (node (node (node (lf 1335435) (lf 136351925076026) (lf 1335435) (lf 1335435)) (node (lf 11289668610479358230546) (lf 846758097832820756) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 14698569875) (lf 8523800663)) (node (node (lf 14026940557) (lf 124809334865934) (lf 14026940557) (lf 14026940557)) (node (lf 34638576050203) (lf 120960238354454) (lf 34638576050203) (lf 34638576050203)) (lf 15034196172) (lf 3326217)) (node (node (lf 12013854883) (lf 124809469427768) (lf 12013854883) (lf 12013854883)) (node (lf 56630687948871) (lf 7969840213335401267248) (lf 56630687948871) (lf 56630687948871)) (lf 62129454227529) (lf 3539291)) (node (node (lf 26941055082509) (lf 999883789067042828) (lf 26941055082509) (lf 26941055082509)) (lf 8707854109071898132676) (lf 7449731119) (lf 126458199326806))) (node (node (node (lf 1646761) (lf 8855464093750886432854) (lf 1646761) (lf 1646761)) (node (lf 33538661720085) (lf 6936714443421567451156) (lf 33538661720085) (lf 33538661720085)) (lf 135804653068487) (lf 13872496543863466033208)) (node (node (lf 99516071190675) (lf 124809469132820) (lf 99516071190675) (lf 99516071190675)) (node (lf 9224227823600260169882) (lf 7010609509406131847194) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 123710025212121) (lf 3162407)) (node (node (lf 1026919682631073957) (lf 124809335308356) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 5973286983) (lf 990906279847919676) (lf 5973286983) (lf 5973286983)) (lf 909421) (lf 3457393)) (node (node (lf 6936768500368374268044) (lf 999900281741705228) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 122609573945487) (lf 13577312605488242360368) (lf 139654083887216))) (node (node (node (lf 5167751181) (lf 139653278580836) (lf 5167751181) (lf 5167751181)) (node (lf 9002857885867424759956) (lf 999900282278576148) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 123709622509721) (lf 1007707)) (node (node (lf 3825410069) (lf 124809334964250) (lf 3825410069) (lf 3825410069)) (node (lf 17114325179) (lf 6936768495413189017636) (lf 17114325179) (lf 17114325179)) (lf 57731139018789) (lf 3211577)) (node (node (lf 3825606697) (lf 1044959922616074328) (lf 3825606697) (lf 3825606697)) (node (lf 15638077641) (lf 8560262142076933308496) (lf 15638077641) (lf 15638077641)) (lf 1941675) (lf 3359103)) (node (node (lf 131403519221927) (lf 6051198666989325418510) (lf 131403519221927) (lf 131403519221927)) (lf 62127843434513) (lf 811059) (lf 8855473078959908634670))) (node (node (node (lf 113261375783055) (lf 1022424876948422668) (lf 113261375783055) (lf 113261375783055)) (node (lf 1405189058262794264) (lf 999913476418306068) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 121510733439179) (lf 2089201)) (node (node (lf 221205) (lf 124809469280294) (lf 221205) (lf 221205)) (node (lf 13624713411) (lf 6936768496512700645414) (lf 13624713411) (lf 13624713411)) (lf 108203214782563297027211302) (lf 3457357)) (node (node (lf 3959791659) (lf 7010429357724455305228) (lf 3959791659) (lf 3959791659)) (lf 14698504331) (lf 16175177957) (lf 123157785346106)) (node (node (lf 11216124826914660876304) (lf 999890386271125518) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 132505178579089) (lf 1728691) (lf 9150611980239078457396)))) (node (node (node (node (lf 1597603) (lf 8486529206778466173004) (lf 1597603) (lf 1597603)) (node (lf 12148170899) (lf 6493947549655459119124) (lf 12148170899) (lf 12148170899)) (lf 1531287650886631444) (lf 2040055)) (node (node (lf 1543675923) (lf 1022401787740766228) (lf 1543675923) (lf 1543675923)) (node (lf 94905178124558541550600218) (lf 990882088310046746) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 140202833862871) (lf 3293455)) (node (node (lf 10773132750418941878306) (lf 1022435875286089788) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 118211393151171) (lf 990896383437815856) (lf 118211393151171) (lf 118211393151171)) (lf 132506789404901) (lf 3490145)) (node (node (lf 97318390292621) (lf 7010510422517748121612) (lf 97318390292621) (lf 97318390292621)) (lf 8707854107422429315212) (lf 16175194287) (lf 123159932829786))) (node (node (node (lf 1812062219) (lf 131955757547606) (lf 1812062219) (lf 1812062219)) (node (lf 103915996995749) (lf 7010510426915794632724) (lf 103915996995749) (lf 103915996995749)) (lf 1108004270019068102) (lf 136905775456473)) (node (node (lf 12080816274) (lf 124809065988118) (lf 12080816274) (lf 12080816274)) (node (lf 4094124077) (lf 8560136011600552755226) (lf 4094124077) (lf 4094124077)) (lf 15101321425) (lf 3440941)) (node (node (lf 15503532199) (lf 124809335324742) (lf 15503532199) (lf 15503532199)) (node (lf 7047028805) (lf 122060556173372) (lf 7047028805) (lf 7047028805)) (lf 892971) (lf 3424627)) (node (node (lf 8707709974640019669132) (lf 990895281510252556) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 131406606491791) (lf 16175194289) (lf 95669054717996))) (node (node (node (lf 112159850864778) (lf 136355548954736) (lf 112159850864778) (lf 112159850864778)) (node (lf 12819308711) (lf 7969840197942238478356) (lf 12819308711) (lf 12819308711)) (lf 1008925627905540248) (lf 2056379)) (node (node (lf 12416393365) (lf 1022408385884373028) (lf 12416393365) (lf 12416393365)) (node (lf 12819325103) (lf 8560081973902582349860) (lf 12819325103) (lf 12819325103)) (lf 134705812644037) (lf 3391803)) (node (node (lf 11879653543) (lf 138004280344680) (lf 11879653543) (lf 11879653543)) (lf 6107537483) (lf 1958059) (lf 3473791)) (node (node (lf 131403384938639) (lf 990873291411587086) (lf 131403384938639) (lf 131403384938639)) (lf 101553310987325458780586000) (lf 2007267) (lf 7600977391653600460852))) (node (node (node (lf 139279) (lf 124809334849548) (lf 139279) (lf 139279)) (node (lf 1515689) (lf 122060555845652) (lf 1515689) (lf 1515689)) (lf 122610245001371) (lf 1974497)) (node (node (lf 4093861909) (lf 1130506872374657072) (lf 4093861909) (lf 4093861909)) (node (lf 8338874188302428700867) (lf 8560118003799113007142) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 128108608413863) (lf 3375445)) (node (node (lf 11745468587) (lf 999880490532110348) (lf 11745468587) (lf 11745468587)) (lf 12249124497688531386380) (lf 15906676909) (lf 123158993305676)) (node (node (lf 11879702697) (lf 999895883829346318) (lf 11879702697) (lf 11879702697)) (lf 8855446076609906933904) (lf 991349) (lf 9150666023434607001652)))) (node (node (node (node (lf 335897) (lf 8855473095452583051340) (lf 335897) (lf 335897)) (node (lf 12550824099) (lf 7231817312605183361044) (lf 12550824099) (lf 12550824099)) (lf 12618104419557713788998) (lf 16577781975)) (node (node (lf 12013707411) (lf 1022420479438716948) (lf 12013707411) (lf 12013707411)) (node (lf 103916399648923) (lf 6789194537325686030362) (lf 103916399648923) (lf 103916399648923)) (lf 140202699579599) (lf 3277079)) (node (node (lf 125906229436579) (lf 1044959920737026108) (lf 125906229436579) (lf 125906229436579)) (node (lf 963883583378350274) (lf 990895284463042616) (lf 963883583378350274) (lf 963883583378350274)) (lf 136904835899593) (lf 3359079)) (node (node (lf 103915728511141) (lf 7674638245168773726220) (lf 103915728511141) (lf 103915728511141)) (lf 12322920481182758551622) (lf 17114718415) (lf 126459138850916))) (node (node (node (lf 11476770955) (lf 131956025983066) (lf 11476770955) (lf 11476770955)) (node (lf 103916265447573) (lf 7674638249566820237332) (lf 103916265447573) (lf 103916265447573)) (lf 6510288983) (lf 136905641238745)) (node (node (lf 1252047977019793426) (lf 1022407285701640218) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 12685058221) (lf 7969930273233320935450) (lf 12685058221) (lf 12685058221)) (lf 1013431976714764496) (lf 3178801)) (node (node (lf 1384489) (lf 124809335406672) (lf 1384489) (lf 1384489)) (node (lf 13490512069) (lf 990910678028714046) (lf 13490512069) (lf 13490512069)) (lf 811083) (lf 3375481)) (node (node (lf 34637904994343) (lf 999903580276637708) (lf 34637904994343) (lf 34637904994343)) (lf 8781650092566125297806) (lf 132507057660081) (lf 117659287601196))) (node (node (node (lf 1215997189231337482) (lf 1022398488668962828) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 135252682408114) (lf 7674701299961603538964) (lf 135252682408114) (lf 135252682408114)) (lf 1117015867454455960) (lf 1720444884832141374)) (node (node (lf 1269787) (lf 1022424878559035428) (lf 1269787) (lf 1269787)) (node (lf 1564857) (lf 8560118002699601379364) (lf 1564857) (lf 1564857)) (lf 9003074085041039229124) (lf 3244351)) (node (node (lf 12416524453) (lf 6493893502061884063756) (lf 12416524453) (lf 12416524453)) (lf 13893214411) (lf 1663147) (lf 1409068)) (node (node (lf 8781505959783715618958) (lf 120955808694286) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 114912858317001) (lf 2023651) (lf 8855364995867386429492))) (node (node (node (lf 5435957261) (lf 1022398488803180558) (lf 5435957261) (lf 5435957261)) (node (lf 12416622761) (lf 120956614033430) (lf 12416622761) (lf 12416622761)) (lf 9224362949183415074970) (lf 3416479)) (node (node (lf 794649) (lf 138003474677808) (lf 794649) (lf 794649)) (node (lf 125907840311491) (lf 6936804530807277813808) (lf 125907840311491) (lf 125907840311491)) (lf 9076843046387410583718) (lf 3424599)) (node (node (lf 11745452195) (lf 6125012663782550487052) (lf 11745452195) (lf 11745452195)) (lf 121509793849485) (lf 7584211047) (lf 123159127523406)) (node (node (lf 16174686381) (lf 990895281644470286) (lf 16174686381) (lf 16174686381)) (lf 745555) (lf 16712114405) (lf 112162668904506))))))
set_option maxRecDepth 524288 in
private def p20791 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cf4358469d8e7a1a72374c73d0dd11bf638c86fc8a8f1cc42a346fb8e621cba37ac7450e851b2e3a286ca8ddb1d1437d46e38dc61bd2373c6e30dd91b9638887248dc31c4437046c58e221b1235ac7110d691ab638886ac8cf71d2c33d46dd8e961b9a364c7490db91abe3a486ae8ba71cec2e9468f8e72174a346c7330ba5083e364820e80471a3c01146858d1a008a33ec6850045002e33e800a8cf719ec00543a1858a163432680e102e20e8236dc6db0dca1d6c3a747078ea61d343838466978f19345e342938ca20a4a14dc65105350a5632882948533194414c44658c9e1192230c64f08c1118e327846288cf193c23344d38982134a617c4c7185d305e0bb8c16839f055c0e74bbf811a2efa5f3c4c517cd31362c5872a977b19545de4bb98cae2ee25d8c155176119ae329866a8a4b194c292447d8caa11f223dc65508f50abe32b82ae8903195424044798caa11e223fc65508fd0446265811085ef132417b4501898e1402270c4c509c113fe26384fe89fb131c27e44fb898e13ea153c657054d0aa632b82a88557195c15542ad8cae0ab2271c4c509c5139626284e4980319546004c4b865a30aa023c069008a011c2b04c4988da03aa17ac32309920bd42f84c478ab6061c0c285f1081310242058018988b161c27643a581160e94621c04700d531060c082d703b9210e327864d108530fe265855b025606ca4dec9bd01f2298261ec0ef01f2263261dc013027a099261cca7701f2272a61bc1ff03711ae639886b894cb0d645b046f18e621bc24e0ca6501f227024c2c0ef01f226125c5cb8b0ba530d60a088f0986709ec618c2cb04b930be2c884fc8e3b1cc438e4c2d8b0e13aa344c73d0d12008a615c3db1837306c011468780461a1c08b4c29978209820e5c1cb02791c0638086998e921a6239ac74d0e6a174a610cc210d391a5e36287110d2d309e04b80bc984b1b443604c238bf61cde3a287370ba51a463a4869098431cf43534c1f8caa122260ec6f7082d1a1e143868698371a2439e86f29833022c01840ed81b600c2075c0ed001a03aa60bc1f5182b165c0ee4c13819203542104705980211fc2b0840f081a05f40bc80188cff19fc38246ff8e8a1bfa608c6e50db5303e0f981da981b07cc0ee47238e621c8a605c5ab03c6076a604c40508c5301e5eb8560980b18342c3865a980702240354c018ab217ac23f4bff83022f525fec30f09d52fee07d8a608aa708642a94b5d86be0e3a5adc65716b60ab45ae821f04422f82345c68b00452d6e32b855f030a061c5ad46d18e7a1b4236ac7110da91c9e27b85288a8f1c9c2a34bf98ae62fae1b48bea97ef165c2b04bdf8cae17bc10f822117be12025fac40d00312fce0c0856097e31d443824b858cae03941b78b8517dd1986326866097df195c0c380e505592fb618e8b56978f162c33047178b2a2e9a340c6810e2d2d9e32b8b6688b3008c5e3827088ab10fc210443988aa00b422c4433887217842194beb8b2a15821b5c36b06ce006232ec64d0c1a161c32e44ef898613ba5f4c4c70b360c7430f850097cf056c0aa84e097cb131c265813c8e1b1a043864be38e9a1c1a5f0c36f17bf0db400c4b738cae08645b94bdd86ca0d8400c4bdb8cb60fd61fa870697b3071c3aa4bd78992132c00c4bd58596195c10c82ae8e57183c32d46ef8e621bba1bbc567078e0d5402783768d772d7c395416d8ace05b42d586bb0ea21caa5e9c579174d2f462c0874f8c9a1972341c6830e9d2f3e0c081dc8e9f1d3c32d4b8384be1c862f7843a838f1d14390416d82da07940e346638eaa196a2a9c5570aa62dca29bc1ff03610e865c18662837b14dc2a285ad037a0e825e6c3fd083d196e326865a8d7b1cc435e4bcb8c2e09ec3254bc984de008c5e3c6d30d171ca43454bc5843a097a5e1c2ed0641073e27881cf02792f060aa810702552efe0d18054977b101c23d4bbb8142027c2f84bb984260a9a5dbc21104bd02c6108821d01612d5e3108b56976b108c21485f09767035c0184bb1820e04a2125c24f0496180430181610a512ebe179835f063d2eb60bb817902792eae0ab815503612ea6086818887630ec45aa832506460e9c176838e96ab0cfc1a0838e87630ec45aa4ba78cae05ec2b04ba58b362e8e1af8560974302740584b9f829e09aa5cec0e701d20a9423b85609737035c0584b998caa015402b8b9782ee15e45cac3630ac110b6217842d0be12e4e1a083a707ed2e462e083f8971f0d140184b8d834e0152355c05500ae15e40d842878e961aaa142c285050e00c25c5c7370e8a1b625c4c02508ad2e1e1fe843f083d2d8e203865516c612041b683208e272dd4256467f8ea21c4a1fac67f0ea50fc61f8802907e92e162f7848096b32d642404b698cae05ec15e82aa8adb15b45b44b8396d60a5a5c0c21304a5137e26284de96ff188c2f84b7d8caa0d8c23f4b7b8c9a162c1ac865b0b9a11825bcc283049d2dde10c85f096eb2d7c3894b7385960a9a5b8c655080e12641b4847896df1954203849906d212025b6c65704320a9a5b5c7530daf1d3436b4b69809e06525b3c21903020a9a5b2c3c509592d8e1b4840709012d8632783ff08c12d7e3a8874e96bb11fc2f782ac96b711fc5acc40d081e00625abc4c70b3a04ec2804b5585e60c9a292c61d0cd5148e291802f0a49) (ReplayFast.packedGroup 6 0x149a6cdc34f0b8a02441fb4d998b02181c3a746bb8c061aea393c3450e4d1ba637483d69b2f1a1436a8b9e9b2b15242a781dc9b272f046c58d918aee137a393c15b0e4d363e17683069b1b1a9c0804d8b820e049a6c4c08d00a9361e10c862104bd36160958bc102c213f26c1c21f030a0a9a268c5f509a132ee3098cbb0be12b9e4dc8ae7031e2c4a6c0c5c705d12fd62af818517ea11e26bfc363090611f25efc5ef17bd35f62af8185030e1ce261dc40508cd1a0e341873e8e670d8c23c467f89861cca21ec67f187510c6275862b061610f42184d7b893619aa6bccbd716ed35de15682dd055d2f7e240836f17bd35d620384309ae7046c6a74d7188ea2d6a6b7c61716ed35b6286862a855700f41554ba5898e2e925bbc65716ed35ae0bd82bd16e5049630181251ad30afc1264d6786d20ee26b2c49118651c6638c862a9ac7085c5dd82529ac31d3c29e82929abf150414887349abb18a420a4d5b8a32192a6acc6530c3a34626abc6210be118fe2c086070a1a18fc3a74d55836206dc0fe805696bb0f845ae4d5382c2149a633c7570eaa1c7437a84d30c5a044c6334d518bc609326a5cd4b0ead353e1098b81049a035c0594ceb99d61d52268c50d09a11c6638c87409a9b06e40da811b02fa00626a5c6fb0b5535262f0864a9953036422b46bb8aee32a231fc6bb0b5118de31f86370be13386009800d19c1351e191831f175e334a6a2c03b010e015402b8cfb00d2350e1af85a30fbd35062ce81da873315242aa839287230e642a683909a7f0e341bf856083af075c3ef4ba3860e0c0c2ba8ba29a7b13cc21583229a77153c2af83949a73180c2724d378042007c1ce831101820f0637386a287770eec1e04d358b3219aa699c02b08b934c6012845c9a5f0e1c1fc4d2d811e0fda695c0bb000e04ca694c5490aaa0e523efc5790fbd349e017802707ed349666c80b308be18045dd4d2386621a22690c6210b3a04ec27e4d1f8a9a157c0d8426386f60e242b0425b84c6178c12d4d1d883a02fa68dc0a30be1346610885f09a2f17c468ac10b025509260b0801317760924689c4d90255344620c84569a1f02740594d0d89b60c1a685c38106053426190851707ed341e01e80569a0b01240744d03843a0062680c5c107ed33fe01a806299cb33943494cfd89ae0c1a67dc03b010e01aa2e7c5ed0bbe09822e5c5cb0b9e33e63a78b6b052533de01f808f00ad33d60ae812a86d70dac6694cf382be04a2678c61704b933be0638ce701321a4c34e80bc80131a2c011869f0dce02fc004831099db0ce42558083185533ae37a862c99d31a3439f4ce7806e0182672c69d0175338e3108500994b0ce44a246e5994a019228ac6850dca145258dcb1b09562c623fdc5f70bfa1fea670c40908691ca6306865d17b21ca23a4c33f0e91337e37a875499bb06840944cdb8cae08645bf4cd981b202e266bc17b0555088611082ac99ab0ff420b4cd38b361582668c03d01d1333e02180e8999b021c02d4ccb8b1a1d3a664c21904bd331e10c82cb0551331610c82d90551330e303865e998304ec1324cbf804a02ca65ec59b0c3e0c7427d45fb822a17ec2694c5f84f6185c38f82cb0432195c2a982a718be0ba42ad818502ae17c409e8cbb8c7613ea645c2bd191532e63048736996f086c09e4cb5842209d41264cb382ee07723efc1770ac1118e1ff84628fb710b41de43c58fb60f143ef4cb1853e17c2657c36b0ac131663018c588df31be43a94cad8c3e17c2640c3e106be166c6404ca78c06137a3e7c58d0f9d0b361668ca6884311042104cab88821052654c12509c1329e0c08c7e994b1a243494ca3805e00ac22f445587fa11525bcc60116f132862af81b4993f1fe415a880c993b15d40944c9b86be1282603c0e501c60a946034c99804a0fe264bc213049d3256170866a992706a42b04c6f87fa31ba648c125191f15dc2724c8d82de0a5a645c17b054d089e37686f50e6e105c113862e9837306c1ec4c89808a01c2643c17b18fd321601f80549907046c0d84c3386c630ca640c31d077131fe15d8bb898fb0b3462f4c7b8bfa1cda374c6e90de531e65af84610a76196a63bc503061613ea63ac70d08c531ce176831e98e32f8c2304c6f8882107a636c04707791c46388873e98d715d418084de98d31cd43a94c6784ce0932632c04300d1318e0b3852a98c31b143424c5f83020a9a62ec2090529316e021807096b31a1436281ec8ad315a45ac4c59824a093262bc153028a1cc262ac0bf0d3219f2629c04318053146021806a989f0f841af83b8988b082414d4c3f811601ba61dc445095930de213845c9867120c23c412f82ba04ba616c1650a4d30261ac846083f707f40fd803097fb17dc222862a96c31a1436281ee96b30bec268475182e20a6a3a6c6ff083d1d2e044806e877715541dd474985da0c8a3a2c5070c551d0e220862a8e0b0d5c5b0458f8caa1c120dec58f03791cf62628c3e8e77087461d416d83ca05b239cc65516b11cce3088bfc8e63130c622472f81f62612394c4c318591c962b98c368e3f0864619471b8c9a302214bc651052d134626084d089d7130c275465f8c9a197a276c4c309d91be63a686f88e331d3438d468d8ea21a32388c7510e3d1ace39486b28d871ca436146958e521a52375c7290dd5083e39e820e8d63)) (q (ReplayFast.packedGroup 6 0x369c1c38b10817f0bac1a8801b012a106405f86a30d361a7c27386dd0dd61a2c1888073073600c422784530a5201f404184cd13362c3417e83731b4d09261a8801b012a036c018864900e6106462a423587820c5210ec0151a19008600a8e50803f0d2c2098b0880372a0411a8aff02a62c5400d834516160d44587841d06962c24175834f161a00a4010801f012a003405f869f1a6e1bac4f88311073601aa00dc23515fe054c58a814b159e05145778a810042007c00d813f012a004c00a88f511ee087404e80a104922a842ea84f51aae06ec30b86230a520c8c26684d509b62c2c58482eb01761a6c34f86dd0d2a0bf46fd837313e2074c717899b036a0dd40938b0d015e306210ec23515fe054c58a814b159e0514577813f0026005447a88f714763434584824b1a2638f409e821d1c7e2f1431b85f10c4639225e2c1bb046a2bfc0a28aef1502007c00d80950bc202945e28aa103aa27c46728dfa9c7f104c5874e3d846a2bfc0a58acf02a62c540a28aef002604fc12584f51a2628ec47a88f71c7e028c71e46a3862a1b9c35180bc8497005411a8aff02962b3c0a98b151a1a2c2451d814515de085c127824b0baa176430084f7014e104c5878e4908762c4425c86409aaf004c09e821d1aad374626d85289ac7003402a464188da1222122cc21020108d60068013002a23d447b821d046a2b3c0a0814d15de2c5412c8d6309ee0d1472384090be2190463182450cee37426b1c27b046a2b3c0a08aef04b2053458a800d0026091406d83510c92102421d84b508bd09165878235159e05045778259029a2c5410e82451c9a005447a88f706960c1c18184d7177617c451d80a515422c441c580f51335091611a8acf02822bbc12c814d162a005447a88f71ac6180c1228a3b08262c24120c34b060d08d600a823504b2188c5778147162a19245878e4f048228ec728c4131a1a2c22727c13f002604ac26d8e4d9612104c6d78a3a9c8f0d141914235843a2a0400f813f012a004c47a88f71c8e08d42f8812b099a13745848e4f083202fc34d86dd1c9a2c4c010842716160bac17e8373096a123c5884e4d91ee23d42f88e4d161d393e47b88f5043a391c2f88013027e08d409585ff1c922c3c009813f025613745848e4d92ca392e2098a3a9c9310e425c8b109c8f02840528e459c7a28ea721c1271b2204aa720c38b00ad192606d864906a2116a71fc5f1014a38f60778aa09c77104c1818b089c730bb419f83029c6f0e0c1f94e358c36127c70c4e338192054c05d826f1c631b543504e2f8076021c02b4e2d807a1aaa715c09d1c0d090e5dd80b2846b090c11a85f09c530094014845e9c4f0d341d38427063d38961c583029c471854309832297230d3c25d8b909c4308d40954e1f82ce14a2625c14b01a2020c6254b9b847e2e6a70ec03f00821582686c34b1a19362e0aa8d8a9c37021c02a4e198b3e19aa18cc017063204f270bc02b005a13dc2954e1589b22f02709c6851c231b541354e0f802e004c1838e0d805a02d2705c3b3188538260a5826a9c0f03640594e05876a0c7a5c4c0291711380e09e800f00d138060408d8c9bff15c41cb4dfd866a1a2a685c3471a1537ee01b805e92cb09146d7472f8e5e2594079896c9be737cc07e80f310c5377e2ad84c50996208402b8027011a04ac0d84cf59756072c12f4cef928a03cc48b4c3580ee33ba4a2c8cd0956232a44fc91f01e62352410c55b1041222e44f88db120608bc44e482380ee222a410c1b719ea06d240fc0c5012e02ea3f6c4c70fda0bec41187ef8a0a20823f6c50d0a0e0bec40f47eb898a131c3f587ef0a121fb246bcddf12660ccc4a2411791ae30d44734007800e045a2e1c5c30a4537e606980cd115137de043803b00d137d626284cb1bc604aa6f9c8c501e221b26f8c90301fa21aa6f3c55b0bda131426585d7036a06c46d08de69bdf00340594de58d1618a46f24ded920603cc4614cf5898a132c67a4deb81b2117a6f4c0b3049d379e127812a8fef177c2f6825e8fe71fdc3f9489f9bce227c11488989bcf08ac11688dc9bcb1b4c1364de38056048405c4917922a12ac48b4de1870e015a46bc14d028e235a6efc33b066e24aa343c1030d0d37766ee80fb01e6225a6eec89f01de23126edc07d010621ca417c38b061120b641688310a1220ba6ebcdd710da03e444f4dd781f6375a6ecc241109137266e480b29baf03f442f4db3868636ca6eac943095625326e9c8a9095622926e8c0db0686117a6e7c0ef118d373607788ca906b24fc419c5a711f920b626284c7105a20d428688328c7f158c31f4dcb813a02da3fbc5050fed3696348805e909313142658da4908f242c3148946908b211c422850d1091211e2838509108d372600680569b8f230c45f822d112d371606380bc9b8702045b04dc180ae36fe00680b49b7b177c2f584c7099210dc21a83a706410b6e2ef85ed098e132c09e82db04bd36ee49f84ab128d36e626284cb02c204aa6dbc3af19f536d626284c9060d36ce26384c9084e0c8a6d8c381068e0c126d7c0d7017105a609a81689b5b0d1c047838307f136ae43b80f91155367e6cf864a9a5f023c6974d8d8d123632630cc6103d536a65e081da9b4f023c1f94da582be04aa6d1c939129a107445e4da1813a00f45eb4d9f898a131c6cec02d0056) (q (ReplayFast.packedGroup 6 0x15a6aacd55007a06da72ec08d00b52d9e2c285aa93370b5c5b346958d2a266a72dc60b088218ba72cca4301de2a920acc1590279395e047864290ab141442a4c5183b607642d18c5098db155c2ad855f18d9350609d8d40998318846604e4b9c9611e272ac1b51c5e07625f3cbe70279394e09e825a96db2db42ab85248e2318242bf850909da1c443164e518c9e0ffc39a4de99afa2f7c1574c718e56101463887529a9f00f402c4cf38426353c04e8b8119e6093a6a7c2131a9e04a4015815f1bd135462ea8d50990705e46414e4f86c611f210bc5ef042e2f842404e4d881a0db423c4bd386c62f4a088c11b0221392e2f585609c9305ec0d84e3f8a1a33ac6cc4d4b8b02158c6cc850d1a95302e2ce8d210276140c6054e3d8b2e05dc0fa857303b62f040d84e3b82ee15cc2b04e2796ae3484710c345063d1c5e2b983690e2d35962038d649c13003c00980e89a6f003c0bc8d548557016401f82aa86d7131c1b54c078cae301a197c32f1a6d2fd60c38bf49977131c65d4de78a96379a676c0d319d9311e32b8c469a7b035469e4ddf818e38226abcbe51aad18de04c86369abf152c6ef45438a86357a6b8c4691ae1172e29c85ca8e7b152c39e416d8b0a05b2586c27316192a061c38a808d370db434d445b8692116a6dbc1611b6d344e0b08d128c730d9431c482182be3882268c56309a119fe2a588208b13162433f4cff80ea33fa66ec15d19b9315e3068c568e6318343984c27818a309a0e5c15703951c7e30b871e9b4b01e40f68da50d7d35a60438d689c3700ec70d4d8f867e363a712c3491b6934d630c8d349923180c6484c73867e31ca5e1c33f17852f1610b8bc49c0b03842324125842209cc0924de186a2117a076c16301d9259606b8964899b0c0c26683069ba3023c02d432586820e9c1924db7869637424b2c965048535a601d8cfb0b4601a269ec62904dd34de20e8008994f049c653812889c317fc2704005800a018a698c08b075e314268ec54d077d346e2d183bc9a27136c0954d0b8ae61722684c0b301720034018812100a933f6046864299ef023c1c38d0699cf15242ab81b08d531b0c354406d811601b2672c04b0092158260cc09102ca17141024bc5842a00625d7c59506be2c562b8856096231ce40718018961f02240234b0d842235a2585c34106412c26673809919c92bbe348869900c2000405d41df805234c20ecc1df0aae07623adc75b0cc12a8623e847f080e129a540c655071200f46008e1c87230e441c749f1881e11e247bc6250cf11c0e26484c5005a0c1a375c407093611e236ec5e104bd1a8e1398bb68d37004400a840d01ce11fa324c5db04bd0a5615a82948c8700f402a463980a213d60be804c872315e402a8390889f164427d41b98d161c0c22540ab87761d2471c8baf0b360efa00dc01b1501007e2b784e08037007c015802f11ea23dc05584190036031406480cb14762bfc587844f08b5006e0558419003e00bc015801b161e2c4c25a845680f7029468d401b8156106400f802f0036025400a841d16162c4c18f807b074e2c3419c81b8899b15d427042fd83361582055c01b012a005406380ab1542029405182fd161a020c27a8c5485fb02ac550809d05f902ae06380951b8a02ac34f4249820604ca10ec26300ad02ae00f80270036003400a80ef01e228ec4cd8b11013e028402b8387161a020c27a868a803f006c04a8015003e2a04063821d161a02ac4f88077099a2c3c32482491616190c6e2869f0d160cac31c8b088c87106458984b31711092610e8b0d099a2c3c00a8248899b1a6c05589f100ee0874586801f1502031c04e8aa10036025400a864316162c446858b09066a37f433e869f0d221332321c0ab13e201dc54080c70036025468e869f1bfa190c584469b815627c403b821d161a2a04063801b012a0d041a6834716162c3c5848d1d1bfa1a7a055c21d161a02ac00f809d0d2b03c4550464981b20d340184643843a2c3400a86399a162c4210ec015003e027c05084f501062a04063821c89eb0ca419d832d162a13d458546378106031c0dc44f591ea23dc199833916122c3c67e8d3d0be1133667380bd0736106418f444f8c72190c5dd40ab933636dc589407b81560d04586807f00f6266c4f883b519f502ae18f83a71c0a2c3403d89f0803f007c58a82fd161a0cec0558a810106087217ec00d147603e44cd8b110497023c6f041af875e022c03540ab947603145404021845a382200fc021147602ac00d8095001a005447a88f701de03e4550899b1622029405181af1502007c1258b0f0c6e389458482fd161a0ccc34586a90d3e371420c84390952040217ec08f070e33dc355424b882638ec1c58b08843b006c12541b98d161a7c05d41af80e6020c6838387161902fe0d7854f0371007e1a8801f161d0086540801500422c2c10e8b09017e0cd41998b0f161a09267138b12817f00845858a3b018a006c05f824900e6092e33e869904950926062801b002600545c780db15fe092c350869f0daa1a2c124812b044609aa125c095017509261a2808300ee2c344f883ab063e113c68440bf961e08747258b0880430084195821d1611008651d80c5003600845878351043a2c241248aff017e2c4c1258b11095e10e43128bc8849701f4041807713362c344f884b3075e) (ReplayFast.packedGroup 6 0x1434289841119d61d5c3aa84410ba21c7437688030ad235943ff428b8c0214443ce86070c061754145876505a23a045c587a90262141c2c384ed038e1d5475f86808517180c300828b0c0e0b142c6874f0ea605c436b829701be1d5c38e85110f3a17641d087991dfa1dec74186808517180c30085110f3a0a2c30382230be618bc31f87ac8c5f144433b879c85170a2c31786818cee1eb231fc5131a9638fc31f844708923bba317c4111d7d144e3038ebf19be35b2288c6010c0e3c443aa87590d021bd43008603044617cc2228bfd0c5e14442898efe9e2318043038c050cb616343d48e810ec9335621f8cd49e1f02346834f0d8a0a1e9a300c6010f613c2e2c086609e130b4c70c4f078b2e2e52782c36909013a0613982d11d013c0e1b184809e030e4c2474e818bb617547404eff895a03440418e129dfb120c5be4efb8b2e07e42e44ef98baa3bde16986a28c07180c3d14ef585a21a8a779c1f305d13bc63b281e50ebd33ae3038ceb1d7d3bbe0428626909b1424282884c9ddb0f4c3894eeb87723ba61a183229dcf010c07347e783fe1f9a772c66f09491a1e0a086869a571a743588d2a8347068c67e4ee3833e362a770c35f07c60e3a759c00d004a02d2604c5b71c3917ee2028c088ad715ac2fd4bf38cae2fca5cac655172934f60a98d3c9d6315bc7594cad8caa32b23eec2d10fb913be30684ee904315c4758410b82162082633c5f518cd089e2fc82268a5b009c2964eaf8026062230cc6191d5d3b7e1f183b89dbb0acc3e14edb898e16442e48e1d03fe362276cc02507e53b5e2c183cd0b513b563d485090f590a4e0b882929cf3160c1e68e7883eb07d46854ed385da0c12768c59507793b3e1e685ac8f7b15943de4ecd893201aa759c5911d653b2e2c8851709be0e042e44caf8b2a32ba764c0fb14250a5607082949d8f0da424984809d8b15541cb4d6d8bea35b23ebc3d30fad1ede0b787b69d7705dc2cb81f503b516262848588973338745cc4e738b2a15c41f182e50b9132062c5874e934f269c0788aa68f8b0ad43e24bdd892a320217fc57517ba006417f838e882b17dc20a4d9986be3aea603c477180d32b62638cac8f2f03843cb4231815a0ad41184c0d8bee39ca5d9c5a11819058e0b18bb2995b101c6564bbd8822366238dc01301cd1c6620384810e322ef236dc6db05351c661b1848e89a3143438c84d087eb1c6c1fa872a9d8716043954ce98bee0ff46744ec197620982753c6211d4d10561fe841485530b2c1544ebf8b023af6303865a9d7716541f18b971b1e0e3a75cc5910c42107a346c60b0d193ade5f3826099f30b142c6817119f1336e2038cda983b3394073468d8bee0ff4220868d1839104628684c10c0e19342fb87570eaa1c7437a84110e6d365e5d8825a97170844139825c8dd735ec2aa86ea882f0ffc05685f70412038415a841708ce151429f8b8b0531308661080c08e9b1d343aa4cf38aae06d2643c56f09bd31fe09c825c859b17bc681836d09010aa664382190d460aec13982cd18fe17543108d83055233cc2a78be704b535060f981b298ef141c39847e78ae606d2387c1ff0ae6305c0bb87e68bf7141c2fd44ef8b0e13ba347c2c51995189e0a78d96882f08242fb87090e1e1c3437686cb1822105c11882990c4e1504347441f8c1611041fe86ff0dea107c63b87428fbb05dc0f98d408fb31f743ec4d038436340a3f3ccfb03691f763f383c70fb935e602c8d4f008211fa662c2370be12fbe203849b09012db610c8bef198a0b6430e8d7916d93aae0778a569c77127470c4d7b8c3635ea5edcbdb0e0935862ca83e30b91172e32685ca985f18846174b9787c63aac73445d38caa165c5cb45cb8b96174c39b8c110eaa35822e5c5410b952fce2cb8bf288bf165c71d43498692117a75ac2a10ac13ace28b85c89cd315c41f18e689d630f8c1af8392887b0f3421e8a649cf737841a88e7a9d5f166427d4ce98c1633a43a14e9f976a10e2739c3fd1ce510861fe84209abb0d8c1ca4aa381de2a8a2b4c56905f6357265cc4c31971105622087431d3e1052756c5e70bd62eba623c623188d3aae70d83bc9d53387402c42178ab217c210ac215042d3a9e2cd84fa9d4b2f142f84ea38c2e180413a864a9a9317646a44d7981c611d46bc4ea18b460efa74fc50305f2137a74ec0cf082d3a6e2ed85e30c953a66361869e882318ac20884d09d2f03bc20b4e958a063482731c55f03651ace09986b30d3d15fe2bf8e62820f041c09e4e938afe142430484ec9d231424304862c82db04c40b64e8f977602da746c6b500153a2e1b4849308f93a2603d80e6996b180465a4e8799ce1722742c4070be11d0e2fb874289ff188427f4e5b8bee396a655c3fd195539462fb8e509cef160c73b4e8385f61342740c13b04b939fe310813b04c11d0e30587429cfb00b473dc02b0a5939e62b1850d0b511b8637086a09cef0f1c2d44e7581de2ab2728c4c30c123942088c215022139ce2208416822305e40884e718a9a157c0db4d7d86be35f2737c011002a039a210c60b084139b664886bb1cd70d2c181481d8aca158c40e4e6986be0e525cac5711729399e52c80f9136d20ee220883a85df0bbc1b84bd397a6341a732c0d71a1d398e28485aa9afb0f841df4bdf9afa2f7c1564e61955a03c44d64e5f9c3a)))) (q (q (ReplayFast.packedGroup 6 0x24160b183830f0a233c079893f12aa246417287f289a32efc00684d091f302e4381c70302c51aa635481ea91ef020403e88689143034c06388b6908f228449b483381a603444844117827e2f9408b48238106208a0eac5df0bda131c265813d03aa097a3f9c5df0bae192c423883310ad1fc61d78ee507ed1fae26387eb0fe63c5428687f08f0b1e140b148df85ce072a463c373061122d615e8c7c8fe7131c3f987ea908b211442545c5898a131c2e28c2c9143251c20e88b8910f1314264882e90df13146c74383898a13241a383828fff250c1ce89388f4b0d1c6da4785898a132412047018962122a293c09d09a336d401680b282c724bc78f81628897026405e4163925e112c0b18f271262373c45085df0bae11b446384d11c0e03cc078891310de0e1c0478b9b1722192a268c9311e4e11b4463844b001a092c78c44598ab2152c780444b925e24c40b18f2708da231c079891308b203c4437892b09a224b419c8527116a034c04c878508961c046e24785898e132420c841d1c8e24a2293cdcf1142177c2eb8f110c9513466e788a10c8a191c703893311ae2414006815301a22efc70088f888b324ac04186251b9e228425580ff125a19143238cd91266235c482822302a611620b1cf271262373c45085510ab2152c26881631096149c49584ab125a24bc6f58e0708da0d44247800d118e19e41c980f30b922efc489452792623c9c2688785120a149c497846d118e19e407980f10b4a171c489886f11f20b741c3824b1c5e248401988870f37070c6d24785925e24c4793846d1e52231a3c0c387091d058e3cd89291e4e24c46e788a10f0a058c6f58e07005210e40068ecc82c71e6c494878509a224c42ef85eb02c60ebc21b84a682c724b43cd89290f0a373c45085510a961e043d2893306a61724314808902c624123d2c92b09561e043cd89290f0a16944958dcf114237c446380f301e2244c43782e30ffe33ec48288df0736312a3cdcf27126215442a58f131b660d141a0892d126624ac25588450c52172417389048f0b221c03b84d11e4e24c43c2839b093222d40638b09118e31bc49747858616134449884a70f0a24ac6e788a10bbe17ac21b878f869a37aa3c2c4d11262129c20c8f27073a24bc23688b5186a231a3c0c8f709a324c4793849b098e132424e8327125213143c287810f3e1e6c3c785f50886182c268866f0f491e0626389311e4e126c24e84c9064e24a43c284c50f021e342838f2d12651e0626384c9064e24a43c28dcf114222d4262841d061e24b43c080d908ba141c1a889328f0b1e9c3c8830f0f093cb63378522908b131426388449e5737bc02a4f2981e60b8c4894f27891224ba792c5c10a453c8e1c38dd09e4300ac687444b841e112a6e7c9311e42373c320892e9e4324bc78fc4b112613c760ab81cd17c93c6e01581288a4f1314263813f02a6053c49988f90b8a0d3c29347418e8218aa010c0cf00411ffe26284cb0ffe0afc6dc4f1981e221ba78bc03b177d221603b808111093c56283850510ad3b7626284c70cea19dc2914df189961324021809d0031204607c88648ffb1ff415a8810994b204476e87fc9207240c07d8df11b4222724a7c94f067a0cec49e494f994a253a6d8c4c5099236c2789c4c709920c8c24c83209e2308fc6d74eff81f203c444b4ef9909206c229bc55b0a9614da48ac02907da015a436c86d12260dd448a4eef825208f40da4edf82b604f275ec35110093a1601480271009238e47e88e3031e21da5ecc2cb04bd21560fc8bd887070e0c18245cf97ca0972100c5df0bda08040fc8be51d09072e2ef85ed098e132c12f81cb0b9d213e42a884e9d4b00ac05c4e9d842e1232742c2e104b93a0e15f81289c7f177c2f6825f0b9e0b4471f4e8185ba097a419c83312a938fe0ad8be4833f00a4013852682bb1314265819f02ba04a241ac83512a938865d885ce9c230e541844927912a249c0e189009ae708ac1168ae49a9738a468ec34d07ed310605687fc97b3165c62044ef886e0c2c6028bd909dd33ae345869f0181337e2a48d1c96ff340c5bf4733880e1cca646c2dd04b51d16304874498f7162c75e4b0f8b2a0da432a85c9161e0ef263ccbd70caa026c2f8840d1ae60062638cd6b1a9d31be23684a2981f015c02d85731c392fbe5f785551af514961698524852b082414a4313856e3232002c0230d121b9c3498005062512162368484936303e44d84bf18cba2f643984b99813619542ac836f1d49085e32a82170901172e1fe860f0b9526a61ff8c7a900b131c26285288a0319545cc44fd8a0213f41798e208c7f05dc31f47ff82c204a20c2c21f030a0aba382ce1d177d1bce07889a8846717f40568232844302dc6e582208c7f168460746318caa3a12317c09b049a2594129460386be3b7a300c66f0f59026e77c809a8893112474e86308b53009c034456982120622218c609086114462af838e89db182c637409b81361ed2230c2c50ec90e8670886a085172fc463c420f888a1e72082c35718e1026e317860108220e8414586010a22180c2f9875317c6118c1ff84610a7614d426086070c9a1d5439b809b14ca1c143ab86fb0e3a088c3d6850d0a2616a42d584d3088e02141eb8105041e1bca208cebf0f590e862f986030c0214443ce828b0c5e0aa440688051d7e) (ReplayFast.packedGroup 6 0x20da414c85310721f4c5f68828928b02a4133824e927f047c5f3451d82aa041a09bc1370a3a30ba499c34f07f124c67468140925f07945b3492d8122366c63583f686c30d8417b492b80b2016c0068cbe925318d418a492184f6185c10c8bd8922700f40734909819223dc7188b9e91df070c47749058cae195407549018ae6353247dc1b502fa05ec07348f7819202ea327c64f1351232e2ca88ca918f157446348f38bce0c5227ec55509f91e362fb8caa846317f411843d786560f5a124c2d70f1905060a0824891df01dc6fd463f8c3a3bda16ac2d50c7d22a616a88a891cf026c64b460581362c32126c09b0499094e04d8252849f026c12741f78136181209ac2d103ee04d40ec48db8136319a46cc1771ca923560a48e12919b33945ce48cb86be2e5a464c5711b31231e2a78c6c918736d45d148bf8ae23b2a118c2090461105e3278416916f1954725432f81960cba3f6c7ed02b922a60bb8bb29147091c77142f185e2090244ec09b1c2922660d08cfc912f2ddc74448958a9215341de488d87c2313c1dd8d691a5122266c48eb088af03646f588890c2a115a444c0d91a4906a60cc81a9076e0ecc2b0425181360942443c20f109610fc3c843f3874a01bc03583f707e601142cb8b1480ff01fc342407580ea19f213ec27d19e11b8605d86e1058d221601e846d01d1220e01480270a55220612d8cb704bd0c5606c831490ff0514137887d9c62030243ac1c303822be2439c9f513da06fc50048718af205f402881b290df0b5c2cb81818302076a435c0bf036a0424095486985be322a433c5490aae06da432c0f901de2602430c09b1ab10fa62ca83e90926359a42eca3d01f22672426c09b170120be1048cf8904702b460648118b0216aa3d2cb6516ea31ea3c6c21919811e162608c228323064456a470392da03c450d46e781a2292a187c30f17991826304850917f91ace09d825a8623188c04d82110c610bae17580230dce344418846a9813a3b9a2e2c6a90201149e19f8ed289d301142b044b38b4e0cec5ac43c1804e00ac6df8054862b336404d82428613065c6424235891e3c0c24441d191fa01e444740ed874e1aca039c5df0bd610dc1a08dbc803b00740ae807d00ee0c240e88ddb10ba149c78e887d10ce1c0c43882eb09d221842e28863013201cc076831507823712076c70310e2106420e887b10ea12cc1a68ca880e7074403e8861003a376c03b885d06123c74433852710fa1c0c43884e902ba0bac039885f046a107407688748b8b34c443d4235846a309a0e8c5c50612208c78e80730bbe17b4132803b03a117162658309098a337403b815d0a4e171444a8883099e1e143d2888d1112177c2f584c5110210dc20e878c8f4b0c2403980ed869a03b23c2c0770b8a1acc1d3889281db03b40e5470387561aca2e2c03b0612171460146b3898e132458545c58612149c26584c519ba0ebc1d585c483a3074403445c586123c740ae84c5098e23bc472893912b2133c274879e8a4f0d3c2e243d785d60c421c1c6b301750c260408083110a23dc47d803b049623f20dcc4c5098e3c920b1c3310d1505760b18e2502c61314264824102c60e0c26284c9105e0f5c1848703029a06e409f81510a4e375c0ae88111131149e2ad84c50a96132c46c8eef10910f5e18481b902c60e0c26284c9105e035c68785271bb2053443280f1117d0c260dc8163070636c44a783d7127a0c2406b8d0f0f090c261eb81630706131426488a906120e2c07c88748f0b233431b88b687af0f5c0b184c509921e141848163070636c4255838b01f221ca3c2c3d7095606e40b183831b6213142648dd3105e035c3d280f110e50f5e0b184c50992231c0b183831b6221341c181631b62253c0dc87030f0a0f5c069886b10de21a401186e301e221fc4518e65119121fe6d8887f01ae1e9468783dd0b4e0b9c460487f8736229444b83dd073a169c43f8c53113521a606980230dc621a2437c88702c521ae1c181631b62253c0dc870301a6131426480230dc603e4417886982c636c443983dd0b4e0b9c43443d781a6058c6d884c5099236d4184802d0716376c01186e307ae21cc07880f90f49213603988231bb600ec72047038e06149e293887c8e07058c44383828373058c1c184c50992213438181b9105e21f20dcc1630706213438188331b62253c26284c90612363c1c5887510e621ac31484ab010621c443a8861083a06e2426c5df0ab617b4262854b098e132c09f884d02a2054c0a6814711e6236c474812902ba33d2426c911029e072c48047038e06149e0b180f901e222c429388d48e07058c38180f901e2227429388c28e071c0c2ef85d70c9620cc0b183831b62253c07c884d115236d40168d0f01e22332426c07d02c618a40788db1098a13246da8309005a0dcc3d284c5098e008c37183dd109a214a3d2c8a51a1e232a381c163070636c438180f91ba51e1643781628e07058c1c18db11b6a00b468780f112890e0e0b187a5070513460a88149029e239c6ec89108707058c26284c90a960e0c2ac8e108707058c26887850706255438187f3919e03bc4554703927e15442a588ab01f624640d185c905c61fca268c7031a1e1c0c05c84d1047e23e646780f31231134647c878502c60e0c2a885ed098a152c26585d7120a172466e84d10499)) (q (ReplayFast.packedGroup 6 0x29a2284c5090fdd30d626484c70ab2154477545498a92153c0ed4b3b81de234252ccb3701e62b1a512ca59167603cc5124b3b81f6296652c80ef156929ee5228a7b0b4e29ba589cb131676169c5984a8781a2031c5434b6996d23214157491b923603cc4684c2d9226205a58fccfd102d28ce58f8a59149a08a45194b1f81f635cc58f4c23819a2932536ca4312d2169c4e2ca6d01f22712601ca2b1cad2c5645d89571c662432270cb1514f1048e09184e09613138409181a716112b3e15b875e93e302c412f49d791fe23f418a481b811631923f7c7ef1035201e01e80eb13e2039a3f4c807056a1fa22d7c0810b5d25ae61180f101de25aa4b8c97113ae28824b8c9d701e225c2115c22b159d2f4e5e28252960300f44898bd301d10a7e01e829f01cd029e02880a7145528e61b18c9a945715e40ce8560845708ac51c822914552b466a2803b014d28fe2a48ec49263040c49840c5947e2b440628b00963308b4062436596320d9403c8a0880bf01e402f4ac9850609321b2c3651631297607980ef14b9273656480f113992c5e07889c495f7015c0d68e1c95e336e40d94a79958203bc53648759b9a2292439c87510e62bc458b4a5f93fe03cc4f349bb937603e452f4365951e2c8c57d8a0900bf032402f404d86ca01324dbca79136e03c455a4a7981e6300a4c8c5a710c525a653c80f91399218e431899114512196616886501e225a24c8c0f91321275e07780f91311258e4b189d69487268c07c8a4297b3152c2ac838e973b152c2ac8396962b39642d38b9c95e30714578477f8422093a26cc4d709b2347c5ec40a78bda17ac0534777978a093a117c66d0ce210e2115cacf045e08ac56643d387a61ddc1e3877e94931dbc55a49ab85ba19aa4cfca4901f226aa3cfc99f01f228fa287cb1516ca2b340a68b0687ab287458643cb87960f543bf450b8a16143c3cf4c2f987a28940788974985b219450b4c23930603e450c4979805e34ca431c0ef01e225e242fceff10be03bc4314c0381fa2632509c97d01f2284a43ac87510e52f966d98a00938703e44e14bd980a2014c1c841b78a96156c0db4bcd8e76244a5e3c197034a15825e1c54b0ab606d25dfc39100ad2ece52a80ef15612ce659c80fb14f12e8e2a68ca08e83152467947358bf21cd43a048179cce03f407d89748a1314342848816973b2b240778a78833306646494b9b82ee32225c8c5790729258e07c896282d305a40184aff97221862567cacf15fe08b451d42d985b233225c8c4271a690bf60d582fc9683153473148139026212a58ecd350a552b8619b83311681294606680d114a12b6606680d1149128c65188ad914aa08b45704a3195b208ac1148a3095a328fc580822d15a11ef62b387bc95b32b64524822f16392c367218d1516192e0608e801884ab09542f8855b17212a361968333151928b60a7814914591dde1e987768faf16943ec83cd0fad2c565b28b148eeb02043ba47a197021e84284879e97330d0c61b4b9786be0ef25c8c1dd17c92e062868f0c8a23153c2884b778c3a22025bac229000d029e0538bd68b6302042d84b679c6a186c69a8b6693e703344f94b67978610ea5b2c1510292053c5858ade962b2c2c56b4b0d899617c2585c13f1b260a1a56bc14b02a62b5a528ca390b4e294203ac0750d2233fa506c15315f11b9e06986e68eeb01f4041899e87a70f4c1e6877493e703440638a0c92bf021c01845b180ee020c4f945af80fa01dc4af445d86a21172297c5b10a5e16ba033c06701250cfe19f80309613024c0184b03850619e2508c0c701a6284257cc33d1bc927460df81c313a10fe604783f8921302644844af78ae23b8257ac5770bfe137a577c2e31d012bb62f485dd04bd2b9e25486550912254a56ec6530caa128a569c54b0ab20e4a40fc09b047617c21d0c3a11606052456e43a18296053c5694287850e0e840a8814315ed0e861438aed028e2c1a143c14502a6053c57a4005873a0cb400240078296377c36686cf0d320a1c00380ba818b03141d0881e8e5f0864623465f87fe197a381c70301fa1cba409c85707a60f3440949858c3e10da381c9850e05017e0e0805e90ff032443f4ab9811e303a530c09b098e188468c4a5b82ee28f626285770ac1287604d8cc49437027466840cf82a6033c6914a018ab215441de49f595de19f21a3c08f068e38da4f6c34f1a0126e6009800d03111be676186f919a9265621f8eed1d85261e0f1881090a7287407c89868f2f29840778ab88edf1e5c3b7419386be06462cd83bc82b7056c018418d95ce06440c68193134906460c889949073214c07d8838936326e407c8a5a9353064c26787c0933b03841fa496d81c2197a28ac4cf066e14524a7c2b5105d214e4d88a52852f05c416282968c570db45cc44eb85f2057220dc62f013600ac0af8243049d071e30581c70dea32e4275841b0c5520e607e896e8b9717f410485ca906f00b464c482982c2059c12847cf8b0e16043e747838c4618843a4421d811e066c70e821c8cbf31d432e44e18aee1382259c21104990e0e0a884b280bf050c695869300be000400183828cbb1d6432f87590cc2162c3ac8f0b10521e0c41c87590cba3c2c41488510c1e20da41cc7591e1620a42c687d0905319cc3ac8cc30cbe183c32e8bc70cc21634414483797da) (q (ReplayFast.packedGroup 6 0x17bc315847e8fa7158470e85688fa316541b485730b1d1f1e758862103ee17c23dbc27904ee00c23adc2e90b76137c3ad8ce51d5d1a0e59f84ab167911862308770853708243a887b7053518b630386830c591bae32a84790e0e15543758d1e8f8b1f143e3467f9abe00f433f47a59b96353c40b475b894e165446642758b020fd212cc4450f49067e0cf8932843f084413a8cb50c2e3b0208dc47f08f60da42534111843e31e408d811104b23542390cb3309562cba38dc3ef07da00c228ac02d1db105360a685148e0f2d442558b528dd708745d146e79d36185c7518c288dcb027460e46938caa2fe2324c11b0c5d18f61ac87071901137e2da84de8c631f4c162880e8c3703c443c4615948a03e44d240f581ea180e30181bf03862572301c69312c103d628880f5038307040df81c313c107064f281c1153514464e88a3703822752270c4e1144e03c44bb44e181f203bc4c741878ae2157c0c38511072e0fbc02a43f381160fca067c0cf066e0cac50344df8b76158222bc351069a1722212c08100fa268a1eac15d066e0cac49d43cb901a1fe441787d0873330443ad43438c9a18346348c0483af15c46b040798ce601e20c9c00f0e3501e602687ac80eb203416287d0809b0b9416e82e30fee013403a85a500f2064c33c82dd06a23784320802b1639064e2d2807900ea19e416e8bef091105a618e819280f31914026c04d00f205a4247807482d31694026867902d2126c0eb43079daa1ec20ebc48900e905a62d2804d00ea19e416e8aff1c6a186c0eb816906861094183832082d305a421d438581de2b0a183c0111c5208d402a82bd1cdd075e2d280750cf2186c16e866b07322d9c0b4c4070911043e0a68153050e2f04566404d80ea123c24483630c2a18f42038655009a11440878b6f093225d403d8169058228745158e6f01ce13340218399077d05a630a865516de01ec203897506c6114c2288579145639bc073839300860c1a087c2dd0c2a191c5db80750912043c31e8cdb0581043e03a84510912195422b804d021e075c6a28c5b02d1075e03a863d009a123c24482bd0af20d8c203865508a6185422881d7145639bc1c9830796120c1a0ebc0750c7a0134247848908a2195422b8363080e1c6431c842702d20e2c17b8b7e82d325c44c88864821f01d4323863d009a123c24482bd0316114432a845706c618540dd810f1a8a075c0b4807b1dcd05a614389f30eea25c443283cb18c1043e03a848f0c8e013416e82bf0af2114422981d916122f04175805302d1013603a804d0912195431e8615080e25d416e807b01ce18c41088075091e0e0431e838509be191c16088711782096a026c45100ea122432a863d091e0e141c084df0c2a18c420383630b4a34bc3238b6f0e32349c16e842707aa0bdc02686a3021d01362288b6f0c2a101c32a84fb0aae01345bf410f84b60864087813d05d60b0205ec40716f901d616e80bd00ea131c2d284c50a4619e471a84e0809b29a4696804d07e113866a58834817b02f403a85a505ba1bac33c44239a06097a022c04504b502f6301861b0ca613841a880bd00ea16946f08e291cf60c5401580db0a56166416e8e351a6a108c32489d7185e29e4372857507a51b9670e8e5f0e662e341be84e48c0701d4301469785ba38d2270c075017a180c329861b062a38a453684e101d60af432146038b4a19e205ec07500f316946a582dd1c6a19e203ac0750c8a20d403a863d0c8a185405e8655080e0c5403c40bd8c8a114c30a80750c7a191c3128419017a180c270803d1c1210244eb46038486265c05940bd817a29b2290c5ef04c9142e06686e68893159c4974045808a270a14fc0a3053d102e5f28a0487f30cec57042d98c3a0b621d5c14f15ad0ea60668a108713165430143838bc223ca091c52102450bae0bb8d4083a317dc22440c9810a0e0a03cca6d1456138203ac5a508a201d406484530c8e01e416e839b02ba255447e890b12460544068833703a200741d582eb126d074647e8151098a131c0e8888f0386142c37240c987e234b434b407581922dc403a808b075611443f886150876179c20583151a8a333c617407580ea032422982dd0c8e185422885a512a6023c1fc8b0b07120dec0478b3b0cae0af43998e5707521c845b44b3b87120dec047880717060ea4456873292a701d43238615083202f461c40758192114c5b884510b4a0eb41d18075011e0fe41c48b0b12a6195c3994b0b99b20afc79549538e6603ac456cb3b115901d6064839b084e0b7422980790c8e185420c80bd13e601d2064c4510b4a29a469689531616032258ac80b0a0a2022585c4270caa185418a84530c8e01e44f9841912d2290c0a885af14261fbc1988cea92a716942288d2d0cda2c2c25289529617185418a866d094a30e256cc0f110ed28ae2f8807b053d275e4ba80ea8e67387451540c996e21ccc1f840bd8c4a036466c80b3044602544eb83151176243406480bd029e38c413846979c4a2e7203cc6451bc101960e1807900ca1a5c0f54a6981163472502c5590aa20efa287cb0b0a1d265e04a8b1492eb195c65846938382265a067ca050662280a03ac969148616bc4de81510fde258c19881c300ca01d434989ad019e25d2515ca2b00a917a62f485ed062929465288ad89387074c5d447ef9386) (ReplayFast.packedGroup 6 0x7f423f847d0bb217845128243005a009441b83f7075a26dc5408054823702e40128e5e822b02440848a25022a2c0c6d7411582120244512811f0cf2195408a836316fa15e41c785d90bc210346a48e8f1a1a1fc208ac0910212289408f89b70cf21c1c09187f10476046c25385e1081e04546a441238caa02dc05c801500260034050809f005a00ac012847f02460c0c02b8e7115ea04aa08fc65503fa11fc23e85d90bc2090c0168025106e0fdc2bc83ad0b1d045632a87f116f2192462c819b035602cc1b58d9c822303ec53b4091812209ec112409182120244383867908ea04542ff8d6f022a044408f80910d061c1c08486790e4217fc23a84770caa185c5e5851f0a32198465284a71cde225c23083230086346a08ac091023e0ba43838475021219e408a80e501c6360c253801918be1c7c4cd815706310456088811f05d2024438381090cf21c8423a86550c2e198464f81151949047e08480910cf2044438382c308ea1c8432a8617059619846528c9f1e161d4c36b82d105960b84161872101be1f1414d81e5163502460848111023e0ba433c816b1336185c048819f0caa09f42ff892d0aea168c151427d823e0ba408481110cf2087c6e58b1e82d7024460c82051d36055c13e411f82120b440b582f10cf2026c1088ea3196a185c28c84d5023e3ada178c2cb0caa19e430b85ff05e105ae16882cb0222042433c821f02d619e430b8655072d05ae33c821f03fa35240b5847883fb0d8c1b483f082d7372c32a8477069e05ac2a7857b04c6205a0b5c8cd19ca2032088c109022207f40b543b1856a20020b5cd6b0caa1c1c23a86790c2e19840b583978c760bc603d8dcb185905ae30b816a83fb0424088867905d20bc42ff857703fa19546b58617024a067c5e5807b183a244c0738a3f10ce003c68942f18212044433c82e903fa35ac0cf857906c6185c32a82a3069e201c23c839705e235221a7c3ad094d0a8e737822199ca108a0cfc617126605ae74d825e8223042432a867905c204442bb85ff1ad6185c03d891311f504762d18a5a82230424088811d0e0e11dc2bc838f0caa2e446a284a708ea0b8433c8d8f077a1454673411d8212044433c82e10e0e11d432a852d023a02746b58912824718ec31985f0823b0424088870708ea0b8432a8d6b0cf214b473789131a0e00f400980270eee04ac51987668223042408885770cf20b842ff8123023a05ac04e8dcb11f636b4648416b86c615dc0b58e4d08f2103c47d8dad007a2e04647416b894e0f7c1f280dd006104762ff85770caa1b9c47d861700f50446084819f06c615e433c82e1023a027447d8dad122600f40bd82a3044231e408885e10c26006423c832506c104760cf82e1021219e42bc8363023a11d42078d4911f60d3c04788071a5a2c04724859b1aa504760848655033e19e42bc83630586037c23c84a7075a0e9c4668c071a86158467280150026028c0b587771976185c1308edf076204744278b38823b04743a986d716722c5462287a30a0a1fd21d8c85110b2183464f83ca833f042441b82251a1e1b9c17080bf0dd61d042f785e11a92093c0cf8bc107623612375c6e70caa14b2373c08f1a0d14b628a80be844b042433c412f805214b208ac12f0c9a1d7c37387d5100620243078ec307fa10fc08a87550f0a089456d46e785661d9a14dc7b905361eea03ac0750f5d145630b86610a2a1b9a330c09b1a31145631d81611a2d0ec630b821b04c1035606a8a0c8503111421f87ca823b1f3c33041098caa047408487071ae2129c14085150ae20ec46ae4109823a2d6c0848515823a2d6c071851517ea2dca28ac11d16b635c414082a90f490a062b981ff0e2e129c375411d8caa0a0438385150ae2357408e83b1094d1c966048d88876315c42ca88c91196387444483b0823b14543928b7d081a103c2f085ef06c615c4140838f1aba19540ff858f00a2339c00c811d0c92383c51247258caa0a0428a85711aba1c1c6a283630fa233f439247d18caa0a0428a85711aba1c1c6a2836303fe1c923adc0fb14e51c962b8838f1cde129c2ca81d7077a090475883b08a2b0a0438385150e4a289449589b68e4b1f44253451585021c1c32a84770a2a07e422f8d4f102e399416882e88b7f09cc174451585021c1c28a8d4f0f4a205c687809d005a009425384750caa16547378c1d18ca225453083228a2b0a04339870703fe129c2b984770caa16546858e6f183a027440b8e2f077a391c2798eb107cf07dc03d428185020f8c1f38363154113360078ca687cf0a04084c3e707da0fbc2b883630caa393423c85b50b82137c2ec840f19ca00640bc81090c8613346ff43e787c6129a140c6550b7e0a0428a83e708f617642f0824314490f9e25382818b7e19541b483e70fa211fc34d8303081e17842f785d907d60f9c392841b0c5e00c414085c1190e3b02392c0b7144916fe2df85151a1e19542dd85b519ca205c48a8da68b7f0f9c1f585bf05a21edc6c045bf87d6341c2ca83690caa1fe42df8e4d08f2171c2dd84df0bde1784207890119ca15a431745bf8ff20fac68383e70b2a0da432a8e6f0e4a203c732809d0eb616fc60e480f9cde16ec26f8ce50ad22f4a392c57303fe23ec3928ce5013a04843bb82810061203675785608ff30fac68387f79b96205a3f8c24d1aa2))))) (q (q (q (ReplayFast.packedGroup 6 0xb8c160819d01d619bc252859500e61fcc4568815175e0e8c607879d1c52201a039c595033a179c05b80b919b2003404a802d00560094039879d111e015c402835f02222052217c48901d628946d78365016e02e466c802d004a10bc33c849f0cd20c6440582e8885f003402b8579002a19bc0ff84a515ee075c1f18db51a1a090426b842f036215745dd492381d609f40b58922925f232412d492d8612122a405c0eb1016248e3908a48901709f43f48c9f0762062c0d083cd16462ba45478a8716e91fd624581cb06111ca63fe872910160ad43fa442f8b2a17742ef842f1a8a2e5c60740738b2a075c02d80570ae6342c007800d007e01cc1d38caf0bba10da3c2c0f914c507060e08784921b372c66c80b9005a2222483c623084524060bd8c8491f7295407c89b28c730f341d845e78bb2179c2f085eb1d1d0d861b086390845236e04688da91e703f4079897a91b70c2472f48c989ee3b7a370ce9903dd00161be89ff15122cbc5728b2d0386031c0a480048c630ec43fe858b0c5a18c21becbfb164d0d9605c80b7004a358a02fc05f06c90bbe1be82ee8c930b8c40b412b81a2308a000c14f0512192450989631b4a0004370405f963604ac2558a9115fa017c592488f8b82223c45dc5b500e6098c55c48b78b6a05aa457cc17190a3052452c5731d0d225e4be80f114fd171616e89b6810302042e2488f917625244ab890d0c5238ca444c407086610d430f8b6290e303cc07e898290d72aac0778a4a8f7703bc3dd47a5941e28d44e9805f1475070607d81c089d31e945274379866603cc07d8a1e80db075c1bc84e900d9219e0fd8d0b0d562eac2c8810690b3076475d8e1a90a7188c440433d867a0cd4595439987322cd2428cdb905f90eb616e83ac909f12ac199832d168520de32b8eb4906b07bc5b086c1065a0ccc546869d184e299a010c01d02ba07bc5b086c106661b44452890700422382417c1c316b11f8652080f913410ec61d887e0902b06740d68560901f015c0088320901b2b14404c0f11391201e53c84ab14e603bc562480394e62c945758b1915211a9e19c832d16951a2634486a690033b2454447df807a38a402a47d98fbe1f645a7833716891fe6278888282b7056c27b88828fe31fc44b980f114451fc607c80ef13151f8e3f1896701e228523f1c0f901de25fa28ac51517651f7e19c87de87bf0f7c2e240c5818a2a0a3dfc7bf1565005e00b80131c1a0c823ebc7d716251f7e199833b16911f6619a833d168d1f5e07d8a7a8fab2abc0778a528fa30ce41998b28819b034c0668a568f9f3aac55947cb9b5e0ba23dfc0f113691eee53e89e300be2a620e0c0f3143103de0e080f70a211ee66308143038627aa3a8c0f301fa262238bc34f0ea1145607980fb1441141628a85048c93205c324896305ca1c5a3d2c0f9135d1e1655380ef148d1dde4e980ef13c51d6605b8cd919c10f161e287d88ea3295c1168ae2878b12a43eb83c4861302341848d3e86f70dec60146118af221aa187c611061d1d2653980f913911cd66e580b7081e2df21ccc4ab16610a4e162839905251c7e5828ad5045a291238bc1c314851bae02780ad088225ca367caa501e2268a346ce7514991a0e52680f9135919ee07980fd1301192e4cc80f1153d1926617829d137918ee3f182b90f7d18ce37b8e968c5f1c343ac8c7a8c27130c296434389860d0a1ddce470775180e33d86ce8bff06cc160452d841214b22bdc2090e6914b6056868c8a3715e417e8392852f0b1414b415982b209921a0c5910c42146c6858341089d11ee11a847a8a3f184c2ff8d5a8a330de426f451581e603ec514450594ba2ada275c89509ab03645cc447d962e2b0223cc8af01f221ea222c85301e203bc4b7441b938e03e453743f787ee26c214bcccb16d60a5a1fbc0fd01f625da1f2c48914490f7e28880f90c0507160e181c515e50eae1cb847e821f0eac0878adf02922c1a1e5c3cb15f6016a1e5c38d0e650eb615782c0872f19542a6855506c6397a0adc3451c2e056a087c151021d0e460ae82f915a50dae0a7815116410d3e2558a3085e310fc1784319805a00941fb42f1888a2052159c5790fbe13ac1c942a382ba0be45ce429b94b605dc6d442858bae177c3254037806e1e6a141c54d0aaa172213ec1e50ecd050e0df814318c108965738d3e83f7153c2ab85c883cb1d7c15987708247024409184a312a1048e048855b0ab2152c2a888b71802129c0ae82f9024607945ec8e571739079660085ed0bd613142658d79102e1e947328d0f1e360932091cc0102ba0be42eb854b0bbe156c2f681e517b22e7457b805307be368433c828516f2048c32582e11b7206c20f2cc010bda175c2ef867f03ca19e45bc82831b3e343a0f2c67f0ab6152c6aa81210aa219cc3f381ff0dce341c2e48029100906ae28688da812302443ce419f84e6365c259416b811e05ac6e8412b8256282a088c111128105ae6428262812302440b58a58822312ac4a44091812204440b58a1b166e03f44e5411182d6044459b416b8122128a095c4ab1411048e17480dd03f5047e2938eb10e91045606980c71521042616287508123045404881090caa047c33c8a25136e24ac1b18b7d0bb217bc2f0840d12ca3a3c121864b083618bc0128d0d07220e3c0078c9c823f045404881090caa) (ReplayFast.packedGroup 6 0x1644311825b02aa220202ac5a5009a00842368477094e005c32a8cfb007a27cc02a85c10b6a1b9c1a38e57122a062c05382dd034e0dec659801d11fa3c4c1ea811716c1029e72b85b50b8216ec48986550c46029c0cd821d1176328c6f340a78a6e138c1f3406d833628f45e04055807a39bc02a89130146029c00982e900da02fc321406d9226028c053801300da341c05fc2d1004e0c72053ceb1017d01b62b98913014600f432a8053071e188c17c815d08be01ec0fb826109b2219a02ac2dd120d008633c804d094e101c00b86550b4a00842dd85c10b6a015416e82c103160284617885f10ca25ac431848f0ba6053c03685af03de1b043688d3d0fe2328c2148427089e214a050c08f0f02049a02ac7030f022892010c017009a19540108e2900aa0b741608573014233ec5cd806f1c16217c5fb40a18582062c4f985a50b62305c3ce80a110ca25ac4b88445029e2d841e487890ed60b143b040a18582129c2d8818b13e6109c2148e290b4a101c20c81a70142043c5b080a7024f30041d540a78316169432a846b091e0e2c053883507f216cc0ea40a19cb2123c1c5836080ab129c0108427194638a420c8017009a19543818a250a2a33ec2478571067a01546428ddd001e387478381270b2204f4050433d838203740a78a250e060e2c04189f30b4a062c41a422b8b66214206ece4501e603ec50b4021802e013401080dc818b213c5b040218582008467d87f1101625c2010c79d00421fc4255897080431e740d380210d1a396453c814f100500860d385b10ae6062c285865508d6123c1c58053018a0084087c14f145a05240778a92804316945b087d90b66008439940c580e61ccc2d984e3021e027c06240dd802e013425382e9144a123c28a822b01ba09f409bc80b0f9d03760e0814f01ba2894381838b0a2a0b0c28585a5080e062c0298623086e0c2c19e8503171e04dc6e187290fa10cf60c585150106053c2d287d916c108ae3ce809f8956027a0eac38514e1028613e81c10ece1e943dd822a813f2a8c52040179b96027c00b804d016e123c00a800d014211fc2e281d4848326cc0788ab0817f07dc656409f9b9619e400b804d016e02e4009800d013e00ac05f82c105d237cc1208591172a0b440c44241809a19541688189063a2ebc25340bf809a02e4012802b005a02dc04f80a1001a004c00a8cd90cf2005c1b680bf05ba241c25383e31ce620847588240817f005c02680b7001a02e4012802b0e7a174c034818b0186025439a8cd90b4a184405f88bf0a2e13741d985af07821a5419e836b16c10f06438867b11e623dc0a786e086db19e439e85d3027a32343f383c1063a0f8c19188c68237131c32a836919a5005e02680b106ca19e400b82dd02360db41e58027005637021b6c365033a15cc32a84c70b221a4c40a8e1d094e0db448343cb86ca19e47178c17016e004c72941d586d2241c253405f90e6017c3b1411b86ca19541b180530e6a02dc05c80130056046c72984c70b220f2a08dc05310b222bc0ea85d28163027448940179d4a15cc32a8017098e164408d84c70caa1cd405b8469070e027c3e340178ae60ba424f82d1002e0da42ca848f0b1d005e25385e70c46005c66c8436802f005c18e80b1005a0094407449f8caa0d8c0288735016e02e466c824b08d20054009809f005a0f0424c81d7064620146a28ed087830c842538437063a177c2e943b38f7e03f4079898a86cf164c2ca84a4863b04f4311826085b726e405b422f804a02e2102cb550641078600680b680cb0b446fb404d809a128c117806505ca03ac0f08489136d078603282e5009a128c3338add01d608140f08e1b03e637da102ca2506ce24b20f0c065011a0b9c172804d094619a4333866f15ba06a464283c1040a07843fa82db124506a60e5811d834a023456e8e5f14722f1a032c04d08720192039c89b01de2302032c04d094619bc075831d05c6019434b849f09420ed416084a30cd2199c3328add023a01cc4f88ea70d66009473e8577008d04762a5855b0e7a378c0d9407389420ebc3ba83b3076a0b040c584a30cd2199c3328add01d606a44f883710186047415987010d9e11f403986a716c239f4087469780ca03ac24f804d09461994334831d05c6019416088a90d2e131c56e8aef0bb63a3a34bc0eb09460dc424fc489185d0dc61b88b7680cb0134251831d05c619a43328add00ca00ec6a284c908450d9e24487f280cb0c74171804d094619943338669058222a41b381ad034e06740c584a107362b74075849f098e2e9440a8701074639643cb83a100ca201c3b789e6893f128c16088a905c619a433386651102009c1f2842f8bda2bba1f2c1ad15ba10bc40a4367858206b456e84a107ca131c40a8e1d06ce108a217ca391cbd0f964408371805627c218ec04d094619a407587cb07c90a6e14d8d8a85e717bc36e42ef863a2612039c5230f422732026c0eb091201342e289b7185e0b8c24f404d89121064075842f05ba0b8c17282c1033a062c0d381ad074201cc33c86530d2e199c67d849f1cb204ac3f98e1d102a0bbc1798427009a352c53c85b110690bce075812b1cb233ec1d0888f07e20dc453c85b105e61a9c499c3d316c1223e3f983a104c629e4401c803101712ac3ce449f816e044600a800d120d01ce244842f05ca)) (q (ReplayFast.packedGroup 6 0x37413e8f230faa37745d98777038610e4066806d1b2a0764280813b1106032428240a380aa013401f849d19f619bc24d801b000a000c45482e3144a03740878515022e01b603680a30faa1ddc3e781c305021e72051c6390fd101b642b8c9f0faa1ddc3e781c30f9a110c3e4403f8cf2015401f8e1b0036000c13c800505c6289406e827d1e462ecc2d8806d0a0a054419d87d50b4a1ddc01b882f018e29f2036ca251e4609f45d98de1026d00fe33c801b000a000c026865500da11ac171803f0b2e296c71e403f80060b8c026865500aa001400d806d08d600fc234857304ee028c07a88a51db6342c2ca84a7020e024c311827904ee029c19f8436814f029c13240f5809a000c02a801b000a01b432a846b007e028c17180dd0ae6062c13b85b3045614dc0d88e1d01ee2eb40498df70a2a390407a40f7809a195402a8003000a01b4235822b0b66006c01f80a31bee0b8c28a80dd08d2062c75883410f6e014c0628ce30a4e03d607a80f70f8903d604287d5019a1f443dc814302922b2a062c4f70041028e171827904ee0d245cc80c5094e188c05188a5089e029c0838264814f176c6c8810a814709e46f0409380a6123a01fc573049600fc1718ef909bd01b61718a2480370b7c001400580aa0134002849b00060b8c236801b0c86395c13e81df0125006e001827700aa0134002849d19f6199c332866f09360b7c171846d08ee22a45e6801b00da077c05380938e421e72036c03d1a0e1edc5df857906962d5430c401b811e2e4c4f684fa800b19e4001827904ee0b7c17180551226028c026847508da11dc7378655012600143218d4f0ae238a409184990c46099421b801b0409001602a8913000609e413b809305be0b8c051804d08ea11b432a8573000a048c24c86230e1e099421b873b003713dc76d400580aa244c001827904ee024c16f82e301460134236847704ce19545cc80c5094e33ec38786230b622f3413284e70b2232b4227806d0be6140c1be8631000a006a062c4990b2a117468540a7910e1d6a049c71b0dcd01560018daf05c6192462487028007024c0268003093a126c32a80a7018a11ac07a8cfb021e047c17486650cce0b040c58815034e22a426484c7064e0dc426284c70a460f540ae82f90bae143c2d88073024e142c63080550fd6249a093c5ed12f2173a08fc2d30005043e1c383f081eb0134062846b014e024c001849d0936195433286670cd20ba4160810f023e03d4159848e81eb0b0407a84f5016e0054211411f809a000c049849b01f2045e24d8438821f0c6421c80b901f3221c3f840f580e23acc03740c5814e024c0268003093a126c32a869b18021994333866905d20b040c580f519f603e440a83e5034e28e4014802503be0c7c4f885b11cb229e4181810f07a6142c06240f5985e03d41b7842281f319540fe881502d503d6600865508fe176474740938006024c05fc66905d1024e0018093053e19945774093817e029c026846d08ee000c24e849b0582372c5c8877514861a0c4e28813078a09a4341814f0316024c194893281271a0c0a78e6f063e1fbc19683d3012502fe053804d08da39bc001849d0caa0fc416082a30af20b7433286670441029e3378002806b0cac19a8934804326140c884a6802f19546008397154211fc2ca8c0f0ae23ab42c78c8480271e6c01b80351315000e33c8017009a000c23680bf102e0b0405f804d000611b40108017002634c41d387ef0b4a290c341814f0b5e17044b483310127062c4f98b6080270134001846d002e02fc40b8573004216541b486551a160b7405380130ab62bc2009c18b0b4a11b45218683029e1dd42ca8d0b138a15cc7348e6f0932195460e8693002627cc07a80290126077c18183b5018b03143ce40f5925e231a05fc04d0042000c33c846d093203d405f864303be0b0404840bf81ea16541b48655102a02fa07ac46d02ba0be457b8d070dce38bc0148f13140102fe2368499009310e409140038cf2005c0248703009a0084160859512d630bc42f870306d2126432a819908be1a4c0be81790006018e1f1848e8007062c2ca85a510ca053c381839b0eea25c468581ef05ba1b0435f86c70d621a44371800300d2077c3f8833909560f6a001c14f07363b4446487e301ea04cc0a0800300c6256c07c89ce809319e402680210caa165402483e307d6303c2f580a0809300842ca804d06d2005c0248655144a300440a82c0809300842d2804d09320e6c00b80491c360b0413e85b10382037428a814f017e0dcc1c584390a161f4460d40bf8b4a016c0ef8ced0f9d01260108595009a0da424c80170caa15cc685804905d2067440a811b0992391c5688ed080ab371c0778dd30f3901262ca8d0b06d21954428818b0b4a0e6c16e81c101ba145429b814f010a35140f78ed10d821b1c36886e300920dcc1c583d908720de43e8404981ba145404281c1029e1694607811f03be142c13580490fd21f441ed404983821c5c1a780f304522a52010c679009a00842368477094e005c32a85a500aa290c40b868305ba0b040a7818b014e316c02485af0b8216d40f789690d821b4469e8749194610a421384fb10a5012640b82c1014e012425340a78ae6165c75d829b05d5012640b82c10ae639bc05381b30092241a053c2c1014e342c6dc8198814f) (q (ReplayFast.packedGroup 6 0x11d42f8804b1cde3124354823f05ba137c60a8ed109aa343c016832309f2017a010c021012318fc000402185ca0082020cadd01b9008600082730042004c020848f071a122433c800100f7195400d40418cf2004c020807b018a22b45d7407b80020b7433c80130146241403d404185ba028c0108e1b000219e404d8d4f00b2374472c868d008229e40a780910946129476888ad084e10b411b88028123000423f85e10d450116310810704a1008600080210122011433c40918042307c337809080d301a4245409180020b7400982e3014601ee5db85e30121008600980010576028c61780eb08ea0b7417182e50042218433c4021985e1a0c06880eb08ee241473780010136088c33784df0eea008402180e7178a01ec048c2510c46096c06e856f176100862d28a43137a258c0e180cc8027155c2ae854f00020aec051809b00261c1470d816b190a3aa40148025012a08e412380b10122000c1c58deb0be2139433280270052157c33c81fb0a5213cc01040918aba024404f86650485027e2af85570aba03143ed84a28123157c2ae809108fd0256000863f012a028c0098c85000238a416e85570aba153c38282bb05c619e42d28e1b0752155c2ae816b0b62153c2af822304221a8c31182510fa606ec3ce888710d603bc066809e812b028c00985570aba153c754816b1c3638742af80010576026c62480e7071e01ec332855f0aae188c3c183bd094d004e000863f0025018e2ab855d0a9e1b92022c00310c1004e00082bb014603e411f82dd008a0b74000809b0aba025407c82391d3e000c2f88247047e0aec05182e50cf2096c31180031892157c2a780010136129c009806303f6346c3c184e50e4d03360a781ed184a09aa009c39b021a16942d7855d0312004401980cf019a192c530813d005e04fc191879b0026276c19789f8819f04340c48033002216bc068839b021a15742a7809b0446298409e8edf17ce00bc09f81d7060a0c8c13586cd1c261a4403080ce81f30254244809500020aec6248311087203e204ac00104460254617823f0472398408584a30832225c54382e50d9e21f45cf410b8abe03de23f80a78bc22bba04ac5570aba153c00082bb014633940c980e70312025404e81bb0cf216940fc82dd05c61a0c0228a43029e16bc0f686c10d3a23dc50940a3857e0002048c5e10485006e18880dc800711a424440018006000400d84cb098e152c26285ed0ab6154405182ad054e3684048812d19fa190c72b8029004e14a42e482df0fbe222c3ce87eb014e245a07ac15d05f2353c72b8bd88147006c07a80010ab617b40018d771c36177c2a885ed098e132c14e81a3179e028a07ac2bd0005006e00d80f480e30ae43b3401b8006006c03840ef957e03bc53540718006000433c80710cae351442a82dd030a0b8c5ea8901004e015a07ac071198e000a064c5e30bd1031625280bd094d02ee32b8e570dce05ec13140919ad6000a038c0031ad60b2c10c80710cf219945778b730c820242053c0fb14e212ac53a40918006360c000803d0c86009432c8ba11cae353c1448e2907520244682809506fa0b2436f869d01762002048c0e316da0bfc0fb40718002000c6b58e570c8633f46a7803d0cae35143378571014e15c401382cb1ad6154c5b985c9012211b425284a302d201c2048c55f1b06009c0148219030e38a4048872f0c46102426b8529018a0992053c2a101920372004c67b0d2900060008003198e002433780030002029c66340e990e2269a06ec4a317d6129a009c01313f5029e053800100060b740c282e317fe3a9402b40cd8de62aa2053c003014e129c064c2190c462bba053c001185e1224000800316de2ffc171896b05ba061402b8d8704b625e476f87f110c618a43d840a382b2097a025c04b08ee03a2000c0010c82372c6d5407193362dcc311873b1a0901b6236806d09090006320800080db195c16782a500d32ebc252405784b6361c09e400180021fda02ac5b50b76233201fc85d0b4e270200dc2e305b10006000800985c619e416c80028003000c15086571b96190400d82e505c619bc52184250d0604ac25184a5029e10641cd804d138a00041da87ef14260cb40044001800619041728dcb14860b8c2d2829d0001006e6e58003053a1904150865708ee0b9417184df0036290c34189c512d2015401f805709561d2202bc84b0c521d2202ac5a50002000a026c3a309bd00fe2368a430d06053c3ba8003053a26f407285a5051200fc0dd81ed0d7e1b24163403f80d201c424c81de803716cc2dc8836800326f434189f30001003e007800d02fa32ba002c8830a46015c27280111cd5000e02680030036001401f805506ca26dc235806d19b20ecc33c849b110d01b61b2865503f216dc2de8df305b6158202ac00305ce01340ff80550cf2126c33381a880ab000c00d8005007e336417382e1076602dc00a800d120e221a01fcdcb0037013432a8003000a00fc02a801b144a126c3338ddd023a0c2472e4055809a000c002801b007e19e432a81ff1cba15c46ee8724807f000c02680050036195423b846d19fa06840cb81ff05ce00fc24d8667023a28f4263888b0b861fac59c403f83fe19e200dc70308da205a002c2e50007000c6d7800500aa000c026801b007e126c24e866f19f6028c1718667144a) (ReplayFast.packedGroup 6 0x8e6fc807b007612a401085df0ab617b4262854b098e132c00e809d0142170c66e8f0f19fa094c1b9818b05ce222c67a804d00f2008c371809f0b4a0f74476868711c1027e01087eb013d028603d801d1bf200ec254815d05f217b42eb8edd0142093c2878d8c814301ec04e803d04e6010e2ef85510bd6156c2f685e50a96175c42481b10d56386c013804305be099204fc0fb1161027603d8ddc812b17ac2ef85ed0bae3a72049c06102aa0972047c91d02ba13144ac887b13522392043c55b098a152c0d988e30f8102160ae88dd099e247a03cc07902a6051c4744079922205144784073896a2542036c2510bfd01a62268078802f005c244406182ba0be42ef85eb0bca131426585d71d062c3202fc15d05f2177c2f585e5098a175c0af823d161901560ae82f90a96132c0af8ca6806b00d40ae404d91ba1a1c475404989063722021c25704a901060ae82f90ab237bc5df403b82ba0ccc19a893c8043010401d807b008601ec01d8021008219d43c08e2b11f100ee010807b1bae377467b891901f622aa010c0410cea00ec01080791c5623e40208675004201e401d8e2b1be6036405c84510092057417c85ed0a96132c323824d1a12009c0498ca6808738ac6f940218bda175c2f580210bbe010401d8e2b042e19d424489508043010401d804319b2057417c85590a960e4c3238675091e027c6f8840b0042129a021c0410c8e00ec04a801d01b2057417c804911ae19d431285ed098a132c02182231c562e2479582bf049a337402584d10d0a1b541388dec809723d407988c08077057417c804911ae010433a86250bbe17ac2ad84c7099200ec025807908a2114c6eb8ddd003a10ec190840b1bee021c70d895f03e204fc716815f012a2f24481404b807611e4020803b186a131c2648ee9009233ec3238095003a057417c88d71286243c49c8959112622f41ce815313e900ee020867502ba0be42f68647009600ec03c8ddd049e19045ec867f01e9012e0ae82f90ab2152c6d5885f0726121201dc0410cea057417c8559007600f4025803b0cea190201dc8751bba0104323815d05f2012446b86750bda175c33684a70736102c6fb80871c3638bc01d8f1703762e340c5837300e609440428b6518c207ac36386e314a20f62025cb89177d0126322804080873364020c27b1c7e0a1201bcc61029e37b2010c669004100960ae82f908b1003e2f585df086a37542a885590772368c67d800f104d006e46980f110f5005e2ac84cb09920394588400f8ffe224a001c66f0036004c00780030026331a007c6550912246a001c003001e123c00b808d03fe321402640178002003c2448311001e000c0098001091e15c4244846b0f02129c00b85bf0b2a0b443e98054802f16541c5851b00a9003e00d800300262894007808d03fe3214034892a801f000c01b8013003628940008017094a0d9c0078571175e017c0cd8054801f24ac60785731906003c0148027004a023c71484090166172417780151cda14a200bc0bd0d36101c0208e6d08fe028400b862b050600a4013861f0a51006e001801b0002026c0248a1b19b6012404e804b110a195c6a280010426004c04d84a70b2a02ec02181228093195c6a280010426026c0248cf708da128c2528487085a0dfc768404980260004426889911ce057c10982df10d22ee46c182ab1cae04a40c384db03f500de00980488037004c0008c4901d60c4402440038026000400181ff03f2006c019c19f04e615bc04d819f09661a8c12d8621127d006e17080038026000400185be80130adc3b84003802600dc05189b70002026c247857109120d8c00483930caa19bc02a823b000632b46db81fb0035000e0098037136e0004247857109120d8c00483930146000c32a866f00aa207c32a82d114c21e0c2538db7161d002600080130b4a00dc00480a3136e000c24486550cde123c1c0878f07660fbc1f6806101d2034c28c806d198e00ca036c01300aa0002030c0d704fe00c202ac273096500ce32a814f04460c4453082d104d6129c19286cd0da60e6c1d786910d8616bc0f78dfd031615a4019806113ba0cbc5014037802600042df82cb006d010e5da84d51da2129a01bc06d0146027448280550cde00040758311013a039c0218013024600dc27584a68147004c3818641102d01b60368c48813f2b644674095818e0344459407b8bbe10ba009c0130bbe0b743518000808b08445db804504b5018e530852a80bf026c252836700be3874216831717890106203804080bf12941b388cb1d5101065be8d78806f018c02040218c3a2eda009c02100261774000823915dd004e01b8001004208e4009805f0002026c00185f10cca006c33c405f806e017c000801300f618fc33c407b8cde01a65d780c4809b000400dc0690ae2006a01bc05f00020084123823f01460b74172804d0ca6195433c848b0b4a234447f83a1124a00dc0788891199a21e2026c48f000218fc172805f000200841238239047e004c051809b0cf201ec1d085a5094612941b3842d176a0e6c02680951c3622547544095950e109423e80950d4e30aa04ac47d0956203203dc0010cf2004c04a854d00f5025602f8001004208e407b405f80020aec075847510c2000415d80eb062219e417284a7120a000415d8021013a004c04d823901d6)))) (q (q (ReplayFast.packedGroup 6 0x56c1a282650c42318a021c2cb0095009600282e305ca0b740218024806f31043e18825006e013c4b94043891a11cc32a87ad0f6a160400b80550e9e0134160804308c101363d6847308e20af41508d4f009a1e4c3d88ef108821f8202ac75500a71bb43b3879310461ec2026c0e50492220c628815b02720bdc58840258a16123423986550f6a0094160818b009a014c011899f0f3e053c23081bb0101014e0048d07102a1fe412d404d9cde1eb4020802f1c4e26ec4418d06804b0af46a7841b004700bc3d640178c0e183c3c84005891a00143818e2f002e006e1b48f05077e337c20685570049005e28a8009091a2f7c38186550096005c72e81a5011a068446d83971a6e073c00d8480802f00245ef804b0e0638bc28182e904ce005c0268d950046076409d8883072d008e24085d90bde178400d81311982008c2be80530ff61ecc3d787110f55014e01788570bee18b2026c07508c21df41e38788802f012c3ea804104fa327c3fe83b1002e1f741e3813117e21de2025c2d100831ed43d886070ee21d944a78766800b123417182e505ba00141b480408087168c52d817703b61c9c1dc4005891a37a4020836f08de0b34160818b0a1600144b588650eea053c5a080430096220c621404b8aaa157c0ee851d07bd010e31084fd113a085a020c2f30901001616082b11c5e0674002855503ba1ed423087710ece172c3c940058012069c0d68655090220542ec801b09e2001201dc2730efd00de41d885a806b056c13040318f0a26fa017c787078e1dea011c0090caa3aa470e8ba7004634dc744873880531d5c37787ad0f0e0ddc3af402582360eea011c00905fa3aa2010c0c7020100762c68292800f031c003401b8bc2148200bc54911b1003e58f8a248013002400e801b001e00840ae82f9087238a46518419004600c41a68bd9002d008e0ae8009004a255419b80c301b2036c455890b1172025c0a98c54802f00244a88021001e38a400b8e2b004500960108ebc8037057417c800900362e74007894712a2104c4558da100470024010801311f1006e00d8009001e0084262879d1b76251c4a880ed02ba177c2f5843f041e0bec21b88308037002400780210f3a36ec4a3895101da177c2f5843705e1003e00480730cee003a00bc0090fe6341c6d5400f801e12dc0048950801f00244a3801d002e006c0048021098e1314291895502ba0be45ec87ed097e008c2648025092a003c19040258012177c2f685e5098e175c17a800f801e00a4016802f05ca010403080868047002401084c7098a148c4aa85df0bd610dc423882c8037002401084c7098a148c4aa8c011cca372c485822301a9005e004815d128e104c455400f8012246447c80fd143621da004c00f004a002401182e70401003e00780371bb2002401080170996152c0ae82f9006a156c00d81b5194e00bc6f584c5025a088c09f8025106600744ac890f15f2253201bc0350ab6152c00d81b5002e0094047401b802e00d40078025006e091c030802b1742006a01bc021001e00242a58551002e009402685c90f1e0b8c419801d0b4a05744ac88e5121e2534314814c802f005c01ac009001e17ac0128da10469005e01081b90095003e00780171bad003e0078017006a33f46ee40358012009400781ff004700842ef8551192a19e200bc2e5001f005c6eb85d70bbe17ac01b84c502ba0be42f285ed002e00ec1278043161a00bc0118bc1004a002401085510a96131c26480350b9219e416a8df7140a0c84651800e808700dc01d85ed002e093c445855b0a9606c401280210aa23c8c2e487eb12b100ee01b80250012177c2a8854b0076212401a85c916060b7c335403b802e17b41298ddd007a010a00bc0370bbe17b400b805f05ba024a00bc54b0aa200dc0048025009a172401a855b0bda06cc17182510076005c1d6404d8042177c2a889ab0cf100de01081b9006e012e1c88009091d00de01081b9004a002426284c7006e05842948351068a003a01bc07b006e009400485df0bd6156c2f685d71c5a085c244403780423a12012c02503960b9c012403580121e02012c037001200842a8854b004a10e46f584890936115c33c40258a9615440128021001201ec029804d0b9203b401a85a5106600dc02a818b1786368402584d11b85014e012807b006e00242ad854b1bb206c402980559e4619046f94053806e00242a8854b0b9201540048da100a50156010889f19de2112012ce3f004206e40048025098a00842638e1f00f6156c014854b006e37640d880d71e55014e1c88484804717b426284cb004604b2026c0bf0cf100de01b80090c82377201dc55b0bda152c0364037801200840094009897612e4004402380aa093a004c4b1006e01ec004803b009a3b7446f84c9098e17ac2ef84351be228141938da30aa213142a585c91cca38842f68023049a18ea026c4b10722025201dcbc3036e37640e54037801201ec6eb4023872200840ae82f9098a131c4368085123e142440c400991be01ec0118da1096200242ad854b036237d40908dd9031612c42f585df086a228400e8da10076057417c8551098e13240258edd012a01440298bd7015e00c41a983271afa37dc0dd8036801317ac2ef84350bda175c10b855b055a131c2648e1b140a0c9c6d1875d0f161db400480e11189) (q (ReplayFast.packedGroup 6 0xebc5634045808e0ca41968333157a2aec21582ed1c460112023c14b00fa384a00dc10314fe052c03e80c7008e2b0400d832d06662af455d842b18e5011e468834d097a011a016ca7f153a052c4c6807d018e00540168ac1187e06ec0a086af0d9a19f4223826c805b040c0a58339003701fc46a81bb0e962a9200ac98d00fa29fc1cd832f157a0ed45634013985e078461780b7001a004c55d80a1035e30bc00a88d100c60edc05c801b005a34ec461406380d630ba009c00d014206bc5608013158a12ac617898d00fa29fc031806b845e01aa031c39b076a2af420e80628147053c5564013801a02844db88d1185e010425a863500250286563800d8b8a0032022c0d908b500364db80a7185e028404c800d1012032c02282e31cc203c447b86a10d321b54352826f0c4a028c08082e50849028e25480131395011605182e31cc1003605389b7185e0b8c73080a3014e26dc617861b01420b9421286cf019201042ea804501b2026473088f712121a8411186c5016a00340dd81d303d6062c1d6400d801a16a46ab40a38296053c05188a30d9d029e4db82e304b5028e0788992814303c44be400980121e6204fc04108690276281816c812f158c0d5407f82661ad403f4095856a3172028c0511a99017e25884bb0972017a049c6710f39023e30e8f090f0d0236020824e810f1c4c32d40858b063b3a040cef10f5901ee12d813109dd01e6385875716f501d66058b5703060c6c6818cc080e7054c0b14071958e12dc560406d81c225b432e85cd0ba21c3470285450a761b6a033cb5300262cca031c32d06ea1ba41eb40618aca39da02fc005097d016e307872b080a1d3202cc4af0009015e01b83a5182d001625d8004801303843b840038012000a02ac009116d014e0048224809f0024392404d801205aa025c0090cc101260048928808f00241f9404580120e0a021c009062101060048314807f0024587403b80122fca01bc00908bd00d60048d44805f00246a340298012011a011c0090ac100460b88c44800b19c400284830f3219d43da8011000a120c01a8677005e1d5c3aa87530e462f8c014884317ba008c37a86ed0f621dc43d687a9060e0ffc2fb80e1082e32e40e88e9108ce082c1068c5704d60d6c1ae8602805f19dc01740358cea1ed400880050cee00bc3ab87550ea61c8c37a8be300522f743d487b10f5a394474985f7040e04c474882670c4630c2017c4110f6100ae3d880290c5e1e1a014ca650f0d008e303860d0f4d005e3118ef48023001433a84b10906210c33b87b5002e20ac420883f07fa11043078ebf0a26252c0088754802f1ec400b87930f5a0ffc22085f704ea0a2c3194011907a1bb437a82270aea105404d87e4800b001471c848d0cea12c417c80110052008c3c940298f621e3437b86fd16be1d1c62687430f0e0da41f483b90b360c1a013c59703e90096038875e803702dc05c80150035008e3118d74803700b418140058cee1eb400280118ce21ed2002c009002212c4246800506222432002c675000a004405480170f621e4c60686f70dfa2d7c3a38bd11cb61d0c16182671daa361c690846080231eb4011848d000a12c433a867100221f64012802f0052088c01d827305ba0b9428580270eea006a013c21104e609440158026805f00a415f803a80531ecc3b487950ee602b42208651114e14b2012c48d055235ac0148036804719d42468005096212a400887d9004609cc285821104e60944089803b057e1ef415882a9091a1ec43c9877b0ee21d7c027816f032a1adc37a80250e863484183402b9c5e016409a8d9509990096108827304a200ec15f82e505ba195401380250eea11c4530851d050e3632013c05b004e0112011c64d004600ac2308d210f621e4c3b387710c261ea2012c70312e2218c1728024805712346b580290ebe1ec43c987670dd61dea011c48d005600bc0148e2f091a1964011804106d23a82014cc71005100be41c89bb05ca00fa015c2e105ba1f5a012c5a710c9008e3b3802f015a29ba002c48d000a19d42588023080e10d4219861f068a14ac7908888804719c400286750962123432a8043004a008c2388d0f005600b403140238012010c04d8655042a008c1b48ec70bc2090c4b2802d005614ac2cd80350771008e02182150f6a1eb4004809b0caa01242f082431cfa324401140498092140c24080170b02196c3ab86fb004632445d1881d130d008e00b80228093091c05386550902153469c8a610a45010e05c8dcb1b5e00b4015852b0f5a1ed42c0802900861acc0204043802e0b0c02a874e80532f7c16e8de880471eb42c080230cb500964958c91025e39f4024402380521dea002c48d000a12442468011880e188c21a40058cea12a42588671000a00ec0028023091a0b8c17282bf0022353c24684710caa1dd4285822304222984414852b0652006e27486270c29004610a88290a16088c00887f112e225ac43287750672189a008ce2f00b2016c00d80111106389c022402385be0b743bf4005800a009428187ad0f6a010c01181e302ca3c3c1738839009611840f987bd1022014c396404b9b06266c02b4023891a11cc238865505d2059c13c804b0082013413e8d4f11f6008c2d18067171e0ee2026c7dd02ee148c4418a3d1a0e1d02025cb8501c6360c10c801905ee) (ReplayFast.packedGroup 6 0x15c013401f803a1d5437a879300321ec43b387430f2600743aa86ed0dea008c01d87a901361dc43a986d70eae1ae400c87b10036140c03f85070f46014435d8071003e1d7c567811302de0c4c2b684610ef6021434083810872221c033403b84221dc400d80190f62181c3a185031a421d9414b82b100bd009610481e50531008e6b5801d0eaa009400d87a90b0e195c37f87570f2600643d8875f0076011c28185070f46014402486810f3a110c011830f0f0d008e3c980190f621e74221801b0f52161c303806306d2008c04383c30006020a024c01b07ea1e62023c0190f621bd43a1404185521d9a01dc7a90df61c8c00c87b10b1201fc2b3878708921d9416b85a300b10096165801d00321ec43c987550dea396c1338d86803b006c00c87b10c0e00743b88c050cb61ea42c682490ec9007601b8025006e006c00c87b10c0e1a3c3b282890f26007401d87dd04f900ee023801c806f08243b3801b00321ec4303868f0eca301402387a8804b009400d80190f62181c34787650f261b6414c816f0ebe1f7400e40258f26006c00c87b10c0e33e43b286f500321ec400d864d0bee0ff43a18cb900c900761fe80190f6217dc00d83430f51003e32a800f17c200da00cc6750f3a01ac13d807900da185c00d802500321d9c2fe80ad056a1be43c98407003a1d9416887dd0f5200ec034807a80770b44779401d80f2082400e801a8033009433a879d00d609ec03686550c2e006c02182bf00961e4c5db840d081e265417080190ef5009613d806d0caa185c012821115de1a8c10f826100762b24168851f0a39009603c8acf0cea1e74035827b051201b4312801b0ece0b042fe80ad0df21e4c07f8025148e283c060887f0d4228d436a8d8b04de052c51740258caa372c05c836500922dbc01283b30956010203cc9210ee101b63cc89210ee2006c035858100da26743c9406d8ee219d43ce801b00d6160404587a900da1e1c03c83cd14ca0d64378870d073e19741858b5708c101b63b8801b17da1184036408b803630143a98be301c2118a015c02b0f31009e01387ac805300a43d640899d721eb2001c0030f59015e02b87ac80ab01543d640859df61eb2041c1fb0f59020642a87ac80ff1694183407d87121eb203bc86f0f59007e00f87ac80e3321c3d6403f807e1eb2037cebb0f5900de01b87ac80d719cc3d640638b2a1eb2028c56f0f5900b61f187ac800b1694002401b8f6a004e03187ad0ce21e7433687b100a21e1c016806b0df601bc3b280630f5a006c224875f1ad61dc400987a3024a1d9c10480510f0e19c43ce8ed70a6614c41e6852f0cda1ec4169872319d21e4c6bd8bef0b32316c6e587a91d2602b409885108037018c3d686710f3a01443c383cd00261e8c33682d300d61bec378806f0eca161428183070c3234d4185839f0a6a021400d808080a319b43d882d30c3a19c4031839b0b3e38d471d87930f3201c4183841f0e12118c028800880e319b403187ad0ce20b4c30e8e1900261e8c03586fb00de1d94224875f0037049400040138cda1ec4169861d0ce21e7403586fb0e3a018c3d6806f0eca161426085630a1a39e42fa85ab09a61e1c04081131c6a38ec6b586050f261e643b88767080a182c00d801280d7024c03187ad00e20f343c3859f095201aa038c4a90e2a12b4336820f0f6101be33885a100d719b4048852480cb3a543d440638b4a1802028c2a90cda000404740198af2320c028801880bf30344a28e5a80b31c8c37d8e930afe04c40f1818080a7017c745402d887a1e6200dc4430f61003624887990036003406f849706b21194029862f0f69006e24a8786801b12d402c84190952003415880f3005a2b140698a7f1842006a006c41900b212d425b8065010612a408a806b001a018c562406b800e29fc4ef8a8902020b9416e86a5150a2a2c34888ee801b0ce408a8083000e12a403589e7156a006c17282e3001a028c552406b810612a40314065800e12a40388b4d1412034c03b8a8f00c7091422540538cea1ec2027cbe9013a32f2023c273042239fa01ec2090bf21cda01dc6350c8e023201ac03503861c7a01ac9fd13b208b44f440298cae0e94045803b005100ce0e289ef037e27da017cd6509260da432a84830aea35fc6198b5d111a0f841ca8e4d007a0294180802f05fe02ac0bf8df6804b169418c400f843631fa002c05f0cf1000e33b879d0ce619dc00181ff000a0b9400785c715ce1c1c01a8e2b136d001601280050ce6011c0274025840607fc6428e5d0ce6011c33b85b700a61e72002c03319b200143ce8673008e07fc01285c705ca0e62019c1f903fe0b941708032809f0b941fb404780b2000a022c1e703d21a2a014c06f0b2a00a2020c751048100d62de804e805b001c52f40218bea1d1200dc0770041004e328857a801b031c3444007800e00d4006801305c62bb200acefb0cf1004e003801311a200d2009c0071c36003466b80350caa0022006c065000f00346178a7f131a26dc0098223048e08fc54b8aad0036005401680070d9d00b60e6874a802b006c0068c2f136e004c11f8aad048e2a5c0a5822311a229fc4c68015158a01040038aa50112055c0e686211c05001e0c780068037003461789b7002608fc5568247152e088c4c688d114fe031c54e802d158a010400d80451582))) (q (ReplayFast.packedGroup 5 0xa243a986d7000a188c168800f004a1a8c3b3400f85a2002c3cc87570e461d5400d80190f62181c3ee806f0f5204c4261800e802b002c3cc87570e461d5400d80190f62181c2a0817102de1d943af82d10fba01bc3d48131001f31dc3d181250ece0824327400b8ea61b5c00d8009000a010c3b3820902121d9400c87b10c0e0b442fc87550c9a0ad414c854102de05d439b875f0fba1ea415a82090eaa1b2c3ab87230c4608c411984030802099c49881111d26003a004c0050032037c00480e10f321a042038043000211ea004c00900321ec42fb80df0eaa1b2c3ab86fb0ea6001400d8607002a150401c8543052205bc1478173051a0ffc2018401177a002c3cc86ad00862dbc3b3801f0f0e08c4119877b00c2054c08c400981be0a243aa80050a7e0024002835506ae1e1c5b78798802b037c3ab86fb000e006c00c87b10c0e008426187a9002a00745ed8798803b001400d80190f62181c0218b6f0ece1e1c03085031a42253c3b2401581be001400c877b002a101c021801c80431d5c00d864d000e037c1448755000a151c2b280098ef6002400fc005003600643d886070c9a1d9c104803d0c9e0fec3cc801d9dfa000438c40098086002200ac2890011001e002801b0b1a162c2c387650f0e2fb43d44005803600142c387a90b1a1d946908503003a037c5ff87710a721e4c00c87b10c9a1d0c674873f16be00da002c01d0f26006c00c87b10c0e001c3c38c4d0eae1d5435e86f10df61bfc37a80050f5218841fe842109da396c3a18089083e0264185830d182623dc281859d09fe1a7c3b28131008a01cc02e83cf037a0722002c00500361e4c0038787189a1d5c39180190f62162434040139ad61dc2002c01b0f26001c3c38c4d0ea62f8c00285fb0f3100163c980190f621e742218013094e006c3c38c4d0eaa1bfc00e80df061e09643d4877b011200147274007803a1e4c00d80190f62181c003877b0882005400f879d0e56021c3aa83d10dfe1bd422a8e5b0e86054c31b401f803a037c0294015800e1dec00d8793020a1e62003c0070f461e4c00d80190f62181c33180190f62110400d86070dea00846b680890f51001e3c9801b00321ec430380130aea001c017879d0e561d5437f86f5170e1d0c18585031d4e01fc0168015007d001e3c980190f6211041af801d01be006c00987990e56016c3aa830b0dea1d0c2818ea700fe00b4031807d077a128c2588006803b1e4c00e875317c6007c3cc8c3b0a76012200fc0230ee200743a986d70eaa1e4c00d80190f62181c3268655003e17e410482b5129e025414c8765058614f40b7875f0fba1ea40e3850300fe) (q (ReplayFast.packedGroup 4 0x1ec43038bfc800300343408011001a0064007876500161d7c00180090ee20b2c11182190cae001431180010026179c04f40138cae004c1578557009a1382009c2231036395c0198d8b031a0b8c01a4011844600640058011000200243b882cb001a195c002862300aa1d640184011801a1a02007c0090ee2086445a875f00121dc412487a9001a1d5c391871d00321ec400d82a90102000c3b380770ad604c43d1873100a2140c0148084801b00243b882190eaa1bd43ab8723000a188c00c87b1001a0b5c12487a91d2604c412e826705523a442fc8766801b00243b887570df6001c002801900361d946b5875f1de2159c22485ad0a0601fc65e8787078e0f343bd879d1aca00aa005c01300131d4c36b87570df6006c00c87b10c0e0a24004800b0f32003c006876508c2042414b80110ba2081c15887670c7a025c3c387a3002a04943af4015800a0064224804f00fd00360058753002a00343ce800f0eaa1bd43ab86fb00321ec416180170c121ea2006c00f00161d5437a87570df61c8c3a98007000a188c00d80190f62181c32680150586005c3d4807f09863a4c0988b8b0ece17e401e83fb001a10c200bc007000a1f7403a85670ebd005636b8799052a1d9c00b8004801f002c3cc80090512006c00784610cbe006a007c0150012) (ReplayFast.packedGroup 1 0x1b00321ec430380070cb600243b88041001a1a04000800d000600243b88219000a188c3ce800b0a06020c5778b7280171d5437a801b0032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20791 : (runProg 6 (evenMask 217) (s20791,get4 s20791 0) p20791).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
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
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h15 h16 h46 h47 h62 h64 h75 h78 h79 h91 h96 h106 h126 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z4113 u15 15) u62 62) u79 79) u126 126)
  have u66 := (R (R (R (R Z4114 u15 15) u62 62) u79 79) u126 126)
  have u3 := (R (R (R (R Z4115 u15 15) u62 62) u79 79) u126 126)
  have u67 := (R (R (R (R Z4116 u15 15) u62 62) u79 79) u126 126)
  have u14 := (R (R (R (R (R Z4749 u15 15) u62 62) u78 78) u79 79) u126 126)
  have u42 := (R (R (R (R (R Z5019 u15 15) u62 62) u79 79) u106 106) u126 126)
  have good : Claims4 f s20791 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5540 u62 62) u126 126),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u96 Z1226 96),(R Z7005 u46 46),(R u96 Z1226 96),(R u96 Z1226 96)⟩,(R u57 (R u42 Z2091 42) 57),(R u121 Z2976 121)⟩,⟨⟨(R u16 (R u4 Z351 4) 16),(R Z6034 u75 75),(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨(R u96 Z1432 96),(R Z7228 u75 75),(R u96 Z1432 96),(R u96 Z1432 96)⟩,Z2347,Z3337⟩,⟨⟨(R (R u16 (R Z783 u15 15) 16) u32 32),Z6486,(R (R u16 (R Z783 u15 15) 16) u32 32),(R (R u16 (R Z783 u15 15) 16) u32 32)⟩,⟨Z1750,Z7637,Z1750,Z1750⟩,Z2665,Z3725⟩,⟨⟨(R u117 Z1064 117),Z6767,(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z1961,(R u53 Z2808 53),(R (R Z5006 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z5699,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u121 Z1280 121),Z7062,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2212 u47 47),(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u65 Z422 65),Z6138,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1481,Z7333,Z1481,Z1481⟩,(R Z2449 u79 79),Z3428⟩,⟨⟨Z901,Z6570,Z901,Z901⟩,⟨(R Z1814 u67 67),Z7695,(R Z1814 u67 67),(R Z1814 u67 67)⟩,Z2707,Z3787⟩,⟨⟨Z1114,Z6824,Z1114,Z1114⟩,(R Z2001 u47 47),(R u117 Z2847 117),(R (R Z5044 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5835 u62 62) u126 126),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1328,Z7113,Z1328,Z1328⟩,(R u42 Z2245 42),Z3093⟩,⟨⟨(R (R (R Z518 u3 3) u15 15) u27 27),Z6246,(R (R (R Z518 u3 3) u15 15) u27 27),(R (R (R Z518 u3 3) u15 15) u27 27)⟩,⟨(R (R Z1551 u78 78) u126 126),(R Z7384 u46 46),(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,(R u57 (R u53 Z2512 53) 57),Z3547⟩,⟨⟨(R u4 Z973 4),(R Z6660 u46 46),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1851 68),Z7797,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2732 53),Z3859⟩,⟨⟨Z1135,Z6854,Z1135,Z1135⟩,Z2028,(R u128 Z2902 128),(R (R Z5181 u62 62) u126 126)⟩⟩,⟨⟨⟨(R (R Z303 u3 3) u15 15),(R Z5962 u75 75),(R (R Z303 u3 3) u15 15),(R (R Z303 u3 3) u15 15)⟩,⟨(R u91 (R Z1391 u75 75) 91),(R Z7141 u46 46),(R u91 (R Z1391 u75 75) 91),(R u91 (R Z1391 u75 75) 91)⟩,(R (R Z2316 u46 46) u47 47),(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u14 Z609 14),Z6378,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z7525,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,Z2608,Z3611⟩,⟨⟨(R u68 Z1012 68),Z6722,(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R u117 Z1903 117),(R u117 Z2752 117),(R (R Z4926 u15 15) u79 79)⟩,⟨⟨Z1181,Z6919,Z1181,Z1181⟩,Z2058,(R u121 Z2937 121),(R (R Z5371 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5575 u62 62) u126 126),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u57 Z1242 57),(R Z7023 u46 46),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u121 Z2123 121),(R u57 Z3001 57)⟩,⟨⟨(R u68 Z366 68),Z6074,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1447,(R (R Z7253 u46 46) u75 75),Z1447,Z1447⟩,(R (R (R Z2397 u78 78) u106 106) u126 126),Z3353⟩,⟨⟨(R u65 Z843 65),Z6514,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1763 u66 66) u106 106),Z7644,(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,Z2671,Z3737⟩,⟨⟨Z1070,Z6773,Z1070,Z1070⟩,Z1966,(R u53 Z2818 53),(R (R Z5011 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5750 u62 62) u126 126),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1299,Z7066,Z1299,Z1299⟩,Z2221,Z3072⟩,⟨⟨Z440,Z6150,Z440,Z440⟩,⟨Z1496,Z7344,Z1496,Z1496⟩,Z2454,Z3472⟩,⟨⟨(R Z913 u66 66),Z6602,(R Z913 u66 66),(R Z913 u66 66)⟩,⟨Z1818,Z7743,Z1818,Z1818⟩,Z2716,Z3823⟩,⟨⟨Z1120,Z6830,Z1120,Z1120⟩,Z2009,(R Z2880 u64 64),(R (R (R (R Z5049 u15 15) u62 62) u79 79) u126 126)⟩⟩,⟨⟨⟨(R u65 Z218 65),Z5843,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1334,Z7122,Z1334,Z1334⟩,(R u42 Z2258 42),Z3098⟩,⟨⟨(R u4 Z554 4),Z6266,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R (R Z1576 u15 15) u27 27) u32 32),(R Z7393 u46 46),(R (R (R Z1576 u15 15) u27 27) u32 32),(R (R (R Z1576 u15 15) u27 27) u32 32)⟩,(R u121 (R u117 Z2550 117) 121),Z3557⟩,⟨⟨(R u4 Z982 4),(R Z6676 u46 46),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1859 68),Z7810,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2737 117),Z3866⟩,⟨⟨Z1152,(R Z6874 u46 46),Z1152,Z1152⟩,Z2035,Z2908,Z5281⟩⟩,⟨⟨⟨(R (R Z328 u67 67) u79 79),Z5982,(R (R Z328 u67 67) u79 79),(R (R Z328 u67 67) u79 79)⟩,⟨Z1410,(R Z7154 u46 46),Z1410,Z1410⟩,Z2322,(R u128 Z3247 128)⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z6406,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u96 (R Z1653 u80 80) 96),(R Z7553 u46 46),(R u96 (R Z1653 u80 80) 96),(R u96 (R Z1653 u80 80) 96)⟩,Z2623,Z3645⟩,⟨⟨Z1018,Z6736,Z1018,Z1018⟩,(R u117 Z1911 117),(R u53 Z2759 53),(R (R Z4951 u15 15) u79 79)⟩,⟨⟨Z1192,(R Z6956 u47 47),Z1192,Z1192⟩,Z2064,(R u121 Z2941 121),(R (R Z5401 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5586 u62 62) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z7048 u75 75),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,(R u42 Z2138 42),(R u57 Z3013 57)⟩,⟨⟨(R u68 Z379 68),(R Z6088 u46 46),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1464,(R (R Z7283 u46 46) u75 75),Z1464,Z1464⟩,Z2428,Z3382⟩,⟨⟨Z859,Z6526,Z859,Z859⟩,⟨(R Z1787 u3 3),(R Z7648 u46 46),(R Z1787 u3 3),(R Z1787 u3 3)⟩,Z2680,Z3756⟩,⟨⟨Z1090,Z6777,Z1090,Z1090⟩,Z1972,(R u117 Z2833 117),(R (R Z5026 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),Z5804,(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨Z1311,Z7089,Z1311,Z1311⟩,Z2236,(R Z3078 u64 64)⟩,⟨⟨(R (R Z487 u66 66) u78 78),Z6162,(R (R Z487 u66 66) u78 78),(R (R Z487 u66 66) u78 78)⟩,⟨Z1500,Z7356,Z1500,Z1500⟩,(R u128 Z2483 128),Z3501⟩,⟨⟨Z917,(R Z6618 u47 47),Z917,Z917⟩,⟨(R u4 Z1828 4),(R Z7756 u47 47),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2722 53),Z3830⟩,⟨⟨Z1124,Z6839,Z1124,Z1124⟩,Z2014,(R Z2885 u64 64),(R (R (R (R Z5054 u15 15) u62 62) u79 79) u126 126)⟩⟩,⟨⟨⟨Z264,(R (R Z5864 u62 62) u126 126),Z264,Z264⟩,⟨Z1338,Z7126,Z1338,Z1338⟩,Z2276,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R Z6280 u46 46),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨(R u96 (R u91 Z1584 91) 96),Z7506,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,Z2581,Z3583⟩,⟨⟨(R u4 Z989 4),(R (R Z6690 u46 46) u47 47),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1864 68),(R (R Z7837 u46 46) u47 47),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2742 117),Z3881⟩,⟨⟨Z1163,Z6888,Z1163,Z1163⟩,Z2041,(R u57 Z2928 57),(R (R Z5308 u62 62) u126 126)⟩⟩,⟨⟨⟨(R (R Z333 u67 67) u79 79),Z6002,(R (R Z333 u67 67) u79 79),(R (R Z333 u67 67) u79 79)⟩,⟨(R Z1420 u32 32),Z7161,(R Z1420 u32 32),(R Z1420 u32 32)⟩,Z2328,(R u128 (R u96 Z3300 96) 128)⟩,⟨⟨(R u16 (R u14 Z654 14) 16),Z6442,(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨(R u65 Z1694 65),(R Z7574 u46 46),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2646,Z3684⟩,⟨⟨(R u53 Z1038 53),Z6742,(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z1919,(R u117 Z2782 117),(R (R (R (R Z4977 u15 15) u62 62) u79 79) u126 126)⟩,⟨⟨Z1209,Z6972,Z1209,Z1209⟩,Z2077,(R u121 Z2945 121),Z5408⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z5694,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z7057,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,Z2189,(R u121 Z3036 121)⟩,⟨⟨(R u1 Z398 1),Z6114,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1472,Z7322,Z1472,Z1472⟩,Z2438,Z3422⟩,⟨⟨(R Z887 u2 2),(R Z6554 u46 46),(R Z887 u2 2),(R Z887 u2 2)⟩,⟨Z1803,(R Z7674 u46 46),Z1803,Z1803⟩,Z2694,Z3763⟩,⟨⟨Z1107,Z6818,Z1107,Z1107⟩,Z1976,(R u117 Z2843 117),(R (R (R (R Z5034 u15 15) u62 62) u79 79) u126 126)⟩⟩,⟨⟨⟨(R u1 Z192 1),(R (R Z5814 u62 62) u126 126),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1320,Z7107,Z1320,Z1320⟩,(R Z2240 u75 75),Z3088⟩,⟨⟨(R (R (R Z492 u66 66) u78 78) u106 106),(R (R Z6218 u46 46) u75 75),(R (R (R Z492 u66 66) u78 78) u106 106),(R (R (R Z492 u66 66) u78 78) u106 106)⟩,⟨(R u14 Z1517 14),(R Z7366 u46 46),(R u14 Z1517 14),(R u14 Z1517 14)⟩,(R u128 Z2492 128),Z3531⟩,⟨⟨(R u91 Z954 91),(R Z6642 u47 47),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1836 4),(R Z7764 u46 46),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2726 53),Z3840⟩,⟨⟨Z1128,(R Z6845 u47 47),Z1128,Z1128⟩,Z2024,(R u128 Z2896 128),(R (R Z5086 u62 62) u126 126)⟩⟩,⟨⟨⟨(R (R Z279 u66 66) u78 78),(R (R Z5871 u62 62) u126 126),(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,⟨(R u91 Z1376 91),(R Z7133 u46 46),(R u91 Z1376 91),(R u91 Z1376 91)⟩,(R Z2291 u106 106),Z3211⟩,⟨⟨(R u68 Z587 68),Z6354,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1592 91),Z7516,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2601,Z3593⟩,⟨⟨(R u68 Z1004 68),(R Z6702 u47 47),(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R u53 Z1885 53),(R u117 Z2747 117),Z3885⟩,⟨⟨Z1176,(R Z6898 u47 47),Z1176,Z1176⟩,Z2053,(R u121 Z2933 121),Z5356⟩⟩,⟨⟨⟨(R u4 Z340 4),(R Z6016 u46 46),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z7168 u46 46),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,Z2342,(R u128 (R Z3311 u126 126) 128)⟩,⟨⟨(R u16 (R u14 Z663 14) 16),Z6462,(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨Z1712,(R Z7601 u46 46),Z1712,Z1712⟩,Z2659,Z3708⟩,⟨⟨(R u117 Z1056 117),Z6746,(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z1952,(R u117 Z2789 117),(R (R Z4997 u15 15) u79 79)⟩,⟨⟨(R u96 Z1217 96),Z6985,(R u96 Z1217 96),(R u96 Z1217 96)⟩,Z2082,(R u57 Z2950 57),(R (R Z5413 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5557 u62 62) u126 126),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u96 Z1228 96),Z7009,(R u96 Z1228 96),(R u96 Z1228 96)⟩,(R u57 (R u42 Z2093 42) 57),(R u121 Z2981 121)⟩,⟨⟨(R u16 (R u4 Z352 4) 16),Z6046,(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨(R u96 Z1433 96),(R Z7232 u75 75),(R u96 Z1433 96),(R u96 Z1433 96)⟩,Z2376,Z3341⟩,⟨⟨(R u1 Z814 1),Z6494,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1760 u66 66) u106 106),(R Z7639 u46 46),(R (R Z1760 u66 66) u106 106),(R (R Z1760 u66 66) u106 106)⟩,Z2666,Z3729⟩,⟨⟨(R u117 Z1065 117),Z6768,(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z1963,(R u53 Z2809 53),(R (R Z5008 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),Z5702,(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨Z1288,Z7063,Z1288,Z1288⟩,Z2216,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u65 Z430 65),Z6142,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1485,Z7338,Z1485,Z1485⟩,(R Z2450 u79 79),Z3430⟩,⟨⟨Z903,(R Z6586 u46 46),Z903,Z903⟩,⟨(R Z1815 u67 67),(R Z7719 u46 46),(R Z1815 u67 67),(R Z1815 u67 67)⟩,Z2713,Z3789⟩,⟨⟨Z1116,(R Z6825 u46 46),Z1116,Z1116⟩,Z2005,(R u117 Z2848 117),(R (R (R (R Z5045 u15 15) u62 62) u79 79) u126 126)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z5837 u62 62) u126 126),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1329,(R Z7114 u46 46),Z1329,Z1329⟩,Z2248,Z3094⟩,⟨⟨Z546,Z6250,Z546,Z546⟩,⟨Z1553,Z7386,Z1553,Z1553⟩,(R u57 (R u53 Z2518 53) 57),Z3548⟩,⟨⟨(R u4 Z976 4),(R Z6662 u47 47),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1853 68),Z7798,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2734 53),Z3860⟩,⟨⟨Z1137,(R Z6865 u46 46),Z1137,Z1137⟩,Z2030,(R u128 Z2903 128),(R (R Z5192 u62 62) u126 126)⟩⟩,⟨⟨⟨(R Z304 u3 3),Z5966,(R Z304 u3 3),(R Z304 u3 3)⟩,⟨(R u91 (R Z1392 u75 75) 91),(R Z7142 u47 47),(R u91 (R Z1392 u75 75) 91),(R u91 (R Z1392 u75 75) 91)⟩,(R (R Z2318 u46 46) u47 47),(R Z3237 u47 47)⟩,⟨⟨Z644,(R Z6386 u46 46),Z644,Z644⟩,⟨(R u128 (R u96 Z1645 96) 128),Z7526,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,Z2609,Z3613⟩,⟨⟨(R u68 Z1013 68),(R Z6727 u46 46),(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R u117 Z1905 117),(R u53 Z2754 53),(R (R Z4930 u15 15) u79 79)⟩,⟨⟨Z1182,Z6922,Z1182,Z1182⟩,Z2059,(R u121 Z2938 121),(R (R Z5388 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R (R Z5579 u62 62) u126 126),(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨(R u57 Z1253 57),(R Z7027 u46 46),(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R u121 Z2125 121),(R u57 Z3002 57)⟩,⟨⟨(R u68 Z367 68),Z6078,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1448,(R (R Z7261 u46 46) u75 75),Z1448,Z1448⟩,(R (R Z2398 u78 78) u126 126),Z3355⟩,⟨⟨(R u65 Z845 65),(R Z6518 u46 46),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,Z7645,Z1765,Z1765⟩,Z2672,Z3738⟩,⟨⟨Z1076,Z6774,Z1076,Z1076⟩,Z1968,(R u53 Z2820 53),(R (R Z5021 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5794 u62 62) u126 126),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1300,Z7083,Z1300,Z1300⟩,Z2223,(R Z3073 u64 64)⟩,⟨⟨(R u42 (R u14 Z453 14) 42),(R Z6154 u46 46),(R u42 (R u14 Z453 14) 42),(R u42 (R u14 Z453 14) 42)⟩,⟨Z1497,Z7348,Z1497,Z1497⟩,(R u16 Z2472 16),Z3489⟩,⟨⟨(R Z914 u66 66),Z6606,(R Z914 u66 66),(R Z914 u66 66)⟩,⟨(R u4 Z1822 4),Z7746,(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2717,Z3826⟩,⟨⟨Z1121,Z6833,Z1121,Z1121⟩,Z2010,(R Z2881 u64 64),(R (R Z5050 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z5850 u62 62) u126 126),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1335,Z7123,Z1335,Z1335⟩,Z2267,Z3102⟩,⟨⟨(R u4 Z555 4),Z6270,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z7491,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,(R u121 (R u117 Z2551 117) 121),Z3566⟩,⟨⟨(R u4 Z984 4),(R Z6677 u47 47),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1860 68),(R Z7823 u46 46),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2738 117),Z3868⟩,⟨⟨Z1160,(R (R Z6878 u46 46) u47 47),Z1160,Z1160⟩,Z2036,(R u57 Z2920 57),Z5282⟩⟩,⟨⟨⟨(R (R Z329 u67 67) u79 79),Z5986,(R (R Z329 u67 67) u79 79),(R (R Z329 u67 67) u79 79)⟩,⟨(R (R Z1415 u27 27) u32 32),Z7158,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,Z2323,Z3263⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z6410,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u1 Z1663 1),(R Z7557 u46 46),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2634,Z3647⟩,⟨⟨Z1023,Z6737,Z1023,Z1023⟩,(R u117 Z1913 117),(R u53 Z2760 53),(R (R Z4968 u15 15) u79 79)⟩,⟨⟨(R Z1203 u32 32),Z6961,(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2066,(R u121 Z2942 121),Z5403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5660,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1268 121),(R (R Z7049 u46 46) u75 75),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u42 Z2151 42),(R u121 Z3027 121)⟩,⟨⟨(R Z384 u80 80),(R Z6090 u47 47),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1469,Z7309,Z1469,Z1469⟩,Z2429,Z3385⟩,⟨⟨Z864,Z6538,Z864,Z864⟩,⟨(R Z1788 u3 3),(R Z7649 u47 47),(R Z1788 u3 3),(R Z1788 u3 3)⟩,Z2681,Z3758⟩,⟨⟨Z1093,(R Z6802 u46 46),Z1093,Z1093⟩,Z1973,(R u117 Z2834 117),(R (R (R (R Z5027 u15 15) u62 62) u79 79) u126 126)⟩⟩,⟨⟨⟨Z175,Z5807,Z175,Z175⟩,⟨Z1313,(R Z7091 u46 46),Z1313,Z1313⟩,(R Z2237 u75 75),(R u128 Z3083 128)⟩,⟨⟨(R (R (R Z488 u66 66) u78 78) u106 106),(R Z6190 u75 75),(R (R (R Z488 u66 66) u78 78) u106 106),(R (R (R Z488 u66 66) u78 78) u106 106)⟩,⟨Z1505,Z7357,Z1505,Z1505⟩,Z2485,Z3503⟩,⟨⟨(R (R Z938 u3 3) u27 27),Z6622,(R (R Z938 u3 3) u27 27),(R (R Z938 u3 3) u27 27)⟩,⟨(R u4 Z1831 4),(R Z7759 u46 46),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2723 53),Z3833⟩,⟨⟨Z1125,Z6842,Z1125,Z1125⟩,Z2018,(R u128 Z2890 128),(R (R Z5055 u15 15) u79 79)⟩⟩,⟨⟨⟨Z270,(R (R Z5866 u62 62) u126 126),Z270,Z270⟩,⟨Z1339,Z7128,Z1339,Z1339⟩,Z2278,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R Z6282 u47 47),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨(R u96 (R u91 Z1586 91) 96),(R Z7508 u46 46),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,Z2582,Z3585⟩,⟨⟨(R u4 Z990 4),(R (R Z6692 u46 46) u47 47),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1865,(R (R Z7843 u46 46) u47 47),Z1865,Z1865⟩,(R u117 Z2743 117),Z3882⟩,⟨⟨Z1167,Z6891,Z1167,Z1167⟩,Z2044,(R u57 Z2929 57),(R (R Z5310 u62 62) u126 126)⟩⟩,⟨⟨⟨Z334,Z6006,Z334,Z334⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z7163 u46 46),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,Z2330,(R u128 (R u96 Z3308 96) 128)⟩,⟨⟨(R u16 (R u14 Z655 14) 16),Z6450,(R u16 (R u14 Z655 14) 16),(R u16 (R u14 Z655 14) 16)⟩,⟨(R u65 Z1698 65),(R Z7575 u47 47),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2647,Z3691⟩,⟨⟨(R u53 Z1041 53),Z6743,(R u53 Z1041 53),(R u53 Z1041 53)⟩,Z1924,(R u117 Z2783 117),(R (R Z4978 u15 15) u79 79)⟩,⟨⟨(R u96 Z1210 96),Z6976,(R u96 Z1210 96),(R u96 Z1210 96)⟩,Z2078,Z2946,Z5409⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),Z5695,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z7058,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,Z2191,(R u121 Z3037 121)⟩,⟨⟨(R u1 Z404 1),Z6122,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1473,Z7323,Z1473,Z1473⟩,Z2439,Z3424⟩,⟨⟨Z895,(R Z6556 u46 46),Z895,Z895⟩,⟨Z1805,(R Z7678 u46 46),Z1805,Z1805⟩,Z2698,Z3776⟩,⟨⟨Z1108,Z6819,Z1108,Z1108⟩,Z1977,(R u117 Z2844 117),(R (R Z5037 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5816 u62 62) u126 126),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1322,Z7108,Z1322,Z1322⟩,(R Z2241 u75 75),(R u128 Z3089 128)⟩,⟨⟨(R (R (R Z514 u3 3) u15 15) u27 27),(R (R Z6220 u46 46) u75 75),(R (R (R Z514 u3 3) u15 15) u27 27),(R (R (R Z514 u3 3) u15 15) u27 27)⟩,⟨(R u96 Z1527 96),(R Z7373 u46 46),(R u96 Z1527 96),(R u96 Z1527 96)⟩,(R u128 Z2494 128),Z3536⟩,⟨⟨(R u91 Z961 91),Z6646,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1837 4),(R Z7766 u47 47),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2728 53),Z3841⟩,⟨⟨Z1129,Z6850,Z1129,Z1129⟩,Z2025,(R u128 Z2899 128),(R (R Z5113 u62 62) u126 126)⟩⟩,⟨⟨⟨(R (R Z280 u66 66) u78 78),(R (R Z5872 u62 62) u126 126),(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,⟨(R u91 (R Z1388 u75 75) 91),(R Z7134 u47 47),(R u91 (R Z1388 u75 75) 91),(R u91 (R Z1388 u75 75) 91)⟩,(R Z2292 u106 106),(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u68 Z592 68),Z6358,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1597 91),Z7517,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2602,Z3596⟩,⟨⟨(R u68 Z1006 68),Z6717,(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R u53 Z1888 53),(R u117 Z2748 117),Z3886⟩,⟨⟨Z1177,(R Z6906 u75 75),Z1177,Z1177⟩,Z2055,(R u121 Z2934 121),Z5359⟩⟩,⟨⟨⟨(R u4 Z341 4),(R Z6018 u47 47),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R Z7170 u47 47),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,Z2344,Z3319⟩,⟨⟨(R u16 (R u14 Z664 14) 16),Z6470,(R u16 (R u14 Z664 14) 16),(R u16 (R u14 Z664 14) 16)⟩,⟨(R u42 Z1729 42),(R Z7619 u46 46),(R u42 Z1729 42),(R u42 Z1729 42)⟩,Z2660,Z3710⟩,⟨⟨(R u117 Z1058 117),(R Z6748 u75 75),(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z1954,(R Z2805 u126 126),(R (R (R (R Z5000 u15 15) u62 62) u79 79) u126 126)⟩,⟨⟨(R u96 Z1219 96),Z6987,(R u96 Z1219 96),(R u96 Z1219 96)⟩,Z2083,(R u57 Z2955 57),Z5416⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5564 u62 62) u126 126),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1231,Z7014,Z1231,Z1231⟩,(R u57 Z2095 57),(R (R Z2998 u106 106) u126 126)⟩,⟨⟨(R u4 Z353 4),Z6054,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1438 96),(R (R Z7234 u46 46) u75 75),(R u96 Z1438 96),(R u96 Z1438 96)⟩,(R (R Z2395 u106 106) u126 126),Z3351⟩,⟨⟨(R u1 Z819 1),Z6502,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1761 u66 66),(R Z7640 u47 47),(R Z1761 u66 66),(R Z1761 u66 66)⟩,Z2667,Z3733⟩,⟨⟨(R u117 Z1067 117),Z6769,(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z1964,(R u53 Z2810 53),(R (R Z5009 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5707 u62 62) u126 126),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1289,(R Z7064 u46 46),Z1289,Z1289⟩,Z2217,Z3052⟩,⟨⟨(R u65 Z431 65),Z6146,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1487,(R Z7339 u46 46),Z1487,Z1487⟩,(R Z2451 u79 79),Z3469⟩,⟨⟨Z908,(R Z6588 u46 46),Z908,Z908⟩,⟨(R Z1816 u67 67),(R Z7723 u46 46),(R Z1816 u67 67),(R Z1816 u67 67)⟩,Z2714,Z3799⟩,⟨⟨Z1118,(R Z6826 u47 47),Z1118,Z1118⟩,Z2007,Z2859,(R (R Z5047 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z5838,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1330,(R Z7115 u47 47),Z1330,Z1330⟩,(R u42 Z2254 42),(R u128 Z3095 128)⟩,⟨⟨(R u4 Z548 4),Z6254,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1568,(R Z7388 u46 46),Z1568,Z1568⟩,(R u121 (R u117 Z2538 117) 121),Z3550⟩,⟨⟨(R u4 Z978 4),Z6666,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1854 68),Z7803,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2735 53),Z3861⟩,⟨⟨Z1146,(R Z6870 u46 46),Z1146,Z1146⟩,Z2032,Z2904,(R (R Z5206 u62 62) u126 126)⟩⟩,⟨⟨⟨(R (R Z306 u3 3) u15 15),Z5974,(R (R Z306 u3 3) u15 15),(R (R Z306 u3 3) u15 15)⟩,⟨(R u91 (R Z1393 u75 75) 91),Z7143,(R u91 (R Z1393 u75 75) 91),(R u91 (R Z1393 u75 75) 91)⟩,(R (R Z2319 u46 46) u47 47),(R u128 Z3243 128)⟩,⟨⟨Z645,(R Z6390 u47 47),Z645,Z645⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z7527 u46 46),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,Z2611,Z3620⟩,⟨⟨(R u68 Z1015 68),Z6732,(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R u117 Z1907 117),(R u53 Z2756 53),(R (R (R (R Z4935 u15 15) u62 62) u79 79) u126 126)⟩,⟨⟨Z1186,Z6923,Z1186,Z1186⟩,Z2060,(R u121 Z2939 121),(R (R Z5395 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5582 u62 62) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u57 Z1254 57),(R Z7042 u75 75),(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R u121 Z2126 121),(R u57 Z3010 57)⟩,⟨⟨(R u68 Z372 68),Z6082,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1455,(R Z7265 u75 75),Z1455,Z1455⟩,(R (R (R Z2399 u78 78) u106 106) u126 126),Z3357⟩,⟨⟨(R u65 Z849 65),(R Z6520 u46 46),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1770,Z7646,Z1770,Z1770⟩,Z2677,Z3739⟩,⟨⟨Z1087,(R Z6775 u46 46),Z1087,Z1087⟩,Z1970,(R u53 Z2821 53),(R (R Z5023 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5802,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1302,Z7084,Z1302,Z1302⟩,Z2226,(R Z3074 u64 64)⟩,⟨⟨(R u42 (R u14 Z459 14) 42),(R Z6156 u46 46),(R u42 (R u14 Z459 14) 42),(R u42 (R u14 Z459 14) 42)⟩,⟨Z1498,(R Z7349 u46 46),Z1498,Z1498⟩,(R (R (R Z2475 u46 46) u47 47) u64 64),Z3495⟩,⟨⟨(R Z915 u66 66),Z6610,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R u4 Z1825 4),(R Z7750 u46 46),(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2718,Z3828⟩,⟨⟨Z1122,(R Z6835 u46 46),Z1122,Z1122⟩,Z2011,(R Z2883 u64 64),(R (R (R (R Z5052 u15 15) u62 62) u79 79) u126 126)⟩⟩,⟨⟨⟨Z225,(R (R Z5860 u62 62) u126 126),Z225,Z225⟩,⟨Z1336,(R Z7124 u46 46),Z1336,Z1336⟩,Z2274,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u16 (R u4 Z557 4) 16),Z6274,(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨(R u96 Z1581 96),Z7501,(R u96 Z1581 96),(R u96 Z1581 96)⟩,Z2560,Z3581⟩,⟨⟨(R u4 Z986 4),(R Z6678 u47 47),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1862 68),(R Z7833 u46 46),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2740 117),Z3875⟩,⟨⟨Z1161,(R Z6879 u46 46),Z1161,Z1161⟩,Z2038,(R u57 Z2921 57),Z5294⟩⟩,⟨⟨⟨(R Z330 u67 67),Z5990,(R Z330 u67 67),(R Z330 u67 67)⟩,⟨(R Z1418 u27 27),(R Z7159 u46 46),(R Z1418 u27 27),(R Z1418 u27 27)⟩,Z2325,(R u128 (R u96 Z3297 96) 128)⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z6426,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u65 Z1689 65),Z7567,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2635,Z3651⟩,⟨⟨(R u53 Z1027 53),Z6738,(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R u117 Z1914 117),(R u53 Z2763 53),(R (R Z4970 u15 15) u79 79)⟩,⟨⟨(R Z1207 u32 32),(R Z6967 u46 46),(R Z1207 u32 32),(R Z1207 u32 32)⟩,Z2068,(R u121 Z2943 121),Z5404⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5677,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 Z1270 121),Z7055,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R u42 Z2157 42) u46 46),(R u121 Z3028 121)⟩,⟨⟨Z387,Z6094,Z387,Z387⟩,⟨Z1470,Z7315,Z1470,Z1470⟩,Z2432,Z3386⟩,⟨⟨Z882,Z6546,Z882,Z882⟩,⟨(R Z1789 u3 3),Z7650,(R Z1789 u3 3),(R Z1789 u3 3)⟩,Z2692,Z3761⟩,⟨⟨Z1101,(R Z6803 u47 47),Z1101,Z1101⟩,Z1974,(R u117 Z2835 117),(R (R Z5028 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5808,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1316,Z7097,Z1316,Z1316⟩,(R Z2238 u75 75),(R u128 Z3084 128)⟩,⟨⟨(R (R Z490 u66 66) u106 106),(R Z6202 u75 75),(R (R Z490 u66 66) u106 106),(R (R Z490 u66 66) u106 106)⟩,⟨(R u14 Z1506 14),(R Z7358 u46 46),(R u14 Z1506 14),(R u14 Z1506 14)⟩,(R u128 Z2486 128),Z3505⟩,⟨⟨(R u91 Z948 91),Z6634,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1833 4),(R Z7760 u47 47),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2724 53),Z3835⟩,⟨⟨Z1126,Z6843,Z1126,Z1126⟩,Z2021,(R u128 Z2893 128),(R (R (R (R Z5056 u15 15) u62 62) u79 79) u126 126)⟩⟩,⟨⟨⟨(R (R Z275 u66 66) u78 78),(R (R Z5868 u62 62) u126 126),(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,⟨(R u91 Z1369 91),Z7131,(R u91 Z1369 91),(R u91 Z1369 91)⟩,(R Z2289 u106 106),(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u4 Z566 4),Z6286,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1588 96),(R Z7509 u47 47),(R u96 Z1588 96),(R u96 Z1588 96)⟩,Z2599,Z3586⟩,⟨⟨(R u68 Z999 68),(R Z6694 u46 46),(R u68 Z999 68),(R u68 Z999 68)⟩,(R u53 Z1874 53),(R u117 Z2744 117),Z3883⟩,⟨⟨Z1172,Z6892,Z1172,Z1172⟩,Z2047,(R u121 Z2930 121),(R (R Z5338 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u4 Z335 4),Z6010,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u91 Z1424 91),Z7165,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2334,(R u128 (R u96 Z3309 96) 128)⟩,⟨⟨(R u14 Z657 14),Z6454,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u65 Z1700 65),Z7576,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2648,Z3696⟩,⟨⟨(R u53 Z1043 53),(R Z6744 u46 46),(R u53 Z1043 53),(R u53 Z1043 53)⟩,Z1937,(R u117 Z2785 117),(R (R Z4991 u15 15) u79 79)⟩,⟨⟨Z1212,(R Z6978 u46 46),Z1212,Z1212⟩,Z2080,(R u57 Z2948 57),(R (R Z5410 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),(R (R Z5696 u62 62) u126 126),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z7059,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,Z2198,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u65 Z418 65),Z6126,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1476,(R Z7328 u46 46),Z1476,Z1476⟩,Z2441,Z3425⟩,⟨⟨Z897,(R Z6558 u47 47),Z897,Z897⟩,⟨Z1808,Z7691,Z1808,Z1808⟩,Z2699,Z3780⟩,⟨⟨Z1110,Z6820,Z1110,Z1110⟩,Z1984,(R u117 Z2845 117),(R (R (R (R Z5040 u15 15) u62 62) u79 79) u126 126)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5826 u62 62) u126 126),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1325,Z7109,Z1325,Z1325⟩,Z2242,(R u128 Z3090 128)⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R (R Z6222 u47 47) u75 75),(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨(R u96 Z1528 96),(R Z7379 u46 46),(R u96 Z1528 96),(R u96 Z1528 96)⟩,(R u128 Z2497 128),Z3540⟩,⟨⟨(R Z966 u67 67),Z6654,(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R u4 Z1838 4),(R Z7783 u46 46),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2729 53),Z3854⟩,⟨⟨Z1132,(R Z6852 u46 46),Z1132,Z1132⟩,Z2026,(R u128 Z2900 128),(R (R Z5136 u62 62) u126 126)⟩⟩,⟨⟨⟨Z291,Z5954,Z291,Z291⟩,⟨(R u91 Z1389 91),Z7135,(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2293,(R Z3233 u64 64)⟩,⟨⟨(R (R Z595 u75 75) u80 80),Z6362,(R (R Z595 u75 75) u80 80),(R (R Z595 u75 75) u80 80)⟩,⟨(R u128 (R u96 Z1636 96) 128),(R Z7518 u46 46),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,Z2606,Z3606⟩,⟨⟨(R u68 Z1008 68),Z6718,(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R u53 Z1891 53),(R u117 Z2750 117),(R (R Z4912 u15 15) u79 79)⟩,⟨⟨Z1179,(R Z6909 u75 75),Z1179,Z1179⟩,Z2056,(R u121 Z2935 121),Z5366⟩⟩,⟨⟨⟨(R u16 (R u4 Z345 4) 16),Z6022,(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨(R u91 Z1429 91),(R Z7178 u75 75),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2345,Z3325⟩,⟨⟨(R u16 (R u14 Z666 14) 16),(R Z6478 u46 46),(R u16 (R u14 Z666 14) 16),(R u16 (R u14 Z666 14) 16)⟩,⟨(R Z1735 u2 2),(R Z7623 u46 46),(R Z1735 u2 2),(R Z1735 u2 2)⟩,Z2661,Z3713⟩,⟨⟨(R u117 Z1059 117),(R (R Z6760 u46 46) u75 75),(R u117 Z1059 117),(R u117 Z1059 117)⟩,Z1957,Z2806,(R (R Z5001 u15 15) u79 79)⟩,⟨⟨(R u96 Z1222 96),(R Z6989 u47 47),(R u96 Z1222 96),(R u96 Z1222 96)⟩,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2956 42) 57),(R (R Z5417 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5570 u62 62) u126 126),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1235,Z7020,Z1235,Z1235⟩,(R u121 Z2121 121),(R u57 Z3000 57)⟩,⟨⟨(R u68 Z361 68),Z6070,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1439 96),(R (R Z7244 u46 46) u75 75),(R u96 Z1439 96),(R u96 Z1439 96)⟩,(R (R Z2396 u78 78) u106 106),Z3352⟩,⟨⟨(R u65 Z840 65),Z6510,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1762 u66 66) u106 106),Z7641,(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,Z2668,Z3735⟩,⟨⟨(R u117 Z1069 117),Z6770,(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z1965,(R u53 Z2817 53),(R (R (R (R Z5010 u15 15) u62 62) u79 79) u126 126)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5718,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1291,(R Z7065 u47 47),Z1291,Z1291⟩,Z2220,Z3062⟩,⟨⟨(R Z436 u75 75),Z6149,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1495,Z7343,Z1495,Z1495⟩,(R Z2452 u79 79),Z3471⟩,⟨⟨(R Z911 u66 66),Z6594,(R Z911 u66 66),(R Z911 u66 66)⟩,⟨(R Z1817 u67 67),(R Z7737 u46 46),(R Z1817 u67 67),(R Z1817 u67 67)⟩,Z2715,Z3806⟩,⟨⟨Z1119,Z6829,Z1119,Z1119⟩,Z2008,Z2878,(R (R Z5048 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z5839,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1331,Z7118,Z1331,Z1331⟩,(R u42 Z2256 42),(R u128 Z3097 128)⟩,⟨⟨(R u16 (R u4 Z551 4) 16),Z6262,(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R Z7392 u46 46) u47 47),(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,(R u121 (R u117 Z2544 117) 121),Z3551⟩,⟨⟨(R u4 Z980 4),(R Z6674 u46 46),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1857 68),Z7806,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2736 53),Z3863⟩,⟨⟨Z1151,(R Z6871 u47 47),Z1151,Z1151⟩,Z2033,(R u128 Z2905 128),(R (R Z5233 u62 62) u126 126)⟩⟩,⟨⟨⟨Z317,Z5978,Z317,Z317⟩,⟨Z1394,Z7145,Z1394,Z1394⟩,(R Z2320 u46 46),(R u128 Z3245 128)⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z6394,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z7528 u47 47),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,Z2613,Z3633⟩,⟨⟨(R u68 Z1016 68),Z6735,(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R u117 Z1909 117),(R u53 Z2757 53),(R (R (R (R Z4950 u15 15) u62 62) u79 79) u126 126)⟩,⟨⟨Z1189,(R Z6928 u46 46),Z1189,Z1189⟩,Z2062,(R u121 Z2940 121),Z5399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5584 u62 62) u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1256 u27 27),(R Z7043 u75 75),(R Z1256 u27 27),(R Z1256 u27 27)⟩,(R u121 Z2128 121),(R u57 Z3011 57)⟩,⟨⟨(R u68 Z373 68),(R Z6086 u46 46),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1461,(R (R Z7279 u46 46) u75 75),Z1461,Z1461⟩,(R (R (R Z2400 u78 78) u106 106) u126 126),Z3359⟩,⟨⟨(R u65 Z851 65),(R Z6522 u47 47),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1782,Z7647,Z1782,Z1782⟩,Z2678,Z3741⟩,⟨⟨Z1088,(R Z6776 u47 47),Z1088,Z1088⟩,Z1971,(R u53 Z2822 53),(R (R Z5024 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5803,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1305,Z7085,Z1305,Z1305⟩,Z2232,(R Z3075 u64 64)⟩,⟨⟨Z469,(R Z6158 u47 47),Z469,Z469⟩,⟨Z1499,Z7353,Z1499,Z1499⟩,Z2481,Z3498⟩,⟨⟨(R Z916 u66 66),(R Z6614 u46 46),(R Z916 u66 66),(R Z916 u66 66)⟩,⟨(R u4 Z1827 4),(R Z7755 u46 46),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2721 53),Z3829⟩,⟨⟨Z1123,(R Z6836 u47 47),Z1123,Z1123⟩,Z2012,(R Z2884 u64 64),(R (R Z5053 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u14 Z248 14),(R (R Z5862 u62 62) u126 126),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1337,(R Z7125 u47 47),Z1337,Z1337⟩,Z2275,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u4 Z560 4),(R Z6278 u46 46),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1583 96),Z7502,(R u96 Z1583 96),(R u96 Z1583 96)⟩,Z2576,Z3582⟩,⟨⟨(R u4 Z987 4),Z6682,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1863 68),Z7835,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 Z2741 117),Z3880⟩,⟨⟨Z1162,Z6887,Z1162,Z1162⟩,Z2040,(R u57 Z2927 57),Z5303⟩⟩,⟨⟨⟨(R (R Z332 u67 67) u79 79),Z5998,(R (R Z332 u67 67) u79 79),(R (R Z332 u67 67) u79 79)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z7160 u47 47),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,Z2326,(R u128 (R u96 Z3299 96) 128)⟩,⟨⟨(R u16 (R u14 Z653 14) 16),(R Z6438 u47 47),(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨(R u65 Z1692 65),Z7568,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2639,Z3675⟩,⟨⟨(R u53 Z1032 53),Z6739,(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u117 Z1917 117),(R u117 Z2780 117),(R (R Z4972 u15 15) u79 79)⟩,⟨⟨(R Z1208 u32 32),(R Z6968 u47 47),(R Z1208 u32 32),(R Z1208 u32 32)⟩,Z2072,(R u121 Z2944 121),Z5405⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5693,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1271 121),Z7056,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R u42 Z2159 42) u46 46),(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u1 Z389 1),Z6106,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1471,(R Z7316 u46 46),Z1471,Z1471⟩,Z2433,Z3388⟩,⟨⟨(R Z885 u2 2),Z6550,(R Z885 u2 2),(R Z885 u2 2)⟩,⟨Z1802,(R Z7656 u46 46),Z1802,Z1802⟩,Z2693,Z3762⟩,⟨⟨Z1105,Z6809,Z1105,Z1105⟩,Z1975,(R u117 Z2836 117),(R (R Z5029 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z5812 u62 62) u126 126),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1319,Z7098,Z1319,Z1319⟩,(R Z2239 u75 75),Z3086⟩,⟨⟨(R (R (R Z491 u66 66) u78 78) u106 106),(R Z6214 u75 75),(R (R (R Z491 u66 66) u78 78) u106 106),(R (R (R Z491 u66 66) u78 78) u106 106)⟩,⟨(R u14 Z1508 14),Z7360,(R u14 Z1508 14),(R u14 Z1508 14)⟩,(R u128 Z2488 128),Z3530⟩,⟨⟨(R u91 Z952 91),(R Z6638 u46 46),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u4 Z1834 4),(R (R Z7763 u46 46) u47 47),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2725 53),Z3837⟩,⟨⟨Z1127,(R Z6844 u46 46),Z1127,Z1127⟩,Z2023,(R u128 Z2894 128),(R (R Z5071 u62 62) u126 126)⟩⟩,⟨⟨⟨(R (R Z276 u66 66) u78 78),(R (R Z5869 u62 62) u126 126),(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,⟨(R u91 Z1372 91),Z7132,(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R Z2290 u106 106),(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u68 Z586 68),Z6350,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1590 91),Z7510,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2600,Z3591⟩,⟨⟨(R u68 Z1002 68),(R Z6696 u46 46),(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R u53 Z1879 53),(R u117 Z2745 117),Z3884⟩,⟨⟨Z1174,(R Z6897 u46 46),Z1174,Z1174⟩,Z2052,(R u121 Z2932 121),Z5352⟩⟩,⟨⟨⟨(R u16 (R u4 Z339 4) 16),(R Z6014 u46 46),(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R (R Z7167 u46 46) u47 47),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,Z2336,(R u128 (R u96 Z3310 96) 128)⟩,⟨⟨(R u14 Z658 14),Z6456,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1706,Z7586,Z1706,Z1706⟩,Z2649,Z3707⟩,⟨⟨(R u117 Z1053 117),(R Z6745 u47 47),(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R Z1948 u46 46),(R u117 Z2786 117),(R (R Z4995 u15 15) u79 79)⟩,⟨⟨(R u96 Z1213 96),(R Z6979 u47 47),(R u96 Z1213 96),(R u96 Z1213 96)⟩,Z2081,(R u57 (R u42 Z2949 42) 57),Z5412⟩⟩⟩,⟨⟨⟨⟨(R u4 Z155 4),Z5698,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u121 Z1279 121),Z7060,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2210 u47 47),(R u121 Z3039 121)⟩,⟨⟨(R u65 Z421 65),Z6130,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1479,Z7332,Z1479,Z1479⟩,Z2444,Z3427⟩,⟨⟨Z899,Z6562,Z899,Z899⟩,⟨(R Z1813 u67 67),(R Z7693 u46 46),(R Z1813 u67 67),(R Z1813 u67 67)⟩,Z2706,Z3784⟩,⟨⟨Z1113,Z6823,Z1113,Z1113⟩,(R Z1998 u47 47),(R u117 Z2846 117),(R (R Z5042 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5833 u62 62) u126 126),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1326,Z7112,Z1326,Z1326⟩,(R u42 Z2243 42),Z3092⟩,⟨⟨(R (R Z517 u3 3) u27 27),Z6238,(R (R Z517 u3 3) u27 27),(R (R Z517 u3 3) u27 27)⟩,⟨(R u96 Z1537 96),Z7383,(R u96 Z1537 96),(R u96 Z1537 96)⟩,(R Z2502 u80 80),Z3545⟩,⟨⟨Z970,(R Z6658 u46 46),Z970,Z970⟩,⟨(R u68 Z1848 68),(R Z7787 u46 46),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2731 53),Z3858⟩,⟨⟨Z1134,(R Z6853 u47 47),Z1134,Z1134⟩,Z2027,Z2901,(R (R Z5163 u62 62) u126 126)⟩⟩,⟨⟨⟨(R (R Z302 u3 3) u15 15),Z5958,(R (R Z302 u3 3) u15 15),(R (R Z302 u3 3) u15 15)⟩,⟨(R u91 (R Z1390 u75 75) 91),Z7139,(R u91 (R Z1390 u75 75) 91),(R u91 (R Z1390 u75 75) 91)⟩,(R Z2294 u106 106),(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z599,Z6370,Z599,Z599⟩,⟨(R u128 (R u96 Z1639 96) 128),Z7520,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,Z2607,Z3609⟩,⟨⟨(R u68 Z1010 68),Z6719,(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R u117 Z1900 117),(R u117 Z2751 117),(R (R (R (R Z4919 u15 15) u62 62) u79 79) u126 126)⟩,⟨⟨Z1180,(R (R Z6913 u46 46) u75 75),Z1180,Z1180⟩,Z2057,(R u121 Z2936 121),Z5369⟩⟩,⟨⟨⟨(R u4 Z347 4),Z6030,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1431 96),(R (R Z7184 u46 46) u75 75),(R u96 Z1431 96),(R u96 Z1431 96)⟩,Z2346,Z3331⟩,⟨⟨(R u16 (R u14 Z771 14) 16),(R Z6480 u46 46),(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨Z1744,Z7633,Z1744,Z1744⟩,Z2663,Z3719⟩,⟨⟨(R u117 Z1062 117),Z6766,(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z1959,(R u53 Z2807 53),(R (R Z5005 u15 15) u79 79)⟩,⟨⟨(R u96 Z1223 96),(R Z6997 u46 46),(R u96 Z1223 96),(R u96 Z1223 96)⟩,(R u57 (R u42 Z2089 42) 57),(R u121 Z2974 121),(R (R Z5530 u62 62) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20791 ok20791)

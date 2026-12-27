import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s25038 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 102263641718842) (lf 90119) (lf 90119)) (node (lf 11208532131) (lf 1080976068271784012) (lf 11208532131) (lf 11208532131)) (node (lf 13490512069) (lf 882783598464761870) (lf 13490512069) (lf 13490512069)) (node (lf 111830139851395718072385586) (lf 122060287737944) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2885902347) (lf 1135026961925505114) (lf 2885902347) (lf 2885902347)) (node (lf 12684976269) (lf 1022401787203895308) (lf 12684976269) (lf 12684976269)) (node (lf 14564237461) (lf 7231844335302459260950) (lf 14564237461) (lf 14564237461)) (lf 3260675)) (node (node (lf 12013723795) (lf 1144001175227056158) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447603) (lf 16845865052) (lf 103916265447603) (lf 103916265447603)) (node (lf 1859779) (lf 7305649331493499338784) (lf 1859779) (lf 1859779)) (lf 3547567)) (node (node (lf 10805797013) (lf 918833285265195060) (lf 10805797013) (lf 10805797013)) (node (lf 69823216607263) (lf 1153018271025725452) (lf 69823216607263) (lf 69823216607263)) (node (lf 1958091) (lf 140752387866660) (lf 1958091) (lf 1958091)) (lf 3408255))) (node (node (node (lf 1335443) (lf 112159112151116) (lf 1335443) (lf 1335443)) (node (lf 10847144904496058220550) (lf 9371972922318135263308) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 981896882577490058) (lf 6789122476433113088020) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 17248755897) (lf 8560181070686570725444) (lf 17248755897) (lf 17248755897))) (node (node (lf 1207006482650996740) (lf 1135039056419192944) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 26941189316623) (lf 124809469083662) (lf 26941189316623) (lf 26941189316623)) (node (lf 118211661586583) (lf 747680007689912342) (lf 118211661586583) (lf 118211661586583)) (lf 3326221)) (node (node (lf 1237015) (lf 9298239963929923944478) (lf 1237015) (lf 1237015)) (node (lf 12819259559) (lf 1044959922616074328) (lf 12819259559) (lf 12819259559)) (node (lf 1892455) (lf 8560081971703559094304) (lf 1892455) (lf 1892455)) (lf 3490135)) (node (node (lf 1302559) (lf 9298140896832749518900) (lf 1302559) (lf 1302559)) (node (lf 175926021652528) (lf 140752387670028) (lf 175926021652528) (lf 175926021652528)) (node (lf 16175177933) (lf 828759094633889840) (lf 16175177933) (lf 16175177933)) (lf 837756401169678366))) (node (node (node (lf 319495) (lf 1144026463994478599) (lf 319495) (lf 319495)) (node (lf 7046766629) (lf 1080990361923141710) (lf 7046766629) (lf 7046766629)) (node (lf 5302214671) (lf 6789194534027151147028) (lf 5302214671) (lf 5302214671)) (lf 68727329366109)) (node (node (lf 711647915559436422) (lf 6862999530218191224862) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 8781505959783715651726) (lf 124804905271322) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12765696388745191374874) (lf 1153025968278323222) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3162395)) (node (node (lf 3825410069) (lf 9371783754641110941742) (lf 3825410069) (lf 3825410069)) (node (lf 1515673) (lf 6051198665889813790732) (lf 1515673) (lf 1515673)) (node (lf 13282160193960214593576) (lf 7305766425083811184672) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3457381)) (node (node (lf 105014166282395) (lf 9298077849736501100602) (lf 105014166282395) (lf 105014166282395)) (node (lf 11953940559313576148996) (lf 999881590177972238) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8523735119) (lf 1153029268558086192) (lf 8523735119) (lf 8523735119)) (lf 810743599364210734))) (node (node (node (lf 1253509) (lf 139647037456462) (lf 1253509) (lf 1253509)) (node (lf 3959808043) (lf 9298185953719744233562) (lf 3959808043) (lf 3959808043)) (node (lf 6107619411) (lf 1153025968144105492) (lf 6107619411) (lf 6107619411)) (lf 141304358887647)) (node (node (lf 10805715087) (lf 8855274911780210950174) (lf 10805715087) (lf 10805715087)) (node (lf 3959857203) (lf 124807187562532) (lf 3959857203) (lf 3959857203)) (node (lf 140202699612319) (lf 6789194537325686030362) (lf 140202699612319) (lf 140202699612319)) (lf 3309873)) (node (node (lf 50031738740763) (lf 9371909855430677545006) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107381) (lf 7010483400919983849484) (lf 12685107381) (lf 12685107381)) (node (lf 893003) (lf 140748226527264) (lf 893003) (lf 893003)) (lf 3424627)) (node (node (lf 7010483411371519295630) (lf 9298140900131284402234) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 963880284776317062) (lf 999887087736193038) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1153054011731837160) (lf 1153025970560024632) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 1135002772669693998)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026922978682372154) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 8412679180088710447180) (lf 1351717) (lf 1351717)) (node (lf 15638012101) (lf 999917874062229518) (lf 15638012101) (lf 15638012101)) (node (lf 1859795) (lf 17181687996) (lf 1859795) (lf 1859795))) (node (node (lf 11476770955) (lf 1144034161180262490) (lf 11476770955) (lf 11476770955)) (node (lf 15906349233) (lf 124803965747212) (lf 15906349233) (lf 15906349233)) (node (lf 14094467220) (lf 999887088273063958) (lf 14094467220) (lf 14094467220)) (lf 3547567)) (node (node (lf 7748434236364146507923) (lf 9298122870339612098590) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447573) (lf 140752723623998) (lf 103916265447573) (lf 103916265447573)) (node (lf 59930162274341) (lf 846768000148488224) (lf 59930162274341) (lf 59930162274341)) (lf 3293509)) (node (node (lf 12684845205) (lf 8855355988668131672116) (lf 12684845205) (lf 12684845205)) (node (lf 140200551866543) (lf 855787292689154060) (lf 140200551866543) (lf 140200551866543)) (node (lf 2056395) (lf 828753597075750950) (lf 2056395) (lf 2056395)) (lf 3539327))) (node (node (node (lf 1089541) (lf 963882479369502796) (lf 1089541) (lf 1089541)) (node (lf 11745419427) (lf 9372026965513663807564) (lf 11745419427) (lf 11745419427)) (node (lf 6241755205) (lf 7305631310497920057364) (lf 6241755205) (lf 6241755205)) (node (lf 17181638840) (lf 140752388128836) (lf 17181638840) (lf 17181638840))) (node (node (lf 1187981) (lf 1144052852743716988) (lf 1187981) (lf 1187981)) (node (lf 91277957880799342247591950) (lf 1022407285298987028) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 972895731106496662) (lf 792716003963699222) (lf 972895731106496662) (lf 972895731106496662)) (lf 3260687)) (node (node (lf 84023517438318590189256710) (lf 810743595673223214) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 104465954128038) (lf 127558583386204) (lf 104465954128038) (lf 104465954128038)) (node (lf 108203214782563297027211302) (lf 828750298540867616) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3440987)) (node (node (lf 18144022421519) (lf 9371972909123995729972) (lf 18144022421519) (lf 18144022421519)) (node (lf 4765294659) (lf 666610816350584846) (lf 4765294659) (lf 4765294659)) (node (lf 1941733) (lf 882808892869345328) (lf 1941733) (lf 1941733)) (lf 86866653331463))) (node (node (node (lf 1368199) (lf 119855693643854) (lf 1368199) (lf 1368199)) (node (lf 11342766245) (lf 1144046255204073550) (lf 11342766245) (lf 11342766245)) (node (lf 647245) (lf 792714904452071444) (lf 647245) (lf 647245)) (lf 1711436586065690716)) (node (node (lf 1187857) (lf 8043591150937750011934) (lf 1187857) (lf 1187857)) (node (lf 3288719377) (lf 1022418281220735008) (lf 3288719377) (lf 3288719377)) (node (lf 122610245066907) (lf 999907978994302998) (lf 122610245066907) (lf 122610245066907)) (lf 3408159)) (node (node (lf 5973155865) (lf 8855355985369596788782) (lf 5973155865) (lf 5973155865)) (node (lf 11585104751532957909018) (lf 8559955859918876213260) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 132506789404841) (lf 8560145022098342395936) (lf 132506789404841) (lf 132506789404841)) (lf 3228009)) (node (node (lf 122606352326807) (lf 1035930175722340410) (lf 122606352326807) (lf 122606352326807)) (node (lf 15369543875) (lf 999883789201260558) (lf 15369543875) (lf 15369543875)) (node (lf 17114734831) (lf 122057602596912) (lf 17114734831) (lf 17114734831)) (lf 918829990555516974))) (node (node (node (lf 1384593) (lf 1080981567239487574) (lf 1384593) (lf 1384593)) (node (lf 1400995) (lf 9371981937213971415130) (lf 1400995) (lf 1400995)) (node (lf 1761491) (lf 1153049057888632852) (lf 1761491) (lf 1761491)) (lf 1153061709118554334)) (node (node (lf 11879587985) (lf 7896125284738862252062) (lf 11879587985) (lf 11879587985)) (node (lf 12148170899) (lf 140752723410980) (lf 12148170899) (lf 12148170899)) (node (lf 1144036915530088606) (lf 103364428529690) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3309881)) (node (node (lf 10671579283) (lf 9298185929530488422446) (lf 10671579283) (lf 10671579283)) (node (lf 1548469) (lf 1153009474932572172) (lf 1548469) (lf 1548469)) (node (lf 909355) (lf 8560081973902582349860) (lf 909355) (lf 909355)) (lf 3449251)) (node (node (lf 8191210140627843072142) (lf 9298185936127558189114) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1035945575395639430) (lf 7231862345302922264590) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1153054011731804336) (lf 140752388030520) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 918833289090400308)))) (node (node (node (node (lf 1597573) (lf 1080966172666970119) (lf 1597573) (lf 1597573)) (node (lf 15369281699) (lf 9371909871923351961676) (lf 15369281699) (lf 15369281699)) (node (lf 5302231115) (lf 140752387686414) (lf 5302231115) (lf 5302231115)) (node (lf 8389566565) (lf 1153030369009254462) (lf 8389566565) (lf 8389566565))) (node (node (lf 13624270987) (lf 1144039658604183652) (lf 13624270987) (lf 13624270987)) (node (lf 846773498378748044) (lf 1022398488803180558) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 12618104419557713788998) (lf 6789140491931134230550) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3227913)) (node (node (lf 10182836929063844724740) (lf 8855419026968287068190) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 828761849185206420) (lf 1044959921273897028) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 107598382910851810972958756) (lf 1153012774809681952) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3408207)) (node (node (lf 12684894349) (lf 1026919677798498356) (lf 12684894349) (lf 12684894349)) (node (lf 17114325151) (lf 1153025967607234572) (lf 17114325151) (lf 17114325151)) (node (lf 7584194661) (lf 140750106181670) (lf 7584194661) (lf 7584194661)) (lf 131950455947269))) (node (node (node (lf 565253) (lf 1035940073407561804) (lf 565253) (lf 565253)) (node (lf 8486285992611741450374) (lf 1135024762163740750) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 112713566560397) (lf 1153009475469443092) (lf 112713566560397) (lf 112713566560397)) (node (lf 1040507) (lf 122060286951512) (lf 1040507) (lf 1040507))) (node (node (lf 25840603750411) (lf 7527055295275178770462) (lf 25840603750411) (lf 25840603750411)) (node (lf 97318524477583) (lf 140752723279892) (lf 97318524477583) (lf 97318524477583)) (node (lf 5973401673) (lf 828744800982728726) (lf 5973401673) (lf 5973401673)) (lf 3195157)) (node (node (lf 14429708439) (lf 7527109347266800336942) (lf 14429708439) (lf 14429708439)) (node (lf 104465551376534) (lf 17181728990) (lf 104465551376534) (lf 104465551376534)) (node (lf 1071984270166999206) (lf 882808891795603488) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3318163)) (node (node (lf 34636696870935) (lf 9372026952319524274228) (lf 34636696870935) (lf 34636696870935)) (node (lf 13624713411) (lf 5903633721598635327502) (lf 13624713411) (lf 13624713411)) (node (lf 1957999) (lf 1044938479454978096) (lf 1957999) (lf 1957999)) (lf 1026907585385365534))) (node (node (node (lf 598057) (lf 126452897726542) (lf 598057) (lf 598057)) (node (lf 11879653541) (lf 9371927891819419615318) (lf 11879653541) (lf 11879653541)) (node (lf 925775) (lf 846777894947979284) (lf 925775) (lf 925775)) (lf 140754468946108)) (node (node (lf 139279) (lf 9297969747952281223198) (lf 139279) (lf 139279)) (node (lf 11216124826914795094032) (lf 1022424878290599968) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1126021967331803290) (lf 140752387751958) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3309861)) (node (node (lf 14563877015) (lf 981880382318821422) (lf 14563877015) (lf 14563877015)) (node (lf 105016045559963) (lf 6789077436038792790028) (lf 105016045559963) (lf 105016045559963)) (node (lf 15638241481) (lf 891800693324169248) (lf 15638241481) (lf 15638241481)) (lf 3285391)) (node (node (lf 87421577519247) (lf 8043744288718243676218) (lf 87421577519247) (lf 87421577519247)) (node (lf 8412634141899923931268) (lf 6493974567954688507918) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17114718383) (lf 855787295641944120) (lf 17114718383) (lf 17114718383)) (lf 963865986829303854))) (node (node (node (lf 1646761) (lf 1144031962022789206) (lf 1646761) (lf 1646761)) (node (lf 12550791339) (lf 8855473108646722584676) (lf 12550791339) (lf 12550791339)) (node (lf 14698602707) (lf 999883789738131478) (lf 14698602707) (lf 14698602707)) (lf 17249067261)) (node (node (lf 1812111379) (lf 9298077834343338311710) (lf 1812111379) (lf 1812111379)) (node (lf 12550824099) (lf 124807187660848) (lf 12550824099) (lf 12550824099)) (node (lf 6241853473) (lf 891797394789285914) (lf 6241853473) (lf 6241853473)) (lf 3473723)) (node (node (lf 12550627475) (lf 9298239972726016966702) (lf 12550627475) (lf 12550627475)) (node (lf 4228341791) (lf 738667310877016076) (lf 4228341791) (lf 4228341791)) (node (lf 109412288176133264657432618) (lf 8560118002699601379364) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3391869)) (node (node (lf 270367) (lf 9371981919621785370682) (lf 270367) (lf 270367)) (node (lf 5973286983) (lf 1153012773601722382) (lf 5973286983) (lf 5973286983)) (node (lf 958547) (lf 1044939579771912254) (lf 958547) (lf 958547)) (lf 981883683739484212)))) (node (node (node (node (lf 1597575) (lf 1135009369739460666) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 9371927886321861476428) (lf 1368103) (lf 1368103)) (node (lf 14698520779) (lf 8559964871516177481748) (lf 14698520779) (lf 14698520779)) (node (lf 8523800663) (lf 122058542121022) (lf 8523800663) (lf 8523800663))) (node (node (lf 1155085) (lf 1135033558861054054) (lf 1155085) (lf 1155085)) (node (lf 1062952877562298508) (lf 720654013959503886) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 122610110881991) (lf 8560027923010472411158) (lf 122610110881991) (lf 122610110881991)) (lf 3178765)) (node (node (lf 12147925139) (lf 9298185920734395400222) (lf 12147925139) (lf 12147925139)) (node (lf 12416606359) (lf 124809469542470) (lf 12416606359) (lf 12416606359)) (node (lf 1062977070778040516) (lf 7231916398394055458848) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3211601)) (node (node (lf 103364831690900) (lf 9298122882434240004148) (lf 103364831690900) (lf 103364831690900)) (node (lf 4228325409) (lf 999907978323214348) (lf 4228325409) (lf 4228325409)) (node (lf 7315693645) (lf 1153030367398641702) (lf 7315693645) (lf 7315693645)) (lf 783713205641134110))) (node (node (node (lf 1613957) (lf 1135019265209892940) (lf 1613957) (lf 1613957)) (node (lf 3825541159) (lf 1135026961187029070) (lf 3825541159) (lf 3825541159)) (node (lf 1062962225558880396) (lf 7231862348601457147924) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2089211) (lf 140753059430504) (lf 2089211) (lf 2089211))) (node (node (lf 87420906365067) (lf 8486285987109820284958) (lf 87420906365067) (lf 87420906365067)) (node (lf 105015105872015) (lf 124804636835862) (lf 105015105872015) (lf 105015105872015)) (node (lf 1777865) (lf 103364160094230) (lf 1777865) (lf 1777865)) (lf 3162391)) (node (node (lf 2214797335) (lf 8412553062806469427246) (lf 2214797335) (lf 2214797335)) (node (lf 1405154423310975000) (lf 5903597691702104670220) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 62129454243941) (lf 122058408460320) (lf 62129454243941) (lf 62129454243941)) (lf 3514795)) (node (node (lf 10551816850933027127310) (lf 8043699252721969889338) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 8338874188302428700867) (lf 7010438366023221690382) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7584210991) (lf 8560145030894435418160) (lf 7584210991) (lf 7584210991)) (lf 1134993976442454046))) (node (node (node (lf 1253511) (lf 138547391594574) (lf 1253511) (lf 1253511)) (node (lf 15637815465) (lf 9298239994716249522262) (lf 15637815465) (lf 15637815465)) (node (lf 925769) (lf 103364025876500) (lf 925769) (lf 925769)) (lf 14093884496544902529086)) (node (node (lf 3288604689) (lf 7896044219945569435678) (lf 3288604689) (lf 3288604689)) (node (lf 16174686377) (lf 124809469231136) (lf 16174686377) (lf 16174686377)) (node (lf 68725718605901) (lf 7010483408616565243930) (lf 68725718605901) (lf 68725718605901)) (lf 3408175)) (node (node (lf 12416458905) (lf 1144009971320078382) (lf 12416458905) (lf 12416458905)) (node (lf 9224227824150620029098) (lf 6125039685380314759180) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8855486620552901755048) (lf 999917875270189088) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3457393)) (node (node (lf 122608365592731) (lf 9371909862027747311674) (lf 122608365592731) (lf 122608365592731)) (node (lf 98530627489893313900199942) (lf 7231844330904412749838) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 141303419363561) (lf 1044938479991849016) (lf 141303419363561) (lf 141303419363561)) (lf 1035923580733145134))) (node (node (node (lf 1812045835) (lf 1080983766262743130) (lf 1812045835) (lf 1812045835)) (node (lf 11879669925) (lf 9372026979807314968678) (lf 11879669925) (lf 11879669925)) (node (lf 14698569875) (lf 6493974572352735019030) (lf 14698569875) (lf 14698569875)) (lf 141304291885296)) (node (node (lf 10403094675) (lf 1026907583170592798) (lf 10403094675) (lf 10403094675)) (node (lf 31339638464533) (lf 124807187726392) (lf 31339638464533) (lf 31339638464533)) (node (lf 827491) (lf 6789140497428692369440) (lf 827491) (lf 827491)) (lf 3375425)) (node (node (lf 14698373275) (lf 8486340042399976734772) (lf 14698373275) (lf 14698373275)) (node (lf 8523341855) (lf 7010555458514021908492) (lf 8523341855) (lf 8523341855)) (node (lf 1941707) (lf 7969849213937586257956) (lf 1941707) (lf 1941707)) (lf 3506557)) (node (node (lf 10805829777) (lf 963882476215320652) (lf 10805829777) (lf 10805829777)) (node (lf 7047028805) (lf 855787292823371790) (lf 7047028805) (lf 7047028805)) (node (lf 974899) (lf 140750643232836) (lf 974899) (lf 974899)) (lf 1135006071070359604))))) (node (node (node (node (node (lf 548871) (lf 963872583899070522) (lf 548871) (lf 548871)) (node (lf 11476967587) (lf 1135019264605536332) (lf 11476967587) (lf 11476967587)) (node (lf 14564270279) (lf 1153029266276384782) (lf 14564270279) (lf 14564270279)) (node (lf 2056419) (lf 140751985410136) (lf 2056419) (lf 2056419))) (node (node (lf 5033385995) (lf 1144034160575987717) (lf 5033385995) (lf 5033385995)) (node (lf 12685025445) (lf 1022405085738827788) (lf 12685025445) (lf 12685025445)) (node (lf 14497235140) (lf 7305631311597431685142) (lf 14497235140) (lf 14497235140)) (lf 3293443)) (node (node (lf 14161207443) (lf 8412679154799943008286) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740197) (lf 17181728956) (lf 101716973740197) (lf 101716973740197)) (node (lf 1859747) (lf 8560027928508030550048) (lf 1859747) (lf 1859747)) (lf 3178821)) (node (node (lf 10805797005) (lf 7896125296833490157620) (lf 10805797005) (lf 10805797005)) (node (lf 12819325103) (lf 7231952416195958210572) (lf 12819325103) (lf 12819325103)) (node (lf 1958059) (lf 6789194543922755797030) (lf 1958059) (lf 1958059)) (lf 3441023))) (node (node (node (lf 1597587) (lf 112155421147143) (lf 1597587) (lf 1597587)) (node (lf 11342766243) (lf 8855473095452583051340) (lf 11342766243) (lf 11342766243)) (node (lf 1679437) (lf 846764700808249364) (lf 1679437) (lf 1679437)) (node (lf 15638143161) (lf 122058944774212) (lf 15638143161) (lf 15638143161))) (node (node (lf 1155211) (lf 1135039056553410672) (lf 1155211) (lf 1155211)) (node (lf 34637904994319) (lf 140752723230734) (lf 34637904994319) (lf 34637904994319)) (node (lf 122609976533143) (lf 6789194535126662774806) (lf 122609976533143) (lf 122609976533143)) (lf 3162383)) (node (node (lf 47830836387863) (lf 9372026940224896368670) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819259543) (lf 140754334449752) (lf 12819259543) (lf 12819259543)) (node (lf 57731273252903) (lf 1153018272367902752) (lf 57731273252903) (lf 57731273252903)) (lf 3277145)) (node (node (lf 18144022454295) (lf 9371927873127721943092) (lf 18144022454295) (lf 18144022454295)) (node (lf 175926021652512) (lf 5534689832924518449166) (lf 175926021652512) (lf 175926021652512)) (node (lf 1974509) (lf 8560118009296671146032) (lf 1974509) (lf 1974509)) (lf 918821190502694917))) (node (node (node (lf 581639) (lf 1144026464598868044) (lf 581639) (lf 581639)) (node (lf 3825606697) (lf 1135033558256894030) (lf 3825606697) (lf 3825606697)) (node (lf 5302181903) (lf 846773496901402644) (lf 5302181903) (lf 5302181903)) (lf 14020088513050675347548)) (node (node (lf 783705509597364358) (lf 7527082316872943042590) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8781505959783715618958) (lf 1022407286104293408) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12765696388745191309338) (lf 882787996511272982) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3195163)) (node (node (lf 5972893717) (lf 918829986730311726) (lf 5972893717) (lf 5972893717)) (node (lf 1531963) (lf 6493920523659648335884) (lf 1531963) (lf 1531963)) (node (lf 132506789404901) (lf 7969849211738563002400) (lf 132506789404901) (lf 132506789404901)) (lf 3408231)) (node (node (lf 122606352326811) (lf 9371864826031473524794) (lf 122606352326811) (lf 122606352326811)) (node (lf 11953940561512800755716) (lf 1153003977508569102) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 8523735087) (lf 8560181059691454447664) (lf 8523735087) (lf 8523735087)) (lf 837765197128482862))) (node (node (node (lf 1384581) (lf 981902375571374166) (lf 1384581) (lf 1384581)) (node (lf 3959775267) (lf 9371972930014716657754) (lf 3959775267) (lf 3959775267)) (node (lf 5839151171) (lf 1153029266679037972) (lf 5839151171) (lf 5839151171)) (lf 141304358887615)) (node (node (lf 11879456911) (lf 9297996769550045495326) (lf 11879456911) (lf 11879456911)) (node (lf 1482931) (lf 1022421580024102948) (lf 1482931) (lf 1482931)) (node (lf 140202699579551) (lf 7231916395095520575514) (lf 140202699579551) (lf 140202699579551)) (lf 3375413)) (node (node (lf 50031738707987) (lf 8855419035764380090414) (lf 50031738707987) (lf 50031738707987)) (node (lf 12685107381) (lf 7231844329804901122060) (lf 12685107381) (lf 12685107381)) (node (lf 892971) (lf 140752387833888) (lf 892971) (lf 892971)) (lf 3473779)) (node (node (lf 8191075032088930599054) (lf 9371927876426256826426) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1035937878814244998) (lf 8560009904213916385294) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9445818464107210014896) (lf 882806688208945208) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 1144009971790233646)))) (node (node (node (node (lf 1138821) (lf 1035930177802911802) (lf 1138821) (lf 1138821)) (node (lf 10773132748219717271556) (lf 8486466156383682871372) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 15638143177) (lf 1153040261392826382) (lf 15638143177) (lf 15638143177)) (node (lf 1859763) (lf 882809986743828542) (lf 1859763) (lf 1859763))) (node (node (lf 13624254603) (lf 1035953267547095140) (lf 13624254603) (lf 13624254603)) (node (lf 15906250893) (lf 124809469067276) (lf 15906250893) (lf 15906250893)) (node (lf 14497120404) (lf 8560009908611962896406) (lf 14497120404) (lf 14497120404)) (lf 3383707)) (node (node (lf 1220629) (lf 9371909846634584522782) (lf 1220629) (lf 1220629)) (node (lf 101716973625493) (lf 1022425980218163268) (lf 101716973625493) (lf 101716973625493)) (node (lf 64328208785445) (lf 7010510433512864399392) (lf 64328208785445) (lf 64328208785445)) (lf 3342661)) (node (node (lf 12684845197) (lf 9298077846437966217268) (lf 12684845197) (lf 12684845197)) (node (lf 140200551866527) (lf 103363489005580) (lf 140200551866527) (lf 140200551866527)) (node (lf 1663147) (lf 8560118003799113007142) (lf 1663147) (lf 1663147)) (lf 98965106622469))) (node (node (node (lf 106501) (lf 981896877879017548) (lf 106501) (lf 106501)) (node (lf 127005338427555) (lf 9372081008709192351820) (lf 127005338427555) (lf 127005338427555)) (node (lf 5167947789) (lf 720657310414012436) (lf 5167947789) (lf 5167947789)) (node (lf 15571026104) (lf 999917877820325958) (lf 15571026104) (lf 15571026104))) (node (node (lf 13758505101) (lf 1144052852877934716) (lf 13758505101) (lf 13758505101)) (node (lf 91277957943850287122169870) (lf 124807187431444) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 999917878962077846) (lf 8560081966206000955414) (lf 999917878962077846) (lf 999917878962077846)) (lf 3293455)) (node (node (lf 10256777027746147745798) (lf 8412526041208705155118) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 104465954128022) (lf 17180680284) (lf 104465954128022) (lf 104465954128022)) (node (lf 128108608413863) (lf 8560118000500578123808) (lf 128108608413863) (lf 128108608413863)) (lf 3473755)) (node (node (lf 34636831121431) (lf 8855473082258443518004) (lf 34636831121431) (lf 34636831121431)) (node (lf 5033730115) (lf 8559955861018387841038) (lf 5033730115) (lf 5033730115)) (node (lf 16980484301) (lf 972880885416919088) (lf 16980484301) (lf 16980484301)) (lf 86870478929950))) (node (node (node (lf 1630343) (lf 119852807864327) (lf 1630343) (lf 1630343)) (node (lf 11879653543) (lf 1144052852273938510) (lf 11879653543) (lf 11879653543)) (node (lf 7583948877) (lf 999895884231999508) (lf 7583948877) (lf 7583948877)) (lf 14020088513050675347548)) (node (node (lf 1140973581) (lf 8412526032412612132894) (lf 1140973581) (lf 1140973581)) (node (lf 7583703087) (lf 124807187529760) (lf 7583703087) (lf 7583703087)) (node (lf 122610245001371) (lf 1153030366324899862) (lf 122610245001371) (lf 122610245001371)) (lf 3490079)) (node (node (lf 10268893333) (lf 9298077843139431333934) (lf 10268893333) (lf 10268893333)) (node (lf 11585104751532957843482) (lf 5903633720499123699724) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15638257865) (lf 1153025968949411872) (lf 15638257865) (lf 15638257865)) (lf 3309929)) (node (node (lf 105014166282383) (lf 1080966172667134010) (lf 105014166282383) (lf 105014166282383)) (node (lf 13758963909) (lf 1153006176531857422) (lf 13758963909) (lf 13758963909)) (node (lf 16175194287) (lf 140749300269104) (lf 16175194287) (lf 16175194287)) (lf 95666437734446))) (node (node (node (lf 1646737) (lf 1080981567373705302) (lf 1646737) (lf 1646737)) (node (lf 1532075) (lf 9298239996915272777818) (lf 1532075) (lf 1532075)) (node (lf 1794259) (lf 5903651740395191353366) (lf 1794259) (lf 1794259)) (lf 1153061709118554302)) (node (node (lf 792721505079378060) (lf 8043699237328807100446) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 1532083) (lf 1022424878693253158) (lf 1532083) (lf 1532083)) (node (lf 139652943790238) (lf 140750106083354) (lf 139652943790238) (lf 139652943790238)) (lf 3359035)) (node (node (lf 10671579275) (lf 9371972905825460846638) (lf 10671579275) (lf 10671579275)) (node (lf 2072765) (lf 6789140486433576091660) (lf 2072765) (lf 2072765)) (node (lf 811083) (lf 1153018272636338212) (lf 811083) (lf 811083)) (lf 3187075)) (node (node (lf 8191210140077751713934) (lf 9371972912422530613306) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1646665) (lf 8560027918612425900046) (lf 1646665) (lf 1646665)) (node (lf 1153054011597586608) (lf 882809993186279486) (lf 1153054011597586608) (lf 1153054011597586608)) (lf 98964972617780)))) (node (node (node (node (lf 1138823) (lf 1080966174210916410) (lf 1138823) (lf 1138823)) (node (lf 15369314469) (lf 8412697194487219961932) (lf 15369314469) (lf 15369314469)) (node (lf 6107537483) (lf 1153049057485979662) (lf 6107537483) (lf 6107537483)) (node (lf 8389566517) (lf 972881979291402302) (lf 8389566517) (lf 8389566517))) (node (node (lf 11476885643) (lf 1144039658738401380) (lf 11476885643) (lf 11476885643)) (node (lf 1062952877965000868) (lf 1022399588314824718) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 12618104419007622332438) (lf 846766899965755414) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3260681)) (node (node (lf 1243022086067363844) (lf 9298140884738121613342) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 846776247694688404) (lf 140752723673156) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 107598678076771388835266596) (lf 6789194540624220913696) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3440975)) (node (node (lf 12684796045) (lf 1080962874132250676) (lf 12684796045) (lf 12684796045)) (node (lf 140200551768223) (lf 882782498953134092) (lf 140200551768223) (lf 140200551768223)) (node (lf 8389533805) (lf 7305766428382346068006) (lf 8389533805) (lf 8389533805)) (lf 138547391594503))) (node (node (node (lf 1155205) (lf 1035940073541779532) (lf 1155205) (lf 1155205)) (node (lf 1384489) (lf 1144031961552699470) (lf 1384489) (lf 1384489)) (node (lf 130305886822541) (lf 6493992585651732906004) (lf 130305886822541) (lf 130305886822541)) (node (lf 1007707) (lf 140751984623704) (lf 1007707) (lf 1007707))) (node (node (lf 43433863667727) (lf 783713201815928862) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015240155279) (lf 1022401787874983958) (lf 105015240155279) (lf 105015240155279)) (node (lf 5973401625) (lf 8560117995003019984918) (lf 5973401625) (lf 5973401625)) (lf 3227925)) (node (node (lf 7895918115861830975622) (lf 837765193437495342) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515577) (lf 17181925598) (lf 1515577) (lf 1515577)) (node (lf 1044962122311188646) (lf 891816091050360864) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3375457)) (node (node (lf 34636696870927) (lf 9372080995515052818484) (lf 34636696870927) (lf 34636696870927)) (node (lf 13624729795) (lf 6051207674188580175886) (lf 13624729795) (lf 13624729795)) (node (lf 7584211047) (lf 140750106263600) (lf 7584211047) (lf 7584211047)) (lf 1026907585519583262))) (node (node (node (lf 79791760605869320014184452) (lf 131950321729614) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12416524453) (lf 8855464093750886432854) (lf 12416524453) (lf 12416524453)) (node (lf 647185) (lf 7010591491709087449108) (lf 647185) (lf 647185)) (lf 139105000063164)) (node (node (lf 2214731789) (lf 9371756724247253647390) (lf 2214731789) (lf 2214731789)) (node (lf 11879702697) (lf 1022425977802244128) (lf 11879702697) (lf 11879702697)) (node (lf 1126020317460381850) (lf 6051252716781923729434) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3162407)) (node (node (lf 10805780629) (lf 1035923578652573742) (lf 10805780629) (lf 10805780629)) (node (lf 103916399648923) (lf 7231799293808627335180) (lf 103916399648923) (lf 103916399648923)) (node (lf 15638241449) (lf 999907979665391648) (lf 15638241449) (lf 15638241449)) (lf 3375473)) (node (node (lf 122606218076311) (lf 8486466146488078221370) (lf 122606218076311) (lf 122606218076311)) (node (lf 1630279) (lf 6789122473134578204686) (lf 1630279) (lf 1630279)) (node (lf 1974385) (lf 882808893406216248) (lf 1974385) (lf 1974385)) (lf 981880385204600878))) (node (node (node (lf 7379454317793767374980) (lf 1144031962157006934) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11745452171) (lf 9372026978707803340900) (lf 11745452171) (lf 11745452171)) (node (lf 14430134467) (lf 1153006177068728342) (lf 14430134467) (lf 14430134467)) (lf 141304359002353)) (node (node (lf 1812127763) (lf 9371864810638310735902) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 124806381666352) (lf 12550824083) (lf 12550824083)) (node (lf 761889) (lf 1153030366593335322) (lf 761889) (lf 761889)) (lf 3506491)) (node (node (lf 14698111123) (lf 9372026949020989390894) (lf 14698111123) (lf 14698111123)) (node (lf 8523341883) (lf 1153011673955860492) (lf 8523341883) (lf 8523341883)) (node (lf 1958125) (lf 855787294299766820) (lf 1958125) (lf 1958125)) (lf 3416479)) (node (node (lf 270361) (lf 9298239979323086733370) (lf 270361) (lf 270361)) (node (lf 7047028807) (lf 1153018271159943182) (lf 7047028807) (lf 7047028807)) (node (lf 958515) (lf 140750240579646) (lf 958515) (lf 958515)) (lf 1026919680013271092)))) (node (node (node (node (lf 1204363) (lf 1144016568860000314) (lf 1204363) (lf 1204363)) (node (lf 56628003282983) (lf 8486529206778466173004) (lf 56628003282983) (lf 56628003282983)) (node (lf 13758980235) (lf 6051252713483388846100) (lf 13758980235) (lf 13758980235)) (node (lf 7986798679) (lf 140750239793214) (lf 7986798679) (lf 7986798679))) (node (node (lf 1206973497100812292) (lf 1135033558995271782) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1062952877964951692) (lf 1022424877082640398) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 122610110881943) (lf 6789149499130388987926) (lf 122610110881943) (lf 122610110881943)) (lf 3195149)) (node (node (lf 12147957909) (lf 9371972897029367824414) (lf 12147957909) (lf 12147957909)) (node (lf 12819308711) (lf 1044959921408114758) (lf 12819308711) (lf 12819308711)) (node (lf 1062977070778040484) (lf 7305703374689027883040) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3244369)) (node (node (lf 103364831690892) (lf 8412697181293080428596) (lf 103364831690892) (lf 103364831690892)) (node (lf 4228259873) (lf 1153030365653811212) (lf 4228259873) (lf 4228259873)) (node (lf 8389501005) (lf 140752387883046) (lf 8389501005) (lf 8389501005)) (lf 810734797835190277))) (node (node (node (lf 1105927) (lf 1135019265344110668) (lf 1105927) (lf 1105927)) (node (lf 7046766631) (lf 1144034160575987790) (lf 7046766631) (lf 7046766631)) (node (lf 129756131049612) (lf 738671708923527188) (lf 129756131049612) (lf 129756131049612)) (lf 2056411)) (node (node (lf 96217938927759) (lf 8855220868584682405918) (lf 96217938927759) (lf 96217938927759)) (node (lf 7010555477762724118670) (lf 140754333909014) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1777817) (lf 122058408378390) (lf 1777817) (lf 1777817)) (lf 3211543)) (node (node (lf 3825410071) (lf 8486340039101441851438) (lf 3825410071) (lf 3825410071)) (node (lf 12416622745) (lf 6493893502061884063756) (lf 12416622745) (lf 12416622745)) (node (lf 62129454227529) (lf 1044938478381236256) (lf 62129454227529) (lf 62129454227529)) (lf 3375461)) (node (node (lf 10551816850933027094542) (lf 8412634134196832010298) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 1613893) (lf 7231799294908138962958) (lf 1613893) (lf 1613893)) (node (lf 8523735143) (lf 1153025970023153712) (lf 8523735143) (lf 8523735143)) (lf 1134993976576671774))) (node (node (node (lf 1384583) (lf 138546787237895) (lf 1384583) (lf 1384583)) (node (lf 15637881001) (lf 9372026971011221946454) (lf 15637881001) (lf 15637881001)) (node (lf 925713) (lf 1044938477575929876) (lf 925713) (lf 925713)) (lf 1720444884832141374)) (node (node (lf 270353) (lf 8043618172535514284062) (lf 270353) (lf 270353)) (node (lf 16174686353) (lf 1044959918857977888) (lf 16174686353) (lf 16174686353)) (node (lf 8389369933) (lf 7231844337501482516506) (lf 8389369933) (lf 8389369933)) (lf 3440943)) (node (node (lf 14563942553) (lf 8043744282121173909550) (lf 14563942553) (lf 14563942553)) (node (lf 9224227824150619963546) (lf 6493974566855176880140) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 909421) (lf 1153040262600785952) (lf 909421) (lf 909421)) (lf 3482023)) (node (node (lf 122606218043535) (lf 8412697184591615311930) (lf 122606218043535) (lf 122606218043535)) (node (lf 98531217785703672605851654) (lf 7305631307199385174030) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132507192074417) (lf 140750106329144) (lf 132507192074417) (lf 132507192074417)) (lf 1035923580867362862))) (node (node (node (lf 2885787659) (lf 1080983764853276679) (lf 2885787659) (lf 2885787659)) (node (lf 12685025451) (lf 9372081023002843512934) (lf 12685025451) (lf 12685025451)) (node (lf 14564352197) (lf 6789122477532624715798) (lf 14564352197) (lf 14564352197)) (lf 3162371)) (node (node (lf 12013707411) (lf 1035914782559551518) (lf 12013707411) (lf 12013707411)) (node (lf 11363716797751741530148) (lf 124806918537272) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 843875) (lf 846766900636844064) (lf 843875) (lf 843875)) (lf 3408193)) (node (node (lf 102815008776339) (lf 8855274923874838855732) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638576082975) (lf 7231916387398939181068) (lf 34638576082975) (lf 34638576082975)) (node (lf 1941675) (lf 1153025969217847332) (lf 1941675) (lf 1941675)) (lf 3539325)) (node (node (lf 88521290481808) (lf 981896874993238092) (lf 88521290481808) (lf 88521290481808)) (node (lf 729161) (lf 103363623223310) (lf 729161) (lf 729161)) (node (lf 811091) (lf 108864268369990) (lf 811091) (lf 811091)) (lf 1144013270325116980))))) (node (node (node (node (node (lf 155659) (lf 981886982408585274) (lf 155659) (lf 155659)) (node (lf 12013838499) (lf 1144026463994495052) (lf 12013838499) (lf 12013838499)) (node (lf 15638012103) (lf 891790797719519246) (lf 15638012103) (lf 15638012103)) (node (lf 2056403) (lf 14899707996) (lf 2056403) (lf 2056403))) (node (node (lf 9597722763) (lf 1144034161046044762) (lf 9597722763) (lf 9597722763)) (node (lf 11879620749) (lf 1022421578413490188) (lf 11879620749) (lf 11879620749)) (node (lf 14497235092) (lf 7969714098252183502870) (lf 14497235092) (lf 14497235092)) (lf 3416479)) (node (node (lf 12013756563) (lf 8486466131094915432478) (lf 12013756563) (lf 12013756563)) (node (lf 99517816152213) (lf 17181925564) (lf 99517816152213) (lf 99517816152213)) (node (lf 1876069) (lf 1153011675298037792) (lf 1876069) (lf 1876069)) (lf 3195205)) (node (node (lf 12684894363) (lf 8043699249423435006004) (lf 12684894363) (lf 12684894363)) (node (lf 12819325087) (lf 828739303424589836) (lf 12819325087) (lf 12819325087)) (node (lf 1859787) (lf 8560081975002093977638) (lf 1859787) (lf 1859787)) (lf 3473791))) (node (node (node (lf 1597603) (lf 112159246368844) (lf 1597603) (lf 1597603)) (node (lf 127005338443943) (lf 9298194953222417596492) (lf 127005338443943) (lf 127005338443943)) (node (lf 5167996997) (lf 7010483405318030360596) (lf 5167996997) (lf 5167996997)) (node (lf 17181769944) (lf 1044942872669552708) (lf 17181769944) (lf 17181769944))) (node (node (lf 13758472331) (lf 1144046255673950320) (lf 13758472331) (lf 13758472331)) (node (lf 34637770711055) (lf 140754333843470) (lf 34637770711055) (lf 34637770711055)) (node (lf 999917878962176198) (lf 846773497035620374) (lf 999917878962176198) (lf 999917878962176198)) (lf 3211535)) (node (node (lf 47830836371475) (lf 9372080983420424912926) (lf 47830836371475) (lf 47830836371475)) (node (lf 12013854871) (lf 15235530844) (lf 12013854871) (lf 12013854871)) (node (lf 108203214782563847118798918) (lf 846777895753285664) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359067)) (node (node (lf 18144022454287) (lf 8855464075059188760628) (lf 18144022454287) (lf 18144022454287)) (node (lf 175926021586976) (lf 5903624714399380570126) (lf 175926021586976) (lf 175926021586976)) (node (lf 16980484325) (lf 1153022671488221232) (lf 16980484325) (lf 16980484325)) (lf 918821194462494750))) (node (node (node (lf 1171591) (lf 117656804573262) (lf 1171591) (lf 1171591)) (node (lf 7046832169) (lf 1144040757645852750) (lf 7046832169) (lf 7046832169)) (node (lf 12322920480632667160590) (lf 7010555462912068419604) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 1711436586065756268)) (node (node (lf 783713206245908614) (lf 810734799580200990) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 8781505959233624260750) (lf 1022408385615937568) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 104576584816600607743361050) (lf 8560172038198548529174) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3244315)) (node (node (lf 3825475609) (lf 7896125293534955274286) (lf 3825475609) (lf 3825475609)) (node (lf 34638576050203) (lf 7231790286609372577804) (lf 34638576050203) (lf 34638576050203)) (node (lf 15638257893) (lf 855771896305139744) (lf 15638257893) (lf 15638257893)) (lf 3424615)) (node (node (lf 88521357582479) (lf 981886979388588090) (lf 88521357582479) (lf 88521357582479)) (node (lf 13490495683) (lf 5903651735997144842254) (lf 13490495683) (lf 13490495683)) (node (lf 7449731119) (lf 1153030368069730352) (lf 7449731119) (lf 7449731119)) (lf 837765197262700590))) (node (node (node (lf 1646725) (lf 1035945570965700694) (lf 1646725) (lf 1646725)) (node (lf 3959775243) (lf 8855473103149164445786) (lf 3959775243) (lf 3959775243)) (node (lf 6107586627) (lf 122055723548692) (lf 6107586627) (lf 6107586627)) (lf 141304358756543)) (node (node (lf 10805715085) (lf 9371783745845017919518) (lf 10805715085) (lf 10805715085)) (node (lf 12550840499) (lf 1022425978070679588) (lf 12550840499) (lf 12550840499)) (node (lf 139652943790294) (lf 1153018271965249562) (lf 139652943790294) (lf 139652943790294)) (lf 3424565)) (node (node (lf 50031738707979) (lf 9298140893534214635566) (lf 50031738707979) (lf 50031738707979)) (node (lf 1548475) (lf 720652912367501324) (lf 1548475) (lf 1548475)) (node (lf 909411) (lf 7010510435711887654948) (lf 909411) (lf 909411)) (lf 3539315)) (node (node (lf 8191210140627843104918) (lf 8486529196882861523002) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8486466154191170060422) (lf 1153009475066789902) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1085498367919587504) (lf 8560172056890246201400) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 1144009971924451374)))) (node (node (node (node (lf 1204357) (lf 1035930177937129530) (lf 1204357) (lf 1204357)) (node (lf 10773348921001831055364) (lf 8855401037858544992332) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1044953874296258756) (lf 122055320895502) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1728691) (lf 1153029269497610302) (lf 1728691) (lf 1728691))) (node (node (lf 10403045515) (lf 1080989263820882020) (lf 10403045515) (lf 10403045515)) (node (lf 12684927117) (lf 140752723214348) (lf 12684927117) (lf 12684927117)) (node (lf 1761367) (lf 1153009475603660822) (lf 1761367) (lf 1761367)) (lf 3178761)) (node (node (lf 10182836929063844724740) (lf 8412697169198452523038) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 846777897163571364) (lf 124807723843652) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 107598678076773038304280644) (lf 999890387479085088) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3260743)) (node (node (lf 10805747853) (lf 9371864822732938641460) (lf 10805747853) (lf 10805747853)) (node (lf 12819226783) (lf 140750105968652) (lf 12819226783) (lf 12819226783)) (node (lf 9224444023323630321834) (lf 1153022670817132582) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 112159246352389))) (node (node (node (lf 172037) (lf 981896878013235276) (lf 172037) (lf 172037)) (node (lf 15503515811) (lf 981902372551442510) (lf 15503515811) (lf 15503515811)) (node (lf 6241755149) (lf 999887088138846228) (lf 6241755149) (lf 6241755149)) (node (lf 140753059381432) (lf 122059078991942) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 1679501) (lf 6641611579735509680158) (lf 1679501) (lf 1679501)) (node (lf 91277957943849737030778894) (lf 1022424877485293588) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 999917328870719638) (lf 1153018271696814102) (lf 999917328870719638) (lf 999917328870719638)) (lf 3326223)) (node (node (lf 10671546515) (lf 8486313017503677579310) (lf 10671546515) (lf 10671546515)) (node (lf 101167016493206) (lf 17181728860) (lf 101167016493206) (lf 101167016493206)) (node (lf 131407143297191) (lf 1153022670414479392) (lf 131407143297191) (lf 131407143297191)) (lf 3490139)) (node (node (lf 34636831121423) (lf 9298194940028278063156) (lf 34636831121423) (lf 34636831121423)) (node (lf 5570617411) (lf 1153002877996924942) (lf 5570617411) (lf 5570617411)) (node (lf 2072813) (lf 103365904924720) (lf 2072813) (lf 2072813)) (lf 963857190602063902))) (node (node (node (lf 335879) (lf 119855827861582) (lf 335879) (lf 335879)) (node (lf 12416524455) (lf 8855419057754612645974) (lf 12416524455) (lf 12416524455)) (node (lf 647241) (lf 8560081965106489327636) (lf 647241) (lf 647241)) (lf 140754468946156)) (node (node (lf 2214731791) (lf 8486313008707584557086) (lf 2214731791) (lf 2214731791)) (node (lf 7583703081) (lf 138001327063072) (lf 7583703081) (lf 7583703081)) (node (lf 1126021967331868874) (lf 122055857766422) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3178789)) (node (node (lf 10805780631) (lf 9371864819434403758126) (lf 10805780631) (lf 10805780631)) (node (lf 11585104749883086422042) (lf 6051207673089068548108) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15638257833) (lf 882793494069411872) (lf 15638257833) (lf 15638257833)) (lf 3359083)) (node (node (lf 122606352326799) (lf 1135009369000886330) (lf 122606352326799) (lf 122606352326799)) (node (lf 125907840344261) (lf 6051252710184853962766) (lf 125907840344261) (lf 125907840344261)) (node (lf 17114718439) (lf 140752387964976) (lf 17114718439) (lf 17114718439)) (lf 95666571952174))) (node (node (node (lf 1384601) (lf 1135024762768031830) (lf 1384601) (lf 1384601)) (node (lf 1400971) (lf 9372026973210245202010) (lf 1400971) (lf 1400971)) (node (lf 1728707) (lf 7010456384819777716246) (lf 1728707) (lf 1728707)) (lf 1153061709118423230)) (node (node (lf 1204243) (lf 8412634118803669221406) (lf 1204243) (lf 1204243)) (node (lf 1466531) (lf 1022425978204897318) (lf 1466531) (lf 1466531)) (node (lf 139652943757470) (lf 1153025968546758682) (lf 139652943757470) (lf 139652943757470)) (lf 3391803)) (node (node (lf 12550660251) (lf 8855473078959908634670) (lf 12550660251) (lf 12550660251)) (node (lf 1564735) (lf 7010501415318493364236) (lf 1564735) (lf 1564735)) (node (lf 811051) (lf 7231952429390097743908) (lf 811051) (lf 811051)) (lf 3219847)) (node (node (lf 1318945) (lf 8855473085556978401338) (lf 1318945) (lf 1318945)) (node (lf 4899528773) (lf 1153011674090078222) (lf 4899528773) (lf 4899528773)) (node (lf 974965) (lf 972881985733853246) (lf 974965) (lf 974965)) (lf 98965106835508)))) (node (node (node (node (lf 1204359) (lf 1135009369605242938) (lf 1204359) (lf 1204359)) (node (lf 15369412773) (lf 8855419052257054507084) (lf 15369412773) (lf 15369412773)) (node (lf 6107553867) (lf 5903633724897170210836) (lf 6107553867) (lf 6107553867)) (node (lf 7852564533) (lf 999917877283455038) (lf 7852564533) (lf 7852564533))) (node (node (lf 13624369291) (lf 1080990363332509798) (lf 13624369291) (lf 13624369291)) (node (lf 1062946280492531852) (lf 1022401787338113038) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 119311441748167) (lf 7010501420816051503126) (lf 119311441748167) (lf 119311441748167)) (lf 3293449)) (node (node (lf 10268876947) (lf 9371927861033094037534) (lf 10268876947) (lf 10268876947)) (node (lf 12819308723) (lf 140754334285892) (lf 12819308723) (lf 12819308723)) (node (lf 130307766132933) (lf 846773497706709024) (lf 130307766132933) (lf 130307766132933)) (lf 3457359)) (node (node (lf 846764701211852940) (lf 1135006070466002996) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1144019321196232862) (lf 999906878811570188) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 7584194637) (lf 1153025969352065062) (lf 7584194637) (lf 7584194637)) (lf 139647037456389))) (node (node (node (lf 1220741) (lf 1080976069681348684) (lf 1220741) (lf 1220741)) (node (lf 2751782949) (lf 1035947767908483150) (lf 2751782949) (lf 2751782949)) (node (lf 129756131049668) (lf 6789140490831622602772) (lf 129756131049668) (lf 129756131049668)) (node (lf 1007675) (lf 140752388292696) (lf 1007675) (lf 1007675))) (node (node (lf 81604190059559036492267526) (lf 7895990176750040891422) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 131403519221903) (lf 1022405086409916438) (lf 131403519221903) (lf 131403519221903)) (node (lf 1549287205854838808) (lf 855787293360242710) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3277077)) (node (node (lf 1253401) (lf 7896044228741662457902) (lf 1253401) (lf 1253401)) (node (lf 3825639465) (lf 140753059471464) (lf 3825639465) (lf 3825639465)) (node (lf 1071983720075411622) (lf 972880884343177248) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3408225)) (node (node (lf 34636696838159) (lf 918836583800078394) (lf 34636696838159) (lf 34636696838159)) (node (lf 14161600707) (lf 6789077437138304417806) (lf 14161600707) (lf 14161600707)) (node (lf 8523751535) (lf 7231979457584931782704) (lf 8523751535) (lf 8523751535)) (lf 1035914784774340638))) (node (node (node (lf 1106053) (lf 131950455947342) (lf 1106053) (lf 1106053)) (node (lf 15637749925) (lf 8855473100950141190230) (lf 15637749925) (lf 15637749925)) (node (lf 7583932489) (lf 8560117993903508357140) (lf 7583932489) (lf 7583932489)) (lf 2089087)) (node (node (lf 3288473613) (lf 7527109338470707314718) (lf 3288473613) (lf 3288473613)) (node (lf 11879702673) (lf 1022435873407041568) (lf 11879702673) (lf 11879702673)) (node (lf 6241869901) (lf 6493974574551758274586) (lf 6241869901) (lf 6241869901)) (lf 3309863)) (node (node (lf 12416393365) (lf 1080959575597367342) (lf 12416393365) (lf 12416393365)) (node (lf 105015911276715) (lf 675616916093714444) (lf 105015911276715) (lf 105015911276715)) (node (lf 16175145161) (lf 8560181050895361425440) (lf 16175145161) (lf 16175145161)) (lf 3408241)) (node (node (lf 105014032031887) (lf 8855401027962940342330) (lf 105014032031887) (lf 105014032031887)) (node (lf 56630687883331) (lf 846764700405596174) (lf 56630687883331) (lf 56630687883331)) (node (lf 7584161841) (lf 103366441795640) (lf 7584161841) (lf 7584161841)) (lf 981880385338818606))) (node (node (node (lf 1138699) (lf 1026940570868416602) (lf 1138699) (lf 1138699)) (node (lf 12550758563) (lf 9372081021903331885156) (lf 12550758563) (lf 12550758563)) (node (lf 14430134419) (lf 6051252714582900473878) (lf 14430134419) (lf 14430134419)) (lf 17249067249)) (node (node (lf 5570256915) (lf 963857187447881758) (lf 5570256915) (lf 5570256915)) (node (lf 1482805) (lf 140752723509296) (lf 1482805) (lf 1482805)) (node (lf 729121) (lf 140752387784730) (lf 729121) (lf 729121)) (lf 3522875)) (node (node (lf 12550627467) (lf 9372080992216517935150) (lf 12550627467) (lf 12550627467)) (node (lf 4228243487) (lf 6789194529629104635916) (lf 4228243487) (lf 4228243487)) (node (lf 1941731) (lf 1044938478649671716) (lf 1941731) (lf 1941731)) (lf 3441021)) (node (node (lf 270353) (lf 9372026955618059157562) (lf 270353) (lf 270353)) (node (lf 598085) (lf 8560117990604973473806) (lf 598085) (lf 598085)) (node (lf 974947) (lf 107764756742212) (lf 974947) (lf 974947)) (lf 1035926879402246196)))) (node (node (node (node (lf 1335435) (lf 1144016568994218042) (lf 1335435) (lf 1335435)) (node (lf 56628003266595) (lf 8855464088253328293964) (lf 56628003266595) (lf 56628003266595)) (node (lf 14698504387) (lf 6125039689778361270292) (lf 14698504387) (lf 14698504387)) (node (lf 17248887001) (lf 140752388079678) (lf 17248887001) (lf 17248887001))) (node (node (lf 9887797105876965343236) (lf 1144040758115811430) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1433647) (lf 1022425976594284558) (lf 1433647) (lf 1433647)) (node (lf 119311441649815) (lf 7231871356900223533078) (lf 119311441649815) (lf 119311441649815)) (lf 3244301)) (node (node (lf 1253525) (lf 8855473070163815612446) (lf 1253525) (lf 1253525)) (node (lf 12819308695) (lf 140754334302278) (lf 12819308695) (lf 12819308695)) (node (lf 1044961022799544484) (lf 792721501521838112) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3424599)) (node (node (lf 103364428988556) (lf 8486484157588052852788) (lf 103364428988556) (lf 103364428988556)) (node (lf 3825606689) (lf 122055186677772) (lf 3825606689) (lf 3825606689)) (node (lf 16175177957) (lf 846777896827027504) (lf 16175177957) (lf 16175177957)) (lf 810734803271188510))) (node (node (node (lf 122887) (lf 1144026463994478597) (lf 122887) (lf 122887)) (node (lf 3288670245) (lf 1080989262411497550) (lf 3288670245) (lf 3288670245)) (node (lf 1062962225558880396) (lf 8560027921910960783380) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2056379)) (node (node (lf 96217938911371) (lf 9297942726354516951070) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781505959783715651750) (lf 1022405086678351898) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1794139) (lf 140750106050582) (lf 1794139) (lf 1794139)) (lf 3227927)) (node (node (lf 5972893719) (lf 8855274920576303972398) (lf 5972893719) (lf 5972893719)) (node (lf 1515701) (lf 1152999579327774732) (lf 1515701) (lf 1515701)) (node (lf 62129454227497) (lf 140750106132512) (lf 62129454227497) (lf 62129454227497)) (lf 3391845)) (node (node (lf 88521357615255) (lf 8486421110491804434490) (lf 88521357615255) (lf 88521357615255)) (node (lf 11953832472922519257092) (lf 7969669057857863204878) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7449927759) (lf 882802290162434096) (lf 7449927759) (lf 7449927759)) (lf 1144001175697211422))) (node (node (node (lf 1646727) (lf 138547525812302) (lf 1646727) (lf 1646727)) (node (lf 8560118009301034123428) (lf 9372081014206750490710) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12396716463577138528272) (lf 140750106034196) (lf 12396716463577138528272) (lf 12396716463577138528272)) (lf 1720444884832075838)) (node (node (lf 401425) (lf 8412553054010376405022) (lf 401425) (lf 401425)) (node (lf 1080961229026295952) (lf 140752723378208) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 140202699612375) (lf 999887088541499418) (lf 140202699612375) (lf 140202699612375)) (lf 3457327)) (node (node (lf 14564139161) (lf 8855401021365870575662) (lf 14564139161) (lf 14564139161)) (node (lf 9224218816401005428890) (lf 6789122472035066576908) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 893027) (lf 122056528855072) (lf 893027) (lf 893027)) (lf 3359091)) (node (node (lf 122608365592727) (lf 8486484160886587736122) (lf 122608365592727) (lf 122608365592727)) (node (lf 127007083520195) (lf 7969714093854136991758) (lf 127007083520195) (lf 127007083520195)) (node (lf 141303419347177) (lf 7231979461982978293816) (lf 141303419347177) (lf 141303419347177)) (lf 1080959577006932014))) (node (node (node (lf 5033271307) (lf 1080983766396960858) (lf 5033271307) (lf 5033271307)) (node (lf 11879669901) (lf 9372081028500401651824) (lf 11879669901) (lf 11879669901)) (node (lf 14564352149) (lf 846764700942467094) (lf 14564352149) (lf 14564352149)) (lf 3195139)) (node (node (lf 14161191059) (lf 1080950779504345118) (lf 14161191059) (lf 14161191059)) (node (lf 11363716797751741530132) (lf 138001461510206) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1876195) (lf 7010501426313609642016) (lf 1876195) (lf 1876195)) (lf 3473729)) (node (node (lf 102815008776331) (lf 9297996781644673400884) (lf 102815008776331) (lf 102815008776331)) (node (lf 69823216705583) (lf 792710506405560332) (lf 69823216705583) (lf 69823216705583)) (node (lf 1958115) (lf 1153029267752779812) (lf 1958115) (lf 1958115)) (lf 3359103)) (node (node (lf 1335331) (lf 1026932871938031692) (lf 1335331) (lf 1335331)) (node (lf 860233) (lf 140750105985038) (lf 860233) (lf 860233)) (node (lf 811059) (lf 140750777450566) (lf 811059) (lf 811059)) (lf 918836587491065914))))) (node (node (node (node (node (lf 548875) (lf 1026922978548154426) (lf 548875) (lf 548875)) (node (lf 8338730055520019054755) (lf 8043744298613848326220) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564270277) (lf 1153030365788028942) (lf 14564270277) (lf 14564270277)) (node (lf 2056371) (lf 17181409372) (lf 2056371) (lf 2056371))) (node (node (lf 10403029131) (lf 1144034160575987719) (lf 10403029131) (lf 10403029131)) (node (lf 12685025421) (lf 1022424876948422668) (lf 12685025421) (lf 12685025421)) (node (lf 118761350267028) (lf 720658409925640214) (lf 118761350267028) (lf 118761350267028)) (lf 3514795)) (node (node (lf 14161240211) (lf 8855401012569777553438) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447589) (lf 1022424880303865918) (lf 103916265447589) (lf 103916265447589)) (node (lf 57731139018789) (lf 6789149504627947126816) (lf 57731139018789) (lf 57731139018789)) (lf 3227973)) (node (node (lf 10403094669) (lf 8412634130898297126964) (lf 10403094669) (lf 10403094669)) (node (lf 17114325179) (lf 8560117989505461846028) (lf 17114325179) (lf 17114325179)) (node (lf 1859755) (lf 1153018272770555942) (lf 1859755) (lf 1859755)) (lf 3506559))) (node (node (node (lf 7158066364012550996100) (lf 963882476215304197) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15503532199) (lf 9298239989218691383372) (lf 15503532199) (lf 15503532199)) (node (lf 51132458688581) (lf 7231844334202947633172) (lf 51132458688581) (lf 51132458688581)) (node (lf 17181769912) (lf 140750642446404) (lf 17181769912) (lf 17181769912))) (node (node (lf 13758472331) (lf 1144046255808168048) (lf 13758472331) (lf 13758472331)) (node (lf 91277957943850287122169894) (lf 1022405086275698708) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 999917878962176150) (lf 7231916392896497319958) (lf 999917878962176150) (lf 999917878962176150)) (lf 3244303)) (node (node (lf 10256524826167014998022) (lf 6862999539014284247086) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12819161239) (lf 16846143580) (lf 12819161239) (lf 12819161239)) (node (lf 108203214782563847118798886) (lf 7231952427191074488352) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391835)) (node (node (lf 34636831121435) (lf 9298185932829023305780) (lf 34636831121435) (lf 34636831121435)) (node (lf 1597507) (lf 6051198666989325418510) (lf 1597507) (lf 1597507)) (node (lf 15906676941) (lf 855787295105073200) (lf 15906676941) (lf 15906676941)) (lf 86866653331461))) (node (node (node (lf 1237127) (lf 119852807864325) (lf 1237127) (lf 1237127)) (node (lf 7046897705) (lf 1135039055815114830) (lf 7046897705) (lf 7046897705)) (node (lf 5302231113) (lf 7231916391796985692180) (lf 5302231113) (lf 5302231113)) (lf 1711436586065756252)) (node (node (lf 783713206178758790) (lf 7896017198347805163550) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1450033) (lf 1022413883174158368) (lf 1450033) (lf 1450033)) (node (lf 12765696388194831515674) (lf 891795195766030358) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3277083)) (node (node (lf 5972959257) (lf 8043699246124900122670) (lf 5972959257) (lf 5972959257)) (node (lf 11585104751532957909034) (lf 666609716838957068) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16175145191) (lf 999903581618815008) (lf 16175145191) (lf 16175145191)) (lf 3457383)) (node (node (lf 105014166282391) (lf 1026922976333381690) (lf 105014166282391) (lf 105014166282391)) (node (lf 13758931139) (lf 7010456380421731205134) (lf 13758931139) (lf 13758931139)) (node (lf 16175194343) (lf 1153040263674527792) (lf 16175194343) (lf 16175194343)) (lf 918829990421299246))) (node (node (node (lf 1253521) (lf 1035945571099918422) (lf 1253521) (lf 1253521)) (node (lf 1433771) (lf 9298194960918998990938) (lf 1433771) (lf 1433771)) (node (lf 6107586579) (lf 140752387735572) (lf 6107586579) (lf 6107586579)) (lf 140203773386943)) (node (node (lf 11879456909) (lf 918821190637289502) (lf 11879456909) (lf 11879456909)) (node (lf 12148170915) (lf 124805576359972) (lf 12148170915) (lf 12148170915)) (node (lf 122610177982622) (lf 855787293628678170) (lf 122610177982622) (lf 122610177982622)) (lf 3277113)) (node (node (lf 10404368998033136959498) (lf 9371927869829187059758) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 16980091067) (lf 8560009903114404757516) (lf 16980091067) (lf 16980091067)) (node (lf 909387) (lf 6789194542823244169252) (lf 909387) (lf 909387)) (lf 3252619)) (node (node (lf 8191210140627843104910) (lf 8855464078357723643962) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1035945575462789254) (lf 6789140487533087719438) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1153054011731837104) (lf 1044936275599786040) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 837768495663366196)))) (node (node (node (node (lf 1335429) (lf 1080966172666970117) (lf 1335429) (lf 1335429)) (node (lf 12148056227) (lf 9298122895628379537484) (lf 12148056227) (lf 12148056227)) (node (lf 1663051) (lf 140747018567694) (lf 1663051) (lf 1663051)) (node (lf 137454121795762) (lf 891817185998585918) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 11476787339) (lf 1135032459349426276) (lf 11476787339) (lf 11476787339)) (node (lf 15906349197) (lf 140754333827084) (lf 15906349197) (lf 15906349197)) (node (lf 48934106488855) (lf 6493992586751244533782) (lf 48934106488855) (lf 48934106488855)) (lf 3211529)) (node (node (lf 1243006692703223812) (lf 8486484145493424947230) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 846777897163571348) (lf 124809469526084) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 107598678076773038304280612) (lf 8560036935707285307424) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3342663)) (node (node (lf 12684894357) (lf 981883680853704756) (lf 12684894357) (lf 12684894357)) (node (lf 17114325167) (lf 855760901188861964) (lf 17114325167) (lf 17114325167)) (node (lf 1941613) (lf 855787294433984550) (lf 1941613) (lf 1941613)) (lf 9060335621))) (node (node (node (lf 303109) (lf 1026932874152804428) (lf 303109) (lf 303109)) (node (lf 15503581351) (lf 1080981565829988430) (lf 15503581351) (lf 15503581351)) (node (lf 51132458639373) (lf 8560009907512451268628) (lf 51132458639373) (lf 51132458639373)) (node (lf 1024123) (lf 140752388145222) (lf 1024123) (lf 1024123))) (node (node (lf 1171471) (lf 6862972508620426952734) (lf 1171471) (lf 1171471)) (node (lf 97318524510351) (lf 124804502618132) (lf 97318524510351) (lf 97318524510351)) (node (lf 1777753) (lf 846777895082197014) (lf 1777753) (lf 1777753)) (lf 3178773)) (node (node (lf 14429642899) (lf 9297969756748374245422) (lf 14429642899) (lf 14429642899)) (node (lf 104465954029718) (lf 17181925468) (lf 104465954029718) (lf 104465954029718)) (node (lf 1071984270166999238) (lf 855787294031331360) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3539291)) (node (node (lf 17044242358287) (lf 9298239976024551850036) (lf 17044242358287) (lf 17044242358287)) (node (lf 13356277955) (lf 5682272792713718054926) (lf 13356277955) (lf 13356277955)) (node (lf 1941709) (lf 122058408591408) (lf 1941709) (lf 1941709)) (lf 981871589111578654))) (node (node (node (lf 335889) (lf 125353386082382) (lf 335889) (lf 335889)) (node (lf 15637749927) (lf 9298140915524447191126) (lf 15637749927) (lf 15637749927)) (node (lf 7583948873) (lf 1153018271562596372) (lf 7583948873) (lf 7583948873)) (lf 1153060609606910140)) (node (node (lf 3288473615) (lf 8855247890182446678046) (lf 3288473615) (lf 3288473615)) (node (lf 7583703057) (lf 1130507970812559392) (lf 7583703057) (lf 7583703057)) (node (lf 1126021967331868826) (lf 140747555438614) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3195173)) (node (node (lf 12416393367) (lf 963865983540903982) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124557991190806554) (lf 6493929530858903093260) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16175145189) (lf 8560172043696106668064) (lf 16175145189) (lf 16175145189)) (lf 3457387)) (node (node (lf 122608365609119) (lf 1144016568389845050) (lf 122608365609119) (lf 122608365609119)) (node (lf 15369609413) (lf 6125039686479826386958) (lf 15369609413) (lf 15369609413)) (node (lf 16040911023) (lf 1153049059767681072) (lf 16040911023) (lf 16040911023)) (lf 963865986695086126))) (node (node (node (lf 1646745) (lf 1135024762902249558) (lf 1646745) (lf 1646745)) (node (lf 11745452195) (lf 9372081016405773746266) (lf 11745452195) (lf 11745452195)) (node (lf 1728659) (lf 7231817313704694988822) (lf 1728659) (lf 1728659)) (lf 1148555359906676926)) (node (node (lf 1543675923) (lf 8855355976573503766558) (lf 1543675923) (lf 1543675923)) (node (lf 1466515) (lf 124805710577702) (lf 1466515) (lf 1466515)) (node (lf 761945) (lf 882790195534528538) (lf 761945) (lf 761945)) (lf 3440955)) (node (node (lf 14698143899) (lf 9298194936729743179822) (lf 14698143899) (lf 14698143899)) (node (lf 4228341807) (lf 7231862344203410636812) (lf 4228341807) (lf 4228341807)) (node (lf 614443) (lf 828752497564123172) (lf 614443) (lf 614443)) (lf 3375485)) (node (node (lf 2214846489) (lf 9298194943326812946490) (lf 2214846489) (lf 2214846489)) (node (lf 598087) (lf 7305658328797149446158) (lf 598087) (lf 598087)) (node (lf 958563) (lf 122058542907454) (lf 958563) (lf 958563)) (lf 963869285364187188)))) (node (node (node (node (lf 1335431) (lf 1135009369000722439) (lf 1335431) (lf 1335431)) (node (lf 8412526037914533249156) (lf 9298140910026889052236) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13758980291) (lf 6789077440436839301140) (lf 13758980291) (lf 13758980291)) (node (lf 8523800679) (lf 1153040264614051902) (lf 8523800679) (lf 8523800679))) (node (node (lf 7453250302387237781643) (lf 1080990363466727526) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1062952877965000844) (lf 1022405085873045518) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 119311441748119) (lf 738672808435154966) (lf 119311441748119) (lf 119311441748119)) (lf 3326217)) (node (node (lf 1220755) (lf 8855464062964560855070) (lf 1220755) (lf 1220755)) (node (lf 12416606375) (lf 124807858061382) (lf 12416606375) (lf 12416606375)) (node (lf 128108474179749) (lf 7010555469509138186272) (lf 128108474179749) (lf 128108474179749)) (lf 3178833)) (node (node (lf 87971266199692) (lf 1144013269854961716) (lf 87971266199692) (lf 87971266199692)) (node (lf 4228325425) (lf 1153029266142167052) (lf 4228325425) (lf 4228325425)) (node (lf 8389501029) (lf 891803991859052582) (lf 8389501029) (lf 8389501029)) (lf 783713205506916382))) (node (node (node (lf 1351813) (lf 1080976069815566412) (lf 1351813) (lf 1351813)) (node (lf 3288670247) (lf 1080983764853276750) (lf 3288670247) (lf 3288670247)) (node (lf 112713499443340) (lf 7010501419716539875348) (lf 112713499443340) (lf 112713499443340)) (node (lf 2072827) (lf 17181687900) (lf 2072827) (lf 2072827))) (node (node (lf 81605370651179753903570950) (lf 8043564129339985739806) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 105015105904807) (lf 1022424877619511318) (lf 105015105904807) (lf 105015105904807)) (node (lf 1777879) (lf 882808891124514838) (lf 1777879) (lf 1777879)) (lf 3293461)) (node (node (lf 1677910037) (lf 8043618181331607306286) (lf 1677910037) (lf 1677910037)) (node (lf 3825639449) (lf 5460875833932270125068) (lf 3825639449) (lf 3825639449)) (node (lf 1908841) (lf 103364831182880) (lf 1908841) (lf 1908841)) (lf 3490145)) (node (node (lf 10551816850933027127318) (lf 7896125300132025040954) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 14161633475) (lf 846759202847375374) (lf 14161633475) (lf 14161633475)) (node (lf 7584211023) (lf 855780692398161968) (lf 7584211023) (lf 7584211023)) (lf 1080950781048127518))) (node (node (node (lf 1187975) (lf 138546787237893) (lf 1187975) (lf 1187975)) (node (lf 12416589993) (lf 9298194958719975735382) (lf 12416589993) (lf 12416589993)) (node (lf 925773) (lf 855787293226024980) (lf 925773) (lf 925773)) (lf 1720444884832141422)) (node (node (lf 139277) (lf 837756397344473118) (lf 139277) (lf 139277)) (node (lf 16174686383) (lf 124805307924512) (lf 16174686383) (lf 16174686383)) (node (lf 8389369947) (lf 846764701210902554) (lf 8389369947) (lf 8389369947)) (lf 3359023)) (node (node (lf 14563877013) (lf 1135002771931119662) (lf 14563877013) (lf 14563877013)) (node (lf 105015911276699) (lf 6051252709085342334988) (lf 105015911276699) (lf 105015911276699)) (node (lf 16175145129) (lf 1153030366995988512) (lf 16175145129) (lf 16175145129)) (lf 3441009)) (node (node (lf 122606218076303) (lf 9298122885732774887482) (lf 122606218076303) (lf 122606218076303)) (node (lf 56630687948871) (lf 7010483402019495477262) (lf 56630687948871) (lf 56630687948871)) (node (lf 13577312605488510992432) (lf 122058408656952) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 1026916381478387758))) (node (node (node (lf 1006739467) (lf 1080983764853276677) (lf 1006739467) (lf 1006739467)) (node (lf 12550758539) (lf 9298240003512342544486) (lf 12550758539) (lf 12550758539)) (node (lf 14698569923) (lf 6125039690877872898070) (lf 14698569923) (lf 14698569923)) (lf 17249050865)) (node (node (lf 10134659219) (lf 981871586225799198) (lf 10134659219) (lf 10134659219)) (node (lf 29140480991253) (lf 140754334122032) (lf 29140480991253) (lf 29140480991253)) (node (lf 193520221224992) (lf 6493992592248802672672) (lf 193520221224992) (lf 193520221224992)) (lf 3350935)) (node (node (lf 14698111115) (lf 8412553066105004310580) (lf 14698111115) (lf 14698111115)) (node (lf 8523341871) (lf 846773496364531724) (lf 8523341871) (lf 8523341871)) (node (lf 2056429) (lf 7231979450987862016036) (lf 2056429) (lf 2056429)) (lf 3473789)) (node (node (lf 10805829785) (lf 9372080998813587701818) (lf 10805829785) (lf 10805829785)) (node (lf 5973286981) (lf 1153022669206519822) (lf 5973286981) (lf 5973286981)) (node (lf 974931) (lf 1044942878306795588) (lf 974931) (lf 974931)) (lf 1080962875541815348)))) (node (node (node (node (lf 1597579) (lf 112155421147141) (lf 1597579) (lf 1597579)) (node (lf 10846892702916925472774) (lf 9298185946023162839116) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14698504331) (lf 6493974571253223391252) (lf 14698504331) (lf 14698504331)) (node (lf 17248886969) (lf 1153049060707205182) (lf 17248886969) (lf 17248886969))) (node (node (lf 1207006482449645572) (lf 1144040758250029158) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 34637904994343) (lf 124804099964942) (lf 34637904994343) (lf 34637904994343)) (node (lf 122609976631447) (lf 7305658333195195957270) (lf 122609976631447) (lf 122609976631447)) (lf 3260685)) (node (node (lf 1482901) (lf 9298194927933650157598) (lf 1482901) (lf 1482901)) (node (lf 12416508055) (lf 124809066020952) (lf 12416508055) (lf 12416508055)) (node (lf 1062975421309026468) (lf 999895885037305888) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3473751)) (node (node (lf 103364831641740) (lf 8855419039062914973748) (lf 103364831641740) (lf 103364831641740)) (node (lf 1441185969377509408) (lf 140746884349964) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 16980517101) (lf 7231952435987167510576) (lf 16980517101) (lf 16980517101)) (lf 810734797835190279))) (node (node (node (lf 188423) (lf 1144026464464650316) (lf 188423) (lf 188423)) (node (lf 3825541157) (lf 1135032458745249870) (lf 3825541157) (lf 3825541157)) (node (lf 129756131000460) (lf 1153011674492731412) (lf 129756131000460) (lf 129756131000460)) (lf 2072701)) (node (node (lf 6420178585566483398790) (lf 9371729702649489375262) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781442908838841073806) (lf 1022424877887946778) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12765696388745191374922) (lf 855766398747000854) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3277079)) (node (node (lf 2214797333) (lf 9297996778346138517550) (lf 2214797333) (lf 2214797333)) (node (lf 1515689) (lf 5903624713299868942348) (lf 1515689) (lf 1515689)) (node (lf 13282160193960348811304) (lf 7231979448788838760480) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3424613)) (node (node (lf 88521357615247) (lf 8855355991966666555450) (lf 88521357615247) (lf 88521357615247)) (node (lf 97926681079912863791333380) (lf 675618015605342222) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927727) (lf 8560172052492199690288) (lf 7449927727) (lf 7449927727)) (lf 1144001175831429150))) (node (node (node (lf 1187973) (lf 139646903238734) (lf 1187973) (lf 1187973)) (node (lf 1400875) (lf 8855464095949909688410) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 7231979442191768993812) (lf 1728595) (lf 1728595)) (lf 14093884496544902529086)) (node (node (lf 9731956877) (lf 8486340030305348829214) (lf 9731956877) (lf 9731956877)) (node (lf 1466419) (lf 140754333990944) (lf 1466419) (lf 1466419)) (node (lf 122610245099679) (lf 1153009475872096282) (lf 122610245099679) (lf 122610245099679)) (lf 3244337)) (node (node (lf 1269787) (lf 9298122879135705120814) (lf 1269787) (lf 1269787)) (node (lf 9224227823600260169882) (lf 846764700271378444) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1007725) (lf 1044923081460252704) (lf 1007725) (lf 1007725)) (lf 3391859)) (node (node (lf 122608365592719) (lf 8855419042361449857082) (lf 122608365592719) (lf 122608365592719)) (node (lf 127008023044291) (lf 720654011879129102) (lf 127008023044291) (lf 127008023044291)) (node (lf 141303419314353) (lf 855785090444673080) (lf 141303419314353) (lf 141303419314353)) (lf 1135002772535476270))) (node (node (node (lf 1812062219) (lf 1135026961791287386) (lf 1812062219) (lf 1812062219)) (node (lf 12684976293) (lf 1022399588180606988) (lf 12684976293) (lf 12684976293)) (node (lf 14161584277) (lf 7010483406417541988374) (lf 14161584277) (lf 14161584277)) (lf 3227907)) (node (node (lf 10403111059) (lf 1134993975838097438) (lf 10403111059) (lf 10403111059)) (node (lf 11363716796102272647188) (lf 124807724630084) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1892579) (lf 7231862355198526914592) (lf 1892579) (lf 1892579)) (lf 3522881)) (node (node (lf 8043618172539877081226) (lf 9371783757939645825076) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 69823216705567) (lf 8560081960708442816524) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056431) (lf 1044925280483508260) (lf 2056431) (lf 2056431)) (lf 3383707)) (node (node (lf 2617548835) (lf 1035940071326990412) (lf 2617548835) (lf 2617548835)) (node (lf 7047159881) (lf 855762000700489742) (lf 7047159881) (lf 7047159881)) (node (lf 679987) (lf 118759873019992) (lf 679987) (lf 679987)) (lf 918836587625283642))))))
set_option maxRecDepth 524288 in
private def p25038 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xddc3eb48939122224c0394f478c0615fc2a785e30506146a7a2ce4907413d0e0ae80729e830b5c2e582c09e6f0d2c79b84c69e7f3c6c269858d08f211dc1368269004d3cf61da83af09053cee0b68e5186ca394279cc2f305e23b6a777c6390ba23bba79bc6f50e021cba79ac6390b9a19aa326c6370c9938a607481fa8e3b1da438e4d819c52141c6c04f338e021bd23a3c75b0e8d3ace2b88eb30de13cc63be86eb0cb318c432c85f9068d3cbe318861906e61962796ca710edd3cae2eb82c705793ca62bb8573072219ba793c461097d3c9631a816109853c8e3b987349d7313ec75c4f218c2e16ec32b4f1f845e0afa78ec0e301813c6e2c2860909a53c6616383a49e2f0f5c2924f15878e009a76ec5390bad391620480729c8310647204e3f8c7a38fc1ae8e4505e20bcc76e46c18ed61b02750cea100a538fe31e858b04ea09dc71f46e98e621ba2789c5a10bc13c462da86569e1f1d3c2b84f0d8b9219a2785c46b09993c2631786190cb51a1634287709c9b18f47264ecd8c66104c2cd8ecc8d171a2c3b786449e0f09c42c64f058c7a0e242e8866e9e0316bc7804f0384d60d94780c0ad052d1c963bf87248cbb18c432e4e658b82197239bc62f0efa1e0434586850ede1c9c73246878d0e1cda77fc469094d3bf613b817d1dad3bee0b68ed7870a18f476b4ef988da11bc0134ef79d4e1b5a77ac1310661190e31886431de73b04778c6310c2e16ec32c452989f614a2777c3890cd53bb61c7866a9dd713fc28182308e9b1a2c3a685709dd315c43b7877f0e991cb6343872c9dcf166c26c8ee58c623b843218ee38ede1a2c392877d1ce53b8620a85c10c6217b42f88657148212fa76fc7730e4d3b7620f841d004d3b6e20d8417004d290652087269db33afc3c14ed785d60d7a76ac5010a06009a769c6190cad3b4672387529d9f11a42544ecd8f021a14393877d0d161dbc26c86430be212fa765c5b51d9318c432c4eab85d618f41c282711d553b1e1c28ec584d60bac31e8eaa9d1b13f42d48e8c9d8702b414a4ec19d4e1df275fc7690e893af613082a69d770d941ac4eb987ae14a275bc2991d6b039c16e4eb38eb61d3a758c0ad0531195e31886569d5f064c2424ead84c20b2c1534eab82da0d7a754c7251d4f1dfc3b74ea58eb61b72751c0530dce3a863a886929d3f0bbc307810306553a761d783e29d3700dc1248201042d03f623884ce81f703f407d860e9d330b941ac4e9785c60caa74ace951a26091c6904e95848609146954155806a05540394e9389fe14b42c64e8f80963a3a748c3fd07ea353a747c3b307c138ee71d83e7080210d2746c63d04d61632126c049049a01ca745c1870316308a744c2670b5e3a1e20c858c9d0b012c2028072985b30c43328c2c8d9f1db43674e8382b207ea740c0e501d22dd273fc6ed0ee61b2273ec62f0dd61bcc34586870ede1cb4732c4c1098617c42b0864a9caf0dec05981b89bd71574325876f0d161bac3ae83470ada18022aec55d0ac629e630083470ec21da43774a718efe1baa520c6850f01288e6f5842b171126ae318837d0b86098432e8e6106950d561aa891d14f239ec53b89ab0ede1a2c392877d1446299426b8e731481288e31d8e64935739ec53b8a790c6239f44d58e570c2229c427e85a9042a147c1e78a230b36136c3244e7d8c26395a329c6370ca539ee2d68e678c6e0dac3294e6582de18c473384cf08e2399273cc4fd0a3139de35e87670d4d39d631d841909a539ce31885c1082a195c2fb84be9ccf18c426f8e6594aa290430c85c10cad0d5653c8e6706aa25b453b46898d121bfa721ce470e6525b631b85ad0ca50d56318835513da0dfc4b6868b0ede390c3c086850dda395c2f986131356397472c815f09b6047c0ce80ad144539663248563068d395e32384d71cca2992721c6311c8525b61bf86310efa390a1aac6311cb239ac1aa876f0d161df432e85c3070625b21aace6b0c620d5472b4e71842a39b627e83cf0a3d395e3188e6f1cae057c73685ed0be2196c3c081790d0a299439384c09cdf18f4135835c9cdb18c40af8e570c86156c2b0865d0f0205e43428a650e4e130a1aac2e506ae0d544d586130c8e18f426b84db14ca288c20c8e449cd709ac734c63d05d60d6272bc4d71cad396631e8e589ccf29e41bc8a791cce18dc31d863d14ee29944f681611cb9399e53c86311cce27b4734868b0ede0d9c53b8e6b09ae136c5328a23083205e47204e6b8c8e184c1b089aa9cd31df43928a791cce27b4318865b0cba0bac2fb85670b8625b4138838306be057c2638e569ccf18c41b58a771cba05845328e670ede1a2c375877d0cb619742fc8569068d399e3188e650c260da44d54e658c8e191426d858f0b2e288c53880ad079e106421e4e638c62398a72ec6311cba1a2c3b78e550dda1a143c08e638cb619742f6855b0c8939561a485f31ca939863c08e5f8ee61bb272ec6310dd61df41a485f90cb5396e17083469cb30db41c0896d05d609c41ac4e5782f2299272ac34b0ac61912729c6310e4a1c9c34586850ede1e04321855b0cad3946135835a9c9f18f40af8e4d84d60d94175835c9c9718cc0b0834a9c931be4723c77f0ef93916269860d06b9390e32e85c11481390623584d29c7f134c23b8479004d38f627f85cf045e14d271dc3b307d1) (q (ReplayFast.packedGroup 6 0x1dec34483a08db7206c44e87e304c20b841a38f4d0de208643ad885f0dba171415345998c5e3bcc3224439806600e42b8840f10be10e42cc4495892a183a2ccc411107d15c640d87e304c20b841a385bf1d650bde28582f70efa151c44c80390a32223c30387df1eda3dec3fc87df0b7e16142c38537006600dc01c8299087220e47b785990c2a13e431a826105c20d1c37586f10efe1d6c39d874f0a1a10942b842f78a160bda1cfc2e105f50bde17b80390a32223c3be85370fbe13e43038f6d1ef61fe430a85db102a18d413082e1068e1bac3bf873b0a1e16641cf88388a13162c21e439f807200cc21f42f79ef600e428c888f0ff2181c3ef8f6d0efa151c44c85bf09f200d401980370bb6205431a826105c20d1c378875b0e9e0bdc14a858b087a20e42cc85710826286c43f42f78c0e1f7c7b688150c6a09843fc82e1068e1bc43ad874f0dd61dfc37c80390a32223c30a877d0a8e22642df806300aa003c11882f703da14dc27c8033058e0e7c1998c5f0a121b6a2edc033006e20c217bc2f70a1700cc01b82d704ce0a5217bc2f707ef3dec3fc42f78072146444787df05ee18543038f6d006e0fdc2858d6b073a3412285c033006e0a547be826b0dd620543bf82e10dc60bea1fbc0390a32223c30a86070fbe3db417b806300aa1df42a3800f0462226401982c707ee3dc47c185da87ef18543ef85bf09f21e4c01a8033005200dc3a28ef50c46142c37f8a791aca30dc67e8b6d1af2086c09f80d307ee10ac7bb46ff80be002c02a80370f7202fc0f88bcc8a171f7c02f800b00aa00dc01c8d7717d229e405f42f785ee00e428c888f1bba142c2848033006e176c7af465f8b06179a2edc6070fbe3db43be8547113216fc0318055001e08c401c8519111e13e401985db0cbe3bd416f82eb102a18d413083470de21d6c3a786db8ae2103c21c84251071197e7bd87f9113213e437f866b11521f7c36d88990c2e18c43ef85bf0cbe16342078f3b102a09841708eb3068d1bfe7bd87f90fbe13e453c86db8f7202cc42c42f7806600dc7af80390a32223c6ee850b0c0e1f7c7b6877d0a8e22642df806300aa003c11884f9058e176c3a28ef50db6352c3ef85bf1ef61fe43a2860f08be017c01a800b00aa29e47a580bf11522e9454c86171ee60bdc37f86010e021d9277acf7b0ff218a47c083288e8b0b7c17588150c6a09841a382ab1d4a1bc236dcf7b0ff21f7c44c853709f2188c0f887b914f219ac45486310e8a183418c82eb1eae205443682610db51d1633588a900c6015400782310fbe226477a886d1eea1b6e30b85bf05561b6c3b487451e2e216253cc31514f2117c3074ddd8c0e1f7c7b6806300aa1df42a3800f0462226401c8519111e1f7c7bd8ddd0c2a1fe26eec5371efe317e7bd87f9006a00e43148f8518be0be46ee4f858ff213e401980391f020b7c17588150c6a09841a386eb0efe1cec2868f838b3210fc41c4f8180c2003402a860f065a117c24b8a7902653dfe01a80390c46122a53cc38514f2098440a4a79870a0e4440a88a90c6a0b8430b8a789ef700d401b8f7a9ebf3d7c2f34f7b85c63dea36bc77f0dad3df601a8033006e0a5412f826b102a18d41a382df05c21fe47bdc33d06213de62838b349ec33d840294f7780a63d840504f75806600dc12f82611ede0a627b9c2f9073d3dc601b80391af93dbe1b28814906309ac4184f6d86da0ddc4548f6b8b9219aa7b4c033006e178c7afc583052918b67868f3509320c6c3164f4d8b8e14c23bec6070efa22a42e486270bc619ac16383910f7207c47a5c36d06660e1c1c7833d102a1f7c3fc863504c20b841cf8347165f29c437c477d8efa2162547c0350072122250dc46b09111df63be85cb0bc11df63ef86310c4e0ccc1bb8e650efa1dfc37c85eb058e0e8228cc4fd0a31197e318825f04d620541be865f05c21e0472f83468a33153c28c483186ca0a623fec033007210f2303c6070ffa00cc01c858908722a3c41c47fd8c0e00cc01c8f4b0a8e286c2c485970c2210e401980390c721ff4547883e8ffb00cc01c863b0c7a2a3c41887fd10560dcc26b8642963b12dc2524b158eb61d02547cb1508562a3a292c5bb0a491a463b3869100a51c6e38d80528c0f3d347a585570afe179c3038b2f16393d3e7af850e96471cfc3b48774963b2c7456fcadf09ea2c8a58ecf5102b218a235cc76b0d712aee3a3872a82b305647a74607808a012c303862315762c747b4475f8ee61d7c3004b1d963a110c5524f698c0a011c02584a9108a2c8c2478b1c9577011c55d4f6789ae3b927b2c48f10891a4e34980528d631db43584f6380a6026c7b0c69b0d1d3d7e39f87690eea1912303c049008e181c1964f5d81de04a24bac37312e93d6e023804906613d6630a87618ed21d8430046a38ed61a8a7abc6170b7612a41e9865f1db214924bac36f12e91a6e3b6869a965f188c5974f5583ba0cb27a9c13106593d460ad8f4f81d201ca7a6c57f0aaa17827a3c0a9052d286e5828a1b165f18a431d8639165d3d1625d8628965f12dc2728b329437286c5974eaf8c0a1212349c693021e1d4435a4b2f8afe179a50dcf4b0c4618147578f471e960b1c2a383330b122a3c21d8a1a8e371a443b3871a9437286c2168b2e943718e431e8a1b137628841b98f451de13d2e2bf85e09e93) (ReplayFast.packedGroup 6 0x1ce4365473f8eb63c3a398c75b0eb11b963b486e48e171da439f46f78dee1c2a387c6f70e1d1c16398874a8dc31cc437046d58e621b52368c7310da119f63b6867c8e031db438246c38eda1b0a33dc76b0cf51b4e3b586d28c031d9430046978ec6180234ac75d0c01014e34b80528d1f1a54029468d8d1e014a340c68d00a5002634080088d071a0c004467f8cfe002233ec67d00111bd637a87010f123b2262fc37f02c20d242ff8631069615bc2fc85691d921c9e3c087730e4e131a61fc6311cc90d1e31a8346869f18d41a743498c6a0d221a6c6350699192e317864a8c9318bc32444c38c66130a263c633098d12fe31984be898318cc26044c58c661312287c4f90a1d144627c85108a2713e428947d9808a1f6261bc6391ed530b60228f1c97d313fc7a64b738b5e3c0a303c6370c0d2db631e8e509613099c7a04b078c723c32571c04b1d392ac62e08ed281fb18ec07e4a998c7a3a62118c04904610f9602583e487d3012c1f443e380960f8a1f0c04b07c10f9e02583e68cdb18e4336466b8c7219aa334c6390cd119be31c866e89a318ec26844cf8c76133a1afc63d06bd133631d84cc89a718ec2694a798c763c2a328c6370ca1081e2818206877314041dc40c3808a030a063c045018d14d627f85348267011c09940c5808a031205fc045017d030602280c08a3713f428d451d89fa1472299c4ff0a6514c627f85308a5f13fc2974217806e085a1e8c03907a10d6631e835886b718f41ad435d8c7a0d7228fc4fd0a3d193e31b864e8f8318bc3e04a578c7639023a2c0370e8914662ce85188a17168c285489d8c763c6a448c0491dd519ee33d8008812302442c6410d80a60434358868e91170f9428083b50c1d21fe3078109100d206e2c3827704ea183c239c47308ea009a403c5870b0a025c76a47e79eaa0ca23f1cd3d1bb60e746d945278b76149a3ecc091018110e627f822f08711f06319863114dd1e7630b861914ad1d261a087488f2f12dc314479384d60d943bec183052d12ae25b84aa8ee305440a786288e9f11ac3074749867e01ca3a2c05b002e085a376cd4108862f5a375c4b90c491a2e317868a8c8b3c8c3b8462d8c5e29e224bc4970c51109e308859705ef18bc322402989fe10e2007c50b05ee00e428c860700521bac21384ff00c2017c7bd87f30f821f9c31685970c220dbc3fd8f6b072207ec007442785ee184c375802909fe00e428c806100be181c21387d70fb2165c43f87e31ed60e443cb81fb03e22b72213c2f70dd600a427f80390a3200dc30386ed1ed61d1444e881b06de2b8c58388910a0e109a3a2c37716111bb60148587006e00cc37582f7052a0b1c309862f0072146401a836d15622ba417c83a10df61dcc3b886ed0c8a15c42cb88068dd700a41b2858700ab00cc01b829880530bdc01c85190c0e00a402a85db1ef618b6418862f0fe61f043f385970c222a6202ac0390a323dec3f987fb0b2e18447b5836d072201543a2800e80ab172402a801100ca151c298852f0c5a0f82007c00b00be015405f879d0f8218bc0078063046207c43228be50ee21dcc37d8d1105420e9236ece490745191e31786468ae3098472d44398a8e3d32014c2f70c5e00e428c80290ae2176c21c87d7100e20c436e443983da0bdc2cb86130c5e00cc01b883110fe19143b787710efe1dcc37586fb074a0b1c14a843904be396c40545718c0e00a43a280390a32224430380290ae21d16030805f1e1a3dac0e781fa8e8309ec2c6457185ee176c2cb86130c5e1f8c40d826105c20dbc3be402985ee18bc01c85190c0e00a43eb857111220ddc36e86e38bb6201a36ec5c30072146413082e1068e1bc437a875b0e021b743c48ef11116151c7a684390db7086416382a68ae318bc01a80371ed60bec1b68391100e1ec413082e1068e1bac3bf86f903e230b41d182f91a0910e62a385c70bc50bee1c38f6a80530bdc21c85db05f620c42cb84f90c2618bc01a8033005200dc01c85d310fe34146be8c3f16e6191409f80d30eee1dc43ad87730e821bec287853707f23da416383a1066a14fc3a4874b0ece1cc434e86950136000402942fb8c0e0bdc21c85db0ae23dac3f1881b06de0bea2b8c36d0c0e0bdc21c85db05f63c341c8859709f2184c31785710a6e3d3a2b8c5710b9200d40198f6904f61d3a17dc59709f2184c31787e31036098417083470dd61dfc39d86e30a1e0bec29b83330c4d10e617b86070e8a3dac2cb86130c5e10e43c986db0a8e22743ec880b06ee2a662e1826114f319147538f308db718bc01c86db106229e236dcf69058e3dac3f1881b06de1b6a53cce1f0a0e383238ac75b0e2910e67b585970c261e4c21c887f8b3220c61bb83730f8510e62cb84f90c5e1f8c40d836f08711e4e175826b1d751d1617b85970c2618bc1b687450a8e20c43ec85db0f26202a418c7450a6e0db417b85970c26181c2cc85db084e3c342e483910ae220c413d85e69063172401a80330e9f16340cb800d0016132c0bf4571806a00cc0cf44278b2e13e4309862f006600e440d85710fc609841708347081e1bac3bf873b0ede14343258427087a20fa3a2c2f70e9e141c7b482c706da165c01a86130c5e1d14634479384c20b843bec3470d171a2c375474f9ed20b1c1b68597006a00e4309862f18c61d1632282f90dff))) (q (ReplayFast.packedGroup 6 0x33f282cc4dd0cdd415e23884a49fdf0eec286467384d209b47f7464f8ce6193a82acec90ad20d1a34bc73f0d2d414e20483d0a0a3135c67e904f8e5a1de4324504d82c23a2a825cb2f0741412631c904785c6183a822c3cf0a3139c62d78e70a087106420e83d0a0830f1c1dc503f842a16a4149503d8e721d5281dc0ad033940e629c850ca06f0cf474b4e7588e239d27bec5a91ef940d6191860ea0670e4409950318aae003c039502f835e3fa2816c623063e14c2387c1030202183a356c70f0d5940ae2e782bca05302fc340502782a21274099411181de044221fc5350ab110de21f8579086d4096178827506b9408e2d4851a8da7000404e40bf8d721b4c093821f03420a7405f502181a600ac01f80ef0d25407e2bd858b087540762e6866ea0371a3c37082d0a0330ef4350c6f70d41405e352869b01354056235816f099d404e71a84ef1c6d404620283e6a01f15cc2c0843a9f1316bc7c4500782863fc2720d007059619a42c08e4108a2115c7938942a01b29c437c83a2a017175471c50099ac613cc71b50079c82174c6e690071ac6390433680e905ba01b41c881faa00f37340fa81f10ba6401c16e8233049607d40f98d9b08ae1164020876d1c120a1c5d0500781ce038c5d08c1108a2115c7f4500580e20b72801c5932003184c17b4fff85c60ca27fec5cf045e14c27f5c47b0c1d35062d7843c87d70fac1f78d4087d70fec6a18feb07d51ace08786b30d4d3fee082860e9ff303bc08746df8d661b7a7fbc205042d3fd618c860e9fe73eb4087420d83fe08327f8c0f1021d1b3611086d30d993fa603b8fe89a7f1a6c35243eb87d60fbc1fa8d411e3634fa7f7c2e9004d3f367e686a69fd302dc7f486a49fdb03cc0b381290d7a1b127f5c4991a8d3fa634d809c9fcf059c7f2c6c10d313f8e04280df018119667238a710cb13f86305832c9fbf17d42fe8fdd9d923f6e73083469fb3094410b4fd781d23a0a722c0391c893f56591850c9fa717e41a34fd181e6049a7e7c07f016d2f4606d80d117a13f3635e8126987300b4018802f18713f2e13382be9f9307fc11045418d1e1c142a04fc78c2e3bc476c85249f8b04240134fc384c20aaa33dc4010cf5082e0ff820a9f83184c4cd46438c22190a73fc37b04c2395c73f834a9f7f1a143234fbd87a6124a7cbc63d1f2d1c8e1758722818b03840624fbb82221ac435d4fb98b863b227dbc1af17ad3ed62248a0c9f670be45ae4fb186660e8a7d7c2411d410d6e1ad85830cd53eb634f86b48e470e0c138835e896b3a8439184b49037206c1ac4fab845e0cc27d4c59b0c913e9e07f81329f4b17dc2b384be9f470bac7d04f93867a3e4a7d0c26b06ca0d627cfc7870ef23e7632e865b0ab617b43254f9b82c20dc43b24f99939611244df4f9785d6183a1c0c3811f2b170c32e4f9385c60c3a3adc5d10eb53e4617682309f1f0cf43144f779eee0d327c6c2e3067a0c327c5c267052d0b0613382c09f13099c2c64f8781a602827c2c21506253e0e08f830e9f03094416e4f7f882a17142224f2588263c922b5c56b097d3df610a851a9eef15bc2614f758c26191a34ac6950edd3dce34886a69ee3162c14b4f6d823e12127b5c56f098d3da6666848f1c593d7e1e384829ebb047c0cf4f5785ca0c3a7aac379187d39be1b28e6e9e9f1ac43464f4d842a3d2e2d4851e9e8315843254e3f82f238fa79fc4191e4d390e32d8e4309ed191632284f69e7716bc056843e8e371c6c22e4f378b2e18443254a9984d62a6213bc27504ee3be253cc41914f13cc62e686689e4f16bc056843a9ca7394c25f85610ace192c76086569e4711ac2414f1d9d820bda78dc3af07c13c5608f82e71e2a122278bc2f71e1f3cb41a44f0d8b9a100c205852e9e1711a42414f039aae110c5f24ef58e020efa779c70707853bb676f84be9dd70ef437b8052879b169c1e68e789d771d7c3c04eb3811a02fa758c4b90c513a9e1b1835c9d3b124438e87289d3309c41ac46f586fe1bd462f4e8b85c20d22732c08d018d396e2358e59879e120a33ec67d0d49395604680c09ca310642664e4989aa104c3a84e418ba219a271dc4d51ac9387e0f88d609bd7136c2cd864a98d3169c6344ddd8b5619326becea90c8d35e62d2864c9acb104c25f4d1183e213da682c2590ab133f620a84be98d30f3c73c4c638b36136c321434f84c20d3a3bfc0e3018919ee1d783e4824b048c092867b0d011dce3188f568edb00ac7bb476b8c763cfa3b4c6351e6d1d9e3178dea8abf18bc72c455d8abe15723b2c62f1ca91d8e30d8f168ebb012c71d452789f6149a3a7c63b0e9d0bee31c82fa8eb718e477645718c6a15c23acc03f1eb9149627d852482b3095c0ac47518c663c9a3a5c5af1d611cf60c18e8a869718d41a5450d89f21432106c02f0419082e017820a877f00c41df43bd80620ef21e0c0310781027e015809e813700ac04d409d80560272050c02b014104ae01f812a825300fc0944127807e049a088c02d022102d601e80b4816f00f405b42218082088210fc041043d044e0168112878700c41e1410f805a043a1edc04307b50f6602183d88cb718c432d47398ee61cf234ac77f0d2900263a880088d3f1d4434f46a98ea21aa2386c7510e1919fe3b3867e8e0f1d9c38346bd8ece1af2359c7670d651c8639c87208d97) (q (ReplayFast.packedGroup 6 0x183a8afc2ef004d45761ce8d3a970710a45c1515b86de369a8acc61b0ec1455e3788a711d4a1be415383a104320ccc19451558b9a14c28a9c5790b160a628a8c03700660a4250fc5d1071e19ba2cac5950b22287a8a7c02302fd4536083817ea29710ac5c24e878b423a1a210c18705310ec61d88420a29302b40cf4a9986c22a62219c431086616328a3c5730b0210d28a2c5b90bad2fee5fd8d37035232e274cc3831d31419e02583df004d07a6023804503d130b615e8c2d05893bee83385831df5450e3a385289e130de4784514186f21972776ced308c23bb43c0513f8b46179a36dc5c70bca1b6c5f4513d829e04ca89dc0f70265081e1378229040d44e62cb86110a1d43ae2dc90ea89a344d444584cf09a211e489bc41f004d44d623b841d099944ce20c80ad1a8144c61728e6ea25f09ac1494f2b8b9e3ff411785371e5544863b78569224144b613385a30b191da60b0865d0cb615a42b385f70ed144ae71e8ffd20e710141f04edd85963b722dfc5bf0a7243aa7ecc5af20e63f6414b51299e3a3b22888d0011e5a15c2092c03f024942ee27d90baa0631554818481b8c7a206a3b9c4fb0ee502562c48094a1730fb485c42218476088284fc05b213d43ae2c99110858706bc16150e981a243a2340c0f30d01430606890eaa05f034c8605021819640ba7efc139204115962b28fde8c9f167c327511d82824472845c0d1211542c606890b0a15f0344857511f827e043a7f4c0cb1fd142d612a911e9c57106c715430384a60c0a733c4092169082e11a820a8b4b1694733509d8aea42727ffc33d1ffd1d8e2de876297a303745e845278c2e149a3acc1370eb1149630b85248a5b00f429645ab8b56194a303c5770c0d2b8e2008ae2812b041c04a817ea24f0b2c8254e69870e39a2173c2e905cd3ce676d8f3902e20d72825c36f20960ad27c5c2d71f15193e1b5864ea24b3ccc3bd8646a24707e40fb8072a24329c41a34f438ab6158c7ee46a18b9a40742518534877f095c7a1420d88fe183a048c03f027a1a42047c23b0a0e0832028c0e30186023c048404f80a2013c05086a1077d39560eb8e54a23f145c10b43bd8b461792001c0310e0e1a4400183bca23b0be4089511b8ae6160c149511980320f4288bc09501261632173c2e7004d445633a8b06a22717441c9866aa2230b2c2eb510f8b3e1932161ceb301e63f3215dc2c30b060aea886c5b90555442e27d85b30e9944262a28ffca20f1e2432e510589a2134c23884ec9d330bac74c50398b2240e2881c47109ba1332715c0a704da025a604cc09088638aa880c4e10cd943fe36086aea13303bc84c4ff9826e3fe287ec49f0c1d43ee34d90dc9ff701b403481fa820f041c7fd50f9885a39b603b90f88b4f169c73650f98196027287bc2ef021143d60ff821ea1e700c41fa8ea0a1e313c46d650ef87520fb41de50ed880601ca845c07f21611a0601580db0272068c01f908b0d0143ae216902ea1d306cc8585019839a3f8a14dc42b203242b2148c2910af60a6a873c0e10181439683e8216a1c7056c07081cd03f542b606b90aca1c3035c86fc42d21bb01e404e50db88d6134a86cc15b21af03840fd50d5897a139a869c15b03f5426609b9098a1a3070c0fd50cf80ee032c05b50cd8e1e04ca84cc10f0d5e1ae484c50cb8cea30da864c40307c1431e18a860ea18b095474250c18d361c0486047bf88d6133a3dec7bf0f7a01ca861c47d1fe9430621783bd000e0272005c00b002601ca7d3c1d31f4d42fe217809ca17b0ec41e850bb8ebe1d0c29450b980860ea477543038606085a85bc13f1fe10226044808b0b193e9e24d8fa6a16b145c1e850b3854a02d2858c443016d3ace0d78fce8d2700b434941d583aa3aca857c077215b10ac04e4fa782a23e9a363c6c70d3e027215ac36f0ae10abe15782b50b1942ae0e98fa6a153054424d8132844301041f985230d1e1b5411050a7805e04f401f83ff1f5d127e24f81030265121e23484b7090d42962d0843c811f023c15780c29e37100478d4af980fe02d2578caf1073a2be2851c08d1da942762c3909ca143011c0248fe0a13f011402b82c505b92b865708af8a13b0a648488296a13704dc84cc0ef024d425e0968806a12b1ad4087509380f2026a848c4fd0a063f62570caab05f22b82847c68d0d62044a552c30b154942162019084a11b032c750508b8d72049a552c4fd0a062a9258fc4f509e62c7a844c4fd0a06095410b508788c21302382c7050d1d421627f850109320f92841c0530dee0f0a840c7811cbe0d22816c4fd09fe017402d85589d632b5c57d839d15e505760ae807304ae094c14a4aa584a6085a445c17702e6009a296c03f1786010c0208c0717e2222c295852d0c4a40b4313488b80822fc40218c07008e2a945518325063e12840218c07154a3ac4445507f9d3641f62d48e78a0f70be45d644a18942183a83ccbf3073a2fda83bc2171d360954298435985e209d41ac507588ae11444a150738b5e0a62838c0e5087541be0708eb2a0db011c02281eaa0d71064268506988c2131a833c3870cdd419635486c6a0c711a430745eb8c3211842f55061898e1cb43c38ab0a0b73c7432b4e5388c2416a2f5c4d71ca517a62f585730bd11d8e27d8762a0bf06d45ea4d5787ae355a82ec14d0265416e26b864b1d52) (ReplayFast.packedGroup 6 0x3d5c08f8313041e3be48635199810e009a321c5970c85458631d91608bef17fc2fb85f1230f0dcc890cf4323be448417b4c858ede0bda5eecf2d23fd1b365ee81b51909082e0ff86cd04153c4e2e48f129d8711840b084c69caf16bc761434f86f607c41a746c98bfe131a1a7c161082a395c3648edf1cbe131c2ff834ea2d71dbc2134f8b8b463e2a8a6c63523a50aae2dc853b007a0aaa899cdc10a0e35aa753c179236a3a9a7e9ce471f9f0dcc7d64fc38b860ddc32e4fbb9d8219727d6c65d0cb615a47e94493a30e124a7cfc26122f13dce07781371f751c7e38f84929e8f3b042134ef78b6a1972155c2610596109c77b82aa9d7b14e43b1453b859616e4317859109f20dbc13084270eee1dbc3bd8ea50e621cfc53886891d7a3f0c8a2834b07420e9411d80d1088214ec7e781451ee5192e20a864a9c8716dc2dc895893bb1ddc39890ea8e0b17244e9453f8e0a14fa4dec1f106f2390a4bcc40307c903f607e8979137903f607e8f3f13b927c61e3913293df19dc88749c989aa3b347cf865b0e5a17dc71d40fd939203f422489bc93a716742a785e092f311244e4493b8b463d1a46fc4b709cd16ae88b914c81fb486c07e893b0cea484a07ec9f101fa237c0f884bd139213ac7aa84150b8235743c087871dda1a1434389d312f2344423489ef095e16ac773c18f090924ee07e84bd1c6e13ac07e88df03e235843ad893a9cb73eb47fc493b939203f446f893b0166031460749ed81fe2796046817e92f33cdc4f2880d879e3cea405cc1103523342325c5c11dd903f673d89ef1cb625e44de859b01fa1dbc79b880b0c9627944f686130a9e45aa07ec80d13e203f44e98e47156227224bcc9ef101a27c407e89d31ca227742f586130c2225e473889e49cb7136c26b89bd13ba39460b78a56901b48444f686752341202e405880d20063cdc4bc867313c903f690c89c91dce26f48cc89f101fa396c3b787251c8e39cc4ee847109be394272dc4b71e6e487c4f28ee11cb6277207ec0fd09ae483290fcf370c9627942c9904513d93b9e77389f12333484c2e491989dcf272477391b913b9487626b8f36a437135c90cce7b13dd485e16583a4a42b1a14324521393da484622889c8a41f11a425b84a681fb135c07e89dca41b05bc4ee40b580ee02d2905c4070072011407183be9bc30e6c6f04f398b5e09ac1b2874b015a0f3c1088f3908793d5e1b1811f1ead48262308cfc964744e45918f36a403042c2444f4d8e621bc2339c369023e3d349008f85079219ca903c0ef0d254816209873e8b3f167c329476986fe1da2783c63d1e0d3a1e31d8e86a1d301fc87452038c324792294c6170a5105ee2c3817a8b2b164c2ca4303840a0c0a814c041205148062d48369023e3d3410a82991f0a0f2405182e68ec316b4326456d8e521cbc3b08f330ada0d328ffc261068d3c3e7878646a3fb2c8c32551fb85ae0ef28fcc537077947de1d783d0a3eb114451351f3879e44ca284c5091e0145ee2cd917aa3e3160421e51ef88a2115c4fe51ed88ae26028f5c4070911290652091e498bf0da4497476998be39843b451e99d923bc42e08a42a3cf099c2e582d7057947962e08ec8a3c7170c2e08956a3c3029420d843aa3bf3d0c89451db84c2476a8eeca710ae1150e2e385430a5d178e2d185e2a3b70d1c796864aa3b309a485a51d78b26192a8a1c047008a07822b5c7750ede1d84392856a8e3f450c38f51d384c2474a769c5b51da53f761be85c304c23f728eac0af0589474e2e284110e9945e620a9178a3a3139c33651cf8b060a5a8e6c5a30529472e1148328a26f44d489b84cca39308a461651c78b460a5a294c5bb0a511a561708695200147162c8873ea38706640cf808702fd47061bd9110a37f0bac8dec1791cdd46ee102860ea2bf0bb48af51b982de03f2881c3731cb919a688185810cd146de2c5841d083e015401340fd89be03f236ec6dd1de146d62c584d2a367138450f50598ba2416289dc14b227546c61bb8fb8a35f166c88845658c6215928d6c1790e4546ae2da859322513a2631d85cb1d1146a616f83469483290467e5055814a065a300c6ef20a915962b286010ec23ccc82ac78320a915962b68564a24b44942b84f078b963c1a896c5cb225940160359004a34f18e42e88e88a34b138c336466989ba19a28d1c3910cd546861c88c36a09b0dc4826519d86d246728cfcbff197e06a46a2519d85ae099c780519b872219ba8ccc391232f138c337436786ce3a6219dc26b1cd1046e171811b06760c3a8cac5cd0a5d45161659144a3231744271919087170e2c76251938ba246461c9866e9daf0dc41b788be82fb099c1608c2d1fc6080414a417b85d60e1476b817d1eb605ec76a518f94e246228c6c38d1e55462e4b3822f14d146262b685fd068d461e09082190661461619e862aa30734746d05181806600d40cb4ea785ca3a9a8bfc3fd0d2145f650f8962a2f7104439f51798b8a1cfa751cea3067145a67e7814522d145de024804b0a6945d62c58294a2e70b2c2dc834b1f8606941d24d1d9a3a36da8b8c201065945be10082309f430e1c7d0516d872e0e746a2516b93ca3df44bc516987fa3dca8acc4fb22b11a0e36a8682840f0bb41035167871a3eaa68ec3991a390d2e1b78261069545961b49163815a407c780516188e2)))) (q (q (ReplayFast.packedGroup 6 0x2b4c55a8401093a121229fcadb008a16142ba8ab71592091c56c8aa7061e2afc01681410876037c56e8ad5080e2b1c06e924315b60ff401c84ff096e12ec33d807315a6092402192710a7d2b76257862a95b32adc240862a956f2a942c28ad893fb1ed44fe8adc82ab096c0aa4aa387a216142ba9070950b140c2808045010a009c304860b038a06fc08449fd81f200e42c286090c1615d4281850113fa120455f843b154601147f18085038a06fc7e249fd9546038430489fd02a612124fec1fb039a2cc23dac0f913fa2a1407c80af151a182424284ff15c61ed401c858509fa15d4280840707a210ec0c186090c1616142698ab7021215d421d80e50a0614048f0802721a6182c0e78f5a95d7101c5754b0d961a07ea55bc1c9156d2a1627f8ae308862b4a4fec0f909fe27f45428ae315a52c360b49276951b06345464b0b826e481a355c6d50d552bfe0ad848495eb3a0c7a281fa95d70f442c28f2693fb27f456b8a8581f202bc546858515d527f62c280af01f227f45428a8d15d7063456ccf27157d2b461208692957f182427e850124760f42546c58509fa15d4280843b07a2017491e811724bd2a1655e8a850b0a13f42ba850108760f4420384ef15a92a160c58aca93fb1614304815f09a627f426d84d71e4e27ea4fec6090b0a057c26989fd147339ec51c49fd89de18242c2815f09a60fbc06884d5150a117479384fd09fe14041e889ff13fa280c204853916412a1603f815f015e034438b87190d461a6c84590e9013a06840b08abf15a22a145458a8d0cca13aa568c5870c160644927835d13992afe0d0927315aa2b6455bc49b09cd2ab60a692409537165c3088598950f2bd459a47b588862c62159c6110b2e47f20a5c04701fe0aca07cc0f924a5042e079812881f312dc587810b155a182c07c913b150e0cc43da814b162613a23dacb0f24a642145858a8715d6042c55680f922763f8427f86231622148c55b804500ae1ed454d81a91d062b42543c0f9161e0124273814b82162ab401a924881f32c3c0858aad006a16142c380f9008e052c07b90ab03b63b54586809681f32adc07c8a87157d03e6587810b155a00d430580f902d607647ad8ed4950f042c5568a87031e2bfa543c10b155a2a1c586c19315fd2a1e0d08ad1161a04e40798a8700f2034c09386bb0d361b0c04e84d502cd224607b92548567140c280803323310ac612582b11121075615981d4a1270354849410b821649a2589c665162549f60e281faa4f70acc3bf5279808208ec346430f8c160a0c1879090821b03bc086527782d63b5292fc03524bd491e01a9246a46f48dc3135273a4e6068c0d28a92a4eb011402482c4a47313f427f92390c4d49ce55a81af152d49c65698ac50a462b6a937c42f0ed949b60e58e8296432ca42ba86530c1213cc2778adb1642063c9278489080e161427e85750a0210ec1e850318682187c81852458b0e15d414a4ab38b0e15d49224a9595662a540d48abca4d7093c11852698c121222933c4f3162d127627f8501093a0f92932c1f30a81498e2cd84db0c91498630484848dff1bfc213525f831a0604403525d831a427292dc4d514dd496626b84db1431431612a90c524af102c21f52498a061404924525583b642a28fed1fd0a19494e3048482a4a3037c039524f8aea0644329524d89fa13fc925c06b00d21562924c88b1139491e0c481170326201a57ac5d515e949160c9829495e32bc4565524395b617545635241838e07ea91fce7b0cf148f6304923b880e121288fc005223d48e6314840b1a09428e07f90a2a46f13f427f824f246b18a4919c40b0ab114a625483d30a513b962c98ee48a533c8476c8528a45f48bc0bd92309ac3358427a8e32a46311a47cb522f806a00e4243522d896e1892915c5550aae01ca914cc0d088638b2913ce2f0886304240ec7c501661e82404d227101220646ee92291001202640e8805101229e4913c7ff08922002256c4710959207640084d71012012c023841508a2204c88a881d0b823bb42558802a44b11a4256480990122002789cf2101f9202622487ff101211448228812901320249128819244e012401480fd245619d422487ff1e26168429b922d0e861d8c25b8802a45b165c30887390d0a143479b83bb09ae10d420c8804a457207479084490f021ffc3428f3709ae12dc4028e5109d9489691292298cee489e2288812a44b377422487fea2ef17348bb52238352110c6a852218a8e14ba862c037218912b6023804b0959487e42a8853004d486e176860ea433123c66850ed809643b23fec58b0af61ff2909c17916d948460f88e7ea3ab08648ea4abb882a1d4455d8eb89e7b38f479e912a9cd309ac1b28e68a41b170c31651c59de23b642934eb98c363ae28c7c89d0c76134c20e841f1fb7457c3074f9f89f24712774c46f1df23b6c052843c8ecf18d417b87770ede463c7cf468b89f2165c77484268bfb1a2c1a645f58bf617bc2fa85fd0ecd144e289870b0eea109a316c62d241a17cc7ed520d9d9217b431651df9e6a08c28e9c59305ed0ece39687870e5e3ccc7e742f18a6a14c41d9907284eb0bc413a835ea36b2fe469781a91969416e65e81a917f93d5e1e484889d7316f475c4a998c2e416a189c61920b5083e127832e82e344c40ba81711daa0d8454c82e50c7a) (q (ReplayFast.packedGroup 6 0xddc3dc8f7b0ff215c43e1cf33220d1ee60088f6e8dc700340088e7b0fbd176e1b591508ab70df445240118ab6115c008455b8022164c01a80390f72121c244882908d63b4c415878109ae4852008c00d0ab61f742e18011006a00e4243886915722adc43c455b9ef6176c2ad80110b360bdc3b788391061176e30886130fe5156e2ad800d10b21f5c213876f1c8e21b400680350072186424387ce8ab70dcc2d1800d06ee176c3e140119ef61f4c0088859105e00343e384270ede391c7e14011802221642ad8597158a0ddc00687ca8ab700347a440118b4600442ad85970fe6003442c87d70cba1e0472f87af0dc5004600887eb1ece2b143f840118c26004478e8894802300e401a86190c2e121c008806507c221943fbc5c724411f4e7bd8035006e00e441a87f70b4e22342cb8a1b0fa618642438868943700341bb87dc8fa7184c00687dd0b8644a23e5c7cb1ece1f4a452c26124191fce42c87f2912b00347dc886d9d9217043e548319c8e00344188f949073168c2ed47af86fa15c23d6cec123ad195e5388e4706fe3eb22acc5b50bad142e01b80391e9500363d6803500722a9c243800d10da18642ac87850e62195c133850b114216d42c887af0a6e14e445247af806600dc2eb8457058e2abc41c4657801a00e401b8f4b111d15663d68f210cae22642da84391141003601c8035001a286c01c8035090e1ebc2c988951ef60bdc324861309ae1fc2006c039006a121c006848b091218342358ad500ca14143d68655006e00e4031850b0ab219e42728a8e95ab3ff471e822f0c460cb4194838d204d22563d6876f1c8e3c8456a889495b3099c7954ad5802244aa44ac7ad10ca142c769889495a7086401447af806e00e47a587ae959700fc5854ac78c2237aa562c033007210648524ab9882613647764a8f9b0238e2452cffd1131216601b80390b3a147a3d6c7ad0f7220fc28584571149212627c8f588f5f142c44647ad956e1eb41c99113219619c43d7885911421ee422588388f7300cc01c84368f5f1ebc424845110f11ec626d92148f5f00e401a8487006600e43d78437104220a441a84610b2641423d7c59b09b2104c324876f0e4a12fc22f8a8e8f5b2adc55c87af007200d424387ad00c2017c0fd87b10f7219c43ad47b1957200dc01c84d7158a3cdc7a587b0958b135c230876f0e4a13040af91809587164c3244abf835e322255ec60d09112ae601c8035090e2adc0d084e7143d2ade01c803514352ad666c8fb718fd2abe2d78294955701dc065901701692aa61719160954f0dac13385ad00a92a8e02480470c1a0cc254bc049008a162c2c082c4951710048fb4a81805600f48464a7f83662be243fc37906e225023dac47d0c1d127617c8c5a861f424408f830e83eb16142ba843c829703b41dd9252823303b41dd926882130c7c31540f987520f6207bc609022e1222076c1f501f2046424080ed0aea1ed455f40ed81ee13cc07c8119021203dc076814b150242dc35a8a7f0d4a101c24e926700860544023813f005a00e41f7887f1d422a7c119925081db03dc084813f005a03b408c8a8b0d6a2a5c5798ab9007e2c94596908524ce0fbc750824504862ca430f8afa952f13cc07b4a8b81ee13cc0848ff9157129fe07c8119021203dc35890b709022afc2118a851ff229fc540814b09e62ae2540c0f709e62b0253fc119150229fc7d38a8a950b1a6c3588a84821303e408c8481021203da08ac1a91fd103b607c81190aea120455f8585087603e408c848101ee03b4084c4f3155d03b608a818b023203dc07684f3153e2b0459290b7210a1abc93386a310fd03b607b813f022a062c07380f90232101c24080390c12182c022808505623b54076810902a21274039853f24ce08cc0fa83ef0d250456073828501f204642038039152e04541df804b009200ec02380f701b6499c07b84f307de2b9c55c8aef046a2c2a08ac0f7152e04fc07c811909020a1408a8ae102261ad40fa84f315ce2bec592823f210a2c5c0218aa187de3a821f9c3f31d4107d60fa80f6952f03e408c848115552a4e73b909a83ab038c0ea4a91a1f61a32546c0e31ca92a1688f809c93fb03c4349487f834a422a3dac585087514fe021804115d9046658f80f6822b00b40178aa881ef03e407b8115023214fc0c7818d0c123db484e453fa4c20466070815b03f600e42408abf0b0a15d4542843a822b03dc3da80f9151a04543048afe822b045454881fb0342046402390991525046608a81fb007218243058603161a04640c8909710fd046655f80390c12182c0ce80a51daa04240e48aa0822b13f4280806b154503de07c89fd0f6a2a5c07b853f0c3a498207bc4fd0a0214fc20483d1008a00e42c285750a06120456a843b07f6037c042802701da03dc08a8119156a3914844813d0466093c12c8ac3158a2b1c01781ff01ba40a229fc53f09022b542778ad68a7f2b6c1fe8aa7156e2a0c06b8acb0a7e05040a18ac924162b5229fc53f15860ac456281ff00822b6c120802f00721a343588ad31fe22af2569c2b1158a038c02285030a0202348518027156a03b48144acb956e14fc9224ab7954e13f42808ab702862bac56a4ab7956e0374563828715952ade56d853f158609041fe8ab7008a14042818039010a009c0768693154d2ade3048043007e) (ReplayFast.packedGroup 6 0x22363c38c3f13de1e1c7788a4308722232484c5ff069122368f1865c8ecf0dbc3b346838be6474a2face7b121115c6124916e8a93089c2a48be888830e945978570884339ec52e436180821a0c446421586c244c413582e51f0a16a410a842086f717d4130862f0b2616e416586490eee1dbc3bd8ea50e621cfc5388689221a0a9c8a2834b06f60e941d080d1088208ec8b44b0f8c664812586c0ad22a63c9a585c54f1ef92bfe1b98ec90f02397c342855f8c8e17cc2af4af38ec63b64558400d801a4922577c00d24552bb6006912295d700348764ae7801a3f6a570c00d231d2b760068f388ce700343394ac5801a457a55cc00d226d05ee006817a956f003483344d1801a1342173c00d05cd2abe0068e3e91170034445415d801a057213bc00d04ed206e006881a88e700342394aa7801a3c52403c00d100d1d260068748954300347a84159801a05623b5c00d0ed52a460068eda951f003477c424d801a0932542c00d1d09009e006802680e700340394a41948210b42158dbc94832df42148b7a943718e430749dd9d723b649014171801a05c24decfbb23a522a62e885cd046122963ad91de914304ec09342ab86de0aaa41fc043107d22660698a8480730b8401c468b8c5e1a2a1cfc613073d225602392469127038493642f18b020bc2447c5032435082e11a820a822304dc08847a58ba21e9207cc3ed01f1223611a90f4910b16d472140b5819602d243cc1bf20dd12b626e84ac86f70dec8b9417d803a05f22b5c6330ad521c6317917a90db184c89248698af246da432c63322f1217e8b68d1c812b161404a4859806242e2429c049213d00ce21580030d3a02740008007006520fe06d8aa0907334f41cc8dda905f1a1472f82e12002158c1a345a78b520f3c2d3820904220bfc900800d079e3ba2410c619230d1fe609884b709c63bfa3d2c2ed072209bc11487f9058909d6006817b1dfa05b47cb82751df1040e1988329020644f233bc469096e12122d2c04b008e12dc76745438a86218422485a51085150e41085430cee169423587a5105e1ff23d2c7a509b639ec3dd483189da29e2417c82f09d920560258045008e2ec42218c828cef150c410867710a6012c02280471992110c5e046778a86208402c80570cee13cc41f88308cef016402b8045102a07ec0f88bde8b4b3cfc41045438a8620843d5884f0b4a39ec42e45a590721e043428ac710b1150e41085a50cee150c3d587ed0c2620e43c086851bd6216679f88249073012c1c08f2110a238f43e645439042150c279883f00b2015c418c4ed1061150e22486770b4a20842a191f30fd1150e228804b0c263cfc41b854310663c847df8780902b016402b804b10bd19de2d284fd104220e426d88150f5619dc3fe48158b4a20e440a88210892216242fc1fb24452166400837f1cba057c882858b00b20da481f811f1c52066241cc821107247cc41248399042016402b883909fa2aa240ac821102a217c4128859106b016402b883490bf169427e88210096011c26d885f0f562aa427688451c5a333430c848f1379217e2d284db10421ff442cc4ed08e23a9a40ac821083205e48824677955213b22d2c5a5102a1eec6bc867708a21eda40ac5a51042016402b81fb03e22054429c4ed107f11c441745a58b4a217241cc4ed106b1ff4279883183f62052417c04b008e12dc254482b885a2d4a410c4eb104120a602c805703f5208602c80571cf607ec41087ab109a21740f884d71ab920863fe84f3102b012c0228be10886354a3fec04b008a48a23fdc8d509b6238a24fc14f093e3fd23fcca1f03b60cc23f9c2e320c51fc62308a4109de1242386c02b152104a60d1812887b31aa438680b7000e0f621e0c3a907da0f023f5c1c921f91f7e19f83288fbb474427447d788d22c723e9c4a5095204c427547cf865e3e4419547cb9c1e110c5ff47c781a643723dcc3f507fa3882371c02d00562cfa36dc5af22ca3c9c0568e9b22e9121e2438d4b072e34b2243c39d1bc1029e2d7826d014e0a521dfc02f1f5d080e09e812880cb1584324406385220a5c101821680bf061c0c68cd680ab003403983bf04b2189a01bc18f0312078201ac59d0a9e146a019c03108560fd4775400f8ae6160c14c400d9ef600d40068821001e114441a400d801a017c031800f05ba00cc01b805480c3277480140558b5e1ff414a40398c26476a01ac449001e115c42940118c26475a007c055006a004400787fa806b01540088035001e22a201ac61300aa1b6c0078039006a121c28c801100c2017c0318065112620fc4388597158a217c72988848db7015436d800f8cea168c00746db8022112442f45db8052151c33a90cb0636189a2cfc66b0ae6193224ec49d1bb10156006805f00c60dac8a8859f05b90046006805f00c6015416e85db0021142e2c883770b863b747688ef08023142c02a800d00be00dc031801105ba1b6c6b540118022015445082cb0dc5142e008805511421b8c16586db0022015445086e3001a017c01a80370072018c16e8377189e3dec3fc82f90742142c37e888f0e62164489985588db7015432a867887ef0b847ee40558f7200442cf91510b46003c02a85df07ee09ac40a43f78b3e00441fb86e304c20df42e1801105c20ad47ee86f10c2e3a9436d88988f731b8c2e1801106d6))) (q (q (ReplayFast.packedGroup 6 0x4545a4473d98762e9c5a0803d00563d8487c46e388ae13cc7368b468713025461586e3174a305459f8c211b6e30ba088c28703321cf42798c58812b034406d8ba4809b12ec31084b90c3a174c6878111012a067c66f838905061164590804d169a2ec4659824119212ec67fc86b517622fd41df8be6976306a47a78b7189e62e125a6c23f048e32647db8bea964300b45658b2105f232c45da8b5121f200f47b04b21959600b45a68bb3192e10b401e88990d190e2666f83891ff21ad434f849d1f2a1fa66948b5d21f22f4a24ecd5f17c643e45b3438999be3b645d8409581ce0a1414381990fd22dc404a82331f3a0ff424e8d74812b0a1407381190c723ad4039827d051602b481185d110a616345908393071211ac04a4f9d9596324c740c4f31961324e17c8c9296e32dfc63e8acb07fa127468147e981a2036c5ea41118c42343c25d84b90c3a044c35a869f0fd2067c66f811108ae11642798fc5050602845b8823f1709044666f8d0f02261ad434f81111f3a3e9422b8e6d1d013e7622a83fd1cda2d9a3f4cd0f02261ad459280e708b63e7422b845909e63f141198073015a1fa27e2c02d1d422b2c01e8bbe9f3b343c5bf84591f492dfe1198f9d16fd3efe070814d24f93eee5f98ce5035e32b27dccd2317e606a46564fb7835242627d7c45708a22092252c4a5095114f621590ad00661a7429e8ef29f4b2b2c76a8ef9807a2ec229dc5d320ea36f422b845123de14ec5014ed5805a423a760c1b121352aae1528aaa85370fd414d4d0f828204fc09b8c7a96ff3b546874b4396ea2d0c5bf8b7b1df22d3a6f4c13b00652da65f28b6900ee3b02623c0451bd1309e6268b431882309c6234f9d809201ca7cccf871a323a446898c1f1d2a2d6c0a080329df3091c77c4e8196ce091c5ae4c27828a091c1fc803297733a446108c15167e30bc613813b1d012ebe0d38bb9035a06ac5d74b2189122c8488c80729f2b0ff41238aca9f23188477b4e81848e00ca59dc15b03f6174c5bf8b810c423bdc740824716753d3e35786b50d461a7c867844b1cd92cee5a18b3b16fe2d3c0688f4e9f0f036c06b8b5a99bf036c66f4f8588ae11444734cdf81ae034459c4c45988a3102646ccdf17ca06bc6464d219a4231e47a7c3fd15953b6601e802d1696322c6438c7b21f2050476c4db7a1f20ff401f813b048e3d825bcc247073236dc5bc4db99b460e646dc4c4587323112568c0ef07fa2b42088c02d17a62ec45f18141007e044412383fd1e9d305e0a28139182d37262798dc89ef718e40998f391d3d312662484f3183d02268bb85cd0112009a7b7cda51a460e646dd4f6b9a463d9e2798dca9d832da46188ec119190f8e20483af151615141f140898112445c0cb4f598aee162421d4f51884e18447ea4f49859641d2592c33d16493ce631c870f206527960eb89e4825703bc0954f259e360f841dac3b509113c768c980c285470a8c55540cf819e3bfa78ac3ff15953bfe03b8ec09dfb028c54743f380860fca77cc3f915953bde08c86790c5612ec33b8eed8c724332774c663222d3b760c58de7170e10b47c34b2585c62c9276dcc2f1596322a76ccbc10d39362e0c786769b0b18e431d84e88d5b0ea414d40f98886422c35680f8979f010401e8bce9b0736146c18245046e362a6c1cd851b0608ec6d14d858472091c1218d849b1b363411b8da49dab08ec1238d069a1f343c11c8d2a98db01dc14d4bc78b1a132c2d54bc1848e45fa252c1d309492ee66368cd903522f1a0d3cbb90366069c0d88bb097732ad40d281a317712afe66e8abf03462f0266eccdd157e2f82062c1cb0189237e86d88de9d83396c04d4e2782821a4a5cbce27173e10a45cb4e27885610b47134ea797e6110c6e24b9b967a110c5cd4e9d8ce21d82742c3f500652a1612c8a849cef1354792427184c209c2730c3c7004d39562308e9d2411392e0b0872514e23dac72547058cea1c12722c4ff208d390e8fc87629c7f13f42d4858c9c77186432d4e2d86063faa710c60d09050f6e22190e90d5a0f6a6dbc3fd027200fc069802b1fbe1a3462284811b6e40bc6da4155809610140aa4e0f8e1e417234ac62f0d2920861708613104111061b78440957f069455f4de981c601ca669cbcd18ea0b0c6694de181ae036c59f4ddb808e012419741e5a0da07ac0f280e100e5093e024824f00e5254e2dc85b70b66254a6decf991b03115c6bcc451136931c62bd857324e92dbe018802f00562dba5e4cc7103522f22320c41309aa130a2b0c5610be2190425f4d2d86ce1cb471d4d1d85f2315a664c41d083e009a641d00d1d15316e83d8bec985b334418e8de897d3138480a4b7d85c20d1a597c4d9165d2cd61c390ca84e316e43a6408d8b9e09c41c1822f0e4630b404682c4966330dc79a92350c4d2cbe2cd904f1c9109d61c282748f5b1eb47694b2985c22122592c3691f052c868f58484963f0dcc7648e611d152c7612b825305212c6601580d51d412c4e07981af02cd2c4627e860e94bb062433b488d86ce196c32e872d1f491fc624d8721839244ea31bc1cf1c5115a61b3872107ae1fc21b3c7870cb61e1c32e86190f0e3bdc52e888d1de219541aa86f30ad2170458884ff148e28bc31b836708d2272c8d4860e96231e1c77b8a5d111a17042e1895494bb1e1c3bc84d71f39) (ReplayFast.packedGroup 6 0x2c941dd848101da067c0cb8feb020e116c08a808903aa175422c8cb31cb63b72044c243077603b431c80dd0baa1abc1e490230b520844044867b09391abe2ea80dd04862a2c24ec39d1db60fbc6aa445b877603b431c8c69078e16bc22a82051d361d141978ee9004d11562d7901f0529045630e8621009a044c240811508b60eec07686391fd6188425b861d08aa360c12383211b71115622a84811e36036c24e8c4d1b860fbc565449d81b60ff45bc8acb0cca312a08acb5b1d2a307c06b8d2082270134310861d0226064c08a849d0c3a18840268113032604541ce86ae8da3140c30746af8c3a1884026811303261abc08a46cfa0fe360a35cc3f507fa36fa357c4f31b591a0611f82471ad1045608a81d48a0f360c83f8d708787307c2ea8c2e82270134310861d022607541e1849d893a116e2798da087870a3422c8d0f03aa036c1e1818b08b612762ea8dd888b7328c6b38da3007e2b4222ccc410baa31521e1c1d51a1e0f0c2ea84f31bcd0f0e06d8ca31ace368c670803f04820ff44fe41d59a26175469541138226075414683c3093a175462143c3893a036c2ea83fd048e11620eac28d022b0f0c68a41138226062c08a80db08b6075424e445b88b612768ae8db088b7036c2ea83fd188608fc22ccacb1949045674a8115078717548ae4115983e116c69041138226036c08a83c303ab17541fe824718662b2c647411583aa04541ce8caa822b04541ce8c4c822b08fc06d811483ab036c2ea83fd03aa11562798ca883ab08fc5658c4882273a540898cf70baa340a089c11301ba175422c8eda8227307c66a8c79223a1abc35c8ec11a3e199468b40bf8c720a14089822108fa02fa089c285090202fe141819e812b0e3c197408f805e141c1fc908280bf18e485e83d100be1634012824b1151017e31c90bd0b1a198c19740538086010464f404d8976188425c84b70c3a18e4592804d08fa1204110805f00a6038c62381110466023c04a86811d020fd406d813900662dc204ac0db028a0254368814501b6330c64e8b53198a20ac65b804107fa1c340c48c6e812b051406d86cf09e6044c0ea83991c15023e0718111188e08cc0c9808f195e036c01f81391ba600c41fa84f30d1e35bc6f380bf1b11023e22a8145188e08cc06d803f012a00c41fa84f308ae216477583a707c237ea029c05f164a18e4110808f00a6127427986d59ade09046f3449d847e091c1e1c4f31afd014e24e8e8116de036c01f81390d020fd4019805316d62e145c386f70a0e2e0c1e1468189e6378a24ecb6f01b60514340849d0da30fd401984f316a912765dd8b53198a330c01e849c8d03051406d86810d9f0fd435bc033073213cc5c7866517391a0601f814501b61a040c486b70d221a7422b84f3172639b460046b787fa37da340c4f3022738945c9811319dd12765e0869d21f1044e1fe8680811f017c59286390442174c0c380e7011e08cc75a807304fa17441c78852811f0a1c0738113011e13cc6b7408f9d0200bc08880db007e04e46e983f50d1a1b3c2798d89011e379a089c287022611562798cb88227051406d803f012a43cc35f84f319d22fec07988a0812b13cc6fa405f964a18e4110851d012a038c5bf811100be10dc0898d2b19f2349c28391ee82271474592811302760cdc22a411396de3a4424e845b02262d2c0198c80893b2d5c67f80d70065044e01f8e9108b61b8c34780530d221b5437b869d093a34c40c48112893b00cc2148b5907862d9c29c8fc882272d8c86f8cda80bf038c748819300be34a46958cf91a0e349c283842907861c2405fc6d1011d017e63e813b18fa33ec0428e9100be34ec6848d371a6203cc0ff8507085202fc38183c2812b2c9431c8221012a1274089823f048e340a110d09104a246ec87241138d6e147424e8113066e088235bc03f1df112767488d2916ba34ac3f48cf91a4e10b434e85071de5044e5b78cdf1d22014c34886f70d3a127437186b7022600cc5ab46e396ca00cc6a6411382261ade5b190f917b108865b78cdf1d221154110803f0d6d088621b8d2916ba34ac67c82211a4d1ade09d8ea288ab10dc6438b4b191631d46408221885a141c4c34095830e039c142828716fe04448aa8c7d1a4a2f3c748813b17aa034404a802f00a634ec69b8d310dee044e283842907850446024824b00e502566698bcd08860f9c680404d8976188425c84b70c3a01346238251049602540888113050e065c0ea832e822706640ea8c510732315a088cc15184230bc60d8c1d027600bc0ff81111bc22ee41108f1b185104461438c22812b311c12582510466343c04a811102260a1c0cb81d508b2036c565845505f20e6464a445581b600b46598b51193632c493c842d1131044e06d8113022b11645654113992632ba088c0db188e092c119845909e62b2c76a8041194102561c48111012a044c06b8acb18f60be463a41139f662d5a04acd0f005a044c35b86b10dd2045406b8094822b0ce45ae41119a1e0a1c08a811087133a441fe83ef1e36355208acd2505f233ea088c02d02261ac422d809595963b6c93c8c76809b188430e804d012a04440cf82830712305c08a84550e7a00bc3718ba917462cdc216803f0ed91b8e01e86910d3a1b8a22ac45518aa090461a4455847e091c61e411588aa0ff42278bab1832)) (q (ReplayFast.packedGroup 6 0x174c16382dd04a2017c1c5919303da2c9458685d30109021e0c180df03d5017e00085d3232606441c582c703da2c9402f8437010b1adc0428dbc80bf464c30e800103f2056c25c811122aa174c1c58e9d031e046413d828903220b741289023058e12dc00281ed0c722c941dd8feb00be0b7c807866f06da0e9437e86fb162a1d1c3988e5f0d0a021c23d90030e11021e8ff80f72006021a0dec6150a1a477439d40bf8ba602fa002c0050ba6187425b8e9d22763bda002c61d000207240e3901d038a06f40fc81a1008e18e425b84b91d3a19bc57691930b0616042be83e704ea001423e8481031a1ed41dc81d5812e2b12002c57d0b0215cc0ad800503aa067411080a5086a3fac1e38ac483ab07b45928191201e04062e986b7017f36f4044d07500eb0b2c220400587ce2c9412881110a363c9c38181910a0e16c2000c62100022c9400286651f4e198403a861d011241fc05f90a902020ca205fcb250002001424d80890c3a3e9c33080750cca41fc33880bf22aa06840ed907d03a908862e98dbd20ea0b2c8ad41d58c3a2c9425c83e720fe0aec5b68f3b013741d42e98dbd05960dbc2d880311b69022630e8001000a3e9c330849b00ea19940a880470c7214740448117112244ec25c867104ea026c11087b5064a0752110c89515e1075612e81d500e5026e24d913b02a222447d380470c7208848aa83e7013508860a88047064a04443da80e7100d026e04d81a1044201cc073843705aa16c2110cf3b01360b4c2d8409b806200bc6b68d77073233fa044c001000a3e9c33080750ba619c47c884b91f4e05440238089013603fc03941d5815203aa07fc0a9032d026e023825d0446122477e819681133e9c0a88047011201cc07381968113092c55e87e6810b110483a40758c7212042038197033218740568032800b00040a8800500ea045c25b903280eb12dc0428001000a054481980ff03a90016000861d000a12dc89d8b25010a407430e8005090241fc23e8001008e18e450f866f1e520ca411085811cf23fdc03883e707722b1403a80a3087a116c83a808905963722044c0890baa35545b386ad1a9d022668d8d190d5a2d6a002d01d010a00040a880470c722c94002907f096e12e4338866f0ae616042be83e7086a0ca430683b9158a028c86686d50cde15cc73c81a1232609d42d840058002174c0028e7b1ded00160428001000a0f240ea83bb01da026a002c08503aa00040e8816d010a2c9474d81a1077603b450f813106523c6c04d8ff71cf60f1c12886f7000a0224016853a83ab065c14681988137011c31c816b158a3faa002cbd10dee360c1e181d5071200b40a08e270d1a1a44002869b0d4e026c2df8b3903162f522dfc0052162354a154c197050e0662044c089188903de07e89d713d23af44e6408781fa16fc4bb40858002054402386390c3a12dc25c8671010e147407b901d0cde15cc2c0857d0ba20f9c7bd81a104ea10d4154847d0f6a0ee41928ac502d6079c0428b6f0b63360483a853b06de010c0208d9288f724ac213892e855319bc2c08573086a011c13a866f0ba241d46c08261164a1adc1708c39034216c42c185730a3a2af4194821908f6065c0af834d052a1bc41638ea50a7600f4154447b9b0219bc2e89075164a1adc06f81e703161b8a07bc087096e00040a88f3901ee40ca043c671096e18740008151008e18e42e983bb090211ec0768f910c1e3ce40d09193203a2b8c1928f971e52146c0438507032e07440b586f7158a0f1c29d470992d225bc30a9038810f464c59280df03ce021c56283c703161c0e35b90751b021b8e16586e28def010c020803d17dd1b8e825836f1a3a35ca22cc01d08b11b56016803100562d12368d0e51fee1b42369cd0f182a04ec61046b98d6e360483a82e10b7209842eb8f4d06991ade22891ec8d5f138c26e817e8d0311f4863405f877603b402f4003885e000a29ec0dd1f0d141e016802f00562d0224ec01f229d116e1f787b8847f1b5411f82471afd044e5d7811288b300840bf43bf88de11ac8e1424189aa136c48940df81be021478e8fe2834f17348cd411582220cba029c03f00a5044e55a81a7178a06d46354089873a0e6c629404d827e305a019c3bb01da0a3414782810a3642f42c64007815201ca001c003077e49ba000cb250c3a188402680890002045408980dd0066001a08ac245047a090c28340338c42187401983f5022900ce08a8033073a17546594033827200cc1ce85d5170d04561ce85d51bc9001e044861d1d22187431081130112000406e804d000e045412085d51915090674a80330276075208ac5d516cd001e2ea8d4e80030224089804d0c4218745928f8700022dd46898d9f1946368c6d0802b007e04e41fc902f04821a32000c04d02263e1c08a80890c42187459284591482116c0a286b9000212740c48da90062000c775869d000e02745bb40018d7200fc0008b4f195614f4653449d828a290424e81450d6d12765bd870d19c5116e5ad8d1918f23a446f442418482116a1dfc69d0da504560448113009a188430e8b251f0e04546208d9f1946368c6878ff907f200fc35a8acb077e116e3678d66822b01340898089164a187431084590d723e1c7cc8b43184e051408a44598d9e1a0208acacb0066329a044c113009a188425b861d0c72) (ReplayFast.packedGroup 6 0x3ac3a78fe3064202b47e5804c81d7014c27340858976188c20591d10cd613242e880550912062c88d82550441014e25d80010016001c31181c3222600dc20585d300aa062c3f1404d9f0a41d41658fb8806f00dc04285d30016001c07581d503d62c943118fa7009a199c1b6840b0a6e000408c820f0e9e3c9416f83210a6a014c12792571a0a1d6c11982550a7a254c283815c849f001c10780eb0cce002c31c811903aa07ac2648489006e3d5c28a8bc704d23ebc445420f806e139a0f5c351033d07560058185000e12ec0ea854d0a8a03ac31b86231f4e044414841d5800e002c01b84e70c72046408385d30e9e07ac02b924b02ee0bb400f40eb800e188c000800b00673e9c79a820f006500de003800b0002076479a91130c463e9c01b800b000e076425d81d70386188c2058fa701d6093c197403784b21f3a003c0010c4e002c18081d5006e18e408c800703160e1c1df90c6800f002c31c81190002189c25d800718d21bac18085d30cd60c942b985830ba238b402a818b0525001e00083010c4e3ebc19f800109761bac003430183aa0c04042c35b01090c0600086270602075400586390232139c26490c6860300dc0cf80010c4e0ccc00581d523a219ac2be874f0ba20d4c180836083ab0dac056836b001600040ec81d486d70004313800b222605b4592833306c341d46c091270d6d00de1b0800b0002070c0ad8637150e18e401b84c909cd0d86000800b038619ac2c185730c4e3f5c0c2877c86b7106427342218a2e2cc2005c00b14ae08842734329a4e62a52192d1470cd508860058001044212048a391a28443002c000903b044212040c984368443046411081cf048302b40cb42218c7219ac2b98581201e10d48f081911fd60f1c8a18ac483ff15cc8f841d5a01e19aa0dec1ff06c1069e3618166806f431c313400b806e06f444e81a70002002c0ea819b1fc603fc7c241d5837a00dc23590d300ae2b820dec03709cd039e41d84d5110100de25d84b9001600042e99113006e073c0cd81bd00ab039c75a805b00a906f60009075059636ca01bc0010cd615f42c08f350126002c1ad91130c7200dc0cd81992286120423e83b90c1e028c5624037897612e42e981f90442015402d82dc80671d6c3e7400b8066000400585d308fa12e42408639050600dc86d889d0af2160420f841d1d1e147c0de866a806f12042738193031e11f431c83910cd63cd401b85830b0215f404988910f6a0ee40ea4037831e12e40ab9143011200da005c03308fa002c89d800109ce3e140c780ff008a2b82005c03308fa045c0c9818f09720e4431c80010482183c24081570cd63cd48a185730b06160404983b903aa0a5456280b900161d2419442418ba615f4543902d100e077c33540ff991a03fc5e581a918e50696165910c81ff06940d18bc28183090447884d711d5022607180548067022425d84b90c72139c235848911be04647f5841f083a00cc71482a8806700042c0866b0b1618e419280ff032e0304019824f057e3d247b543258322017c18a8e670c4d06f630790c706422b14313805b087d02261d583910111057683a8d8104c20c92044c0010cd6160c2b9836b07162c9488984bb097202248a18073067e189c29b824f0aa61f7c30684890776165483a8d810d6e47bc1b781bc81132c9425d84b903da06440ae808910110eae0fc80fe8713153403941d5a28607520aec07300aa057414a832984aa189a192d0751b021adc8f791ff0c6a164437881bd1f3e0fd421283ab1dd50a260d581ad176d09d664381b517bd097620d8096844f15d42c2843484470e5c68a41eb82b643420f2d1350939071e8c1885f0736377a0e2c2890e81069e0a88eec8267096462341158aea161c14c41119f263fdc74d832c820309f4145858c81ef15d42c3829681bf466c09940c38af23dc205fc573239d007e547801e809b0134369409388060f9a019c281086600ca043c63922aa46547478e92810b16bc21d40018c4212dc000401f9eae009a002c32b158a0f1c55e40018002056c30e8085003e18e4592800508fa12040c68086800b00040ad801f21ae0012043d07d213a07ec714860f00d23fdc1484005823239ec000815b0c3a021400f80050c722c9425c8f2503f638a4034805701ca0a440ce8087020e024c55e907f21ca1b3c3a78053003a139c0bf8f0509ce187483a86b708b6056c0fd80e5019238a41658b3b1482312c3b68acb066e328a049c2911fd63fdc10285a90792009c04982968137262c26b8984810b1874042408798d23c9c21b805f1fee3faa042c00103da001400f8191031e056c71481fb00d203841b284b700d602148ca80870cca046431c8b25143e026c1908feb086e0402044c0890d6d026e592832d01863fdc63486b7164a026c7fb8c69017d021e043866105821f3a043ca1f0f9d007e000861d003e3c348bb9155044e2bb2042c18f1e49007e000801f0c3a1984332800503f207340f680850582021a061cb250137017c7938100810f0e2c59287cf065e092481186db0201021625c815b0229017e2bc9174803f069c00f800100be00141c8866f0ae6160c0438296803f00040c28191097212dc1f381f900be3a74002815b07160e448c981a10cde07940f585730b06403c0618295003e092410983d10135017e8c9800103f2))))) (q (q (q (ReplayFast.packedGroup 6 0xac61fa80ec83eb064c0fa425583122272006c5750afa09542f280ed0776089c0a584b705621884758853b1cf619e40038a27106e135c0068a14856315d42be82550bca03b41dd822709fa189c5438b2d060e14ec1588a1c84ab13fc0a5857d09fa15d430e85e7246609545598118856303b47bc8ae88087010c158853e860f03b41dd86090c0613f412983070da1010e021803d153902461ff809083bb077489d45518886154227ac4f51c2d237e54784848e131c246c648a989d639d427640c3817e0a440618e8d042d226670384ef1c05224683e83028d9b1b3470b465f896e001a14bc29123b20a5a255c46909562bac253420f83ba083a07ccdc517e6370407c8ce48af715ec32f487f896e18aa218c52b24d50ec621883b090bf36b41cb8dd4851f0a04147858c90b31d2431544738a620e262a5838884d309a423940638b5e018a429ca15089228da415ce5f16f9124e306845f07ae186c38e8ebf0925202e40589f908ae28ba405c4511f691f0e1be87c323fd202622491f48ad711842b5455187de1c6a1e6c551079915362a6862a87cb00941f2427785d609da403c5bd07ae1c543a3844523aa3ae23f4c5cf0a5d1b265478f96886713ec21943b3882a0eca112c2250a9a14c20d2c26106de069213bce3d04ee3eaa1d9c3b30d92079a3f3c2a51efd1f7e37883e68fb329c41b7918922991f1e2e7822b0a6910962e784248927124c75c437b86de0dea2b6c56d098d0e162368f5e84ef04847de417b870a0bac0bd8f5b04ed1ee620f841d152e009a2b6c6350ad9077e0ef8fca8f6b086475c477d8c7611ac72246958c261a523b6ca5709c91d662e582d7227d079e1b990810cb9078e0f3831d03c500e61b780388cf71d6469c43b592f219ec1da47599bae0e746d743219bb60c823a0c0cb05851c2611c82431b0d1b1e02a80cb17c90d7e03f80d10e1207ac22486c684ef3e5c175827706bd1cfe12182451bb10f0e7c283c28e7b2a8c3a4473b80f201fc59e47278af216042f2425d84e6097220cc5a108311b362778e1a835b06b4366470d817e0ef2111cd2f044634920a7c14f21991c2606581eb20ca3aca28bca8f1ebe009a13ac51704ea467a289c5970c22144a2fec61305c217f2381c461082a418237ec5af01863c0421e826d04d23982371c46b09091b6e117832e80fb1b8c27786da80f701f403d873e8def0bb419641ad835606b45de46e38db613cc6a146db9c2613d46a245d5a0a61792028c14b00a116262ea85888d5b18d459445878b0e1ab2028c96d00a11b566a38e1509e23862369c37311c11b3e309830080a3014433c86458c8a35822c4c5891ab91ae683281ea8b0f13cc2c3405180a21ab66ff84f51a6d19c613480268b1313d4718458588d613b426740518b12161423584850c7604740b7819b21b602a4028458589da1612028c5810b462bbc2f282d700a219c4340cff50c5519c60f090c70c55191627984ef1ab5175627984ef1ab116fe77085ea8b63105439391e48b2b392439683668b13158427285848b0f13bc69a45859a7213c4700457789ca38da2b0c4e51c09154e4e68449138114f62bc85810bcd023e076808f10b22b920e3c85f038e34a229dc42901d9147e2e4913e8a3b38bc71c85231b35014e029894709ae252a12cc5a123c2096228bc517035606a45ff4517997e06b45df4515880e10da1fcc0ed07f20fb458d450783e20de46a3448785b20b6c039406589ae019223dc37106de22ea22dc37306ee22ba220c6490ac2191a21fc4d707b510d62cb9050886718c430b8ebb1e41109605d82c080cb17dc1b9888d07661e0425f868500c9106680785e487cf0dbc8ff43db9dc23b8c32343d98b762a621e8c78111190f0e477844911f90abe3ec82ae877f39b469f80b48113011404443ab82b638a21c5cd5d199a06a4606436b8c8a19221b0c3ef07b50a2e1458bc919b90d5e1b48e9a86a71d641ec86be86a31a6c3e3412981e604a2192c80b1ac50c86562832a860b035c74243018b6a26f2081c60d02050a2e0af8abe84fb165c7a84129827204a213cc1d113d904ae09b812a8067154c01942598c1a2a9a069c0d30e19093e5558dba84430dd443f42138aee162421e420f890e3dba0f5c07f162507568058dcc81d703ac5ce842b1c4505767658ed10ab104562168b8281d710b42148b94819b332486d40858c320fda019c2132045002e06880dd17e5001e00380011c81001e0058007030e00040058007006612040ff866b03b20d6c6a040338016001c0c3800b010a00ca026d05b1a7900ce0038157001600042e980cd0c4600cc333804d01d615d42c3924d247248dc862829481d700040058007019a174c019804d0a6e12e423e815702be18e4307835701d606243288291058e341412c917700e60b547c685950d7103ae18282551fed0136333800b03b2001c23e84811f4e000431c84fd162216a47a58357178e06043ad8279009900ce06686230065033623e84810c7241f43138189019a19ac3408aa50229033658e857d001e183c1858ff6803f046408390230422007a042c1d700021d6c7324055819a034c59e405389b613544b24037a132313a003c5d30002002c003803700a6021433384bb081618e408c80eb00aa0a2c13e8eef178d03ae003800b0232000401b80530ba6021433381831f4e) (q (ReplayFast.packedGroup 6 0xbc3ad806d091a070c6728bf300fe027465680f30342100c6e2908b09ca1a9425e81a6805f01246e681cf1b7607345f981c319ca00dc05b8dc7005e08c42908071080e100c065402f816e371c024806d091a02746568dcd0386339407981cd17e600fc01b81a1004a07f41008d6b005e08b44bc8dc515da01fc2038dc121160ea433e40cb9b8a37041d48360816f37340e18ce5013a32b407981a1027a02dc35f8126816f01b4246809d195a123c6e280b71b9e04f46e681c319ca03cc0e781cd17e600dc0d0800b214e35ac10088a5024e1aec36184e5097a07aa05bc405086214ac1f2406d9b9a070c67281a1013a32b4079806d1b8e080c35d81cd17e61afc354807f001602dc22480ca80e300dc576406d834237340e181cd00da00dc038804b15d901c66e681cd0016027465681c317e606846e280f903660fbc1a9807080db101c20180f8806f06fc656820f19ca06840368181006d01b60368333041e339469187e303121d2a065c69b0d6209345c08e6d019509360c69007189d083e7b5820f0197032c5f9420f80da0274656813b028208cc0d087af170222843a086bb0d7e1a6c54084471cd906fe04e806d0666083c6e641b39d4e032e0e68dcc80db36940368f6a80e31204627406d80d201c4036824d1b0e068406581bf030607045f9824f1701032e034807100da09346c38ce51b66063c0c88c4f170201e46e6809d195a07340e78bf31b76032c3a64141813a32b407980ef0efe339204ec7c3189e00b457b8fbf0a5a2fcc04e8aad0192039418e8b811b4a05046e58327064643e4384869d0d021a4204ecfbf17e602740e48dcc813b02bc6dd87c3189e05340fd80e517021f7c67280f10366372c216809d1fd2373425e8ea709461f723efc1851b651f0e0c78db28f5f06446d9477f8302313a3a7cff321f1027606b8079085a3f9c04e474b989e07c484c433b89323c6a0b6c74b0e9e0d94812816d155e382419d84ea8e970d943a7826b0e96081419d8e7b16e602b431e867905b6177c21b830f079621623b3c06f1c511d7e1e584368e9f09ac1b280ad15ba3f623a6c1b5152642ca2f3caf501d2179a36fc7710bc9157630d855c847b08f406c82d10dbe42da39bc8a920d51c7e538816106e2242472545ef84c21d9c2f785f310ca1f7a1e7c3cf1e15147e0e9903685572c9473d851f142239a4155838f2196202a28fc9831cf6283c309851f136e0aac17083732242185c5058439141a11444fc451f9cf6283c1b2826b1d8e23a41758e9906ba46f44a2815f140e0e0426b8736855726dc4a2836f104e283c3a68a090b2e147c213855b0ef6284434483a503e223a4155871f0cea283228fc945058e0b2c50685970ab6284433a851e8e9b283c4db89450e9e1d341658a0d20fa3df4382898314220fdc30b8a0b1e361fda3a6c74f06de1d34199833d2096260a3a7c5370a9e283487587550d07397c342868307cd1d36130862b0e9a28442ad85931efa28343a787af13051d3e2e186f11e663a943c48ef1054e2b4c505474d8e0a001c506471fa342202a388c2e3060d1c3e79083548d2f11a412a455d87ae13ec31a8461082a1d7c85d86970e221f9c2ae46d189ae35f425f46c98b26394a355c853043f115c22889fa816b0a8410f86ab01691b1e2db874c8d030fec1fa8dc7061e37020b9ca5702e627c4338c26d0ce1194e2bd82be8c1f166c2cb8a1c8ae3179481b44958ae20cb20d2c59b0b2e284a01ec37b007a0692006c00d09290a3e006828e8c170034364414f801a053a080c00d020118260069046838b00340e24603801a2f1a2f2c00d219916fe0068e0e8b5700343f9459d801a3fd22c6c00d143515f600687ea8aeb00345544569801a430a29fc00d15cd14ee00691608a0700342d54501801a3c1a27fc00d1d1113f600691a6894b003474344a1801a44b2106c00d0419041e0068106893f00348634425801a12821fcc00d1f110ec6006904886530034387430f801a3faa186c00d1f2d0c1e006874e81f7003407d42b1801a3a7a157c00d0b190956006860e848f003491842278b9647ea112c59d0bc907d6487808d116d038e3bf800d01c60aba0f1c37311b506f6006868082af003481a414b801a127a0a2c5c30f8504ce26b85be82330b54212409981321b1a073c13b01cd034e2dc80d28117022c1d840f78b9e0892076c61b0e3d039e11c833881a70dbc756409b805e06f2047c61b0ad1010e25284e4801b15d402186530019022607384d709b620b2006c089001a03b41dd8227011e04640c0889d0136039c26b853b1059026e044804b056201140768b17153e2a241d48c6c811f023c006408981360224187800d0112010c305830d24ba0462044c14b001a022404dc043001a03dc047c18d0231022625c8158808700340c78118801b010c8508119023e003484e81190a06140408b80a3004d010e0a586211606003607683bb023207d408c82551cf6052c006811901120a0c27f8501096e25e402181930c4218741fc80d30a76047c04d84f315922b6c54180d7048e0cdc04740d3831203b456b8afb047e2a2456081450856034a044c5750c9a003408c814b02ae12dc2be81330c4e062444e84b9011222541948b2d0182078c8d184e48267052c2ba864d001a04640ab840b02662cb429d8189248e227407384d71059) (ReplayFast.packedGroup 6 0x185c79083d70f061e0438e868509de124490985f10bee09a2127c0b100fa093c0d6427585d63d6a127c0b103d201f431f86790086016402b81fb00961fdc127827510a2185c2dd8aff1d8a200213ac04b008a1f2c1b9837700923b148f387c4849f02c402c805703d201f402181fb09be12f431f86790386012c3fb8049008a011c44f887310c20f5c3e58d97198e301467882a501a21ae453f41ad8b4a1392021c543228605bc0258ddb15461884021407d8162199414384bd09c2137433a824f000e016402b81fb00fa11443d5407d808a011c13a807d008a011c27781ac849f016402b81fb22ee012c00a8013002e00640228897243e1edc12781f107ae1bb440a81b517b50a1e05882870b4a139a143c0b103d2199433a84e31bb645dc02b804700ba0a1c42a884d10a221142c990370e7a0c3427d861b08c21fb434a8800850f02c40f486650cea138c1439177008e0a3444b88670d9240dc30987f4851b0a2c228886a85170f5c30d803b09ae2aec9048e550e561cb425984b10e8e1de43b18f3708a2114c11d87910a810a1e228887c84d337ac3ff41e99cf607a210ec2e1028907a60f488a308a221720f4c0b11cf619d42d2812502ff20ec224885c824b150c72884e4816309a473d8045008e0a3442e81e90f5620a414580b1100205e442684d7071502c602380450f560a2c00a8013068605fc2568845008a012c8bb88510f1e01240238a1f0f9a07c46448d0d1aa62f8410e821b07de0f5406880b1024907a61468e7b10ba09a491288451df62004173804b008e135c143815f210e1cbc39687251e661de4399830903d207b47b484f686130db43b242e797d22132146c269051a20d4173845117d221f2173c67504d10a3673d826908a21ff426b911511450a1e1c8906c84d339ec143828d04d2012c02284d724510a36134828d0b4a21ba146c8ab082a012c55884610f023b7c2a184c702be41b41b68679011e1fdc44d42879cf60a1c1368880850f169473d826900960114914826904da2224431808915621e0434284ef008a012c604861d18d2109c43a426990ba2184134826d109a0a1c2d28844850f17ac3088613109e2c2c3f6426d8f7e05bc2a1426990ba218442a825d964a16943f688450c2617ac3d6884d09b629e4412424f90d612b443e40cb8ba6015c02d829d0596032a126c4dd14f211c431d84b7241e1f5c0de83e31e4508e620a85f30bfe1b42118cb7d0671083e1738254840316bc157826d04d106fe26b856a8367135c43641a7893e18a20a0c09320221892095c2610ab904a60b0871f0ede3e6c26b8e7c824f1bc43c28fac81cf057c88140d986f20dc44e140a58b221854286409d86e23a2a04cc4f51a95015607281fa809f2f7417b4031814a0972005c4250661000e001800b034220a2005c00317fa011c5e1818f21322eb2001cbfd00062fdc0258c0700922fc40238bc30a5a2f9409c803100aa013c5d683090326062459e8bcb013200dc015800b0d7e2fb411a8ea080ab015406c8287005d013e0239099178500c60f88be480171d142828047178604e40058c030902303c2788c0a8017012c6038099005614b41d483c10e021a34027842f181d000e0238bc3001600c4001809d175902661f683f1180612046054003823e00c40058049008e2fc411c8bc302760ccc0258c0700b2015c02d87ef065e11a425484ab0902300c60783ed01ce2cf400180d5013218dc01740e783262ff2018c03117da039c1468bfc81cf0bd400b803117da002c024804717e208e45e1813b0096301c2968b3d0056039c5d6812b0d7e2ff4141802f01aa2c641f983ed182642d460140e781ce2f940c78bfc81cf2ff40188bed06660a0c83c40318016011c5e1813b05f22eb45fe818f032606245f28b3d179603fc607873b02523fb435d84d506a1002e01882f5008e2f0c0258c07091e302c19980170c4e002c6018481216a316a018c04b180e011c0248333065e2f0c6088bf1047204ec073832d0dce0b8c3c581268017011c0248333065e2f0c0258c0718222fc411c813b0062002c07386e7024f20fc5f2810f839e20a2005c0470666012419682e30096301c1d4803107de01245f88239008e2f0c09d805b0a5a2ff40878bed1fee0a0c146850500162cf4346842b1de9043e5fe82f9175a063c60784f317c9032e16e802e813b3dcc095407187f60524347402f819600bc7b38d23021e02740388fbb01c2054c0fd410f9ece348c04e807101963eec6e6810f20322e02087cc4f1ece348c04e8071019633947dd80e1005e434c6e58dc7200e1ad434f90e081973d9c3ef8d22816f059c87f810e80e3372c03884ef1b8d01c66e580b71ece348c01780711b9a10b40658499024e2fcc7538fe8824f3d9c691802f21b1032e7b38d23016e00bc0658e8281f33cd404940cb885a37347b38d23013a32b4017806b01c243545f9835f1fd2339475381811e4902de6d98f671a4602746568da502763d9c691802f031e064486c8c4f170205043a78bf280e32e040728e8280db1134750402f805e3daa01bc1391fa100be0d0809d195a00bc35386bd21361f0c627402f834237340e681c319ca073c6dd802f1b0e2fcc152800b15f100be024803715da00bc14e809d195a37340e18ce501e607345f981a100da371c09e800b1f9a2be2036cdcd039a))) (q (q (ReplayFast.packedGroup 6 0x355a191c309127a0abc16e86670cca24cc22489310b42179a184c24d000e0abc16e8665060e0bee18a8628855f445415742e788a224f216ed0cb055f24f4152c45112650a86230843285030a0480f428d80fa0c3a145c22108b50a1e1b883a2850b03ec083819484eb3ff430f86da84db0de43694269829a38a2124cb1d05220924197425d8262459a12cc1f106e20e8c41786fa849f0dbc1bd82cb0d061bec27983a48477195c8b54151896e05442f2420f808a0fe2001c003041d0806001820082db000c0b64173800605ca11ac0030ce1086e00188de83d3000c23941d980060e220d6c0030c1506a6001851680a3000c028418b80061bf20bfc00304b105c60018486819b000c066401f8006007a002c0030009056600181708273000c2d34125800640c2087c00315dd032e0018aec8163000c29f408980062b8203ec003158901ce001886880db000c55c405d800619ca02dc00309a10166001888a80af000c40d404f80061d22025c003154101260018158808f000c3b5404580062a42021c003151d009e00180268077000c0394037a10e130c20982aa803312cc0f984f6802f1954769870e802b38d490c8e2e802739444184003808600dc01d8013000611444304003808600dc01d80130032011c0248003109a01944008eab09d60972001c017008600dc01d8013003202b4022804b0846032c00a80028093005c05680450096005c2118019008600dc01d80130196000c6ee885d002b489c00a84eb03420efa00bc043006e00ec0098049009e005c41d85ad0c9a20ea024c043006e00ec0098049009f115c4124049803218fc0448043006e00ec0098ee5002e20b2023c019008600dc01d80130196015c02d82dd0faa011c3e480170f99011e5b987c500ca37743f040198076093c021803700763ebc0094017808600dc01d844b0025005602580451735004e00987611145004e45380150026005c00c921f008e10fc43e84491ca220da023c05900ae062c3db403b806e010c027803b00922154720806d008e0172036c4e30f55011e02c805703f6138c003804b008e043c6608e111eca385a024c04900b2015c00a8013008a011c0d081fb10aa0c9407f86af00bb001c322404f808600dc01d804f00960114001817f244e043c036404f808600dc01d804b008a000c036845107221eda024c38704e900ee01d836d04e900ee024803b06da013c02e807d06e21e6203ec7cd22ee1f6c8d291010fa20a2c3ea405d807601241b7804f86da45dc3e280fd0cda20041ba87a109c24694402828b1005012601d80490f8a032c4094049807601241b787e080930db42cf403b86da18e454b8c710ba2099c1574037808600dc027803b186e21841bb87cd152e31c42808373100100ee01b8043009638441f78045000603440248d95008e330402e804f0ba600ec03e8c61005a04dc058845d0aa21c6411b82350d3600bc6bd8e6d050a2e42058c4db1c3501f601b8043009638441f780450006011c660804f0ba602c403e8e0d09021b32058c0d108ba1c5c38c86a30d363acc7368ced030e2e4203ec4291c350176027804300f9013e01b813918e22a5c2808043008a000c025806d024a06d402e80b10f7620648d08373009d04e60258043006e0114001806d035a0a9402e80b10fc1049602280030096011c092405d806e010c0258045008e000c036805d036a049202ec139035a0114001804b00da0a940d487990eb601720d4d1a1035a0114001804b00da0a9491384e502de06a43f2837302f61f120d4c16f152e436a09cc1ad008a000c025806d054a30dc09c805d80b2015c02d805d0f7a1e6454b8c710a020dcc3d04139986e06b40228003009601b4152922709be1d643f287d500ca48bc3e2406d8886384201bc043006e01b403ed10f10b901b603e8037009e010c05891a103b21eea027c043221e22aa01bc07d00860114001805900ae016c02e8037009e06a4430404f806e010c022800306da17244e9806d035a04e40ec87b30b2e18440f486ff06661d6c1b68049008e1e6419682df009d07a60248045058e0a84329879883b3016402b818b83f605fa09cc759008a000c17d881c80db1eac02180450006016402b804703f603fc02681f101a206240c58b68806f010c8d0807d10c20e3402181ad008a012c91381cf1e06036c0ec87f7113e1e540d0803b008e1f9410d81e9199633cc09c803700da1afa0f4c0450886000a0d6c0450006012c02484431b3106a63de80b30eb21f920bfc04500963c0c0018047035204962218cca8163010c887407d86da010c0258049008a1fdc03e922704d221443c0851d0d0a153c427910f10ba195490e826d109901f632a8125008601f4887817e80fb19540d64043816207a431f807d0cf2010c0d6c10f047606b2134cf21187e214211dc23b049f39442a1423b849e0db402587f70ba6169411d826908922182134c26908922142134cf210f021a147d4423b809600ec4218833104a0aac3c6864315e60f5c4ee8d51047611342299264849f0db402587f70c7e0a1c2a184df02de394486d84db108620cc41282ab1de22bcc3c4853709e61a2478c8726808707a431f807d0cf202c402c8057008607ec127828704d2136c7288842850f0224092c5a5024909a602c805703f6012c3fb84df1ca2136c41988250556) (ReplayFast.packedGroup 6 0xcf47c785db06b211f40a041dd860e0bbc17680cc82831254188404782be011a044cc37160e19a430885970c1a0bb418a80890bb6189c0a08059099614dc7f781dc87bf013c43f43dd80fa0c1a1eac53b1cea05dc03e43c1826205341af43b382620d7a1d4c46b0dc6062404443a786e2320a1c5c37306ee0a2a08ac1152296378a1c4cef1119907be0f78337074502f61b98388806305ac05e803087130de44604359863a1b7c24b815683c70de40f1435386d201fa082c36500fd01b630682ed020a01b2007c5d11f02003a19dc0d709090cc62e083b286533d5451b4313823e0da40ce42f385ce0a2a0ccc05d14bd065e02e8916811706640cb81930116122a120c2411e4e02b421b841b082e0bca147c369133d08ae2dc85b7125107a61118dd107363672045c08b051d01be2e99004804f152c037806b0b9e1fa40f483dd0456009a09bc5750bc9043620f802680bf3c9c056805e805b04dc01f802d021909ce08785e884bb063c03f414d829a097471e826f04e60bbc55b42fb82e244fa179c07d04190ba6234858c858b0bb48e542c38b9e3c7a110c2211dae2392061c35901850a6e12a847d0c5509de92c925b145509c62d18298849704b4013423782e2178a119c4e91c6d080629a90730a6107ae308831283bb11dc1dc41b18c760d4a0d5c63504e1068e8ce8330816b08dc05a418b815a062a0bfc2e902fd05361c682c48247181410040f986f2116a079c417208103be31e82f281c30e0c13b40db829a15f206bc4b9097600ea068c98b13820fdc4a540c988d2040a062c4b70c721a5c33a82fb219501fe44c804d9c12077465e807f18ba03bc09b80c9018a013443c818317fa2e343a78e06809b031406481dd01c20684732804c818b077465e807f18ba33ac06280d71a79031667580c901c2077465e81af03622ff40628df281930a7403f8c5d03ba32f40648d3d01a233ac06bc1a32131034614e80d101ae032469e81dd197a075c06d80e081af032406b40e180fe31740ee90991979032606481dd197a01fc62e80ef026e438c5fe80e10342070c67586b315f1038603f8c5d03ba32f486980e51dfe2e3206dc1ab049637ca068c0c903ba32f403f8c5d01de04dc01f869307de0fd46fe833b1bf1032606d8d3d0192034486981cd17f9035e0ee8cbd00fe3174026909880ff0e2c1c483c119d601fc06480e101ca2ff45c680d71c0603cc2218dfd1e3637e407c86bb0d3642ba07cc3c119d601fc1c480e117fa035c70181dd197a04f40d78fd081e7077465e813d0585035e1e08ceb071201fc07080e50e762e345fe838b03ba32f42408df9172e4084221829b1bfa0e9c864407f9c12381c06b8bfd01a20f04675807f1132077465e84811bf203cc1d48b8d217e3f940f540f38712035c5fe83c119d6077465e84bd01e6430419440f38712226406b8bfd0716110c27384e51bfa073c07c40d79132077465e83c119d603cc1c583891c0e38240e6818d09022e346fc8437172e01e406b83f5215a0aac34c869b0d82048c0b384bd0ca20302091c389031a2e34015815303ba32f401f812303621a346f982330c6e224c01d802f08161cfa125d27b0572092c017438b91320f546fc83891c0e382424c8dfd030206346758b8d00f210bc06b838b217d0f562408898878306041c443a9831a0e2669e84f31c0d07760ee8e08865306345c6424b846e36420eecb0503ba072444c83292151077669e81dd0496380a0eec1dd1f4e06620eec389160a07746f9856910710e2e34e870721dd0e2624d8e031a7a092e2788e068097092c025438782961e5a1bdc41508c21b421b0c2d71d560d841bd8387071211244e543899cf60b5c1c48449148d0e2616b92630ede29c42248e471f9e29221c3ce7b144e28a450089bf06e6170432e87810d0a20bc213898900ba28721bdceab08ae0dec3b78e4714e235e42288fcf14090dee22b8e7b05ae0e1c8018b2508a226021b0ce7b05ae0b1c1b0837b070f289c2288a0286f7112422b8a4686c346cc8c8836108ae164c8c885d10c72099c155845113f6135c2308ac30eee1dbc3988725097e103c2b38e3f0bae47bc29c918d13fd0d861b08a0d1402285423084150da24144309860f00ba26221b0c449146e2cbc517435f9e162b8c767435388e2415c25484df02950b162e7822f1c7a097416283df017a01f21a8cf410ea10ce623c8026866302b48f38e9b064f0b5c13391cc864b18cc20a86c68013002484a42f388de0bcc12a432391c6248445e912711a10c260b984a4844b153c11242e7884636f416ec38f21950a9626b844085170a2c16e893506120a9449e89ef127e0b9c3b78e470e4a0abc4a084d71ce624ca173c2a5127a0c8c49c904512620b9c6f5432385ba24d4145921d061346e449b42dd855e250473d893f0c320c2449e8f110f021a1416e43099cf624fc157894105ce17ac49b828b1ca224c4224893285cf184c3088927161624e2145ce7b12660abc4a0828b127e30fc3c08685061224c4173893f208a109c49c42dda0060b72184cdeb158e184c22b8939124e2c2c49e42af92660abc49b863905ce432c88a86750e0a24e4184893f0b2e184419184e31ca624d2191c4e708d2127c3cb43098c9e0b9a16ecb25124d0abe5f482af115e07c416e8323061224f43328933049a24d42ed80fd0282)) (q (ReplayFast.packedGroup 6 0x7a078c0eb11aa01a44e180f11eaa26d2078c0eb11aa07c42218069138603646bc89bf0f021e243428689084e0e8c4dd8333096e020a075c311017702ec4dc40e58d0a0a9205dc0691386110c21f89b4816f135c68887351dbe1a141a84069816e01a44dc85c90cea0c1c05d80530dd612ec11b40bb8e0a26ec4da867501760aac22185370a8e03f43b187430e720222034c06911aa07c42218d7909ae26fc33a90cb0e0a0db44dd8f370ef21dec34386891a2212bc7d88628817735e406289be80d301a45f489b8816f36044df4069888601a41558461136a135c67e872d0ef235e44df87051e6e26ea034c4e31af244544df40538c560f1431240359e460f2402c402380462c944d1402385ea008c0b68277006a0d942b04035848e008e0118a6d08a228ea011c9e3004609844b3856304be126c30985a305ae0bdc01a877706da1d1c8f380690432462c19382931476064c75c867714a100d64f1802304c2259c2b1825f05c2126c30982f7105e3c5c3bb8735162a00d41998337087229a40298083016e298a029c49b0c26008c2b182f70eea1b944f1826304ca0b8444188870bce12bc25b8a5122b203d4231867f00121b1417f816700a607c413b84f6816f0b5c2d1862b0a6e44e410483270526081c05181930435020e2a7862a806b126c30980230ac60bdc3ba86e513c620bc37d82e11e2e174c13083a107460e7c11e82fc8047278c01186f10eee0ad45be89670936400c5368069006a109c531406986da479c16b85cb05ea089474d402393c60b8424d86130bce1cc40348209017629b42c990030bfa1dd43b786e514e20e7c17f82b516fa0cdc078896706da0dc4133802314d2442c04180b681771d1c24d82f501ca0ad45be896706da0dc48f38b09122a08648c58e9b017613ec51d85bd10e23ae450c8a51079a153c1ef40e585c2126c30980e480d3278c170849b0c2601a45be80e58dde3ccc3bd82f7084e166c5318a190dca04e2034c73113c60db41b7896704ce01a4536802314d213ec07240238936164c0118f2a81cb126c801876f0b26179c2d9910b081e28ec4388f27143101a64b3849b064e479c056918b1476286427d85bd10e1014e17a849b041200d45318597015a05b419389e32382259a011c5b71475006e011801b025e0c82025c04b04ba11f408a818d01d6120407284370c3a1884074806903f2063c08f913b00a61c3491f8007039d014e580805304aa08148724115809606040fc81dd09cd03ae025825d0c42120407480e5148204541cb80eb01ca072c33a81f909d9072e91f8665031e288a075c04b09020394075418d83021efa06fcd851665014e11f8cb91bea2e2c6ea813b0609012e0c6818f21a6072c24081170972035c12e862100a6001c33a8be90096193c39082488097054c0c681cb031e012c19787f1001e037a029c25d0c42035c25c818d031e072c02987210492012c197405384ba48fc0c6818f1f16072c0c784b904ba0a6c3108def08fa060426781170316014c42f429ba47e054c0b8405384ee0ddc02942738c2617aa0e7ca1509ae11720e5c18f0396073c0a984b902e1072e8698153039e06340e081cb090211f41de857f0b0616042e38097012609cc1dc86210bb20a6a1dec153077a073a14dc07d05350ef608783bc839f434c0e7807f247e198c8cd464f886e03ac50a845d09ae38120bfc17f1f0519360988cce8673117422484c285cf0b9c4df40038c760ce400140d19cf60342191ce7b0645190e73d91e88c7f39ec40446379cf625d22a9ce7b0aa5014e73d805284ef39ec13b40c19cf60302307ce7b0ff5049673d81248c1739ec8f146059cf6317a2fbce7b0f39179e73d87c08bc739ec42d45db9cf6215a2d6ce7b14e9169e73d89648b4b39ec4b7459f9cf624ba2c6ce7b12bd162e73d89cc8afb39ec518456b9cf623fa2b4ce7b1329157673d88bc8aa339ec4eb45439cf625f22a0ce7b102d14fe73d89128a5b39ec4f045219cf6293a28ece7b14cd146e73d89ae8a2f39ec49245059cf6238a280ce7b123d13d673d8a4289e739ec49044f19cf6255a277ce7b13ed137e73d8a7a89a339ec52c44c39cf6291a256ce7b12e112ae73d8a4a895339ec51544a39cf629f224fce7b13e5126e73d8a6e893339ec53544979cf629da24ace7b1365124673d88d0891f39ec4cc44879cf6268223cce7b135911ce73d8a0288bb39ec513445b9cf6252a229ce7b11e1113673d8a16888f39ec4c544439cf62702220ce7b144910ce73d8a60886339ec48c442f9cf625a2216ce7b147d10ae73d89a6885339ec4f4442581aa3d8a1e2c3c50c420ea2202c63b04ce1ee40e282bc87e70bb402d43c58c423c8c18383f3078a0bb417783dd02ee03321f9c6210dc60fcc310861f080a102e0c08586880b295c86d90bd0af2146a201c17707b90fce30f81dd02ee0c1c1818891079201f21f8c1cf1d050ede20e841f07b904361db847902190fbe176917087db17047a3914087cb3d140878142873b08a437b439982ea39ba1acc4650136143a06cc37301b22352128cdab073634d2111c2511fed07a611181e907320e746d341438c4e1bac027413f827e050c6a1431182de0772110c58b0b02107c20e91c900fa1ee423c825481f303e411040bd817a234c1b8897e81173abc0454141986e468431c83b105c6) (ReplayFast.packedGroup 6 0x127c279837109861344002815f007e12b404a8499093a118420a912b1d86125c395861b0b62128c2e8838f04ce201a04ac03f095a130c05f84f3093e00140f8809509da48fc71781e522560fa204ac37109a200140af875b071e287c1e284c90762146c74586f10de61d1c36581b7024209d404a87b5092d00fe24f84f3098600140af9210800b032406180050672033c01f84a3143e03540ed80b481ab00fc25185d10f4a0e4431c81e1025a083a067c03f0946287c0e48339016b00fc25185d10f4a18e410780fb08de43da002c03f0946030c067849f0722134431c84ad06de02d428d82b50de629c439686f91c92117406a81ed074a0e8c1638333015a0ac4807818b2336063c0e481cd1c56001206ac0c3095a033c24f80b50a360ad4379872d09a2392422e803f094618e412040b5807e128c26184ad0b8a033c24f826106de0e4426884610c720b8c1d8833d206e3ffc0908219016a125c80e822d01b6035415386d91dbe392422e811f20aa010a06ac2c706d207a2067c03f1cd2128a061c03f094613cc06181611cd2127a061c4f309a200fc2518e69164a127c28d83711d161bcc3968ec3082a130a01fc4c3007e033c25680c309e60e3432a863f247e1db470e40cf898600fc067849f0b82134430c8ec90f02397c15a8b250a35033e061817b09e500fe32a8373007d030e726849f0b82134430c83791d921e0476f80c31d8603260ee84988187104420a845d14ae126205fc4d107a60f5c71e8496816b0f5c2de80ec8123104c20a8a0480f311442c5403f807e1c8c24f407788ae114423940579ffa1b6c3b881d8805b12dc02b862101be056c0fd806b1ff60154016804b0c4638a419980771e4a0cf4299852f062e08b42b98583061e439414a4077a1b2056c71485e900f201dc27681d480f3012c1da407786aa07b42769227011a29241bc86dc805b12dc310815b00ae38a401691d10cd611ac2c080bf09a5015e31086230dd607e4027404d8c6e0a2c1bb84ee807f128c1bb84ac805b224c1998621009a00b418a8307096e01ac02581f9030a139c79281af244e0232016c621009a12dc025831d0322188c449815b03da0fc40fd802d04ae00bc6088cd118ce033c5d0402d86da0ccc01d8aeb080e1454913831b07222e5c2998a050dba27fa005c03f00ae002c01681e916be345463e8c2301aa01fc30f86211a7609441228f1480af002c01f802d03d22b345af8d1518fa00ac06a807f0c3e18841e28d3b04a203ec12280911cd61a7469c805721262f544f28cd680af06d41514041842a145a005c1e9005a00fc68a804116be002c1518bd503a2066a005c03f005a345403f81e90c3e34ec56683c50082053c18f83191a12002c02b819b053e34cc29982790a460aec45c4041959a06840a58d38807f00b41cd807f03d218848788250805b00b40f48f5d1b4e2bf45c4807f005600fc58e80c30c4237b40a3861f078a37c4142824507fe109403c807719ce2fe44f28dee807f010401f8d8f063e32d2016cd171a9607a430f8d49048a18846a183c516c2035401583eb159e2c7414880b518fe00fc09e842500f201dc66c8bd7020e00b406189e51a8d00b61f582f5061600b461240b583d20f14310861f067a07a41488b1d1a2e35241228b6100560fac56780c3063e342c0de8041016a30940ca813f04f2109403b8bd6816b0c7c6858b6108fe03240cd90e5034207440fe80b517ad09762cd87d91909085610a814109e5092622b8452845f0bbc176820e842b085406284e72229085610a85c906110856046844908a50506228808d842a05042b5822f11ee135c323876f05d602347d08900845f46fc0a04215828215ac308861311f2085446241418492240446b87a90f4e15ac11788b3049e0dbc47e87050cea23e40a0859722222312117c249120208bc50f82dd09ce23f422b84fd11cd08be12489010c7215ac46b846904ba0db41b788b30b5641642e888c511ee184c17084d70422191c79987770ede1c947bb83450d2e031444782ef11fa164c11788fb09f616cc587820f11cd08be3ad822f0d4209d212ec2491202235c31c825d0ad611a431c8697049a23dc26b886d116603142e8888f05de083c1e1424991ae15ac1b9806511ee092431d811504bb16ac46242498caa15ac47a84ed0c3229e432d88e70f02166c3d8408d9c8e29c47908fc31f9e23ec459808d11ad07d67908fc303e908fe07280650f023c4a09cc139087224441ed88fc8273195407c823d11b604e445b423d81ca0f420d7cc1119ea06bc6164237916a0234482422980a618a42a7923e82eb166c26d836a82071c8c1c18e99031205d40818229043508963bd87891cc50846397877b054907ce1b98114839f057c0ee41cb86de46ba0dfc67700a106b616d893a80673a641758033073208440d6413784da27d2091c63b023604da022c475008a048a0c6c07f196a199465d41678c3606fa09cc5c301e22bfc3b785ed0c8d04be2e08f2e822b20bc3c08fad1e5a398a019c26b0b5200cc75b912e81e309841be85c30cb100265be83a304c607cc00440e59dbe039205fc183030a02fa007c00f017d03ae592856881b3184c3088976803f110c03489c301d6036446a80bb0c7635e44df81f101e20aac78487810f121a143448427074626ec19981dd0a32153c04181770902)))) (q (q (ReplayFast.packedGroup 6 0x2d601980b4812b01a40198095016b25ec73489b0812b01a4019809513ea48fc0824095800a184c04c877b0d121de434380690032025424680b503e234441d183a5066e0cd406e83fb1cd2203c40884b4816b001426b80168133005c00284d70c8d025673480050c26006400b880f1022275426b80e503e202dc5978f750df60e8c1d284b109661dbc19a80dd0e4a482438d40698032005c09480048067006400b800506f2272400c8033002e12f40028769017620344f383ed139500ce03487810d0a001400b8ecd084e0d940ac816d00662872034c2eb0032068400283811e423c24123830d01de257452a8ad50205006e26b823c8033006400d87f9003201a425b8f0a80d30064034923f0f2d01a600c801b096e11a491f922d0812096c06581311d9e0ebc1f1848502aa01a456f80b080d305ac05c8e2a803700640028017011a10fc491863904223ccc23483b1119e39a447082b51176174434b888f05de083c22488ee8033006c73480188037006400b8005003628bc4ea82111e661124002801704720f9c4ae85d10c720aac4068a530b2e414422f822f04a9006e00b8005165e118400d8a01101a28f430886d1081e3c9a00dc005002e2cbc1bd80050c22184c5928098803348fc00b84bd000a135c2bb4017802e00648dc824d003646fc034809513ea001491f806d04b102560028379247e07c4112868900e30e8c036c3330f2d01a60028575136225ec32b823b0ede030c04c401b8aea233c00d8923048e0014470826d0229006e0028575119e137450f8e6914f222ec47081cb11dd006600b824713be006c00c87f914d9006e00b824713be24441b8846900e21e0400d83b1065229b200dc017048e277c1b880710df60014234899f0c2601b43b78a71056a258c0f8828706661e5c91f86390ba20e3c447801b146e083c2248a14803302d43b78e4701e2258c0a68f2114c9005e0348a4d016a1dd43b7871d1c8e00644ef830d08be39a45368619002e46c40708962803301a404a815f016a1dec34487790d0e1dbc538834b017e258c31c801922fa17441c987a502d2075c1078361058102fe002910314d901b6002842705ee297c2cd806c812b01a405f8e6913be02d4064868500d202d43b78a710df61cd400c4071800a1a1441784270332267a00cc069122207c4526800510ee21ec1b883a3074a006450a880d14be025406a80cf00e1035603482c909ce45f2067c639026a04ec19b85e5051e0632038c24300e21a3a04ac3f507fa09f2038c2430dc21ba4118826105a1006612184db02ea00641fd80dd00e21ba404a40c98ede29c43bb8ea50eea02fc0028a4d072228dc73489df019211b42498a650b9a44ac1008963043208b42e283e704c20dbc15680430be602bc12e8e2b142903264ef876f14e218e41d8899f056a258c2e887a504aa0bbc10786aa817f00145268a6d016a1dbc7238a711e123f3c488817b13bd02d6002842724c6297c036c80d142901a603480bf02be0324483800503e205e44ea910314b628bc05a806c819305bc05fca57145e11241554069862201a48df80bf13ea11ac31d80c914e6033c30489b0819f0014213876f14e2248c1b881cf1d1503264918371000a2034514859b00ba26c430982e1039e3c5a05fc00504da02fc4708821119e1df448e8a9b032d02fe0028f090f021a1421380c3017e295c406815f2206279a061c00508d618ec2cd82f70c2618240ee80e712f502fe0028685084e26fc50e882100ba02664c4880d134901a6734846b076201a446783c3000a2384170861314ae20340af89170b2e3c5c27e809880d339a405f89cb08923cfc03440bf83e202fc036c37101861124036875b1e7e2522036c371060e077416f82ed02be01b402c83490cc219943798a710d961be40dc83a5015e0b1c4f882c11291030e0028e6908d60ec431d89551326174450f861305c207740af8f170b1e099c30140bf86e211ac1d88005016a0c1c0ee899305da0164888859b13e2280205ac1cf1cfd026623d82af06ea238204ac2430462098480d403f826e1c8c4b94005816a13cc04a849f007e126404c84a3000a12b41a784c2800b0e3c0024099807e126404a849f013202d60028391000a025424f84a3247e01fc1c684ad043a0da428d40998ed213ca002c095093e00fc24c8005016a0264279837102c207c466c8d8b19cd026604c8005096e11a400284e30262129a04cc095093e0014251923f06e601fc25b84691dce026205ac0b509e602fc0af8095093e00fc24c80050186138c25183310985030e6f78185096e1b5205fc095093e00141b9836f0946464425640b5812a127c002837103e202d433b81811a5d02d652e8004812b39a405a8e4d02be0254279803f0932128c1bc83670e5a19040b6845c816b0d8c05a923f00fd02d617282e9000902569178004807f00fc2798005012a128c26180bf02be15d428d83791eaa1e0472f8e8b016902fe04a803f0e6e0ce205ac179093d02561268004807f46e4002c00502be13442618095094600fc3818498807f00fc0bc8004812b39a401fc4c3000a057c268849f007e025424c841520d21cac394872f0e5a3ccc3c3812f09460e4405a851b05c20ad41a684ad04be444c2e88a1f100e074c13a8496816b0e4400284d10762124c24b851f203902560b78004807f) (q (ReplayFast.packedGroup 6 0x4ac1758247060e0c3c10684e9018218ac632814f21323332046c07300062c941758247060e0234465890d04e6240a046c0030c22109c3b78e471e423f0c0fa85eb046d01ce0a08003007a23941758247060e0c34485802308be2cbc479812b123610d40464059896e11a403f8ee70c89011e022876f1c8e00f430c91b11e420a2c08380fc808b000c01e842724c62374095801e8083236c09c823e807b016401e8045008e010401140478006135c2758b26808b011c02c80e7007a000c022891500e61a5c592890b11a61184108861305c21b44799840f07ce04bc45f40738006245426b82df05da0bbc17188d31eea1dbc53883e7117e0324107808d089223ca022c03d00832c94020401987f20064273841b082e01140584059808e023422880de808f011c01e805923a20db403f83690eb601cc05188ad014a000c2c985ef0119028e01e80470eb6000c03f836900b247441b680730c5e184c17080a3116a118405291d30eea456445c84e71e61029627380ee814706cc00140738006232445b91110b2e164c48680c302b1016602381410189011e01e83530082245404180028083000c1b98065022a232201ec141007a011c020836d01e50106020800300b201cc26d88b12222165c09f88ec80e7000c1708613039e3c3a020c38f008101660618072808f00f417080030c260d0c02381370e6e03e40af81f31e2e165c8f9891a808f00f4001834300b203e44178781008e30fc0464047800623cc8d788be807b0d0c001803d0e22011c46980bd0146230c2cd92630ab61dbc4568e47020e0e22051c8d3026e1cdc456815f1355011e05f80030186066409f88ad1196023413085c5084e1a2c3b7840f14e2011c1a5407382e604c201ec03d0006136c592879f0f36230c1278a57115a057c27e910311a500f60018ac30eee3a94039803d08ae3cfc3d1407380062b0c3b78a71014601cc2f981cf0691028e1b68373014618ec2ba8369023615c2039c00315861dbc538807302be0d242fc91ab014901ce00180730f5a029659280a3915a234c27e86b680e72c944638e75011a112446140418c7608840974003814a18ec0208215000601cc2da80a30bea11c425b80e7034d01ce0938343042a000c1ca80a500b318ec1db812e8007049c02c849105c202940208073078a000c0c781450ab9000e0398333024e0d0c001805900820dcc052863b0b6a065c05185f508e212dc029853b111e167429b82ef062e1dcc20285cf0a0101ce03980410b6a028c2fa81bd0f2d028e02c84910082049c0528619012f073c58f407380e60854052863b0c5621fc0a8832b09da0fca039c12700b2124402083730a6e03842808617238a0fdc10c81b680b31c440524003824e0d0c052863b042a01cc248833d05c618240918f8d065a11dc74b83ef00b2000c086839505720adc051809680e70294183812700fe010417682ef037a01cc10e855c837b08540734073814a18ec039812e824f14148df80a5837a072c592804106e606f4052821509220874093855d0e8e041c2808469096e042409d81c9063a13ac90741c9808206f40528373024e1d1c248821d0aba041c28086170a7e0b843008469096e042409d81c90b76079c0b181651e862c54002862b086214dc35681cd8c2a0d620e4c1bd0082149c2948537063a18aa084c2190a4e14a429b8108814b092402085b50c6207240e680a50aba023461f87850f02397c0e8850504c20ad47cf84911ce210c20e8c2470379029613381cd039201042da808d187e1e1438a8731014a14048848ffd1c7a10c429b83d30b22156422282c7015e0b0a052c041039a30fc3c28b15037a12dc1e780a50a7210c20e6c04106da0dcc7d185048397091c28241c98a7e105404641bd8a7e01042fa81bd0c9602320dec0c1037a1414592816c837b14fc2fa8461008218641b9865b0f0606f45928490837b01042fa86190c620b844248431028204aa052c469164a0f3c248848308620eec05241b782761572041c4bd09ae13ac71b400f8ba6003a002c083000905fe0bf8004835b06b40024089811200120dac3e5000906be1138004834709c4002419b85f60012062c0c50009066616e8004832f174c1914195834600120c8c3270009063e3ac8004831b15ec002417ba38e00120bac419000905c629e800482df1754002416b82e2001200bc017000905a689f800482b7390c002415993a600120aacb350009052e2a48004824b0494002410f821e00120a3c7f7000904fe38280048277479c002413789fe001209ad1a1000904c62528004825f1284002412da22a0012095d0450009041e21c80048207174c68240fb8a320012079d0cb000900a6014800481e3181c00240ef960e0012076c54f0009039e2e9923e81c3151c00240df8cea001206dc5df000903562ee8004819f176400240c98b960012061c5c9000902fe2d180048177168400240b98aae001205bc555000902d616b800481330b6400240958bc20012034c5e9000900661378018807f11b407940338b8a04aa00cc01d2391005e2d0843a800b2c9403480330032068400b8005012a0dd405a8613007e27d4145863905ce287c04c877909ae07c434384f7095e0e142d78f2723c20d6c03e8696807f00640d0837500d200cc7348973007e3a640c28019002e001491f84d71c3d) (ReplayFast.packedGroup 6 0x1c9402e801f0c7a0dd44a6872305d6057c34b803680bf010401a805b0ef61a243bc86870ede1c9450c805d003e20f4420804b000634440f883a50746090c0a480dd07f612d472790868097012c02ec05d0006017c02080350622286413b805b0ede1c94048875080b7010401a8f75084e016c4c6405f855600d4020805d000646e413b84b708d23db44c68f750ede29c415a83c112990176020803500ba04a450c405d80ba01040d084ed0b0a05dc89a83dc80bb010401a81291432010401a84b71e46014c1dd853707c609f40d882291441016e02e8a2080830104023c0df026a002a020c00b1cd2007c2c98451008246448d98393055627ec26b84610c9203943ba876f0eaa1c943a88567008e2c944c040478b2618bc30982e122b22b644ff4035806a016c02383651c9a001403f405b9d8e00d2028c3790005011e01a865501ce041201ac01f06e62c94023801f022a014402d82ab006a01944c2403588e218ec44784b7006a0772028c05b0556007c02f8575008e08947998fcf0f021a1421380510abd017e023801f022a261c11284271e663f4c3b7405b964a011c00f81151302011c0998047003e04545928985039e3972028c4d71425011e03b8b25088e011c0018051003e08743b4845b089a041c22085bb0c2e025a028c04700061954028845b1d320e0c39191ad030a141c12384e880a30bac023800306f207c41c087870d9639bc0af81b9016611ca023c04700973b1c00f4047808e0aac30c8b2506860dcc068810706221104226808f08e5011e5928447245e007c02386170882041c10e845a808f48bc023801f164a111c1fb81af08b5011e00f8373164a111c29b80e10882185c8e283f70432116c017c38d0275009e0ef813a804b18e42e883f880430de400d4019891e0f5c23c400b804a2c94010800b0006009c801877b0d1200641ba81f1242d00667348639005e0a2c17985d1071e287c00c801e805f009c801876f14e218e4001904d005e17441c78a1f0032087a017c45112a1009e00086b680430084012c00b0cbe077437183a9081500860058639004217441c78a1f08a2115c00c8472804339a4001807908a213c40f8807501d5002e005812d018a139a00ec1170435003605a8fca801704fc061812d0016003400e84cb0c72008406f816880430714080819e803b11ac0618a5721b615e420e82a902de1222006c12d09c2002c061846b01be1b8c1d58489003a0614006401d94ae436c2bc841d20861d9c0b7400b803a2fa408e80030042061c0c4802500b61374855800a804b11ac31c888e801700940398a8d0015009623580210312009402384cc804b132c096402197d2045c00e80c30c72436c3df80cd0af2107c26e913b004a199401040258006044c06380e302f9008689d80030c7203fc2bc80e302e1007606181530302295c5f490db0f7e38a42bc841d09ba05bc0258f22800b0d9406f826b000a00740bd8187037e0074002817901be188425b84e90cf5007604c826b035a035c00280df048e0142002c26b035a02fc7fd81810f26060c74190d304d2068c0028110801b06340d690d2800302b400083bb086d00060068001058e05b40518591003a14dc13e8543092a0dcc2ac815d0eae17b4385850c803b000400e82d305aa035c010401d815a16bc00e80211e4e10dc8f08f59082e0a3200ec00d00020b1c0b680a30a6e3c9c20788850039008600680e70c490036007800104f60b1c0b680a3015a16bc31c865f001a01bc21b83bb004211a433b8ee703120902010c22b0b2200842eb87570eaa1d4c75f86850dae109c2a1859f0ad2123c04580d31d7a082a010c5370a7218ac043847901fa24b4199836f0dfd00762c884f904fa175c2a1859f03561d4a006c00f0002197c31c82830ba20fe420d800d022e081c107400d840e086a000c063101a02b42d7800104ce03dc14a82171fee009400e80210f8e009c7ac869707c10006031800f0146203405685af00be0d5c00081ff087a084c83b853505e208140068f0a800308241dd85130b3e0b2c01780010112022c29b85310a6615fc34b8f1a81171644288903d228902267fb83030a99018e0568455015a018c21b40018002039a031c3c70776003c13f880d06ae08240b680a30b2202b42d78513011214443858757228a181479f900f23c23d6415e82bf00fa0c3c106838d21ce022c22c821a801f003c01ec0e700fd003e40680ad0cbe003c01e829100c6094c315400f8162197c1c2863902da02b42d780e9001e02940ce86e30a0607040e1866e814b02b431c880d0b5e045c05240b18cbe0e1431c880d015a16bc0cf82850316029611a82990446083421b40a3901a11444c8408d84ce38f47fe852b02322a14815408988f214e42154073a36a0a2482f8c7c808f199403f4045938a2544423884b049d010600f881f1046093c4a1403d8b5e02b414b8508800705040208155028201040968003027e00f446e80c5084e1ddc58a84e701be0224183404180e60504001803d011a011c46c84b70082183c26b838507aa236a020c003007a023403980a311ba165c0a0804711b212dc23480450eee1d1c59288c10c26010402980e101fa1664084836d027603e2020c03d0282010400140a3807a050402388d9096e000c076812b00a6183c020408d828218f404680ed01f6))) (q (q (ReplayFast.packedGroup 6 0x14401d8053808a012e224801e8077000423484b70cee0474785805100f22b8c20084490296038401d804b003d010e000810700ba12dc23486771e160d7c57187d700f218ec0ee81b100a6055c1c381890302036c0f4403f8c22184c00b40318082019c8e08068803b0b14018807d003a00fc02184b7012501f61258320809302b40008369023e45248b1875f009205fa03dc68501ca109c0119263003e31a44ed837300530454881899b02be02b4189400786820cfc05d91e1000e0f14310801d0052012c01d83cb081a3c2c3ae404b817647841c2807d01563d640ba869701d201842c440078176001c04a80ab201d00de026803d0046084401b8b2f1e6617fc03783e700d50046008804a809b004402640238022008a03cc0110fa501de008910480eb00442f34073802213b2038c0110b5901be00889d880db0044519406b80222582034c01112b1019e00889ce80c700441ca40618022139202fc0110841015e00884ee80ab004426f4051802212aa027c0110935011e0088494808300444cb402d802227aa015c01112d5005e00889a8802b402400a84b720250056023800101e216fc0208047009e00040288341005a01540348e3702e203848088017003e00540154051800a011c7fd800100a203240008af500d6019c0cd4051802200041ca87cf01c2189a027c047201203a457a4029845a00a2023c001201207dc0fc810f0285011625b8056808705347fe861d1e790036064800c80270044009403d808a014201bcfa91d523592015c4db09aa1482008c001008d002e78d8436800b09ac0008365035a02fc76382eb1cde0014003c1b5024a050a000cb25006e0044003800300160de41808613000100460058007000616d48a087890d1200441bc865501ce07c40384011964a001c001800b06f200ac17591bd02da39bc00f815f089628e42da865d0f023b7c2098011098d00ae00585b5000e000c1bc865d0f121a245928655007a0b3c16680e7009e010c27481ef08ae007c0568ba10056028434d805f0a82162c227868c80bf1da42288a38809f3cfc01b40438a861da4243403d8b6a000c1bc865d0f121a240f883a4801f0ccc43f400b964a001c005800e804b3cfc00f400f801e009424a84ef006e001c00181f1007a039c40685ad0b221854021815f0312061404e83a718621bc419982f9162a143c29b86268087000c52b802302c213ac67a402581ce00f400380250106008a012c03714ae2974009400f801e164c734816d06ca09ac8df801f0046136420986490ede1c94175835d02be1314008c45f0619003e0b6801f1cd2112c2554007800e003c228804308a2003c255801109e2009427a8b250ad20b8402e857d009e39444068a39085a1854150405d896e0f0202dc80d003d010e763858a803b00740d4402580860094003804f01ce3944272805b03ee402202dc38d0119013e007807680870534012c00f00220092003c0110ff2001c0078077070a00940188042804b11442784011809e1fe4027805b004a003c073805d0ea600449178e4709de30fc2c5405d801e48b429b8545228a48bc2c8842880b7013c1658b25001e039c02d806d2095016e1b7849500ba15a2012cb25001e48bc01284ef01fa115c285801f101a10a2012c29d009a16e403180250cb9013e592800f009e017c02d806100c71144255406186de17dc32180258f02397c15a80250ad1017e027800f1cd2001c03c800f00ee0e44592800106de09841c282cb0b722c9415a904b22ae0ccc30682ed1c4218ac03e8e59079642d408180a6809f013c02d8b25001e11442b4857d010a12aa02ecc3f004b0dbc13087811cbe112c5be802480b7003c7638078809f2c940078e6900ee001c2e683850402086403c826106de034c36c8e5f16fa11442b4400f88a2003a012c001003d003e02d8025001e008c2da8593009e01748e987770e623aac1c689c506e618b42cc825f1e5628d202ec613164a263a027c045164a1b3c4c740459d8e0e2a007c04508ae003a022ceab0b26135c32487770e62099c02285b5231a08fa022c025008a273a007c00f003d01165928025008a01944cb4045804a400c170876f14e20f9c022806512b1011601280e7071a013c03282e12006184c522804502ce28ca022c4b707650096228804508ae007c01284170836010a022ce6908ae007c02d800f0089016e728803680af295c1c28402808718e43d2807d00860952027cffd0232152c027805680230534917804c801f2c94007805b164a000405685af09ae0044406842300be0a2c22880610a6e0a0421b805d138e0f2c00585390ff2021c07e405f964a000405684d700221dbc39284230b2604a401c805d00be000c26b856f0ea211443fc894e80bf135c592800100221dbc5388b7d06da04a4001859300721c94056842300ba403c7939197081e12fc3a885fb064a253a02ec76f0e4a1ddc2c984d70c6612f40738885173e2cac03d809f0d3a1af471b84e5096e38cc041848d0342193409e82030216119c260405b9d8e39a407384bd09ae091c119404b803e1124255404187e60c1a01bc457003d00d62c68e490b4d007e00f8077003e00d4254800b003e00d425480df003e00d409a84a8803f00dc02e91bf003d00de020803504ee010401a8a1900be00dc0258002806f010401a805b0ede) (ReplayFast.packedGroup 5 0xae00d801500e60034005895b00f61e0471d4029800204ac00d80730016165c01489da803b0054039800b06da00f400e81e280370054039800d0016004e00d80130079009e000800b06e6041c78940139ffa004a011c21d0ad1005e2c3818900ed002e0008017002a091c25b800b004e019c015800d004621fc8c284d70252001c0208003003e01742cd803900d100ae0138017048e002c8dc8045164a010c001801f0b3600c2013c01700a6000400a8017001a006643f80070095005e0058015000a01cc592800d0046135c1088f330032009c3968779084e3dd47d4805b002d009e00084150016135c67e87510bfe01bc1f381af00d50066000800b04223ccc592806d00ce01045978129056a007c001806902560e340ca40158032016400a401980b201ca006cb250002003401180ed0c3e02dc05c80db0032005c005802309ae00fc323876f14e200140168129056a000c01580cb071a071a00cc0010016135c30e80db01aa14dc1598b2307760824245811d021e122c08b80a9052a08d42368482801b2c9400640138036008411f801300790036000853701b603b407080d5006602e4002823f001a11e407e821d06e61da42d2800304ce006474d81911cae0a4c054801f032634b422f833a80330004017400d8002038429b80cf01b618740768033000a08fc30f80b900ea3c843c287870e8e1b2c29382190032150c2148027027600341c68002801b000409d836d001a02bc0d081f1037604841ce82171fc60642013cf210f0a1d1c293852507a61e1c3658005047e00f414580270006018c0f887cf024206ec059858a804f000410c8f210f0a1d1c01382df1ea615440ad858a804f185479087830c2e01d442482a108be01e42a84019800214dc79087850e8e149c3c08e5f162a1e0c30b80ed01c2187c1b9802700323a2c15a82e102ca058c2178f43039a212200cc7470a4e086429286170b3e1da47ee800305be3d4c00c8568804f000429b8f210f0a1d1c29382190c2e16ec05b80b90c3a036c06786f50006032c013858880670004002803306da0dcc01e81950a5a03f406c81a507b100ce002801108661474243852d0b76185c8e28ef11f8e185417083f7163e159430087811e860eb407a870b1cbe143c1a380810135004601980111de22a6c2b18781133620ac4ed4033933a07cc07e40139d56000a008c6170b7644a454d8fc08017000401d805f0026013c230800500ae2c9402382e10c6a01440308011082a108c09580710c2a02b4005814700aa186c8ac85bd07ae00cc2b68713088a2e640b083be802b018400a40138076004c0084073860e0c4403983f28077)) (q (ReplayFast.packedGroup 4 0x5e0098011002a0034002800110fe001c2a94013801e000c00291b9002a0034009800b06e6019400b898f187e01ec3c04017801607cc009c00100160054008800d002627142e080170f023c8432e80fd020e00f200bc0170029004600783110005003e000800f003600440058379003a03b407080d901fa318c012401d802a003c1e2887f0009003e008800b000a0054006837903e20894344800f0745006e008800b000a00541bf8e5d044a195c0af8f330ede3eb49318781003e39d400bc00d00f500460d08005001600541bc80110cae1be400b800d10fe07c47d84011802206842968017800a12dc18381dd0cee0fcc2658181002d004600580210002002c1bc83670e5a005425e800d000a21fc003801f1cee11242c5400580020054039800d035e0014008804d003a2c94039800b002a003400d8001000e18aa00ec001002a12e425d8b2500e600340d7800102d60074056800100e600540068174803b01cc0058011000a013400dc60b0cba1e0476f801f003611240118034803714b42ca8550802300140398011003e136c7d4876f1c8e006c01380368037004400f84db1f521dbc723801b00e6002c71d8c3f14590046000801500e600340038001001601cc00d812b003a00a4016802b020e0124008402d8b86156c4e881eb13b5) (ReplayFast.packedGroup 2 0x28247164a002c00b837300020054008800d0026001400180190ad1000e000800b00060d9c39680110026001400b8015001a0b8443f8333000e007c26a8d2d0c8222342f8846708ca05943c187810f121b9472f86890892176c2f1800905f9000e00580110026005c0078003000a121c10e805d0b4d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25038 : (runProg 6 (evenMask 217) (s25038,get4 s25038 0) p25038).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4523 := (m.poolC true [38, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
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
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6043 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h40 h47 h48 h64 h78 h86 h91 h96 h103 h106 h110 h112 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s25038 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4380 u103 103),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u65 Z840 65),(R Z5659 u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1848 68),(R Z7012 u110 110),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 Z2929 57),(R (R Z7760 u30 30) u47 47),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u1 Z192 1),Z4644,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u86 Z1110 86),Z5966,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u106 Z2177 106),Z7194,(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3323⟩,⟨⟨(R u65 Z427 65),(R Z5011 u103 103),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1315,(R (R Z6556 u30 30) u110 110),Z1315,Z1315⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7404,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3620⟩,⟨⟨(R u78 Z679 78),(R Z5352 u103 103),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1573,(R Z6828 u64 64),Z1573,Z1573⟩,⟨(R u117 Z2744 117),(R (R Z7565 u47 47) u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4470 u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z941 u27 27),Z5697,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1919 u103 103),Z7071,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u124 Z3097 124),Z7801,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z4714,(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨Z1135,(R Z6090 u47 47),Z1135,Z1135⟩,⟨Z2230,(R Z7223 u110 110),Z2230,Z2230⟩,Z3380⟩,⟨⟨Z493,Z5052,Z493,Z493⟩,⟨(R u91 Z1378 91),Z6682,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2613,Z7432,Z2613,Z2613⟩,Z3722⟩,⟨⟨Z705,Z5395,Z705,Z705⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R Z6882 u47 47) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u117 Z2782 117),(R Z7639 u110 110),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z4068⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4511,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z986 4),(R Z5743 u103 103),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u40 Z1981 40),Z7107,(R u40 Z1981 40),(R u40 Z1981 40)⟩,Z3175⟩,⟨⟨(R Z329 u103 103),Z4938,(R Z329 u103 103),(R Z329 u103 103)⟩,⟨Z1179,(R Z6278 u110 110),Z1179,Z1179⟩,⟨(R Z2318 u47 47),(R Z7264 u64 64),(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3441⟩,⟨⟨(R u4 Z560 4),Z5234,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u124 (R u91 Z1430 91) 124),Z6734,(R u124 (R u91 Z1430 91) 124),(R u124 (R u91 Z1430 91) 124)⟩,⟨(R Z2692 u60 60),Z7454,(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3780⟩,⟨⟨Z734,Z5530,Z734,Z734⟩,⟨(R Z1736 u42 42),(R Z6914 u47 47),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2820 53),(R Z7666 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z4190⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4552 u103 103),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u53 Z1038 53),Z5826,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u57 Z2095 57),(R Z7144 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3245⟩,⟨⟨(R u68 Z365 68),Z4975,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 Z1242 57),(R Z6362 u30 30),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2443,Z7332,Z2443,Z2443⟩,Z3550⟩,⟨⟨Z615,Z5284,Z615,Z615⟩,⟨(R u86 Z1531 86),Z6784,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u53 Z2724 53),(R (R Z7485 u64 64) u110 110),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3837⟩,⟨⟨Z752,Z5564,Z752,Z752⟩,⟨(R Z1813 u103 103),(R Z6943 u47 47),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2906 u104 104),(R Z7704 u64 64),(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4400,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z864,Z5674,Z864,Z864⟩,⟨(R u68 Z1860 68),(R Z7028 u47 47),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u121 Z2942 121),(R (R (R Z7767 u30 30) u47 47) u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z207 65),Z4648,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u86 Z1117 86),(R Z6014 u110 110),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z7199 u47 47),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3339⟩,⟨⟨Z436,Z5027,Z436,Z436⟩,⟨Z1326,(R Z6598 u64 64),Z1326,Z1326⟩,⟨Z2579,(R Z7413 u30 30),Z2579,Z2579⟩,Z3639⟩,⟨⟨(R u78 Z684 78),Z5359,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1594,(R Z6839 u30 30),Z1594,Z1594⟩,⟨(R u117 Z2749 117),(R Z7584 u110 110),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3886⟩⟩,⟨⟨⟨Z35,Z4478,Z35,Z35⟩,⟨(R u91 Z954 91),Z5704,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u40 Z1935 40),Z7075,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u124 (R (R Z3101 u122 122) u123 123) 124),(R (R Z7816 u47 47) u64 64),(R u124 (R (R Z3101 u122 122) u123 123) 124),(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z4730,(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨Z1152,Z6114,Z1152,Z1152⟩,⟨(R Z2239 u123 123),(R Z7234 u110 110),(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3386⟩,⟨⟨Z515,(R Z5197 u103 103),Z515,Z515⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z6694 u110 110),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2639,(R Z7440 u110 110),Z2639,Z2639⟩,Z3737⟩,⟨⟨Z710,Z5407,Z710,Z710⟩,⟨(R u1 Z1663 1),(R Z6897 u110 110),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z7644 u30 30),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,(R Z4079 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4522 u103 103),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z999 68),(R Z5749 u103 103),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u48 (R u40 Z2032 40) 48),(R Z7114 u110 110),(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z334,Z4944,Z334,Z334⟩,⟨(R u32 Z1190 32),Z6306,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2334,(R Z7275 u47 47),Z2334,Z2334⟩,Z3462⟩,⟨⟨(R u4 Z566 4),Z5254,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1470 u30 30),Z6746,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2699,Z7459,Z2699,Z2699⟩,Z3795⟩,⟨⟨Z738,(R Z5537 u103 103),Z738,Z738⟩,⟨(R u106 Z1746 106),(R Z6929 u47 47),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u117 Z2834 117),(R (R Z7682 u47 47) u110 110),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z4208⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4606,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z5831,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z7172 u64 64),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R Z3258 u123 123)⟩,⟨⟨(R u68 Z377 68),Z4993,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1271 121),(R Z6398 u64 64),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2450 u112 112),(R (R Z7358 u30 30) u110 110),(R Z2450 u112 112),(R Z2450 u112 112)⟩,Z3586⟩,⟨⟨(R u78 Z626 78),Z5301,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u86 (R u78 Z1543 78) 86),(R Z6792 u64 64),(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨(R u53 Z2729 53),Z7510,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3861⟩,⟨⟨Z756,Z5575,Z756,Z756⟩,⟨(R Z1817 u103 103),Z6951,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2910 u104 104),(R (R Z7731 u47 47) u64 64),(R Z2910 u104 104),(R Z2910 u104 104)⟩,Z4268⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4407,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z897 86),Z5679,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u53 Z1874 53),(R (R Z7035 u47 47) u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2951 57),(R Z7781 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z214 65),Z4690,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u86 Z1123 86),Z6030,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R Z2210 u47 47),Z7204,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3353⟩,⟨⟨(R Z464 u42 42),Z5032,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1338 u122 122),Z6622,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2583,(R Z7422 u64 64),Z2583,Z2583⟩,Z3682⟩,⟨⟨(R u78 Z692 78),(R Z5367 u103 103),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u91 Z1598 91),(R Z6855 u64 64),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u53 Z2754 53),(R (R Z7596 u30 30) u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3958⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4494,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z966,(R Z5723 u103 103),Z966,Z966⟩,⟨Z1957,(R Z7081 u64 64),Z1957,Z1957⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7843 u47 47) u110 110),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z295,Z4925,Z295,Z295⟩,⟨Z1161,(R Z6166 u64 64),Z1161,Z1161⟩,⟨(R u48 Z2247 48),(R Z7244 u110 110),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3413⟩,⟨⟨(R u91 Z538 91),Z5223,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R (R u91 Z1393 91) u123 123),(R (R Z6706 u47 47) u64 64),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R Z2661 u123 123),(R Z7445 u30 30),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3756⟩,⟨⟨Z717,Z5414,Z717,Z717⟩,⟨(R u65 Z1692 65),Z6902,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2806,(R Z7650 u30 30),Z2806,Z2806⟩,Z4098⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4536 u103 103),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u68 Z1008 68),Z5795,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u48 (R u40 Z2038 40) 48),(R Z7118 u30 30),(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,(R (R Z3207 u110 110) u122 122)⟩,⟨⟨(R u40 (R u4 Z341 4) 40),Z4950,(R u40 (R u4 Z341 4) 40),(R u40 (R u4 Z341 4) 40)⟩,⟨(R Z1205 u22 22),Z6318,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R Z2345 u110 110),(R (R Z7291 u47 47) u64 64),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3495⟩,⟨⟨(R u68 Z581 68),(R Z5260 u103 103),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1476,Z6753,Z1476,Z1476⟩,⟨(R u124 Z2706 124),(R Z7470 u110 110),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3823⟩,⟨⟨Z742,Z5551,Z742,Z742⟩,⟨Z1761,Z6934,Z1761,Z1761⟩,⟨(R u117 Z2847 117),(R Z7688 u30 30),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z4220⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4618,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u117 Z1064 117),Z5853,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u121 Z2121 121),(R Z7185 u47 47),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u124 Z3291 124)⟩,⟨⟨(R u1 Z392 1),Z5000,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),(R Z6454 u30 30),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u48 Z2467 48),(R Z7379 u110 110),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3594⟩,⟨⟨(R u78 Z631 78),Z5308,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 Z1556 32),(R Z6802 u110 110),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u53 Z2736 53),Z7520,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3874⟩,⟨⟨(R u48 (R u32 Z768 32) 48),Z5580,(R u48 (R u32 Z768 32) 48),(R u48 (R u32 Z768 32) 48)⟩,⟨(R u4 Z1827 4),(R Z6970 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u57 Z2917 57),(R Z7739 u30 30),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z4282⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4416,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z917,Z5686,Z917,Z917⟩,⟨(R u117 Z1905 117),Z7051,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z3011 57),(R (R Z7791 u47 47) u110 110),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z228,Z4702,Z228,Z228⟩,⟨(R u86 Z1127 86),Z6043,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2220,Z7213,Z2220,Z2220⟩,Z3372⟩,⟨⟨(R u106 Z476 106),Z5045,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u91 Z1370 91),(R Z6642 u47 47),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2607 u122 122),Z7426,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3690⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z5388,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u32 Z1612 32),(R Z6866 u47 47),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u53 Z2759 53),(R Z7617 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z4056⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4506,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z978 4),(R Z5730 u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1973 u104 104),Z7087,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7852 u47 47) u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z309,Z4932,Z309,Z309⟩,⟨Z1172,(R Z6218 u110 110),Z1172,Z1172⟩,⟨(R u124 (R u106 Z2282 106) 124),(R (R Z7253 u30 30) u110 110),(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,Z3422⟩,⟨⟨(R u4 Z551 4),Z5229,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1418 u27 27) u60 60),Z6716,(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨Z2667,(R (R Z7450 u30 30) u47 47),Z2667,Z2667⟩,Z3763⟩,⟨⟨(R Z729 u47 47),Z5524,(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1706,Z6908,Z1706,Z1706⟩,⟨(R u53 Z2810 53),Z7658,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z4114⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4546 u103 103),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u68 Z1015 68),Z5812,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u48 (R u40 Z2047 40) 48),(R (R Z7133 u30 30) u110 110),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u4 Z351 4),Z4970,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u86 Z1221 86),(R Z6338 u47 47),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2356,Z7298,Z2356,Z2356⟩,Z3538⟩,⟨⟨(R u68 Z589 68),(R Z5267 u103 103),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1495,Z6780,Z1495,Z1495⟩,⟨Z2715,(R Z7480 u47 47),Z2715,Z2715⟩,Z3829⟩,⟨⟨Z747,Z5558,Z747,Z747⟩,⟨Z1787,Z6938,Z1787,Z1787⟩,⟨Z2890,(R Z7695 u30 30),Z2890,Z2890⟩,Z4234⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4634,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u86 Z1103 86),Z5865,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u121 Z2128 121),Z7190,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨(R u65 Z418 65),(R Z5006 u103 103),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1302,(R Z6494 u30 30),Z1302,Z1302⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7400,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3614⟩,⟨⟨(R u78 Z635 78),Z5335,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 Z1563 32),Z6820,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u117 Z2740 117),Z7534,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3878⟩,⟨⟨(R u78 Z786 78),(R Z5654 u103 103),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u4 Z1834 4),(R Z6992 u30 30),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 Z2922 57),(R (R Z7747 u30 30) u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z4306⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4388,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z843 65),(R Z5661 u103 103),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1853 68),(R Z7015 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u121 Z2939 121),(R (R Z7762 u30 30) u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z193 1),Z4645,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u86 Z1113 86),Z5970,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z7195,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,Z3325⟩,⟨⟨(R u65 Z428 65),Z5023,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1316,(R (R Z6566 u30 30) u64 64),Z1316,Z1316⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7409,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3632⟩,⟨⟨(R u78 Z680 78),Z5354,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u91 Z1590 91),Z6831,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u117 Z2745 117),Z7567,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4471 u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z945 91),Z5698,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1924,(R Z7072 u30 30),Z1924,Z1924⟩,⟨(R u124 Z3098 124),(R (R Z7812 u47 47) u110 110),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z4716,(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨Z1137,(R Z6098 u64 64),Z1137,Z1137⟩,⟨Z2233,Z7227,Z2233,Z2233⟩,Z3382⟩,⟨⟨Z500,Z5053,Z500,Z500⟩,⟨(R u91 Z1379 91),(R Z6688 u64 64),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2623,(R Z7433 u64 64),Z2623,Z2623⟩,Z3729⟩,⟨⟨Z706,Z5396,Z706,Z706⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z6884,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R u117 (R u86 Z2783 86) 117),Z7641,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩,Z4073⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4512,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z987 4),(R Z5745 u103 103),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u40 Z1984 40),(R Z7108 u30 30),(R u40 Z1984 40),(R u40 Z1984 40)⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z330 u103 103),Z4940,(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1180,Z6294,Z1180,Z1180⟩,⟨(R Z2319 u47 47),(R Z7268 u110 110),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3443⟩,⟨⟨(R u4 Z561 4),(R Z5247 u103 103),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1447,Z6736,Z1447,Z1447⟩,⟨Z2693,Z7456,Z2693,Z2693⟩,Z3786⟩,⟨⟨Z735,Z5531,Z735,Z735⟩,⟨(R Z1738 u42 42),(R Z6916 u64 64),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2821 53),Z7671,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z4198⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4592,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u53 Z1041 53),Z5827,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u57 Z2097 57),(R Z7151 u64 64),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3246⟩,⟨⟨(R u68 Z366 68),Z4977,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z6366,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2446,Z7335,Z2446,Z2446⟩,Z3563⟩,⟨⟨Z618,Z5288,Z618,Z618⟩,⟨(R u78 Z1532 78),Z6785,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u53 Z2725 53),(R (R Z7487 u47 47) u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3839⟩,⟨⟨Z753,Z5565,Z753,Z753⟩,⟨(R Z1814 u103 103),Z6944,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2907,(R Z7708 u110 110),Z2907,Z2907⟩,Z4250⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4402,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z885 u22 22),Z5675,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u68 Z1864 68),(R Z7030 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u121 Z2943 121),(R Z7772 u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z208 65),Z4674,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u86 Z1118 86),(R Z6018 u47 47),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z7200,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,Z3341⟩,⟨⟨Z440,Z5028,Z440,Z440⟩,⟨Z1328,Z6602,Z1328,Z1328⟩,⟨Z2580,Z7414,Z2580,Z2580⟩,Z3641⟩,⟨⟨(R u78 Z686 78),Z5361,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1595,(R (R Z6844 u30 30) u110 110),Z1595,Z1595⟩,⟨(R u117 Z2751 117),Z7586,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3910⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4482,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z956,Z5707,Z956,Z956⟩,⟨(R u40 Z1937 40),(R Z7078 u110 110),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u124 (R (R Z3102 u122 122) u123 123) 124),(R Z7824 u47 47),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u78 Z269 78),Z4732,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1153,(R Z6130 u30 30),Z1153,Z1153⟩,⟨(R Z2240 u123 123),Z7236,(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3388⟩,⟨⟨(R Z517 u27 27),Z5202,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R (R u91 Z1390 91) u123 123),(R (R Z6697 u64 64) u110 110),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2649,Z7442,Z2649,Z2649⟩,Z3738⟩,⟨⟨Z711,Z5408,Z711,Z711⟩,⟨(R u1 Z1666 1),Z6899,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u117 Z2787 117),(R Z7647 u30 30),(R u117 Z2787 117),(R u117 Z2787 117)⟩,(R Z4080 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4523 u103 103),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1002 68),(R Z5752 u103 103),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u40 Z2033 40),(R Z7115 u47 47),(R u40 Z2033 40),(R u40 Z2033 40)⟩,(R Z3183 u30 30)⟩,⟨⟨(R u4 Z335 4),Z4946,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 Z1191 32),(R Z6310 u30 30),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2336,(R Z7277 u64 64),Z2336,Z2336⟩,Z3465⟩,⟨⟨(R u68 Z574 68),Z5256,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1471 u30 30),Z6749,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u124 Z2700 124),(R Z7460 u64 64),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3799⟩,⟨⟨Z739,(R Z5538 u103 103),Z739,Z739⟩,⟨(R u106 Z1749 106),(R Z6931 u64 64),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u117 Z2836 117),(R (R Z7684 u64 64) u110 110),(R u117 Z2836 117),(R u117 Z2836 117)⟩,(R Z4210 u103 103)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4608,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z5833,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z7173,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,(R Z3259 u123 123)⟩,⟨⟨(R Z384 u104 104),Z4994,(R Z384 u104 104),(R Z384 u104 104)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6418,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R Z2451 u103 103) u112 112),(R (R Z7361 u30 30) u64 64),(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,Z3589⟩,⟨⟨(R u78 Z627 78),Z5302,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u86 (R u78 Z1546 78) 86),Z6795,(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨(R u53 Z2731 53),(R Z7511 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3866⟩,⟨⟨Z757,Z5576,Z757,Z757⟩,⟨Z1818,Z6957,Z1818,Z1818⟩,⟨(R Z2911 u104 104),(R Z7733 u30 30),(R Z2911 u104 104),(R Z2911 u104 104)⟩,(R Z4270 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4408,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z903 86),Z5681,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u53 Z1879 53),(R Z7036 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2953 57),(R Z7787 u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z218 65),Z4692,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u86 Z1124 86),Z6034,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R Z2215 u47 47),(R Z7205 u30 30),(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3355⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z5034,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R Z1339 u122 122),(R Z6626 u64 64),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2585,Z7423,Z2585,Z2585⟩,Z3683⟩,⟨⟨(R u78 Z695 78),(R Z5369 u103 103),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1599,(R Z6859 u110 110),Z1599,Z1599⟩,⟨(R u53 Z2755 53),Z7598,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3967⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4496,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z970,(R Z5724 u103 103),Z970,Z970⟩,⟨Z1969,Z7083,Z1969,Z1969⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7845 u64 64) u110 110),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z301,(R Z4926 u103 103),Z301,Z301⟩,⟨Z1163,Z6170,Z1163,Z1163⟩,⟨(R u48 Z2249 48),Z7246,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3415⟩,⟨⟨Z541,(R Z5224 u103 103),Z541,Z541⟩,⟨Z1394,(R (R Z6708 u47 47) u64 64),Z1394,Z1394⟩,⟨(R Z2663 u123 123),(R Z7446 u30 30),(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3758⟩,⟨⟨Z719,Z5417,Z719,Z719⟩,⟨(R u65 Z1698 65),Z6903,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2807 53),(R (R Z7651 u30 30) u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z4100⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4538 u103 103),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1010 68),Z5803,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u48 (R u40 Z2039 40) 48),Z7119,(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨(R u4 Z345 4),Z4951,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u86 Z1209 86),Z6322,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R Z2346 u110 110),Z7293,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3498⟩,⟨⟨(R u68 Z583 68),(R Z5263 u103 103),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1479,Z6756,Z1479,Z1479⟩,⟨(R u124 Z2707 124),(R Z7471 u47 47),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3826⟩,⟨⟨Z744,Z5554,Z744,Z744⟩,⟨Z1765,Z6935,Z1765,Z1765⟩,⟨Z2859,(R Z7689 u30 30),Z2859,Z2859⟩,Z4222⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4620,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u117 Z1065 117),Z5859,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u121 Z2123 121),(R Z7187 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3292⟩,⟨⟨(R u1 Z398 1),Z5001,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),(R Z6478 u110 110),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u48 (R u40 Z2469 40) 48),(R Z7382 u64 64),(R u48 (R u40 Z2469 40) 48),(R u48 (R u40 Z2469 40) 48)⟩,Z3595⟩,⟨⟨(R u78 Z632 78),Z5309,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u32 Z1557 32),(R Z6805 u64 64),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u117 Z2737 117),(R Z7522 u30 30),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3875⟩,⟨⟨(R u48 (R u32 Z777 32) 48),Z5582,(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨(R u4 Z1828 4),(R Z6981 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u57 Z2918 57),(R (R Z7740 u30 30) u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z4290⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4418,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z924,Z5693,Z924,Z924⟩,⟨(R u117 Z1907 117),Z7068,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z3013 57),(R (R Z7793 u64 64) u110 110),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z4704,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R u86 Z1128 86),Z6070,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2222,Z7216,Z2222,Z2222⟩,Z3373⟩,⟨⟨(R u78 Z478 78),Z5046,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u91 Z1372 91),Z6646,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2608 u122 122),Z7427,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3691⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z5391,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u32 Z1614 32),(R Z6868 u64 64),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u53 Z2761 53),(R (R Z7631 u47 47) u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z4057⟩⟩,⟨⟨⟨Z88,Z4508,Z88,Z88⟩,⟨(R u4 Z980 4),(R Z5731 u103 103),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z7091 u110 110),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z315,Z4933,Z315,Z315⟩,⟨Z1176,(R Z6232 u64 64),Z1176,Z1176⟩,⟨(R u124 (R u106 Z2284 106) 124),(R (R Z7254 u30 30) u47 47),(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩,Z3424⟩,⟨⟨(R u4 Z554 4),Z5230,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1423 91),Z6719,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2678,(R Z7451 u30 30),Z2678,Z2678⟩,Z3775⟩,⟨⟨(R Z730 u47 47),Z5526,(R Z730 u47 47),(R Z730 u47 47)⟩,⟨Z1712,Z6909,Z1712,Z1712⟩,⟨(R u53 Z2817 53),(R Z7659 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z4116⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4547 u103 103),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u68 Z1016 68),Z5813,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u48 (R u40 Z2050 40) 48),(R Z7135 u30 30),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u40 (R u4 Z352 4) 40),Z4971,(R u40 (R u4 Z352 4) 40),(R u40 (R u4 Z352 4) 40)⟩,⟨(R u86 Z1224 86),Z6342,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u48 Z2362 48),Z7299,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3539⟩,⟨⟨(R u68 Z590 68),Z5277,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1497,Z6781,Z1497,Z1497⟩,⟨(R u53 Z2721 53),(R Z7482 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3830⟩,⟨⟨Z749,Z5560,Z749,Z749⟩,⟨Z1788,Z6939,Z1788,Z1788⟩,⟨Z2892,(R (R Z7696 u30 30) u64 64),Z2892,Z2892⟩,Z4236⟩⟩,⟨⟨⟨(R u1 Z181 1),Z4635,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u86 Z1104 86),Z5868,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u106 Z2164 106),Z7191,(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3317⟩,⟨⟨(R u65 Z421 65),(R Z5007 u103 103),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1310 u30 30),(R Z6518 u110 110),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7401 u30 30),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3615⟩,⟨⟨Z637,Z5336,Z637,Z637⟩,⟨Z1567,Z6821,Z1567,Z1567⟩,⟨(R u117 Z2741 117),(R Z7538 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3879⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z5655 u103 103),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u40 (R u4 Z1836 4) 40),(R (R Z6997 u30 30) u110 110),(R u40 (R u4 Z1836 4) 40),(R u40 (R u4 Z1836 4) 40)⟩,⟨(R u57 Z2926 57),(R (R Z7750 u30 30) u110 110),(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z4310⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4392,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z845 65),(R Z5662 u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1854 68),(R Z7018 u110 110),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u121 Z2940 121),(R (R (R Z7763 u30 30) u47 47) u110 110),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z202 65),Z4646,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u86 Z1114 86),Z5994,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z7197,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,Z3331⟩,⟨⟨(R u65 Z430 65),Z5024,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1322,(R (R Z6568 u30 30) u64 64),Z1322,Z1322⟩,⟨Z2560,(R Z7410 u64 64),Z2560,Z2560⟩,Z3633⟩,⟨⟨(R u78 Z681 78),Z5355,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u91 Z1591 91),(R Z6835 u110 110),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u117 Z2747 117),Z7576,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4472 u103 103),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z950,Z5700,Z950,Z950⟩,⟨(R u40 Z1925 40),Z7073,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u124 (R (R Z3099 u122 122) u123 123) 124),(R Z7813 u110 110),(R u124 (R (R Z3099 u122 122) u123 123) 124),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u78 Z263 78),Z4718,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1146,(R Z6100 u64 64),Z1146,Z1146⟩,⟨(R Z2236 u123 123),(R Z7228 u30 30),(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3384⟩,⟨⟨Z506,Z5056,Z506,Z506⟩,⟨(R u91 Z1381 91),(R (R Z6690 u47 47) u110 110),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2634,(R Z7434 u30 30),Z2634,Z2634⟩,Z3733⟩,⟨⟨Z707,Z5404,Z707,Z707⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z6886,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u117 Z2784 117),(R Z7642 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z4076⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4520 u103 103),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z989 4),(R Z5746 u103 103),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2003 u47 47),Z7109,(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R Z332 u103 103),(R Z4941 u103 103),(R Z332 u103 103),(R Z332 u103 103)⟩,⟨Z1181,Z6298,Z1181,Z1181⟩,⟨Z2320,Z7270,Z2320,Z2320⟩,Z3445⟩,⟨⟨(R u4 Z563 4),Z5249,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1461,Z6740,Z1461,Z1461⟩,⟨(R u124 Z2694 124),(R Z7457 u110 110),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3787⟩,⟨⟨Z736,(R Z5534 u103 103),Z736,Z736⟩,⟨(R u106 Z1740 106),Z6917,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u53 Z2822 53),(R Z7672 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z4200⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4602,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u53 Z1043 53),Z5828,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u57 Z2100 57),(R (R Z7167 u47 47) u110 110),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3247⟩,⟨⟨(R u68 Z371 68),Z4978,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1268 121),Z6374,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2448 u103 103) u112 112),(R Z7342 u64 64),(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,Z3566⟩,⟨⟨Z619,Z5290,Z619,Z619⟩,⟨(R u86 (R u78 Z1534 78) 86),(R Z6789 u110 110),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨(R u53 Z2726 53),Z7492,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3841⟩,⟨⟨Z754,Z5572,Z754,Z754⟩,⟨Z1815,(R Z6945 u64 64),Z1815,Z1815⟩,⟨(R Z2908 u104 104),Z7710,(R Z2908 u104 104),(R Z2908 u104 104)⟩,Z4252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4404,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z887 u22 22),Z5676,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1865 u104 104),(R (R Z7031 u47 47) u110 110),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u121 Z2944 121),(R Z7775 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z212 65),Z4678,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u86 Z1119 86),(R Z6026 u64 64),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2189,(R Z7201 u64 64),Z2189,Z2189⟩,Z3351⟩,⟨⟨(R Z461 u14 14),Z5030,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1336 u122 122),(R Z6614 u110 110),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2581,(R Z7420 u47 47),Z2581,Z2581⟩,Z3647⟩,⟨⟨(R u78 Z689 78),Z5362,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u91 Z1596 91),(R (R Z6847 u30 30) u64 64),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u117 Z2752 117),(R Z7587 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3926⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4484,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u91 Z958 91),(R Z5717 u103 103),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u40 Z1939 40),(R Z7079 u47 47),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u124 (R Z3103 u123 123) 124),(R (R Z7827 u47 47) u110 110),(R u124 (R Z3103 u123 123) 124),(R u124 (R Z3103 u123 123) 124)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z4921,(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨Z1155,Z6138,Z1155,Z1155⟩,⟨(R Z2241 u123 123),(R Z7237 u64 64),(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3390⟩,⟨⟨(R u91 Z531 91),Z5203,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R (R u91 Z1391 91) u123 123),(R (R Z6698 u64 64) u110 110),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2658,(R Z7443 u64 64),Z2658,Z2658⟩,Z3739⟩,⟨⟨Z713,Z5410,Z713,Z713⟩,⟨(R u1 Z1674 1),(R Z6900 u64 64),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u117 (R u86 Z2788 86) 117),(R (R Z7648 u30 30) u110 110),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩,Z4086⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4524 u103 103),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u68 Z1004 68),Z5792,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u48 (R u40 Z2035 40) 48),Z7116,(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,(R (R Z3205 u110 110) u122 122)⟩,⟨⟨(R u4 Z339 4),Z4947,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u32 Z1200 32),(R Z6312 u30 30),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2342 u110 110),(R (R Z7287 u47 47) u110 110),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3488⟩,⟨⟨(R u68 Z577 68),Z5257,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1472 u30 30),Z6750,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u124 Z2701 124),(R Z7464 u110 110),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3801⟩,⟨⟨Z740,(R Z5540 u103 103),Z740,Z740⟩,⟨Z1750,Z6932,Z1750,Z1750⟩,⟨(R u117 Z2843 117),(R (R Z7686 u47 47) u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R Z4212 u103 103)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4614,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z5834,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7179,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R Z3260 u123 123)⟩,⟨⟨Z387,Z4996,Z387,Z387⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6422,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R Z2452 u103 103) u112 112),(R Z7369 u64 64),(R (R Z2452 u103 103) u112 112),(R (R Z2452 u103 103) u112 112)⟩,Z3591⟩,⟨⟨(R u78 Z628 78),Z5303,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1553,Z6797,Z1553,Z1553⟩,⟨(R u53 Z2732 53),Z7514,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3868⟩,⟨⟨Z758,Z5577,Z758,Z758⟩,⟨(R u4 Z1822 4),(R Z6958 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 Z2914 57),(R Z7736 u30 30),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z4272 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4414,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z908 86),Z5683,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u53 Z1885 53),Z7038,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2955 57),(R Z7788 u47 47),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z219 65),Z4694,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u86 Z1125 86),Z6038,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2217,Z7206,Z2217,Z2217⟩,Z3357⟩,⟨⟨(R u106 Z470 106),Z5035,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u91 Z1368 91),(R Z6628 u64 64),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2598,(R Z7424 u30 30),Z2598,Z2598⟩,Z3684⟩,⟨⟨(R u78 Z699 78),(R Z5371 u103 103),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1603 u96 96),(R Z6860 u47 47),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u53 Z2756 53),(R Z7604 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3970⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4498,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z973 4),(R Z5727 u103 103),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R Z1971 u104 104) u110 110),Z7084,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7847 u47 47) u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z302,Z4928,Z302,Z302⟩,⟨Z1165,Z6174,Z1165,Z1165⟩,⟨(R (R Z2266 u42 42) u60 60),(R Z7248 u30 30),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,Z3417⟩,⟨⟨Z546,Z5226,Z546,Z546⟩,⟨(R u32 Z1405 32),(R Z6710 u64 64),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2665 u123 123),(R Z7448 u30 30),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3759⟩,⟨⟨Z722,(R Z5521 u103 103),Z722,Z722⟩,⟨(R u65 Z1700 65),Z6906,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2808 53),Z7652,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z4104⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4540 u103 103),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u68 Z1012 68),Z5807,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u40 Z2042 40),Z7126,(R u40 Z2042 40),(R u40 Z2042 40)⟩,Z3211⟩,⟨⟨(R u4 Z346 4),Z4967,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u86 Z1211 86),Z6330,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R u48 Z2350 48),Z7295,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3505⟩,⟨⟨(R u68 Z586 68),(R Z5264 u103 103),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1484,(R Z6760 u110 110),Z1484,Z1484⟩,⟨(R u124 Z2709 124),Z7472,(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3827⟩,⟨⟨Z745,Z5555,Z745,Z745⟩,⟨Z1779,(R Z6936 u30 30),Z1779,Z1779⟩,⟨(R u40 Z2878 40),(R (R Z7693 u30 30) u110 110),(R u40 Z2878 40),(R u40 Z2878 40)⟩,Z4224⟩⟩,⟨⟨⟨Z175,Z4628,Z175,Z175⟩,⟨(R u117 Z1067 117),Z5862,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2125 121),Z7188,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u124 Z3295 124)⟩,⟨⟨(R u1 Z405 1),(R Z5003 u103 103),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1288,(R Z6490 u64 64),Z1288,Z1288⟩,⟨(R u48 (R u40 Z2472 40) 48),(R (R Z7396 u47 47) u64 64),(R u48 (R u40 Z2472 40) 48),(R u48 (R u40 Z2472 40) 48)⟩,Z3596⟩,⟨⟨(R u78 Z633 78),Z5312,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1561 32),Z6818,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u117 Z2738 117),(R Z7529 u30 30),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3876⟩,⟨⟨(R u48 (R u32 Z778 32) 48),Z5583,(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨(R u40 (R u4 Z1831 4) 40),Z6990,(R u40 (R u4 Z1831 4) 40),(R u40 (R u4 Z1831 4) 40)⟩,⟨(R u57 Z2920 57),(R (R Z7744 u30 30) u110 110),(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z4296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4420,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z930,Z5694,Z930,Z930⟩,⟨(R u117 Z1914 117),Z7069,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u124 Z3095 124),(R (R Z7795 u47 47) u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R Z250 u14 14),Z4706,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1129,Z6074,Z1129,Z1129⟩,⟨Z2224,Z7219,Z2224,Z2224⟩,Z3375⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z5047,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u91 Z1373 91),(R Z6652 u64 64),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2610 u122 122),(R Z7430 u110 110),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3719⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z5392,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u32 Z1623 32),(R (R Z6878 u47 47) u110 110),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u117 Z2780 117),(R Z7633 u30 30),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z4058⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4509,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z982 4),(R Z5739 u103 103),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1975 u110 110),Z7093,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z321,Z4935,Z321,Z321⟩,⟨Z1177,Z6234,Z1177,Z1177⟩,⟨Z2295,(R (R Z7256 u30 30) u64 64),Z2295,Z2295⟩,Z3425⟩,⟨⟨(R u4 Z555 4),Z5231,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u124 (R u91 Z1424 91) 124),(R Z6730 u64 64),(R u124 (R u91 Z1424 91) 124),(R u124 (R u91 Z1424 91) 124)⟩,⟨Z2679,(R (R Z7452 u30 30) u64 64),Z2679,Z2679⟩,Z3776⟩,⟨⟨Z732,Z5527,Z732,Z732⟩,⟨(R Z1734 u42 42),Z6912,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2818 53),(R Z7663 u110 110),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z4118⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4548 u103 103),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1018,Z5816,Z1018,Z1018⟩,⟨(R u40 Z2053 40),(R (R Z7136 u30 30) u64 64),(R u40 Z2053 40),(R u40 Z2053 40)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u40 (R u4 Z353 4) 40),Z4973,(R u40 (R u4 Z353 4) 40),(R u40 (R u4 Z353 4) 40)⟩,⟨(R Z1233 u96 96),(R Z6346 u64 64),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2439,(R Z7304 u47 47),Z2439,Z2439⟩,Z3540⟩,⟨⟨(R u68 Z592 68),Z5281,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1498,Z6782,Z1498,Z1498⟩,⟨(R u53 Z2722 53),(R (R Z7483 u47 47) u110 110),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3833⟩,⟨⟨Z750,Z5561,Z750,Z750⟩,⟨Z1794,Z6941,Z1794,Z1794⟩,⟨Z2896,Z7697,Z2896,Z2896⟩,Z4238⟩⟩,⟨⟨⟨(R u1 Z182 1),Z4636,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u86 Z1105 86),Z5871,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u106 Z2166 106),(R Z7192 u30 30),(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3319⟩,⟨⟨(R u65 Z422 65),(R Z5008 u103 103),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1311 u30 30),(R Z6536 u30 30),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7402,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3617⟩,⟨⟨Z639,Z5338,Z639,Z639⟩,⟨Z1568,(R Z6825 u110 110),Z1568,Z1568⟩,⟨(R u117 Z2742 117),(R Z7545 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3880⟩,⟨⟨Z811,(R Z5657 u103 103),Z811,Z811⟩,⟨(R u40 (R u4 Z1837 4) 40),(R (R Z7000 u30 30) u64 64),(R u40 (R u4 Z1837 4) 40),(R u40 (R u4 Z1837 4) 40)⟩,⟨(R u57 Z2927 57),(R (R Z7753 u30 30) u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z4374⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4398,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z859,Z5672,Z859,Z859⟩,⟨(R u68 Z1859 68),(R Z7021 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u121 Z2941 121),(R (R (R Z7765 u30 30) u64 64) u110 110),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z206 65),Z4647,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u86 Z1116 86),Z5998,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z7198 u110 110),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,Z3337⟩,⟨⟨(R u65 Z431 65),Z5025,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1325,Z6570,Z1325,Z1325⟩,⟨Z2576,Z7412,Z2576,Z2576⟩,Z3635⟩,⟨⟨(R u78 Z683 78),Z5357,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u91 Z1592 91),Z6837,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u117 Z2748 117),(R Z7577 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4477,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 Z952 91),Z5703,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1929,Z7074,Z1929,Z1929⟩,⟨(R u124 (R (R Z3100 u122 122) u123 123) 124),(R (R Z7814 u64 64) u110 110),(R u124 (R (R Z3100 u122 122) u123 123) 124),(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u86 Z264 86),Z4720,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1151,Z6110,Z1151,Z1151⟩,⟨(R Z2238 u123 123),Z7230,(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3385⟩,⟨⟨(R Z514 u27 27),Z5194,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1384 91),(R (R Z6692 u47 47) u110 110),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2635,Z7436,Z2635,Z2635⟩,Z3735⟩,⟨⟨Z708,Z5406,Z708,Z708⟩,⟨Z1659,Z6887,Z1659,Z1659⟩,⟨(R u117 Z2785 117),(R Z7643 u30 30),(R u117 Z2785 117),(R u117 Z2785 117)⟩,(R Z4077 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4521 u103 103),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z990 4),(R Z5748 u103 103),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u40 Z2031 40),Z7110,(R u40 Z2031 40),(R u40 Z2031 40)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R Z333 u103 103),Z4943,(R Z333 u103 103),(R Z333 u103 103)⟩,⟨Z1182,Z6302,Z1182,Z1182⟩,⟨(R Z2321 u47 47),(R Z7274 u110 110),(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3446⟩,⟨⟨(R u4 Z564 4),Z5250,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1469 u30 30),(R Z6744 u110 110),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u124 Z2697 124),(R Z7458 u47 47),(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3789⟩,⟨⟨Z737,(R Z5536 u103 103),Z737,Z737⟩,⟨(R u106 Z1743 106),Z6923,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u117 Z2833 117),(R Z7681 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z4206⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4604,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z5830,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u57 Z2102 57),(R (R Z7171 u47 47) u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3257⟩,⟨⟨(R u68 Z372 68),(R Z4991 u103 103),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1270 121),(R Z6386 u110 110),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2449 u103 103) u112 112),(R Z7353 u30 30),(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,Z3585⟩,⟨⟨(R Z621 u14 14),Z5291,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u78 Z1536 78),Z6791,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u53 Z2728 53),Z7501,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3854⟩,⟨⟨Z755,Z5573,Z755,Z755⟩,⟨(R Z1816 u103 103),Z6948,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R Z2909 u104 104),(R Z7728 u110 110),(R Z2909 u104 104),(R Z2909 u104 104)⟩,Z4258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4405,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u86 Z895 86),Z5678,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1871,(R (R Z7033 u64 64) u110 110),Z1871,Z1871⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z7778 u110 110),(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨(R u65 Z213 65),Z4686,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u86 Z1122 86),(R Z6028 u64 64),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2198,Z7203,Z2198,Z2198⟩,Z3352⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z5031,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R Z1337 u122 122),(R Z6618 u47 47),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2582,Z7421,Z2582,Z2582⟩,Z3651⟩,⟨⟨(R u78 Z690 78),(R Z5365 u103 103),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u91 Z1597 91),(R Z6852 u110 110),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2753,(R Z7588 u30 30),Z2753,Z2753⟩,(R Z3930 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4490,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u91 Z961 91),(R Z5721 u103 103),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1942,Z7080,Z1942,Z1942⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7831 u47 47) u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z281,Z4923,Z281,Z281⟩,⟨Z1158,(R Z6154 u110 110),Z1158,Z1158⟩,⟨Z2242,(R Z7238 u30 30),Z2242,Z2242⟩,Z3412⟩,⟨⟨(R u91 Z535 91),Z5206,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R (R u91 Z1392 91) u123 123),(R (R Z6700 u64 64) u110 110),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R Z2660 u123 123),(R Z7444 u30 30),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3741⟩,⟨⟨Z716,Z5413,Z716,Z716⟩,⟨(R u65 Z1689 65),Z6901,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 (R u86 Z2789 86) 117),(R (R Z7649 u30 30) u47 47),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,Z4090⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4532 u103 103),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1006 68),Z5794,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u40 Z2036 40),(R Z7117 u64 64),(R u40 Z2036 40),(R u40 Z2036 40)⟩,(R Z3206 u122 122)⟩,⟨⟨(R u4 Z340 4),Z4948,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u32 Z1202 32),Z6316,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2344 u110 110),(R (R Z7289 u64 64) u110 110),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3489⟩,⟨⟨(R u68 Z580 68),(R Z5259 u103 103),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1473,Z6752,Z1473,Z1473⟩,⟨(R u124 Z2703 124),Z7466,(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3806⟩,⟨⟨Z741,(R Z5541 u103 103),Z741,Z741⟩,⟨(R u106 Z1755 106),Z6933,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u117 Z2845 117),(R Z7687 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z4218⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4616,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u117 Z1062 117),Z5837,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7180,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R Z3263 u123 123)⟩,⟨⟨(R u1 Z389 1),Z4998,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z6434 u110 110),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u48 (R u40 Z2465 40) 48),(R Z7373 u110 110),(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,Z3593⟩,⟨⟨(R u78 Z629 78),Z5305,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u32 Z1555 32),Z6798,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u53 Z2735 53),(R Z7518 u110 110),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3873⟩,⟨⟨(R u32 Z764 32),Z5579,(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R u40 (R u4 Z1825 4) 40),Z6964,(R u40 (R u4 Z1825 4) 40),(R u40 (R u4 Z1825 4) 40)⟩,⟨(R u57 Z2916 57),(R (R Z7738 u30 30) u47 47),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z4280⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4415,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z914,Z5685,Z914,Z914⟩,⟨(R u117 Z1903 117),Z7042,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z3010 57),(R Z7790 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z225,Z4696,Z225,Z225⟩,⟨(R u86 Z1126 86),Z6042,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2219,(R Z7211 u110 110),Z2219,Z2219⟩,Z3359⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z5043,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u91 Z1369 91),(R Z6638 u110 110),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2602,Z7425,Z2602,Z2602⟩,Z3689⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z5372 u103 103),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u32 Z1611 32),(R Z6862 u64 64),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u53 Z2758 53),(R Z7614 u110 110),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z4054⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4500,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z976 4),(R Z5728 u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R Z1972 u104 104) u110 110),Z7086,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R (R Z7850 u47 47) u64 64) u110 110),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z303,Z4929,Z303,Z303⟩,⟨Z1166,Z6202,Z1166,Z1166⟩,⟨(R u124 (R u106 Z2271 106) 124),(R Z7249 u30 30),(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,Z3418⟩,⟨⟨(R u4 Z548 4),Z5227,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1406 32),Z6713,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2666,(R (R Z7449 u30 30) u110 110),Z2666,Z2666⟩,Z3762⟩,⟨⟨(R Z728 u47 47),Z5523,(R Z728 u47 47),(R Z728 u47 47)⟩,⟨(R u65 Z1703 65),(R Z6907 u30 30),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2809 53),(R Z7656 u110 110),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z4108⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4545 u103 103),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u68 Z1013 68),Z5809,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u48 (R u40 Z2044 40) 48),(R Z7128 u30 30),(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u40 (R u4 Z347 4) 40),(R Z4968 u103 103),(R u40 (R u4 Z347 4) 40),(R u40 (R u4 Z347 4) 40)⟩,⟨(R u86 Z1212 86),(R Z6334 u110 110),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u48 Z2351 48),(R Z7297 u30 30),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3536⟩,⟨⟨(R u68 Z587 68),(R Z5266 u103 103),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1485,Z6779,Z1485,Z1485⟩,⟨(R u124 Z2710 124),(R Z7473 u64 64),(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3828⟩,⟨⟨Z746,Z5557,Z746,Z746⟩,⟨Z1782,Z6937,Z1782,Z1782⟩,⟨(R Z2881 u64 64),(R (R Z7694 u30 30) u47 47),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z4230⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4633,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u117 Z1069 117),Z5864,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 Z2126 121),Z7189,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u124 Z3301 124)⟩,⟨⟨(R u65 Z415 65),(R Z5004 u103 103),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1296,(R Z6492 u64 64),Z1296,Z1296⟩,⟨(R (R u48 (R Z2477 u47 47) 48) u64 64),Z7399,(R (R u48 (R Z2477 u47 47) 48) u64 64),(R (R u48 (R Z2477 u47 47) 48) u64 64)⟩,Z3613⟩,⟨⟨(R u78 Z634 78),Z5334,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 Z1562 32),(R Z6819 u30 30),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u117 Z2739 117),Z7531,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3877⟩,⟨⟨(R u78 Z785 78),Z5586,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u4 Z1833 4),(R Z6991 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u57 Z2921 57),(R Z7746 u30 30),(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z4298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4469 u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z938 u27 27),Z5696,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u117 Z1917 117),Z7070,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u124 Z3096 124),(R Z7796 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z4708,(R (R Z253 u14 14) u22 22),(R (R Z253 u14 14) u22 22)⟩,⟨Z1134,(R Z6086 u110 110),Z1134,Z1134⟩,⟨Z2228,Z7220,Z2228,Z2228⟩,Z3376⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z5049,(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R u91 Z1375 91),(R Z6674 u110 110),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2611 u122 122),(R Z7431 u47 47),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3721⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z5393,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u32 (R Z1627 u30 30) 32),(R (R Z6880 u64 64) u110 110),(R u32 (R Z1627 u30 30) 32),(R u32 (R Z1627 u30 30) 32)⟩,⟨(R u117 Z2781 117),Z7635,(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z4059⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4510,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z984 4),(R Z5741 u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z7094 u64 64),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,Z3158⟩,⟨⟨Z328,Z4936,Z328,Z328⟩,⟨Z1178,Z6262,Z1178,Z1178⟩,⟨(R Z2316 u47 47),(R Z7261 u110 110),(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3427⟩,⟨⟨(R u4 Z557 4),Z5233,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u124 (R u91 Z1429 91) 124),Z6733,(R u124 (R u91 Z1429 91) 124),(R u124 (R u91 Z1429 91) 124)⟩,⟨(R Z2691 u60 60),Z7453,(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3778⟩,⟨⟨Z733,Z5528,Z733,Z733⟩,⟨Z1735,(R Z6913 u110 110),Z1735,Z1735⟩,⟨(R u53 Z2819 53),Z7665,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z4120⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4550 u103 103),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1023,Z5824,Z1023,Z1023⟩,⟨Z2083,Z7137,Z2083,Z2083⟩,(R Z3237 u47 47)⟩,⟨⟨(R u68 Z361 68),Z4974,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1235,(R Z6348 u64 64),Z1235,Z1235⟩,⟨Z2440,(R Z7306 u64 64),Z2440,Z2440⟩,Z3547⟩,⟨⟨Z599,Z5283,Z599,Z599⟩,⟨Z1499,(R Z6783 u30 30),Z1499,Z1499⟩,⟨(R u53 Z2723 53),(R Z7484 u110 110),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3835⟩,⟨⟨Z751,Z5562,Z751,Z751⟩,⟨Z1805,(R Z6942 u110 110),Z1805,Z1805⟩,⟨Z2903,(R Z7701 u110 110),Z2903,Z2903⟩,Z4246⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4642,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u86 Z1107 86),Z5962,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u106 Z2171 106),Z7193,(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3321⟩,⟨⟨(R u65 Z424 65),(R Z5010 u103 103),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1313 u30 30),(R Z6538 u30 30),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7403,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3619⟩,⟨⟨Z651,Z5339,Z651,Z651⟩,⟨Z1569,Z6827,Z1569,Z1569⟩,⟨(R u117 Z2743 117),(R Z7562 u110 110),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3881⟩,⟨⟨(R u1 Z814 1),(R Z5658 u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1838 4),(R Z7005 u110 110),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u57 Z2928 57),(R (R Z7759 u30 30) u110 110),(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z4376⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25038 ok25038)

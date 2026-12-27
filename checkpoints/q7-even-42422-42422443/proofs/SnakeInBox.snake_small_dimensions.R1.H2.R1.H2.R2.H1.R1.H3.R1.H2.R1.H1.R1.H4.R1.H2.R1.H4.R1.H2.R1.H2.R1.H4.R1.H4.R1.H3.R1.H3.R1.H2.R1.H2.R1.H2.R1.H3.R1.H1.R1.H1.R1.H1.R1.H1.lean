import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s34010 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 98964972404780) (lf 999920076843614278) (lf 90117)) (node (lf 3288670245) (lf 16107044910) (lf 3288670245) (lf 3288670245)) (node (lf 42336231399437) (lf 124807321665558) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523735119) (lf 120956211920916) (lf 8523735119) (lf 8523735119))) (node (node (lf 1812045835) (lf 1135006071204577332) (lf 1812045835) (lf 1812045835)) (node (lf 12148170899) (lf 9298086854736732602422) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881943) (lf 15235219512) (lf 122610110881943) (lf 122610110881943)) (node (lf 16376463544) (lf 8117288053041151606810) (lf 16376463544) (lf 16376463544))) (node (node (lf 1243006692703223812) (lf 15033491552) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12416622761) (lf 9298140910026889052236) (lf 12416622761) (lf 12416622761)) (node (lf 140202699612367) (lf 747674509326467084) (lf 140202699612367) (lf 140202699612367)) (node (lf 3227927) (lf 6789149506826970382372) (lf 3227927) (lf 3227927))) (node (node (lf 12684894349) (lf 981886979388424236) (lf 12684894349) (lf 12684894349)) (node (lf 1613893) (lf 8855464093750886432854) (lf 1613893) (lf 1613893)) (node (lf 132506789404901) (lf 738668409583337486) (lf 132506789404901) (lf 132506789404901)) (node (lf 3277145) (lf 120958090969136) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1204363) (lf 139646903238700) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 1080990361923141678) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 1022438072027676698) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057856689) (lf 855771900197208086) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 9887797105876965343236) (lf 1144014369836744758) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 103916265447603) (lf 9298194941127789690934) (lf 103916265447603) (lf 103916265447603)) (node (lf 15101272279) (lf 1044959921273897028) (lf 15101272279) (lf 15101272279)) (node (lf 14020088513050675347516) (lf 122056126103578) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 963870386017198214) (lf 1080981567239487574) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 105015911211163) (lf 126457662455886) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025212121) (lf 104463000535052) (lf 123710025212121) (lf 123710025212121)) (node (lf 3359023) (lf 12752027684) (lf 3359023) (lf 3359023))) (node (node (lf 1812127759) (lf 1135020364117164076) (lf 1812127759) (lf 1812127759)) (node (lf 98530627489893313900199942) (lf 9298194966416557129828) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1007727) (lf 12751847438) (lf 1007727) (lf 1007727)) (node (lf 3375461) (lf 12348686392) (lf 3375461) (lf 3375461)))) (node (node (node (lf 122887) (lf 125353251864622) (lf 122887) (lf 122887)) (node (lf 90673421238059478307651596) (lf 8043699249423435006004) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1071978770998050958) (lf 1022408385884373028) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 679987) (lf 999895884366217238) (lf 679987) (lf 679987))) (node (node (lf 1187857) (lf 13691314252) (lf 1187857) (lf 1187857)) (node (lf 9002857884217955877012) (lf 138550948364346) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610245066907) (lf 15235514460) (lf 122610245066907) (lf 122610245066907)) (node (lf 140203773386943) (lf 96767761055776) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14563877015) (lf 1144039658604183652) (lf 14563877015) (lf 14563877015)) (node (lf 68723570810925) (lf 9372026966613175435342) (lf 68723570810925) (lf 68723570810925)) (node (lf 64328477483045) (lf 5682263785514463297550) (lf 64328477483045) (lf 64328477483045)) (node (lf 3359035) (lf 11140726822) (lf 3359035) (lf 3359035))) (node (node (lf 12013838499) (lf 1135030259721961516) (lf 12013838499) (lf 12013838499)) (node (lf 5436416071) (lf 1022425976460066828) (lf 5436416071) (lf 5436416071)) (node (lf 1859787) (lf 14899331086) (lf 1859787) (lf 1859787)) (node (lf 3375473) (lf 8117540273311982485564) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1253511) (lf 927840488345157684) (lf 1253511) (lf 1253511)) (node (lf 7583703081) (lf 9298122882434240004148) (lf 7583703081) (lf 7583703081)) (node (lf 6107586579) (lf 846773493613166640) (lf 6107586579) (lf 6107586579)) (node (lf 2007269) (lf 108861718052886) (lf 2007269) (lf 2007269))) (node (node (lf 11879587985) (lf 1008919575289135182) (lf 11879587985) (lf 11879587985)) (node (lf 100617327796375) (lf 8855365009061525962828) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103053766861) (lf 5903633720499123699724) (lf 139103053766861) (lf 139103053766861)) (node (lf 3178765) (lf 8117450185926272122912) (lf 3178765) (lf 3178765))) (node (node (lf 120409073868947) (lf 123151745138732) (lf 120409073868947) (lf 120409073868947)) (node (lf 3825606689) (lf 138553498501216) (lf 3825606689) (lf 3825606689)) (node (lf 1892455) (lf 855768601125404686) (lf 1892455) (lf 1892455)) (node (lf 3342663) (lf 104465416454192) (lf 3342663) (lf 3342663))) (node (node (lf 1026919682362613892) (lf 963882476215304238) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1663051) (lf 1022438071222370318) (lf 1663051) (lf 1663051)) (node (lf 7315497005) (lf 6936768486617095995412) (lf 7315497005) (lf 7315497005)) (node (lf 3416479) (lf 14497071192) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 155659) (lf 102263641554988) (lf 990910671452045392) (lf 155659)) (node (lf 7046832169) (lf 1035945568885194798) (lf 7046832169) (lf 7046832169)) (node (lf 51132727140365) (lf 1022438071759241238) (lf 51132727140365) (lf 51132727140365)) (node (lf 17114734831) (lf 6493947550754970746902) (lf 17114734831) (lf 17114734831))) (node (node (lf 9597722763) (lf 918834388602028086) (lf 9597722763) (lf 9597722763)) (node (lf 12550824099) (lf 125356540198966) (lf 12550824099) (lf 12550824099)) (node (lf 118211661586583) (lf 1022435875286089788) (lf 118211661586583) (lf 118211661586583)) (node (lf 1024123) (lf 792718202181648410) (lf 1024123) (lf 1024123))) (node (node (lf 12147957909) (lf 15436128358) (lf 12147957909) (lf 12147957909)) (node (lf 11585104750433446281258) (lf 9371954907919625748556) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1144037465621479630) (lf 7969786150348663422988) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3490079) (lf 855780697229885476) (lf 3490079) (lf 3490079))) (node (node (lf 14832279693) (lf 13690830892) (lf 14832279693) (lf 14832279693)) (node (lf 11953940561512800755716) (lf 9372026971011221946454) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15638257865) (lf 855780695753490446) (lf 15638257865) (lf 15638257865)) (node (lf 3391835) (lf 8117414170323392626744) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597587) (lf 100064484048942) (lf 1597587) (lf 1597587)) (node (lf 12550758563) (lf 7527091336166825705524) (lf 12550758563) (lf 12550758563)) (node (lf 100949364581849158054887438) (lf 1022407286104293408) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 132507124990128) (lf 7969714098252183502870) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 13758472331) (lf 12483338298) (lf 13758472331) (lf 13758472331)) (node (lf 103915996995733) (lf 8855355991966666555450) (lf 103915996995733) (lf 103915996995733)) (node (lf 15101272217) (lf 124809469542470) (lf 15101272217) (lf 15101272217)) (node (lf 139104127525053) (lf 120956614574106) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 2214797335) (lf 1026940570734198874) (lf 2214797335) (lf 2214797335)) (node (lf 9224218816401005428890) (lf 8855401038958056620110) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123709958095064) (lf 999906878811570188) (lf 123709958095064) (lf 123709958095064)) (node (lf 3522863) (lf 11006509092) (lf 3522863) (lf 3522863))) (node (node (lf 157231907782670) (lf 15301640236) (lf 157231907782670) (lf 157231907782670)) (node (lf 127007486189767) (lf 9372081028500401651824) (lf 127007486189767) (lf 127007486189767)) (node (lf 811051) (lf 891790796914212878) (lf 811051) (lf 811051)) (node (lf 3408231) (lf 127555697705016) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1171591) (lf 138547391594542) (lf 1171591) (lf 1171591)) (node (lf 26941189316623) (lf 9298077846437966217268) (lf 26941189316623) (lf 26941189316623)) (node (lf 62128917192783) (lf 90166597910564) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007251) (lf 8117396137233185439766) (lf 2007251) (lf 2007251))) (node (node (lf 5435957263) (lf 1026932874287022156) (lf 5435957263) (lf 5435957263)) (node (lf 11437512781245968695334) (lf 9298140900131284402234) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 9224371956933029609626) (lf 15571116136) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1148555359906676926) (lf 101165807632416) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 12416458905) (lf 1135033558995271782) (lf 12416458905) (lf 12416458905)) (node (lf 16980091061) (lf 131955757547606) (lf 16980091061) (lf 16980091061)) (node (lf 107598678076771388835266596) (lf 6493929531958414721038) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3506491) (lf 828759093828583472) (lf 3506491) (lf 3506491))) (node (node (lf 55528357437477) (lf 1135039055815114796) (lf 55528357437477) (lf 55528357437477)) (node (lf 5973286981) (lf 124809469067276) (lf 5973286981) (lf 5973286981)) (node (lf 1663147) (lf 6789077440436839301140) (lf 1663147) (lf 1663147)) (node (lf 3482023) (lf 14899707964) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1253509) (lf 963869285229969460) (lf 1253509) (lf 1253509)) (node (lf 16107577512) (lf 9371954894725486215220) (lf 16107577512) (lf 16107577512)) (node (lf 14698569923) (lf 124806381568048) (lf 14698569923) (lf 14698569923)) (node (lf 16443547829) (lf 118757322850326) (lf 16443547829) (lf 16443547829))) (node (node (lf 1812111379) (lf 1080977169192976462) (lf 1812111379) (lf 1812111379)) (node (lf 828762948696850582) (lf 119860458373196) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15101305037) (lf 82472767504396) (lf 15101305037) (lf 15101305037)) (node (lf 3293453) (lf 8117459193125526880288) (lf 3293453) (lf 3293453))) (node (node (lf 10805797005) (lf 139646432821292) (lf 10805797005) (lf 10805797005)) (node (lf 175925887369248) (lf 139653278580836) (lf 175925887369248) (lf 175925887369248)) (node (lf 108203214782563297027211302) (lf 8117261024846317568014) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3457359) (lf 12752126000) (lf 3457359) (lf 3457359))) (node (node (lf 127005875314855) (lf 1080976068271767598) (lf 127005875314855) (lf 127005875314855)) (node (lf 13893214411) (lf 1022405086275698708) (lf 13893214411) (lf 13893214411)) (node (lf 16980484325) (lf 999895884231999508) (lf 16980484325) (lf 16980484325)) (node (lf 3539325) (lf 15570813032) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1138821) (lf 1105964) (lf 1818704) (lf 1138821)) (node (lf 12416524455) (lf 1035947767908483118) (lf 12416524455) (lf 12416524455)) (node (lf 100344827939109294114947140) (lf 15234940950) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114718415) (lf 693636811356061718) (lf 17114718415) (lf 17114718415))) (node (node (lf 10403045515) (lf 963870384741597238) (lf 10403045515) (lf 10403045515)) (node (lf 33538930286629) (lf 8265105215404137693238) (lf 33538930286629) (lf 33538930286629)) (node (lf 972895731106496662) (lf 16845865020) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2072827) (lf 101165404979226) (lf 2072827) (lf 2072827))) (node (node (lf 3691175955) (lf 16107044871) (lf 3691175955) (lf 3691175955)) (node (lf 11585104749883086422042) (lf 9371972922318135263308) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332555800657) (lf 828739302619283468) (lf 53332555800657) (lf 53332555800657)) (node (lf 3260709) (lf 96768029491236) (lf 3260709) (lf 3260709))) (node (node (lf 990879889287708812) (lf 1035940071326973996) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 918844288368394372) (lf 9372081016405773746266) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15638241449) (lf 8117396132835138928654) (lf 15638241449) (lf 15638241449)) (node (lf 3539291) (lf 122058542874680) (lf 3539291) (lf 3539291)))) (node (node (node (lf 172037) (lf 112159246352430) (lf 172037) (lf 172037)) (node (lf 33538124898317) (lf 102266661453876) (lf 33538124898317) (lf 33538124898317)) (node (lf 113813078204559) (lf 1022424878290599968) (lf 113813078204559) (lf 113813078204559)) (node (lf 958563) (lf 87970996813846) (lf 958563) (lf 958563))) (node (node (lf 5301739535) (lf 1035930177802911802) (lf 5301739535) (lf 5301739535)) (node (lf 101716973625493) (lf 8855364999165921312826) (lf 101716973625493) (lf 101716973625493)) (node (lf 12765696388745191374874) (lf 15235530832) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1139548160517701820) (lf 6493992592248802672672) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 3825410069) (lf 1026943869269082208) (lf 3825410069) (lf 3825410069)) (node (lf 4094124077) (lf 8855446074954330406990) (lf 4094124077) (lf 4094124077)) (node (lf 123709823844512) (lf 9395896332) (lf 123709823844512) (lf 123709823844512)) (node (lf 3375413) (lf 96768163708966) (lf 3375413) (lf 3375413))) (node (node (lf 794657) (lf 17046683692) (lf 794657) (lf 794657)) (node (lf 127008023109831) (lf 1022401787203895308) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941731) (lf 122055320797198) (lf 1941731) (lf 1941731)) (node (lf 3539303) (lf 122058542907452) (lf 3539303) (lf 3539303)))) (node (node (node (lf 335879) (lf 819754097153851444) (lf 335879) (lf 335879)) (node (lf 11142328842871013425166) (lf 8855364995867386429492) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 62128917192777) (lf 15235055652) (lf 62128917192777) (lf 62128917192777)) (node (lf 1859763) (lf 103364159832086) (lf 1859763) (lf 1859763))) (node (node (lf 3288604689) (lf 1135019265209892940) (lf 3288604689) (lf 3288604689)) (node (lf 105015777091763) (lf 9371954898024021098554) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332555817037) (lf 8117206980551277395980) (lf 53332555817037) (lf 53332555817037)) (node (lf 3547567) (lf 103364830920736) (lf 3547567) (lf 3547567))) (node (node (lf 6107127819) (lf 1144046255673950320) (lf 6107127819) (lf 6107127819)) (node (lf 139650796044470) (lf 125358956118106) (lf 139650796044470) (lf 139650796044470)) (node (lf 134705812644005) (lf 7305586271203111387150) (lf 134705812644005) (lf 134705812644005)) (node (lf 3408193) (lf 101166881374256) (lf 3408193) (lf 3408193))) (node (node (lf 88255274414894044026257412) (lf 1144013269854748718) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7047159881) (lf 1022399588314824718) (lf 7047159881) (lf 7047159881)) (node (lf 8389533805) (lf 6493974571253223391252) (lf 8389533805) (lf 8389533805)) (node (lf 3424627) (lf 122059079794758) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1384593) (lf 1008905281503756340) (lf 1384593) (lf 1384593)) (node (lf 131953274978448) (lf 9372080995515052818484) (lf 131953274978448) (lf 131953274978448)) (node (lf 48934106488855) (lf 11811971120) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798679) (lf 14899396630) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013707411) (lf 1144027564110495822) (lf 12013707411) (lf 12013707411)) (node (lf 3825655861) (lf 131955086458956) (lf 3825655861) (lf 3825655861)) (node (lf 123710025195735) (lf 6789122472035066576908) (lf 123710025195735) (lf 123710025195735)) (node (lf 3178773) (lf 990879885126402080) (lf 3178773) (lf 3178773))) (node (node (lf 12684845205) (lf 981883680853491756) (lf 12684845205) (lf 12684845205)) (node (lf 5033730115) (lf 138554572243056) (lf 5033730115) (lf 5033730115)) (node (lf 1071984270166999206) (lf 6936696425724523053070) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3260753) (lf 8117459201921619902512) (lf 3260753) (lf 3260753))) (node (node (lf 8486322021408760414342) (lf 1008919572671741998) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13893198019) (lf 81370504888340) (lf 13893198019) (lf 13893198019)) (node (lf 1957999) (lf 101165002326036) (lf 1957999) (lf 1957999)) (node (lf 3441023) (lf 990899676335702084) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1138823) (lf 131950321729580) (lf 14899970140) (lf 1138823)) (node (lf 15637749925) (lf 1080987063388209198) (lf 15637749925) (lf 15637749925)) (node (lf 1062970472097464516) (lf 1022413882771505178) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13577312605488510992464) (lf 6051252714582900473878) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 13624369291) (lf 1035927978779656246) (lf 13624369291) (lf 13624369291)) (node (lf 33538661720085) (lf 9298140897932261146678) (lf 33538661720085) (lf 33538661720085)) (node (lf 12691792317210438467608) (lf 1859774) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2072701) (lf 12751945754) (lf 2072701) (lf 2072701))) (node (node (lf 118209782145171) (lf 16912539772) (lf 118209782145171) (lf 118209782145171)) (node (lf 103916399648939) (lf 117661569302606) (lf 103916399648939) (lf 103916399648939)) (node (lf 1585320401323098192) (lf 846753701128798220) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3391789) (lf 846766895268331556) (lf 3391789) (lf 3391789))) (node (node (lf 990895282853150860) (lf 13825065004) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 1026932878649892996) (lf 8855473106447699329120) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 909421) (lf 999902480899211278) (lf 909421) (lf 909421)) (node (lf 3408225) (lf 8117450199120411656248) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1220741) (lf 1105966) (lf 1220741) (lf 1220741)) (node (lf 33538124849165) (lf 8855274923874838855732) (lf 33538124849165) (lf 33538124849165)) (node (lf 131406606491791) (lf 1022438072430329888) (lf 131406606491791) (lf 131406606491791)) (node (lf 974931) (lf 855780696290361366) (lf 974931) (lf 974931))) (node (node (lf 79174434898054) (lf 1144016568860000314) (lf 79174434898054) (lf 79174434898054)) (node (lf 6936804533563976614036) (lf 123157785346106) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122610379350227) (lf 124809469689944) (lf 122610379350227) (lf 122610379350227)) (node (lf 1720444884832141422) (lf 91270202834976) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 5973155865) (lf 1035953267547095140) (lf 5973155865) (lf 5973155865)) (node (lf 68723570860077) (lf 9298185947122674466894) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892579) (lf 120955675049996) (lf 1892579) (lf 1892579)) (node (lf 3424567) (lf 882809991709884454) (lf 3424567) (lf 3424567))) (node (node (lf 2617548835) (lf 1080983764853276716) (lf 2617548835) (lf 2617548835)) (node (lf 8486466157489772093574) (lf 1022413881831981068) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1958115) (lf 999920073085517838) (lf 1958115) (lf 1958115)) (node (lf 3391851) (lf 107764756545596) (lf 3391851) (lf 3391851)))) (node (node (node (lf 598057) (lf 918833288956182580) (lf 598057) (lf 598057)) (node (lf 62125695688749) (lf 125356405981236) (lf 62125695688749) (lf 62125695688749)) (node (lf 101553901350691461298454544) (lf 91266109538342) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8389566565) (lf 882787995705966614) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805715087) (lf 13825515598) (lf 10805715087) (lf 10805715087)) (node (lf 105015777091735) (lf 9372080998813587701818) (lf 105015777091735) (lf 105015777091735)) (node (lf 1567320846489067596) (lf 7231790286609372577804) (lf 1567320846489067596) (lf 1567320846489067596)) (node (lf 3227913) (lf 990896382364319776) (lf 3227913) (lf 3227913))) (node (node (lf 14698111123) (lf 113254932529196) (lf 14698111123) (lf 14698111123)) (node (lf 139650796044470) (lf 139652607492186) (lf 139650796044470) (lf 139650796044470)) (node (lf 9003074085041039229092) (lf 82472901722126) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227973) (lf 7969840213335401267248) (lf 3227973) (lf 3227973))) (node (node (lf 810740302977712260) (lf 1135007169977434158) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14564270277) (lf 1022413881966198798) (lf 14564270277) (lf 14564270277)) (node (lf 7315693645) (lf 87970862596116) (lf 7315693645) (lf 7315693645)) (node (lf 3187075) (lf 14899724368) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1646761) (lf 1035926879268028468) (lf 1646761) (lf 1646761)) (node (lf 3959873587) (lf 8265060179407863906358) (lf 3959873587) (lf 3959873587)) (node (lf 122610110882003) (lf 1022420481854636088) (lf 122610110882003) (lf 122610110882003)) (node (lf 16443580601) (lf 6936696432321592819738) (lf 16443580601) (lf 16443580601))) (node (node (lf 14161207443) (lf 14630469639) (lf 14161207443) (lf 14161207443)) (node (lf 101717107974297) (lf 8855401037858544992332) (lf 101717107974297) (lf 101717107974297)) (node (lf 140202833862871) (lf 87970325725196) (lf 140202833862871) (lf 140202833862871)) (node (lf 3293461) (lf 999920074293477408) (lf 3293461) (lf 3293461))) (node (node (lf 14832607387) (lf 1144013269854748716) (lf 14832607387) (lf 14832607387)) (node (lf 13624729795) (lf 8412724221582542372950) (lf 13624729795) (lf 13624729795)) (node (lf 62129454243941) (lf 8117288046444081840142) (lf 62129454243941) (lf 62129454243941)) (node (lf 3490135) (lf 1044931877553176624) (lf 3490135) (lf 3490135))) (node (node (lf 2751782949) (lf 14362001454) (lf 2751782949) (lf 2751782949)) (node (lf 14698504331) (lf 1022401787874983958) (lf 14698504331) (lf 14698504331)) (node (lf 7584210991) (lf 12751896596) (lf 7584210991) (lf 7584210991)) (node (lf 98965106622469) (lf 999920076709396548) (lf 98965106622469) (lf 98965106622469)))))) (node (node (node (node (node (lf 90119) (lf 98965106622508) (lf 120959567364166) (lf 90119)) (node (lf 3825541157) (lf 16912449582) (lf 3825541157) (lf 3825541157)) (node (lf 51132458688525) (lf 1022425977131155478) (lf 51132458688525) (lf 51132458688525)) (node (lf 8523735087) (lf 14899380244) (lf 8523735087) (lf 8523735087))) (node (node (lf 2885787659) (lf 1144013270325116980) (lf 2885787659) (lf 2885787659)) (node (lf 12550856883) (lf 117659958689846) (lf 12550856883) (lf 12550856883)) (node (lf 119311441649815) (lf 1022424880169648188) (lf 119311441649815) (lf 119311441649815)) (node (lf 16376332472) (lf 999887088541499418) (lf 16376332472) (lf 16376332472))) (node (node (lf 10182836929063844724740) (lf 15301910628) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12416622745) (lf 8412724216084984234060) (lf 12416622745) (lf 12416622745)) (node (lf 140202699579599) (lf 6936768482219049484300) (lf 140202699579599) (lf 140202699579599)) (node (lf 3162395) (lf 855775199671664676) (lf 3162395) (lf 3162395))) (node (node (lf 14832377997) (lf 1008908577555300396) (lf 14832377997) (lf 14832377997)) (node (lf 11953832472922519257092) (lf 9371972927815693402198) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15638257893) (lf 90169483231246) (lf 15638257893) (lf 15638257893)) (node (lf 3293529) (lf 14899609648) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1335435) (lf 139647037456428) (lf 1335435) (lf 1335435)) (node (lf 3154485291) (lf 1135033558256893998) (lf 3154485291) (lf 3154485291)) (node (lf 1062970472097415308) (lf 1044959918455324698) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507124990184) (lf 7231844335302459260950) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 81000834017446539126980612) (lf 918836587491065914) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101716973740197) (lf 7600977394952135344186) (lf 101716973740197) (lf 101716973740197)) (node (lf 14564384969) (lf 15235317828) (lf 14564384969) (lf 14564384969)) (node (lf 14020088513050675216444) (lf 10335420442) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 963870385950048390) (lf 1135024762163740677) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9224227824150620029098) (lf 131955220676686) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123710025212065) (lf 990896381022142476) (lf 123710025212065) (lf 123710025212065)) (node (lf 3408175) (lf 882795692287361060) (lf 3408175) (lf 3408175))) (node (node (lf 157232310468630) (lf 14362001452) (lf 157232310468630) (lf 157232310468630)) (node (lf 98531217785703672605851654) (lf 9371981942711529554020) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909387) (lf 882783597659455502) (lf 909387) (lf 909387)) (node (lf 3391845) (lf 118759604551736) (lf 3391845) (lf 3391845)))) (node (node (node (lf 188423) (lf 125353386082350) (lf 188423) (lf 188423)) (node (lf 90673421238057828838834188) (lf 8265060178308352278580) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1071978770998018190) (lf 1022418281489170468) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 111830139851395718072385586) (lf 96767089967126) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1140973581) (lf 981896878013235276) (lf 1140973581) (lf 1140973581)) (node (lf 9002857885867424645268) (lf 139650460008506) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610245001371) (lf 16846127196) (lf 122610245001371) (lf 122610245001371)) (node (lf 140204511707358) (lf 828750297735561248) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 10805780629) (lf 1144039658738401380) (lf 10805780629) (lf 10805780629)) (node (lf 12685107381) (lf 119861129461846) (lf 12685107381) (lf 12685107381)) (node (lf 57731139018789) (lf 5903624714399380570126) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391803) (lf 8117540261217354580006) (lf 3391803) (lf 3391803))) (node (node (lf 12013854883) (lf 1144037459110920236) (lf 12013854883) (lf 12013854883)) (node (lf 5973286983) (lf 124803965648908) (lf 5973286983) (lf 5973286983)) (node (lf 1859755) (lf 127552879132686) (lf 1859755) (lf 1859755)) (node (lf 3408241) (lf 118759872987196) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1384583) (lf 12080685108) (lf 1384583) (lf 1384583)) (node (lf 7583703057) (lf 8855419039062914973748) (lf 7583703057) (lf 7583703057)) (node (lf 14698602707) (lf 1022420481317765168) (lf 14698602707) (lf 14698602707)) (node (lf 2007221) (lf 990874387568263190) (lf 2007221) (lf 2007221))) (node (node (lf 792721505079378060) (lf 1026933973664432206) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 105015642742935) (lf 9298086866831360507980) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832853197) (lf 7231799293808627335180) (lf 14832853197) (lf 14832853197)) (node (lf 3195149) (lf 107762877497376) (lf 3195149) (lf 3195149))) (node (node (lf 120409073868939) (lf 126450682675244) (lf 120409073868939) (lf 120409073868939)) (node (lf 1441184869865881632) (lf 139653010145376) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 57731273252903) (lf 7231817309306648477710) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457357) (lf 972881984928546864) (lf 3457357) (lf 3457357))) (node (node (lf 1368103) (lf 981896874993221678) (lf 1368103) (lf 1368103)) (node (lf 5302231115) (lf 124809469083662) (lf 5302231115) (lf 5302231115)) (node (lf 16175177957) (lf 855780696156143636) (lf 16175177957) (lf 16175177957)) (node (lf 3441021) (lf 122060556189788) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 286731) (lf 112159246352428) (lf 14496235600) (lf 286731)) (node (lf 7046897705) (lf 1080981565829988398) (lf 7046897705) (lf 7046897705)) (node (lf 59929625468997) (lf 122055857823766) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175194319) (lf 6936669408524805292054) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403029131) (lf 927841587722567734) (lf 10403029131) (lf 10403029131)) (node (lf 12550824083) (lf 131953610063926) (lf 12550824083) (lf 12550824083)) (node (lf 122609976533143) (lf 1022438074309378108) (lf 122609976533143) (lf 122609976533143)) (node (lf 1040507) (lf 999895884634652698) (lf 1040507) (lf 1040507))) (node (node (lf 810731505810817156) (lf 15436144742) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11585104750433446281242) (lf 8486529206778466173004) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1144037465621446862) (lf 8117360102938608271372) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3522847) (lf 792723699739787300) (lf 3522847) (lf 3522847))) (node (node (lf 14832607381) (lf 963882476215304236) (lf 14832607381) (lf 14832607381)) (node (lf 125907571876035) (lf 8855446081551400173658) (lf 125907571876035) (lf 125907571876035)) (node (lf 15638257833) (lf 7231916388498450808846) (lf 15638257833) (lf 15638257833)) (node (lf 3440987) (lf 8560136028093227171896) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597603) (lf 102263507337262) (lf 1597603) (lf 1597603)) (node (lf 12550758539) (lf 100067638165556) (lf 12550758539) (lf 12550758539)) (node (lf 12322920481182758551566) (lf 1022413883174158368) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 132507124957360) (lf 8117288050842128351254) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 13758505101) (lf 12483354682) (lf 13758505101) (lf 13758505101)) (node (lf 99517816152213) (lf 9298077849736501100602) (lf 99517816152213) (lf 99517816152213)) (node (lf 1008925627905540248) (lf 15235334214) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1139548161054703836) (lf 1044957169676255258) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 3825410071) (lf 1026940570868416602) (lf 3825410071) (lf 3825410071)) (node (lf 9224227823600260169882) (lf 9298122896727891165262) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1013431976714764448) (lf 107761535320076) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3211569) (lf 120957285662756) (lf 3211569) (lf 3211569))) (node (node (lf 1318945) (lf 15435874348) (lf 1318945) (lf 1318945)) (node (lf 118211393151171) (lf 1022395190134030348) (lf 118211393151171) (lf 118211393151171)) (node (lf 614443) (lf 999907978457432078) (lf 614443) (lf 614443)) (node (lf 3424615) (lf 882809993186279484) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1237127) (lf 138547525812270) (lf 1237127) (lf 1237127)) (node (lf 11142049619144025096206) (lf 113261777895476) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 53331750412305) (lf 124805576261668) (lf 53331750412305) (lf 53331750412305)) (node (lf 2007219) (lf 101165136543766) (lf 2007219) (lf 2007219))) (node (node (lf 2214731789) (lf 1035940073541779532) (lf 2214731789) (lf 2214731789)) (node (lf 11437512781245968695318) (lf 8412724206189379584058) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 9224362949183415074970) (lf 5903597691702104670220) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3416479) (lf 855787294031314976) (lf 3416479) (lf 3416479))) (node (node (lf 14563942553) (lf 1144040758115811430) (lf 14563942553) (lf 14563942553)) (node (lf 138551150198964) (lf 138552827412566) (lf 138551150198964) (lf 138551150198964)) (node (lf 130307766132933) (lf 6936651389728249266190) (lf 130307766132933) (lf 130307766132933)) (node (lf 3522875) (lf 8117396151526836600880) (lf 3522875) (lf 3522875))) (node (node (lf 55528894341157) (lf 1144046255204073516) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047028805) (lf 15234859020) (lf 7047028805) (lf 7047028805)) (node (lf 9224444023323630321834) (lf 82473304375316) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3506545) (lf 127555966140476) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1384581) (lf 963869285364187188) (lf 1384581) (lf 1384581)) (node (lf 131953274978448) (lf 9371972909123995729972) (lf 131953274978448) (lf 131953274978448)) (node (lf 14698569875) (lf 96765278289968) (lf 14698569875) (lf 14698569875)) (node (lf 8523800679) (lf 999920073622388758) (lf 8523800679) (lf 8523800679))) (node (node (lf 1812127763) (lf 1080977169327194190) (lf 1812127763) (lf 1812127763)) (node (lf 855785096552431766) (lf 123158993305676) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 16980386013) (lf 8117261023746805940236) (lf 16980386013) (lf 16980386013)) (node (lf 3326221) (lf 999907979665391648) (lf 3326221) (lf 3326221))) (node (node (lf 12684894363) (lf 837768490630152236) (lf 12684894363) (lf 12684894363)) (node (lf 175925618933792) (lf 131956831289446) (lf 175925618933792) (lf 175925618933792)) (node (lf 128108608413863) (lf 84671925010446) (lf 128108608413863) (lf 128108608413863)) (node (lf 3490127) (lf 882802289357127728) (lf 3490127) (lf 3490127))) (node (node (lf 127005875298467) (lf 1135019264605519918) (lf 127005875298467) (lf 127005875298467)) (node (lf 13758980291) (lf 1022407285298987028) (lf 13758980291) (lf 13758980291)) (node (lf 15906676941) (lf 96766955749396) (lf 15906676941) (lf 15906676941)) (node (lf 3359103) (lf 8117459212916736180292) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1204357) (lf 123154228576300) (lf 15570108496) (lf 1204357)) (node (lf 15637749927) (lf 1080983764853276718) (lf 15637749927) (lf 15637749927)) (node (lf 121509793849541) (lf 16845553686) (lf 121509793849541) (lf 121509793849541)) (node (lf 1144046262788341966) (lf 8117261029244364079126) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 11476787339) (lf 1008906381015384118) (lf 11476787339) (lf 11476787339)) (node (lf 33538930286613) (lf 8486466144289054965814) (lf 33538930286613) (lf 33538930286613)) (node (lf 999917878962077846) (lf 12751495248) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 2089211) (lf 103364428267546) (lf 2089211) (lf 2089211))) (node (node (lf 5838659603) (lf 16107233392) (lf 5838659603) (lf 5838659603)) (node (lf 105016045559987) (lf 9298194953222417596492) (lf 105016045559987) (lf 105016045559987)) (node (lf 53332555800609) (lf 8117396131735627300876) (lf 53332555800609) (lf 53332555800609)) (node (lf 3309861) (lf 8117396144929766834212) (lf 3309861) (lf 3309861))) (node (node (lf 990895282853200020) (lf 1080976068271767596) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 8412634141899923931268) (lf 8855464099248444571744) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16175145161) (lf 101164599672846) (lf 16175145161) (lf 16175145161)) (node (lf 3342685) (lf 1044939579503476792) (lf 3342685) (lf 3342685)))) (node (node (node (lf 303109) (lf 113258623778862) (lf 303109) (lf 303109)) (node (lf 33538393350181) (lf 7896044232040197341236) (lf 33538393350181) (lf 33538393350181)) (node (lf 122609439694991) (lf 1022425977802244128) (lf 122609439694991) (lf 122609439694991)) (node (lf 958547) (lf 999889287296352278) (lf 958547) (lf 958547))) (node (node (lf 5301985295) (lf 1080966174076698682) (lf 5301985295) (lf 5301985295)) (node (lf 134702591025317) (lf 9298086856935755857978) (lf 134702591025317) (lf 134702591025317)) (node (lf 12765696388745191309338) (lf 127558583386192) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 9335178535360133824700) (lf 855774099891585056) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 5972893717) (lf 1080987064797626464) (lf 5972893717) (lf 5972893717)) (node (lf 8389107771) (lf 9298167932724164952142) (lf 8389107771) (lf 8389107771)) (node (lf 827491) (lf 8117540246923703418892) (lf 827491) (lf 827491)) (node (lf 3424565) (lf 8560118003799113007142) (lf 3424565) (lf 3424565))) (node (node (lf 15100813465) (lf 1008923970718318636) (lf 15100813465) (lf 15100813465)) (node (lf 7896134315035445444742) (lf 1022405085738827788) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2056429) (lf 9530114062) (lf 2056429) (lf 2056429)) (node (lf 3260777) (lf 12752224316) (lf 3260777) (lf 3260777)))) (node (node (node (lf 204817) (lf 819754097288069172) (lf 204817) (lf 204817)) (node (lf 11142328842320922066958) (lf 117659824472116) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 62128917192721) (lf 16845668388) (lf 62128917192721) (lf 62128917192721)) (node (lf 1728691) (lf 990896381693231126) (lf 1728691) (lf 1728691))) (node (node (lf 5436088337) (lf 1135019265344110668) (lf 5436088337) (lf 5436088337)) (node (lf 101717107957927) (lf 8855464078357723643962) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057755) (lf 78074720927756) (lf 68725987057755) (lf 68725987057755)) (node (lf 3383707) (lf 891817190561988640) (lf 3383707) (lf 3383707))) (node (node (lf 6107389979) (lf 1144052852743716988) (lf 6107389979) (lf 6107389979)) (node (lf 139650796044470) (lf 126458467762266) (lf 139650796044470) (lf 139650796044470)) (node (lf 128108474179749) (lf 675618014800035854) (lf 128108474179749) (lf 128108474179749)) (node (lf 3473729) (lf 855787295105056816) (lf 3473729) (lf 3473729))) (node (node (lf 88255274414894044227608580) (lf 918834384642424878) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 13490512069) (lf 1022401787338113038) (lf 13490512069) (lf 13490512069)) (node (lf 7584194637) (lf 6789122476433113088020) (lf 7584194637) (lf 7584194637)) (node (lf 3506547) (lf 13289111622) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1646737) (lf 1008905281637974068) (lf 1646737) (lf 1646737)) (node (lf 1466419) (lf 8043618185729653817398) (lf 1466419) (lf 1466419)) (node (lf 12618104419557713788998) (lf 15235153968) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 7986798647) (lf 127553416003606) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161191059) (lf 14362386518) (lf 14161191059) (lf 14161191059)) (node (lf 3825639465) (lf 138552156323916) (lf 3825639465) (lf 3825639465)) (node (lf 123710025195727) (lf 855771899526119436) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195157) (lf 122056528756768) (lf 3195157) (lf 3195157))) (node (node (lf 14832328853) (lf 1008905279020367916) (lf 14832328853) (lf 14832328853)) (node (lf 13356277955) (lf 139654083887216) (lf 13356277955) (lf 13356277955)) (node (lf 1044962122311188646) (lf 855771899660337166) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3342673) (lf 108863462883376) (lf 3342673) (lf 3342673))) (node (node (lf 1035927981128999046) (lf 1035941170838618158) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 14698537163) (lf 1022438071625023508) (lf 14698537163) (lf 14698537163)) (node (lf 7584211047) (lf 7969840197942238478356) (lf 7584211047) (lf 7584211047)) (node (lf 3473791) (lf 122058944675908) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1204359) (lf 131950455947308) (lf 127558113624156) (lf 1204359)) (node (lf 12416589993) (lf 1135030259721961518) (lf 12416589993) (lf 12416589993)) (node (lf 990904631520952460) (lf 1022420479841370138) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13577312605488510992432) (lf 6493974572352735019030) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7453250302387237781643) (lf 1080963975053443126) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64324987297813) (lf 8412724203990356328502) (lf 64324987297813) (lf 64324987297813)) (node (lf 1549287205854838808) (lf 2056382) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 68727329366109) (lf 8117450182627737239578) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 819738705199775878) (lf 17046741118) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 103916399648923) (lf 119860592590926) (lf 103916399648923) (lf 103916399648923)) (node (lf 1585320401323098144) (lf 7969840193544191967244) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3440941) (lf 7969840206738331500580) (lf 3440941) (lf 3440941))) (node (node (lf 2214813719) (lf 963883575726948396) (lf 2214813719) (lf 2214813719)) (node (lf 1630279) (lf 9298240000213807661152) (lf 1630279) (lf 1630279)) (node (lf 893003) (lf 103363622961166) (lf 893003) (lf 893003)) (node (lf 3473761) (lf 107764488110136) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1351813) (lf 117656804573230) (lf 1351813) (lf 1351813)) (node (lf 59926403915789) (lf 9371783757939645825076) (lf 59926403915789) (lf 59926403915789)) (node (lf 1071978770998051014) (lf 1044959918857977888) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 974899) (lf 7305703369191469744150) (lf 974899) (lf 974899))) (node (node (lf 927820697673220230) (lf 927853682484691020) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 9002857885867424759972) (lf 125356808634426) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610379350219) (lf 15235481688) (lf 122610379350219) (lf 122610379350219)) (node (lf 210015244730486) (lf 855780696961450016) (lf 210015244730486) (lf 210015244730486))) (node (node (lf 10268893333) (lf 1080989263820882020) (lf 10268893333) (lf 10268893333)) (node (lf 4094074925) (lf 9371972923417646891086) (lf 4094074925) (lf 4094074925)) (node (lf 1859779) (lf 14899314700) (lf 1859779) (lf 1859779)) (node (lf 3473719) (lf 12752044070) (lf 3473719) (lf 3473719))) (node (node (lf 2886000675) (lf 1135026961187029036) (lf 2886000675) (lf 2886000675)) (node (lf 8486466157489704943750) (lf 1022418279878557708) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2056431) (lf 8560280120191559106574) (lf 2056431) (lf 2056431)) (node (lf 3457387) (lf 108864268189756) (lf 3457387) (lf 3457387)))) (node (node (node (lf 79791760605869320014184452) (lf 918833285130780679) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3288719401) (lf 131953475846196) (lf 3288719401) (lf 3288719401)) (node (lf 101553901350691461164236816) (lf 1022438072832983078) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8389566517) (lf 8117450180428713984022) (lf 8389566517) (lf 8389566517))) (node (node (lf 11879456911) (lf 13825531982) (lf 11879456911) (lf 11879456911)) (node (lf 101717107859607) (lf 113263388508236) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709890977997) (lf 666609716033650700) (lf 123709890977997) (lf 123709890977997)) (node (lf 3260681) (lf 122058542678048) (lf 3260681) (lf 3260681))) (node (node (lf 12550627467) (lf 376876) (lf 12550627467) (lf 12550627467)) (node (lf 4094107697) (lf 125359358771296) (lf 4094107697) (lf 4094107697)) (node (lf 8707908163813707907236) (lf 5903651735997144842254) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3260741) (lf 999902483180912688) (lf 3260741) (lf 3260741))) (node (node (lf 1026913085091496068) (lf 12482723886) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15638012101) (lf 1022420479036063758) (lf 15638012101) (lf 15638012101)) (node (lf 7315693613) (lf 7231862348601457147924) (lf 7315693613) (lf 7315693613)) (node (lf 3219847) (lf 1556560) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7379454317793767374980) (lf 1035926879402246196) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12282405043) (lf 8412634131997808754742) (lf 12282405043) (lf 12282405043)) (node (lf 119311441748167) (lf 101161714188344) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443449529) (lf 855771900465643546) (lf 16443449529) (lf 16443449529))) (node (node (lf 12013756563) (lf 14630838362) (lf 12013756563) (lf 12013756563)) (node (lf 12416639157) (lf 8265123241897275113548) (lf 12416639157) (lf 12416639157)) (node (lf 140202833862863) (lf 738667310071709708) (lf 140202833862863) (lf 140202833862863)) (node (lf 3326229) (lf 120957017227296) (lf 3326229) (lf 3326229))) (node (node (lf 10805747853) (lf 12214255660) (lf 10805747853) (lf 10805747853)) (node (lf 14161600707) (lf 8855446079352376918102) (lf 14161600707) (lf 14161600707)) (node (lf 62129454227497) (lf 999887087736193038) (lf 62129454227497) (lf 62129454227497)) (node (lf 3178841) (lf 11811815472) (lf 3178841) (lf 3178841))) (node (node (lf 3288670247) (lf 14630469678) (lf 3288670247) (lf 3288670247)) (node (lf 8043708269824413548682) (lf 1022405086409916438) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8523735143) (lf 882786896194338836) (lf 8523735143) (lf 8523735143)) (node (lf 100064618266629) (lf 120959433146436) (lf 100064618266629) (lf 100064618266629)))))) (node (node (node (node (node (lf 155655) (lf 100064484048940) (lf 14899789894) (lf 155655)) (node (lf 7046766629) (lf 17046683694) (lf 7046766629) (lf 7046766629)) (node (lf 51132727140421) (lf 124804636737558) (lf 51132727140421) (lf 51132727140421)) (node (lf 7449731119) (lf 127553281785876) (lf 7449731119) (lf 7449731119))) (node (node (lf 5033271307) (lf 1144013270459334708) (lf 5033271307) (lf 5033271307)) (node (lf 12282388643) (lf 119858981978166) (lf 12282388643) (lf 12282388643)) (node (lf 122609976631495) (lf 1022425979681292348) (lf 122609976631495) (lf 122609976631495)) (node (lf 134155989614776) (lf 87971265249306) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 1243022086067363844) (lf 15301640199) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 833265998702641304) (lf 8486511192379956658252) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1008928926708973774) (lf 7231916387398939181068) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3359007) (lf 91270471270436) (lf 3359007) (lf 3359007))) (node (node (lf 14832607393) (lf 1080966172666970156) (lf 14832607393) (lf 14832607393)) (node (lf 97926681079912863791333380) (lf 8855473100950141190230) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16175145191) (lf 747675608838094862) (lf 16175145191) (lf 16175145191)) (node (lf 3342681) (lf 127555160834096) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1597579) (lf 98964972404782) (lf 1597579) (lf 1597579)) (node (lf 3959791659) (lf 1135039055815114798) (lf 3959791659) (lf 3959791659)) (node (lf 1695823) (lf 15234973722) (lf 1695823) (lf 1695823)) (node (lf 1085498367919587504) (lf 7305631311597431685142) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 9887797121270128132100) (lf 918836587625283642) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 101716973740181) (lf 112162668904506) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564384921) (lf 124807857963078) (lf 14564384921) (lf 14564384921)) (node (lf 14020088513050138345532) (lf 118757591285786) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1253401) (lf 1135024762902249558) (lf 1253401) (lf 1253401)) (node (lf 9224227824150620029082) (lf 138552290541646) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123710025179297) (lf 12751831052) (lf 123710025179297) (lf 123710025179297)) (node (lf 3440943) (lf 7969876235535350530084) (lf 3440943) (lf 3440943))) (node (node (lf 157232310468622) (lf 14630469676) (lf 157232310468622) (lf 157232310468622)) (node (lf 98531217821732469624815622) (lf 9372026978707803340900) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909355) (lf 8117450176030667472910) (lf 909355) (lf 909355)) (node (lf 3424613) (lf 120958627840056) (lf 3424613) (lf 3424613)))) (node (node (node (lf 319495) (lf 126452763508782) (lf 319495) (lf 319495)) (node (lf 26941189349415) (lf 8412634130898297126964) (lf 26941189349415) (lf 26941189349415)) (node (lf 53331750412365) (lf 1022420480512458788) (lf 53331750412365) (lf 53331750412365)) (node (lf 2056437) (lf 828744800177422358) (lf 2056437) (lf 2056437))) (node (node (lf 2214731791) (lf 1008918475777507404) (lf 2214731791) (lf 2214731791)) (node (lf 1499191) (lf 9298122885732774887482) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675210) (lf 1859806) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 140204511707326) (lf 7969822190140798730272) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 12416393365) (lf 1080990363332509798) (lf 12416393365) (lf 12416393365)) (node (lf 139100906021045) (lf 123159664394326) (lf 139100906021045) (lf 139100906021045)) (node (lf 107598678076773038304280644) (lf 666610815545278478) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440955) (lf 120957419880486) (lf 3440955) (lf 3440955))) (node (node (lf 8338730055520019054755) (lf 1080990361923141676) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047028807) (lf 1022435872064864268) (lf 7047028807) (lf 7047028807)) (node (lf 2056395) (lf 5682272796012252938260) (lf 2056395) (lf 2056395)) (node (lf 3441009) (lf 120958896275516) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1646727) (lf 12080021511) (lf 1646727) (lf 1646727)) (node (lf 91882494582086001678942224) (lf 8855446060660679245876) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14430134467) (lf 104465416609840) (lf 14430134467) (lf 14430134467)) (node (lf 16980549861) (lf 122055857668118) (lf 16980549861) (lf 16980549861))) (node (node (lf 1204243) (lf 1026933973798649934) (lf 1204243) (lf 1204243)) (node (lf 855785096552530086) (lf 9371873843126332932172) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 16980353243) (lf 675616915288408076) (lf 16980353243) (lf 16980353243)) (node (lf 3244301) (lf 891800692518862880) (lf 3244301) (lf 3244301))) (node (node (lf 981886983751221386) (lf 131948911902764) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 175925887434800) (lf 131956697071716) (lf 175925887434800) (lf 175925887434800)) (node (lf 108203214782563847118798918) (lf 7305604285601620901902) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3359055) (lf 122058542809136) (lf 3359055) (lf 3359055))) (node (node (lf 56628540203047) (lf 1008918473160097838) (lf 56628540203047) (lf 56628540203047)) (node (lf 6107537483) (lf 15234875406) (lf 6107537483) (lf 6107537483)) (node (lf 16980517101) (lf 792714903646765076) (lf 16980517101) (lf 16980517101)) (node (lf 3473789) (lf 14765506652) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 548875) (lf 113258757996588) (lf 122060555386960) (lf 548875)) (node (lf 11342766245) (lf 1135024762163740718) (lf 11342766245) (lf 11342766245)) (node (lf 51132458639373) (lf 124809469149206) (lf 51132458639373) (lf 51132458639373)) (node (lf 17114718439) (lf 855768601662275606) (lf 17114718439) (lf 17114718439))) (node (node (lf 11476770955) (lf 927841587856785462) (lf 11476770955) (lf 11476770955)) (node (lf 6863008549520194945170) (lf 138550679928886) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 999917878962176198) (lf 12617277500) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1007707) (lf 96767358402586) (lf 1007707) (lf 1007707))) (node (node (lf 1237015) (lf 16107044869) (lf 1237015) (lf 1237015)) (node (lf 11585104750433446215706) (lf 8855464088253328293964) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1144036915530088654) (lf 96766418878476) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3195173) (lf 7969786163542802956324) (lf 3195173) (lf 3195173))) (node (node (lf 14832607373) (lf 981896874993221676) (lf 14832607373) (lf 14832607373)) (node (lf 125907840311491) (lf 9298167939321234718810) (lf 125907840311491) (lf 125907840311491)) (node (lf 16175145189) (lf 792711605111881742) (lf 16175145189) (lf 16175145189)) (node (lf 3473755) (lf 103366441533496) (lf 3473755) (lf 3473755)))) (node (node (node (lf 7158066364012550996100) (lf 102263641554990) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102266058326154) (lf 9297978767246163886132) (lf 102266058326154) (lf 102266058326154)) (node (lf 12322920480632667160590) (lf 1022418281220735008) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 132506990739632) (lf 999887088273063958) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 918813498284261508) (lf 1008908580038639674) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103916265447589) (lf 113262180548666) (lf 103916265447589) (lf 103916265447589)) (node (lf 1794139) (lf 124809065988176) (lf 1794139) (lf 1794139)) (node (lf 1139548161054703804) (lf 14899429402) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 5972893719) (lf 1080983766262743130) (lf 5972893719) (lf 5972893719)) (node (lf 1548349) (lf 9298140911126400680014) (lf 1548349) (lf 1548349)) (node (lf 123709958095008) (lf 108861046964236) (lf 123709958095008) (lf 123709958095008)) (node (lf 3309873) (lf 6789194543922755797030) (lf 3309873) (lf 3309873))) (node (node (lf 6509830169) (lf 16107044908) (lf 6509830169) (lf 6509830169)) (node (lf 127007486173379) (lf 1022398488668962828) (lf 127007486173379) (lf 127007486173379)) (node (lf 109412288176133264657432618) (lf 108861181181966) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3457383) (lf 104466221760572) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1368199) (lf 139646903238702) (lf 1368199) (lf 1368199)) (node (lf 11142328842871013457958) (lf 8265069185507607035956) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 62128917192781) (lf 1022438072698765348) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056419) (lf 855787293360226326) (lf 2056419) (lf 2056419))) (node (node (lf 3288473613) (lf 1080976069681348684) (lf 3288473613) (lf 3288473613)) (node (lf 11437512781245968597014) (lf 8855446063959214129210) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 9224371956382669815962) (lf 6493893502061884063756) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3482023) (lf 846764696245076000) (lf 3482023) (lf 3482023))) (node (node (lf 14564139161) (lf 1135039056419192944) (lf 14564139161) (lf 14564139161)) (node (lf 140200551866551) (lf 139652339056726) (lf 140200551866551) (lf 140200551866551)) (node (lf 130307766132901) (lf 855766402102116366) (lf 130307766132901) (lf 130307766132901)) (node (lf 3350935) (lf 999900284157624368) (lf 3350935) (lf 3350935))) (node (node (lf 88253503491431971867082756) (lf 1144052852273938476) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973352521) (lf 16845471756) (lf 5973352521) (lf 5973352521)) (node (lf 1941613) (lf 5903651739295679725588) (lf 1941613) (lf 1941613)) (node (lf 3539313) (lf 990899682912469060) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1646725) (lf 981883683739484212) (lf 1646725) (lf 1646725)) (node (lf 16107577488) (lf 9298239976024551850036) (lf 16107577488) (lf 16107577488)) (node (lf 981902380672499858) (lf 1022438073504071728) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8523800663) (lf 120956346138646) (lf 8523800663) (lf 8523800663))) (node (node (lf 10134659219) (lf 1135020364721520718) (lf 10134659219) (lf 10134659219)) (node (lf 855784546461073558) (lf 125358016593996) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16980353229) (lf 6125039685380314759180) (lf 16980353229) (lf 16980353229)) (node (lf 3162383) (lf 108862389141536) (lf 3162383) (lf 3162383))) (node (node (lf 14832378011) (lf 918833285130780716) (lf 14832378011) (lf 14832378011)) (node (lf 1597507) (lf 138553901154406) (lf 1597507) (lf 1597507)) (node (lf 131407143297191) (lf 6051252710184853962766) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211601) (lf 8117450194722365145136) (lf 3211601) (lf 3211601))) (node (node (lf 819747502366670982) (lf 1144026463994478638) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 14698520779) (lf 1022418280415428628) (lf 14698520779) (lf 14698520779)) (node (lf 16980484301) (lf 828743700665794580) (lf 16980484301) (lf 16980484301)) (node (lf 3383707) (lf 8560181070686570725444) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335429) (lf 125353251864620) (lf 120960775323736) (lf 1335429)) (node (lf 11879653541) (lf 1135026961187029038) (lf 11879653541) (lf 11879653541)) (node (lf 130306960629957) (lf 1022405086678351898) (lf 130306960629957) (lf 130306960629957)) (node (lf 1974385) (lf 999883789738131478) (lf 1974385) (lf 1974385))) (node (node (lf 13624270987) (lf 1008906381149601846) (lf 13624270987) (lf 13624270987)) (node (lf 31339638464533) (lf 9298122883533751631926) (lf 31339638464533) (lf 31339638464533)) (node (lf 999917328870719638) (lf 124809335259228) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056411) (lf 990896381961666586) (lf 2056411) (lf 2056411))) (node (node (lf 5838921751) (lf 16912523388) (lf 5838921751) (lf 5838921751)) (node (lf 105016045559979) (lf 9298239989218691383372) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332555735073) (lf 101164465455116) (lf 53332555735073) (lf 53332555735073)) (node (lf 3326247) (lf 101166076067876) (lf 3326247) (lf 3326247))) (node (node (lf 990895282853200012) (lf 1135019264605519916) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 1026930679425286276) (lf 9298185957018279116896) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175145129) (lf 855787292823355406) (lf 16175145129) (lf 16175145129)) (node (lf 3318163) (lf 12752191544) (lf 3318163) (lf 3318163)))) (node (node (node (lf 565253) (lf 113258757996590) (lf 565253) (lf 565253)) (node (lf 26941055082509) (lf 8043618184630142189620) (lf 26941055082509) (lf 26941055082509)) (node (lf 131406606491847) (lf 124805307826208) (lf 131406606491847) (lf 131406606491847)) (node (lf 958515) (lf 7305658333195195957270) (lf 958515) (lf 958515))) (node (node (lf 81605370723237347941498886) (lf 1135009369605242938) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 134702591025301) (lf 117660227125306) (lf 134702591025301) (lf 134702591025301)) (node (lf 104576584816600607743361050) (lf 1859664) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2089087) (lf 7231862355198526914592) (lf 2089087) (lf 2089087))) (node (node (lf 3825475609) (lf 1135030260326170720) (lf 3825475609) (lf 3825475609)) (node (lf 33539064504365) (lf 9371954909019137376334) (lf 33539064504365) (lf 33539064504365)) (node (lf 843875) (lf 118756651761676) (lf 843875) (lf 843875)) (node (lf 3473717) (lf 101166210285606) (lf 3473717) (lf 3473717))) (node (node (lf 15100813457) (lf 1080981565829988396) (lf 15100813457) (lf 15100813457)) (node (lf 8486430125394151096454) (lf 1022407284762116108) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941707) (lf 8117540248023215046670) (lf 1941707) (lf 1941707)) (node (lf 3309929) (lf 8117450201319434911804) (lf 3309929) (lf 3309929)))) (node (node (node (lf 335889) (lf 837768495663366196) (lf 335889) (lf 335889)) (node (lf 1450033) (lf 119858847760436) (lf 1450033) (lf 1450033)) (node (lf 101553310987325458780586000) (lf 1022420480646676518) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1126034062429536434) (lf 122058542596118) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 5436219409) (lf 1144026464464650316) (lf 5436219409) (lf 5436219409)) (node (lf 101717107957911) (lf 9371972912422530613306) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718605901) (lf 5903624713299868942348) (lf 68725718605901) (lf 68725718605901)) (node (lf 3178761) (lf 104464342712352) (lf 3178761) (lf 3178761))) (node (node (lf 10404369013426299748362) (lf 98959536537644) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 17047216314) (lf 131956025983066) (lf 17047216314) (lf 17047216314)) (node (lf 134705543946405) (lf 8117243010447808053262) (lf 134705543946405) (lf 134705543946405)) (node (lf 3522881) (lf 7231970450385677025328) (lf 3522881) (lf 3522881))) (node (node (lf 125906229436579) (lf 963870381587218478) (lf 125906229436579) (lf 125906229436579)) (node (lf 14564270279) (lf 1022405085873045518) (lf 14564270279) (lf 14564270279)) (node (lf 7584194605) (lf 855771900062990356) (lf 7584194605) (lf 7584194605)) (node (lf 3252619) (lf 118760007204944) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1384601) (lf 1026919680013271092) (lf 1384601) (lf 1384601)) (node (lf 3691421747) (lf 9297996782744185028662) (lf 3691421747) (lf 3691421747)) (node (lf 12618104419557713788950) (lf 11812167728) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 7986667575) (lf 6051252716781923729434) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403111059) (lf 14362402902) (lf 10403111059) (lf 10403111059)) (node (lf 11511025036863824265240) (lf 139651667968076) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 140202833862875) (lf 720652911562194956) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227925) (lf 10738073632) (lf 3227925) (lf 3227925))) (node (node (lf 12684845197) (lf 1080962874132037676) (lf 12684845197) (lf 12684845197)) (node (lf 13624713411) (lf 139654889193596) (lf 13624713411) (lf 13624713411)) (node (lf 1071983720075411622) (lf 7231844330904412749838) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3424599) (lf 990888681219424304) (lf 3424599) (lf 3424599))) (node (node (lf 1035927981061849222) (lf 1080977167783411758) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893197963) (lf 1044959918052671508) (lf 13893197963) (lf 13893197963)) (node (lf 8523751535) (lf 8117414150532183326740) (lf 8523751535) (lf 8523751535)) (node (lf 3506559) (lf 13153992772) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1335431) (lf 138547391594540) (lf 15571075176) (lf 1335431)) (node (lf 15637815465) (lf 1080989262411497518) (lf 15637815465) (lf 15637815465)) (node (lf 1062962225558880396) (lf 124804905173018) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13577312605488510795824) (lf 6789122477532624715798) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1155085) (lf 1080963975187660854) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593337380) (lf 9298167919530025418806) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12691792317210438467608) (lf 1022425980218163268) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 68727329235005) (lf 107762474844186) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 963853893275631750) (lf 17046757502) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105015911276715) (lf 123159127523406) (lf 105015911276715) (lf 105015911276715)) (node (lf 1585320401323032608) (lf 999902480764993548) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3457325) (lf 8117414159328276348964) (lf 3457325) (lf 3457325))) (node (node (lf 2214813711) (lf 1008919572671741996) (lf 2214813711) (lf 2214813711)) (node (lf 56630687899719) (lf 9372026976508780085344) (lf 56630687899719) (lf 56630687899719)) (node (lf 892971) (lf 990896381156360206) (lf 892971) (lf 892971)) (node (lf 3490145) (lf 990893079265935416) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1613957) (lf 119855827861550) (lf 1613957) (lf 1613957)) (node (lf 90673421238059478307651620) (lf 7600977391653600460852) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 999912930287337614) (lf 15235022880) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 811091) (lf 792716003158392854) (lf 811091) (lf 811091))) (node (node (lf 113259362508934) (lf 13691297868) (lf 113259362508934) (lf 113259362508934)) (node (lf 9002857885867424759956) (lf 126456320278586) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610379350171) (lf 124809469722716) (lf 122610379350171) (lf 122610379350171)) (node (lf 210015244730478) (lf 792721500716531744) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 10805780631) (lf 1135032459349426276) (lf 10805780631) (lf 10805780631)) (node (lf 8389107765) (lf 9371981930616901648462) (lf 8389107765) (lf 8389107765)) (node (lf 1859747) (lf 127552744914956) (lf 1859747) (lf 1859747)) (node (lf 3227961) (lf 8117450189224807006246) (lf 3227961) (lf 3227961))) (node (node (lf 11208532131) (lf 1035951066443415596) (lf 11208532131) (lf 11208532131)) (node (lf 1646665) (lf 1022420478901846028) (lf 1646665) (lf 1646665)) (node (lf 1958091) (lf 120955809267726) (lf 1958091) (lf 1958091)) (node (lf 3539307) (lf 122058407804988) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1106053) (lf 918833289090400308) (lf 1106053) (lf 1106053)) (node (lf 7583703087) (lf 138550545711156) (lf 7583703087) (lf 7583703087)) (node (lf 1728595) (lf 1044959919260631078) (lf 1728595) (lf 1728595)) (node (lf 7852564533) (lf 107762206408726) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805715085) (lf 963883579015348302) (lf 10805715085) (lf 10805715085)) (node (lf 105015642841255) (lf 8265069198701746569292) (lf 105015642841255) (lf 105015642841255)) (node (lf 139103322218715) (lf 8117234002149041668108) (lf 139103322218715) (lf 139103322218715)) (node (lf 3293449) (lf 12751994912) (lf 3293449) (lf 3293449))) (node (node (lf 14698111115) (lf 117653515911212) (lf 14698111115) (lf 14698111115)) (node (lf 4094107681) (lf 126458870415456) (lf 4094107681) (lf 4094107681)) (node (lf 9003056068993060733092) (lf 6493947546356924235790) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3342661) (lf 103365904662576) (lf 3342661) (lf 3342661))) (node (node (lf 8412526037914533249156) (lf 927853678659469358) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638143177) (lf 78071970005006) (lf 15638143177) (lf 15638143177)) (node (lf 8389501005) (lf 8117306064141126238228) (lf 8389501005) (lf 8389501005)) (node (lf 3375485) (lf 990910678028746840) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1138699) (lf 1080962875541815348) (lf 1138699) (lf 1138699)) (node (lf 12550840499) (lf 9298077847537477845046) (lf 12550840499) (lf 12550840499)) (node (lf 119311441748119) (lf 1022438074040942648) (lf 119311441748119) (lf 119311441748119)) (node (lf 15638143161) (lf 7231844337501482516506) (lf 15638143161) (lf 15638143161))) (node (node (lf 14161240211) (lf 15033171973) (lf 14161240211) (lf 14161240211)) (node (lf 12416639145) (lf 8412697194487219961932) (lf 12416639145) (lf 12416639145)) (node (lf 122610245099727) (lf 7969732107153134878732) (lf 122610245099727) (lf 122610245099727)) (node (lf 3162391) (lf 14899478560) (lf 3162391) (lf 3162391))) (node (node (lf 12684894357) (lf 918836583665713196) (lf 12684894357) (lf 12684894357)) (node (lf 14161633475) (lf 9298167937122211463254) (lf 14161633475) (lf 14161633475)) (node (lf 108807456308923179341512744) (lf 87970459942926) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3211609) (lf 8117540266714912718896) (lf 3211609) (lf 3211609))) (node (node (lf 3825541159) (lf 15033172014) (lf 3825541159) (lf 3825541159)) (node (lf 1679437) (lf 1022408384944848918) (lf 1679437) (lf 1679437)) (node (lf 7449927759) (lf 9932767252) (lf 7449927759) (lf 7449927759)) (node (lf 8925855788) (lf 1044943972181082182) (lf 8925855788) (lf 8925855788)))))) (node (node (node (node (node (lf 548871) (lf 102263507337260) (lf 127556637229126) (lf 548871)) (node (lf 3825606697) (lf 981902372551442478) (lf 3825606697) (lf 3825606697)) (node (lf 44535388872717) (lf 1022435872735952918) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194343) (lf 5903651740395191353366) (lf 16175194343) (lf 16175194343))) (node (node (lf 1812062219) (lf 837769595174993974) (lf 1812062219) (lf 1812062219)) (node (lf 12282388627) (lf 123157516910646) (lf 12282388627) (lf 12282388627)) (node (lf 122609976631447) (lf 124807186874428) (lf 122609976631447) (lf 122609976631447)) (node (lf 15571026104) (lf 855780696558796826) (lf 15571026104) (lf 15571026104))) (node (node (lf 12147925139) (lf 15301927012) (lf 12147925139) (lf 12147925139)) (node (lf 1531963) (lf 8855446073854818779212) (lf 1531963) (lf 1531963)) (node (lf 1144037465621479638) (lf 792710505600253964) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3408159) (lf 6936768495413189017636) (lf 3408159) (lf 3408159))) (node (node (lf 12684796045) (lf 927853678659469356) (lf 12684796045) (lf 12684796045)) (node (lf 11953940559313576148996) (lf 9298239994716249522262) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 132506789404841) (lf 91268994875406) (lf 132506789404841) (lf 132506789404841)) (node (lf 3359067) (lf 846777890384609336) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1335443) (lf 98965106622510) (lf 1335443) (lf 1335443)) (node (lf 3959808043) (lf 1144046255204073518) (lf 3959808043) (lf 3959808043)) (node (lf 44535523106831) (lf 16845586458) (lf 44535523106831) (lf 44535523106831)) (node (lf 1085498367919587504) (lf 720658409120333846) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 9887797121270329483268) (lf 927843786880041018) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 103915996995749) (lf 8265060181606887161914) (lf 103915996995749) (lf 103915996995749)) (node (lf 15101272265) (lf 1022438074980466758) (lf 15101272265) (lf 15101272265)) (node (lf 114852565098911132447113276) (lf 999920073890824218) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1677910037) (lf 1008926172358901850) (lf 1677910037) (lf 1677910037)) (node (lf 9224227824150619963546) (lf 139651802185806) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709890961569) (lf 8117450174931155845132) (lf 123709890961569) (lf 123709890961569)) (node (lf 3457327) (lf 107763145932836) (lf 3457327) (lf 3457327))) (node (node (lf 157232310435854) (lf 15033172012) (lf 157232310435854) (lf 157232310435854)) (node (lf 113812943986883) (lf 9372081021903331885156) (lf 113812943986883) (lf 113812943986883)) (node (lf 811083) (lf 107761669537806) (lf 811083) (lf 811083)) (node (lf 3457381) (lf 14899675192) (lf 3457381) (lf 3457381)))) (node (node (node (lf 581639) (lf 131950321729582) (lf 581639) (lf 581639)) (node (lf 26941189349391) (lf 8855355988668131672116) (lf 26941189349391) (lf 26941189349391)) (node (lf 62127843434573) (lf 1022424878559035428) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007267) (lf 7969822184643240591382) (lf 2007267) (lf 2007267))) (node (node (lf 3288473615) (lf 1026932874152804428) (lf 3288473615) (lf 3288473615)) (node (lf 31339772698647) (lf 8855419042361449857082) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956933029675162) (lf 2056414) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 140204511576254) (lf 8117396142730743578656) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 14563877013) (lf 1135033558861054054) (lf 14563877013) (lf 14563877013)) (node (lf 16980091067) (lf 125358687682646) (lf 16980091067) (lf 16980091067)) (node (lf 107598678076773038304280612) (lf 81373390077966) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3473723) (lf 855785096081768496) (lf 3473723) (lf 3473723))) (node (node (lf 1351717) (lf 1144040757645852716) (lf 1351717) (lf 1351717)) (node (lf 5436416069) (lf 1022438071088152588) (lf 5436416069) (lf 5436416069)) (node (lf 2056363) (lf 5903633724897170210836) (lf 2056363) (lf 2056363)) (node (lf 3457393) (lf 1044957171957956668) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1187973) (lf 12080701492) (lf 1187973) (lf 1187973)) (node (lf 11879645328) (lf 9298167918430513791028) (lf 11879645328) (lf 11879645328)) (node (lf 14430134419) (lf 96763667677232) (lf 14430134419) (lf 14430134419)) (node (lf 16980549813) (lf 10066984982) (lf 16980549813) (lf 16980549813))) (node (node (lf 1543675923) (lf 1035941173053407310) (lf 1543675923) (lf 1543675923)) (node (lf 855785096552530070) (lf 117661435084876) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 139103322218701) (lf 8117243009348296425484) (lf 139103322218701) (lf 139103322218701)) (node (lf 3260685) (lf 7969885240535582031904) (lf 3260685) (lf 3260685))) (node (node (lf 10805797013) (lf 138546786975788) (lf 10805797013) (lf 10805797013)) (node (lf 175925887434784) (lf 138553766936676) (lf 175925887434784) (lf 175925887434784)) (node (lf 108203214782563847118798886) (lf 693632413309550606) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408207) (lf 1044939578966605872) (lf 3408207) (lf 3408207))) (node (node (lf 88859811120685952352403462) (lf 1035940071326973998) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6107553867) (lf 16845488142) (lf 6107553867) (lf 6107553867)) (node (lf 16175177933) (lf 8117360107336654782484) (lf 16175177933) (lf 16175177933)) (node (lf 3506557) (lf 1818814) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 548883) (lf 1089580) (lf 14764703824) (lf 548883)) (node (lf 11879653543) (lf 1008926169741606958) (lf 11879653543) (lf 11879653543)) (node (lf 59928551661581) (lf 1044959918186889238) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911055) (lf 7231817313704694988822) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624254603) (lf 12214902838) (lf 13624254603) (lf 13624254603)) (node (lf 1482805) (lf 139650191573046) (lf 1482805) (lf 1482805)) (node (lf 999917878962176150) (lf 15235252284) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1007675) (lf 8117396139432208695322) (lf 1007675) (lf 1007675))) (node (node (lf 5838675991) (lf 16107217008) (lf 5838675991) (lf 5838675991)) (node (lf 94905178115550791936065562) (lf 9298185946023162839116) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1843297) (lf 7231952416195958210572) (lf 1843297) (lf 1843297)) (node (lf 3227941) (lf 8117360116132747804708) (lf 3227941) (lf 3227941))) (node (node (lf 846764701211852940) (lf 1008918473160097836) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 125907840344261) (lf 9298239996915272777818) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241481) (lf 96766553096206) (lf 15638241481) (lf 15638241481)) (node (lf 3490139) (lf 104465953325112) (lf 3490139) (lf 3490139)))) (node (node (node (lf 106501) (lf 112159112134702) (lf 106501) (lf 106501)) (node (lf 26941055131661) (lf 7527109350565335220276) (lf 26941055131661) (lf 26941055131661)) (node (lf 122609439695047) (lf 1022420480244023328) (lf 122609439695047) (lf 122609439695047)) (node (lf 974965) (lf 8560009908611962896406) (lf 974965) (lf 974965))) (node (node (lf 1171471) (lf 1026922978548154426) (lf 1171471) (lf 1171471)) (node (lf 103916265447573) (lf 8265069188806141919290) (lf 103916265447573) (lf 103916265447573)) (node (lf 12765696388745191374922) (lf 124809334456400) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 1139548161054572732) (lf 127553684439066) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 2214797333) (lf 1135026961925505114) (lf 2214797333) (lf 2214797333)) (node (lf 4094124085) (lf 8412724217184495861838) (lf 4094124085) (lf 4094124085)) (node (lf 123709958062240) (lf 122055186579468) (lf 123709958062240) (lf 123709958062240)) (node (lf 3326257) (lf 8560081975002093977638) (lf 3326257) (lf 3326257))) (node (node (lf 270353) (lf 16912449580) (lf 270353) (lf 270353)) (node (lf 127008023044291) (lf 1022399588180606988) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958125) (lf 990869989521752078) (lf 1958125) (lf 1958125)) (node (lf 3506535) (lf 990896384243367996) (lf 3506535) (lf 3506535)))) (node (node (node (lf 1630343) (lf 139647037456430) (lf 1630343) (lf 1630343)) (node (lf 11142328842871013457934) (lf 8412643138097551884340) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 53331750395921) (lf 1044959919126413348) (lf 53331750395921) (lf 53331750395921)) (node (lf 1859795) (lf 8117414151631694954518) (lf 1859795) (lf 1859795))) (node (node (lf 5435957261) (lf 1080976069815566412) (lf 5435957261) (lf 5435957261)) (node (lf 11437512780695877238806) (lf 9298167921729048674362) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1810525) (lf 639588118269378572) (lf 1810525) (lf 1810525)) (node (lf 3514795) (lf 8117414157129253093408) (lf 3514795) (lf 3514795))) (node (node (lf 1269787) (lf 1135039056553410672) (lf 1269787) (lf 1269787)) (node (lf 12819316918) (lf 123159932829786) (lf 12819316918) (lf 12819316918)) (node (lf 134705812644037) (lf 7231799294908138962958) (lf 134705812644037) (lf 134705812644037)) (node (lf 3375425) (lf 8560118009296671146032) (lf 3375425) (lf 3375425))) (node (node (lf 88255274414891845003001860) (lf 1080962874132037678) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047094345) (lf 1022398488803180558) (lf 7047094345) (lf 7047094345)) (node (lf 7584194661) (lf 84672327663636) (lf 7584194661) (lf 7584194661)) (node (lf 3391859) (lf 13154893892) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1253521) (lf 981883683873701940) (lf 1253521) (lf 1253521)) (node (lf 131953274978448) (lf 9372026952319524274228) (lf 131953274978448) (lf 131953274978448)) (node (lf 1761367) (lf 1044959919931719728) (lf 1761367) (lf 1761367)) (node (lf 8523800631) (lf 1044957169407819798) (lf 8523800631) (lf 8523800631))) (node (node (lf 10403094675) (lf 1135020364855738446) (lf 10403094675) (lf 10403094675)) (node (lf 1515577) (lf 126457528238156) (lf 1515577) (lf 1515577)) (node (lf 1135030266232520908) (lf 6493974566855176880140) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3211535) (lf 972865486348484640) (lf 3211535) (lf 3211535))) (node (node (lf 10403094669) (lf 12080021548) (lf 10403094669) (lf 10403094669)) (node (lf 4765294659) (lf 139653412798566) (lf 4765294659) (lf 4765294659)) (node (lf 1071984270166999238) (lf 6493974567954688507918) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3244369) (lf 107763951239216) (lf 3244369) (lf 3244369))) (node (node (lf 1035920284480454790) (lf 13825065006) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13758980235) (lf 1022420479438716948) (lf 13758980235) (lf 13758980235)) (node (lf 1135039063399366860) (lf 8117396136133673811988) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3408255) (lf 108864805060676) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1597573) (lf 126452763508780) (lf 14899937368) (lf 1597573)) (node (lf 12416524453) (lf 1144034160575987758) (lf 12416524453) (lf 12416524453)) (node (lf 121509793800333) (lf 1022407285701640218) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129454063665) (lf 84672461881366) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11476885643) (lf 1026920779524898870) (lf 11476885643) (lf 11476885643)) (node (lf 64325255864357) (lf 8265123229802647207990) (lf 64325255864357) (lf 64325255864357)) (node (lf 1777753) (lf 15235530942) (lf 1777753) (lf 1777753)) (node (lf 2056379) (lf 122058542628890) (lf 2056379) (lf 2056379))) (node (node (lf 84023517546404981246148614) (lf 16912449543) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105016045559963) (lf 9372026965513663807564) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332287299617) (lf 855787292689137676) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375405) (lf 855787294299750436) (lf 3375405) (lf 3375405))) (node (node (lf 990895282450497676) (lf 1144026463994478636) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1026932878448541828) (lf 9371972933313251541088) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8855486620552901755048) (lf 8117414147233648443406) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3375457) (lf 882806687403638840) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1155205) (lf 1089582) (lf 1155205) (lf 1155205)) (node (lf 33538393350157) (lf 8264979113515059462196) (lf 33538393350157) (lf 33538393350157)) (node (lf 122609439662223) (lf 1022435873407041568) (lf 122609439662223) (lf 122609439662223)) (node (lf 974947) (lf 91269531746326) (lf 974947) (lf 974947))) (node (node (lf 113809185431691) (lf 1135009369739460666) (lf 113809185431691) (lf 113809185431691)) (node (lf 103915996881045) (lf 119859250413626) (lf 103915996881045) (lf 103915996881045)) (node (lf 12765696388194831515674) (lf 1022438076188426328) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1720444884832141422) (lf 90170691190816) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 5972959257) (lf 1135030260460388448) (lf 5972959257) (lf 5972959257)) (node (lf 68723570860085) (lf 8855464089352839921742) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876195) (lf 999920072951300108) (lf 1876195) (lf 1876195)) (node (lf 3408183) (lf 103365233573926) (lf 3408183) (lf 3408183))) (node (node (lf 123156108083344) (lf 1008926169741606956) (lf 123156108083344) (lf 123156108083344)) (node (lf 8486466154191170060422) (lf 1022408384273760268) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941675) (lf 118756785979406) (lf 1941675) (lf 1941675)) (node (lf 3359083) (lf 999906882032795708) (lf 3359083) (lf 3359083)))) (node (node (node (lf 598033) (lf 837768495797583924) (lf 598033) (lf 598033)) (node (lf 3288719405) (lf 123157382692916) (lf 3288719405) (lf 3288719405)) (node (lf 101553901283135817486237712) (lf 1022425978204897318) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007157) (lf 12751912982) (lf 2007157) (lf 2007157))) (node (node (lf 9731956877) (lf 1144026464598868044) (lf 9731956877) (lf 9731956877)) (node (lf 105015777091751) (lf 9298239979323086733370) (lf 105015777091751) (lf 105015777091751)) (node (lf 68725987057741) (lf 6051198665889813790732) (lf 68725987057741) (lf 68725987057741)) (node (lf 3211529) (lf 972881983854805024) (lf 3211529) (lf 3211529))) (node (node (lf 12550627475) (lf 112155286683692) (lf 12550627475) (lf 12550627475)) (node (lf 17047216310) (lf 138553095848026) (lf 17047216310) (lf 17047216310)) (node (lf 9003074085041039229124) (lf 999881590177972238) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3547567) (lf 846773492338098224) (lf 3547567) (lf 3547567))) (node (node (lf 125906229469349) (lf 981884780365135918) (lf 125906229469349) (lf 125906229469349)) (node (lf 15638012103) (lf 1022407284896333838) (lf 15638012103) (lf 15638012103)) (node (lf 8389501029) (lf 8117288049742616723476) (lf 8389501029) (lf 8389501029)) (node (lf 3449251) (lf 120959030493264) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1646745) (lf 1026919680147488820) (lf 1646745) (lf 1646745)) (node (lf 3959857203) (lf 112162400469046) (lf 3959857203) (lf 3959857203)) (node (lf 12618104419007622332438) (lf 16845766704) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16443580633) (lf 6493974574551758274586) (lf 16443580633) (lf 16443580633))) (node (node (lf 12013723795) (lf 14630821978) (lf 12013723795) (lf 12013723795)) (node (lf 101717107974313) (lf 8265105227498765598796) (lf 101717107974313) (lf 101717107974313)) (node (lf 123710025162959) (lf 8117288045344570212364) (lf 123710025162959) (lf 123710025162959)) (node (lf 3277077) (lf 118757993938976) (lf 3277077) (lf 3277077))) (node (node (lf 14832328845) (lf 1135006070465789996) (lf 14832328845) (lf 14832328845)) (node (lf 14161584323) (lf 8855419057754612645974) (lf 14161584323) (lf 14161584323)) (node (lf 1908841) (lf 720654011073822734) (lf 1908841) (lf 1908841)) (node (lf 3473751) (lf 122057602498608) (lf 3473751) (lf 3473751))) (node (node (lf 1384489) (lf 1135020364117164078) (lf 1384489) (lf 1384489)) (node (lf 14698504387) (lf 15234924564) (lf 14698504387) (lf 14698504387)) (node (lf 7584211023) (lf 103364025614356) (lf 7584211023) (lf 7584211023)) (node (lf 3539327) (lf 118760409858116) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1597575) (lf 138547525812268) (lf 1597575) (lf 1597575)) (node (lf 15637881001) (lf 1144039658134208558) (lf 15637881001) (lf 15637881001)) (node (lf 1062970472097464460) (lf 1022435873004388378) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507192074417) (lf 6936696430122569564182) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 9887652990688889487364) (lf 1135007170581987382) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 93091568025196665124454420) (lf 9371954895824997842998) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1549291054346862616) (lf 124807723745348) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 14020088513050675347548) (lf 990876586591518746) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 7896026202252887867526) (lf 1026938371710943318) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015911276699) (lf 125358150811726) (lf 105015911276699) (lf 105015911276699)) (node (lf 1585320401054597152) (lf 103363488743436) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3522861) (lf 103365099356196) (lf 3522861) (lf 3522861))) (node (node (lf 2214780943) (lf 1080977167783411756) (lf 2214780943) (lf 2214780943)) (node (lf 56630687948871) (lf 9372081019704308629600) (lf 56630687948871) (lf 56630687948871)) (node (lf 909411) (lf 122058542530574) (lf 909411) (lf 909411)) (node (lf 3514795) (lf 1044936275599687736) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1105927) (lf 123154228576302) (lf 1105927) (lf 1105927)) (node (lf 90673421184014633310388236) (lf 112162266251316) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1071970524325265550) (lf 16845635616) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 811059) (lf 8117360108436166410262) (lf 811059) (lf 811059))) (node (node (lf 113259295359110) (lf 13690830855) (lf 113259295359110) (lf 113259295359110)) (node (lf 9002839869819446395028) (lf 131953878499386) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610245066955) (lf 1044959922884509788) (lf 122610245066955) (lf 122610245066955)) (node (lf 1720444884832141422) (lf 999895885037305888) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 12416393367) (lf 1135032459483644004) (lf 12416393367) (lf 12416393367)) (node (lf 8389107757) (lf 9298239990318203011150) (lf 8389107757) (lf 8389107757)) (node (lf 1876069) (lf 5534689832924518449166) (lf 1876069) (lf 1876069)) (node (lf 3277113) (lf 107763280150566) (lf 3277113) (lf 3277113))) (node (node (lf 11476967587) (lf 1080987063388209196) (lf 11476967587) (lf 11476967587)) (node (lf 4899528773) (lf 124807321583628) (lf 4899528773) (lf 4899528773)) (node (lf 1958059) (lf 1044957168870948878) (lf 1958059) (lf 1958059)) (node (lf 3285391) (lf 12617121852) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1187975) (lf 927840488210939956) (lf 1187975) (lf 1187975)) (node (lf 7583703085) (lf 139650057355316) (lf 7583703085) (lf 7583703085)) (node (lf 6107619411) (lf 15235072038) (lf 6107619411) (lf 6107619411)) (node (lf 2072821) (lf 8560181045397803286550) (lf 2072821) (lf 2072821))) (node (node (lf 11879456909) (lf 981897977524863054) (lf 11879456909) (lf 11879456909)) (node (lf 105015642841239) (lf 8412643151291691417676) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101305051) (lf 81373255860236) (lf 15101305051) (lf 15101305051)) (node (lf 3326217) (lf 882793493264105504) (lf 3326217) (lf 3326217))) (node (node (lf 14698373275) (lf 119852807602220) (lf 14698373275) (lf 14698373275)) (node (lf 4094042145) (lf 131956428636256) (lf 4094042145) (lf 4094042145)) (node (lf 9003074083391570215076) (lf 6936669404126758780942) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211591) (lf 882809992380973104) (lf 3211591) (lf 3211591))) (node (node (lf 1026919682161262724) (lf 13690830894) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1044953874296258756) (lf 124804099866638) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 8389500973) (lf 8117315071340380995604) (lf 8389500973) (lf 8389500973)) (node (lf 3391869) (lf 122060287754328) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1006739467) (lf 1135006071070359604) (lf 1006739467) (lf 1006739467)) (node (lf 12148170915) (lf 113261912113206) (lf 12148170915) (lf 12148170915)) (node (lf 122610110881991) (lf 1044959920468590648) (lf 122610110881991) (lf 122610110881991)) (node (lf 16376463576) (lf 720660608143589402) (lf 16376463576) (lf 16376463576))) (node (node (lf 7748434236364146507923) (lf 15033171975) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416639129) (lf 8855419052257054507084) (lf 12416639129) (lf 12416639129)) (node (lf 140202699612375) (lf 90169349013516) (lf 140202699612375) (lf 140202699612375)) (node (lf 3211543) (lf 127554087092256) (lf 3211543) (lf 3211543))) (node (node (lf 14832378005) (lf 12482723884) (lf 14832378005) (lf 14832378005)) (node (lf 8338874188302428700867) (lf 9371954913417183887446) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13282160193960214593576) (lf 6493992582353198022670) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3227993) (lf 118759067680816) (lf 3227993) (lf 3227993))) (node (node (lf 7046766631) (lf 15435874350) (lf 7046766631) (lf 7046766631)) (node (lf 44535388921869) (lf 1022420479572934678) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449927727) (lf 118757188632596) (lf 7449927727) (lf 7449927727)) (node (lf 9060073516) (lf 13288210502) (lf 9060073516) (lf 9060073516)))))))
set_option maxRecDepth 524288 in
private def p34010 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb928cec6930d2e0d5464d519b82964666070807aa32f16343114c278b26188a609c14d0d0124ae613819b182524a6495892900f51c3638686d68db71b6c08087bf0ded465624f90b980b642e43c05191a3221b628c9c77f23231f543b750938d26424a387c7d50e1d250e4a0894300f5463e17d834aa31b40b41b2518b829a01ea8c4c22506720c328c3c30d230212da8c2c46306f60eca8c1c2ed05ca03d409f811c85170a2c14490f0a3031d2c3ab8790a2ff1a4c30686c4a2fb1a3c81350718a3a1e1e8388786859f19d4167517ba03e45e607081b68eeb1f5c3ba476b8f3e1daa8bbc7570e9545d63e487ac8d9b16b43668746a2e7095c1275171876215ba8b7c7eb0e8245b634586b90c760c228b5c7dd22d31fb43f586b6a2cf41cc3ee50cd8d1e43328b2c45f095d458e3478153096545863f687412061457e1cf8caaa2bb1f843cc47658fba1fb43b250d38a6a434a8adc0db017545662e0864f0995455e12a8368859f04541675155873e1592874c79d21d1454e3f6874ea2a30cfc8a7c25706d145361f48418a2970f6c03d51498d2e408c194902505120a2c87a47038fb21c0a8a3d0b900b5408e34b85c9045208ac811473d8faa1cf23dcc7b90fc21d9a369c6d30e2d45162f38622a26317d489851438f7616b28a0c6090d8544561f991148d5f13743578649098944fe08a8e70a27b0e7c802513b8d1219b435d50f38d2e194c144828b21e61332365c6cb0fbd44e6223861ca1bf1a341f285dd21bd44de32c86d30fba1a8289ad0f10b9544c6346879d226243a2889d1130ee944ce3a78368a2631e1c35b86d30c5e1f7434f512f8fda1e1a874c68d096612c42d190e88d7b1a2c35e512d8d2e08ac0b18328a25706c428e51298c021af2893c6890bbe0cfc12b86a5224b0da4891c7df0fc21d42890c51d20e21d9288fc1151ca91e7634487eb0fde1b4c36587dd0f12447a367c6cf0f39447e25984b10b3618cc34f511d81ea048a88dc5f520ed09b610e826684d309b40388268a23302bc22051178c0641da88ac60b0b95444e3eb87f0a2230fd41f8802ca21f1a2c34f910d8e524422885c3b108754426345866b0bf61ae22b4c5350ad1441e29c860f076215d2882c213041a1562881c5390a7a07ba3dbc6d30f6e16b2880c5ad049a1ee43f08722a1ff16b43ee87ed0f6d1e3e367878ea1fb177426a90fb8d1643e434f90638fba1b4c3c387eb20c543e61f386010d1618bc31986b720de12ba87bc7e10f1143d61fc90f387ee00b2878c3ef07d600b2837d06f0f1143be2ea87eb0da61f04876c25f0c3543ae3d587f0a1d318e435b50e78a7614f401650e58cda1ada3b1c7c90ec5438e3ef87e10f85438681587c0a1bf1fbc36587890fd61b4c3ee84d50d3e18cc25750dd8bea1ada86dc5370cca17a42ac50d9815e10fa394d0c30fd51b4636887288d7f1a2c35f50d78ace1c943d5c7d70f5543561118259049940d681a85aca1a70e7c2b450d18f5a1f243bb50cf81be09ba35fc2230d7d1c9e2d6878d0d9b1f243dd46bf8d7e1fcc366872704ae0932866c2790611432e1138279062143260a0811a8d6f1a2c35b4e879d7638e40cd8e86a18f117c1f384b6a18b1e1c861c7ed0fb943063e48726a17f1c9c3e487f2a17b02fc05e802100de047285dc0ed021542e63df86daa16f0a1c32a80f905cd42d61b983b4a16700ec10681bd03b90b0e16c830485730ae432582c2a163013410781eca15f118c26340f181e603c432a50ad84fa0c8a777c27b05cd3b9e23c86549dcb3b9477383c11ddd42ae07e84c108d93b961e183cd1dc9426e2b583d7213542a60de81daa14f198c15e50a586724112851c5eb0bce165a850c3e90b95000600680010705426e026909aa13f0134108807aa13b0fb42e5509b83e200ac1db5099890a195284bc04f07ae01ea84aceff0c2e3bd2849c69706a5424629c908f8d261952846c3052117198c160508982ce05ac1605087855a0c12842c17b03020b02386c7db0e19420e0a481b6a103013410781f28e871d0c3f08706a0ff1a2483e84b306161e1c31a86d30fba1a9a83ec6890e821d2436986cf0fba1e3c25884b30c66166c353507b8166069283cc6910bd2199435650778d1619bc35f507580de12aa839c7ed0e8141c63f68796a0df1b2c3f75021a0421332836c4450a391526299865d0bb61522835c2f106cd41a613e82c0a0cf14dc2ab50658d2a0fb426550638d1618041f386b70c7212ba830c6910bda0fb435986490995417e3fb83690eab1b443aa505d87b219fa82dc153062141668158796a0af197c82ac6910d5d414e1c6802ca0a31a5423184fd07e61312827c69508c613f41f984cca09b196c2ef83410d41412e345904aa08b1a2c82286d30fba40fc3a186cb0fde412e35d86bd0c5e1664350503f861618d481f50498fde411e3f08742a08b1a2c3a087eb061618ec35d504384ee0c222a4c1cb0a9141062228518a07f0c342ce86a0a07b1a2c3c387890da61b2c3ee87ef0d3e166435b503b8d161aec3f786cb0f120f942f090390c7a12ba81cc68b0c06088c35c90378b5a1fbc81ac7e10f7140ce1b983d30cc20e52818c68d02a60c32817c2570c060d9435c902d8e9e40ae3f687eaa053177c19f86a4a04f19bc35d50258996194c194502389964086234846b0059407e037807504e1) (ReplayFast.packedGroup 6 0x1c7235ccf1f1bee0a547c6422f922a00f42ab919d045e1ae43d687ba8fd71ce43f147bb8a721eec1a78c988f7701a4033801100ba473c43a88251296175c32c8883228202e443487bb036d1eb641b822f0d720a3c48a833d0696019c035826718c6095c40746b9845e14e448a919d0d721eb445087eb11722092450c32d067e3c0c40047eb80ba01ac881853924021fac62f81e5068621e23f5c53918aa3c0c0f288788f5b00f42ab91cf23e621d443c88a111051c8629281b68d732454117803b18a200e45fb829519020cf4647828f00d2019c008805d00d6326418b82c30172309460881a117c908be48a803d0aae467411787210f5a1ad402e801500d6252c8e781ed06a21b3479d86b9108220ac42285d70cb20ccc88646b98d720ccc45881e5110d1ae63018689125219bc0f286b912721fac2eb913692971a2443a882510aa175c32c8603066645ba45cc3431e05214630586248f5b1c8401e855700ba005403588b903da1b3402e806b002a07b43d68841108a20942eb86591e060cb488647ad8d1200e401d87ad10f22264331827d1e0619bc15f832d05de40bc40b47ad8c0619ac88487f30f921eb44288f03065a252a428c87510a207947824f03807200ec6b2c66320d1252e88487f30f921eb43358603125207947828f37068621d2494c8970cb247ea45cc06700d6473c45c887904ce47e245cc721239e00f42ab8875114319642eb910d067e2002390c72100ba01ac00a8d6503da1b3401e855723ea0174035801503da00ec01e88a1109a25044a58351117214cc2ff867303ca3ce47818333044e150c86690d10acd1c8602e806b002a35940f686cd00ce431c0d58929007200ec450884d1106252c331827d0bfe079416082bf065a0bbc410822304ae09341b191530e41431e6b291f7007200ec86b90c71049435e02e914100d600540f686cd007a155c01c803b2402431c43a88790a66079475c8609036221c427d86230c52217c2bb82550166435a900c0390076431c42851f7807200ec44190c78cc647826b2d1cf218e220a436c5850c4521a642a83330022019c02e80b9104a1a2400a806b03de1eec43881b10d4235f43ef87e10ea23ae412483688f7721e442a80130022017400b806d09ea13e427d886d02ca0edc434885f02a602cc1cf8d64845f245401e855700ba0054035822f03da1b348fb87baa3fb40b41b351f780d20a3c035830500ba01ac00a81ed0cb60cf48fe884123ee21128fec33d0cb61a248fd866f05e240bc79a81e5102d47ee44b889923ef175c88651f5869e471a821c22721991a8e34486a29e4f089c82147bb80d600f42ab806704ce1eec48fc6090c511eee8fb89408d9b16148e2422f8d9a247c48a865b007a155c033806b04ce47e4117881512720cf42ef910c845f175c8fd81cb068214cc033806b04ce196c3448037007600f43508f1f1e4e33fc78887e5045e095c3e48185108a1eec79585fb0b5a10341f08421105d1b36863803d0aae1b344a050c780ce01ac494c60904ce18a2366c28f122a019c01d806b233a14cc2eb892904ce0d2c8fc86cc9253019c01d806b23e6213413391f4923f245432d803d0aae019c035919d23fa210419e891f1282099c40a91f90bbe443449c491f867a1a2401c803b228247cc457822704ee0c243a0874b0fda1d5c3a78791123e24c40d88dd906ce0a5475b491f80d2019c035806d09ea13e427d8929123e238c0a990c6a3fb245432d828f00ce01ac8ce85d704ce47e4900834b23fa175c299803b0d9b1b341a081cb1e3d1b3600a8011045a1a2441088070ffa205c3048333044e09dc2ff85cb06120f84366520180ce01ac13385d70cb647cc8fb91fda3f60d040e591fca3ff182c31451fd80763c4412b910d108947ee32d8817067a44328fcc5850c0e18928fbc06700d6099c01d884d23eb208412b81cb1e2147ce1a691c6a3e3117c258516f844e430e35090c322dd1da63e48768a3df06c41b351ed8fd21d541b2510d8d12443435051eb88f619528efc1cb23bd47a61468654a3cf21fc8e7c663239d479613e832d04e622d48f1c68f044e0c228f0c27d06860b028efc65d0a66176c12b82230676151c11e87a50fae1c6a8e1c2572385477613a82f10591476e2df8628a3b3095c40e51d7a1821d1a8eac3cd2361474e27b852ea39f00e401d827b239d435e2ff867303ca435c12851d18fda1c828e7c2fb057d31760fc8c5ca36346c402d51cd80b646c405351cb8c16188a8e4c06700d6099a8e3c6090d89471630385709e7f41cc3a74f058a6600ec01e8f050ace150c79f51c3844609322abc5370aad470614182e48aaf19842c68556a37f1424629c1b11df91e9e3e487a6979b31dc629823517994646349869706a91b663ea86d900b5116622c919100b51c3602d870d039946f63d287d70fc51f668cd91990d051bf63ec86fca37712a403d5199829246623e7c7e10f9e190a8dcc4d321f51b6e36d805aa36f46d408087db8efa1bce3ed86f2a36b0f2424f51b380b6027c8d8c6e30dad46b626991aca35f135426988c4a35b135457551ab96ae2d842688af28e731f5c39c51a98cba1f463eb87d10c851dfe3ea877e8ddb1f6437651a780de099a8d2c22506624332868d1750e8d1596338847321a215928d1c6930d2a141a8d0c76d0dc71f6c371519f86aa)) (q (ReplayFast.packedGroup 6 0x1de61f3845f0f521ebc87b876b0ef212dc21681a108ed49be93184b2a4db1d2c916526b84ee0c2a934c5970cfd499e0e58730a4cb024405f51bba3763e0a931d0c50d4d49862748530a4bf045c37e86d4a4bb1994833525b89d6415292cc5ed0d55495e048915aa4ab024405d52538b6a1aaa3e4c4d107ca1f22928c4d12471493e2558682a49b1394355524b89ae49262ee869ea48f17b427086aaa4670fcc91952458bba135491d90c50d3d490e2f686aca48313b491fc5ed0d6114663678518a47b17b427686aaa477117c26a923987ca12ba91bc4db098948d630884fb0d8548ce26f84c4a4633ab40cd8e70a3e706c428d51f1842a07828e6c65f0d01466610e8596a3130f9c257518781ea046a8c1c4f108c613128b2c5d70d4d45561138310a28708540ec510b8c221b0a86ac0db017942f611187a4887b16f421e50ab86e60eda398c65d0e61421e307910a88b3011c22c505b805e473281fc68f230d025602480948acb14d42b24d759aea460a810c695204140be344903ea0531a2c81750278ce24552357c6950d5d1afe30186bea04b1a5c8124f278d1e416a3f6c69323e51f863478f268faf086c8cc47d58d1647c23e9c68f23111f2634691648f8f1a2481442c3827e0b0a3dfc5f921a91ef602590bc8f6b1a2c81347b388f242aa3d1c217210d0c36347830c8a8b14cc2a241d1806607420e7c033039d073601981cc870b00d41c24383806a0e0a1c3c035070d028e01780a2814b00bc052409f805e027a050c02f0141029e01780a6822f010c08b41038062040a05ac0410169079e02281e6820b00c40824389806a0e220e9c03303a5040601881008747011c1d143a5808e0e921d0c04707411aee34586ba8e331f8438c479f8fc21e8a382c7ed0e091d6e3df875a8e231efc38846e78f7e1b9a3b8c7bf0f651d663df87708eaf1f543ac47018faa1c0237ac7d50de91c7e3ab871e8e171d5c38547798f3e1de2384c79f0e111e963e491428f2b1f243e347338fae1cca3c9c7d70f491d363a687928ebb1d343ae47858e9a1e123b9c74d0ee51d863a687608e5b1e543da47138f2a1cb236fc7950e25190e3e986428b5b1ef42d6405b8dbe016a36ec6dd00b51b5e36b805a8dab1b5402d474b8e961d5c917c7f70d6d48b60a9830b0c821a2c18685ab0c76169435b87ef0f131f843c484b6a2531a2c89443098d1e0c22188c68f06210c2e347830a861f1a3c187469f8d121a7a353c6890d4d1a9634486a489671a3425944b78d1a12da257c68d095d12c634684b0896b1a3425a45478a66151a1bcc04f06f1435e29d90d6a193012c86451c78d26471a8adc04922b5471629c91c4a457179c8ff5185809e46128a0c6932281441629b9104a17700e485d50b5809e42d288ec04b223948a630090e4a15f1a5485750ad8d2e42b2854c20d2151426e109909a83db01340f641ef809a07ba0f8c04d03e107d602681f4876f013c1db43bb809e0eea1dac04f07690ece02783b28773013c1dc46c78d261b1a362c6930d891b0e34986c28d931a4c36441f3809a07ca0edc03b03b5132634a84c8898f1a54263432b8d2e0caa266c6950999131634a84c489971a54265506189c241820e2c53d03890dfe29d837e817f012405f45758a7215d208ec04b0239047e025811e8247012c09141218096048205ec049017902e602480b88177012405d40ad806e02b2085c0390215046e025811a8ab314dc2ac455d8a6e15722b9c5390ae515c629c85708adf14e42b741d9807607620f0c03b03c1077601d81dc83bf00ec0ef4393807a0e4a1c8c03d07210e5e01e8396872b00f41ca4399807a0e62191c69706450c9634b8324864f1a5c19343298d2e0ca2826c6892099156e29b855a8abf14dc2af46b38d221aca358c6910d611ab634886ac8d571a4435551fb8d1247ea740c03b1d01155e2f18556a2b31a548ac5103809a440a819c03d2065489e0d891268f731ee42d64cff846e08cc67f522583623b72911c1b11d81488629284aa88b30f0422c521f833a363a04ac0b9012602542e5521d9b86067475749c99392097412f89669393289412b89c8a4370edc29d837b0ca9486632a80ff2421485e2e1822b0452195490ac46508ce00b2909ced11f7e145c7e152118b8648428dbc133006a46da908c5c10136439a907ced11f1a0d847ae520d86fa0fec010846ca41706640c9808b01590de61bc83b4a413191c33f52078cc214dc2ac8681042e3f4285fc603016641dc85f8252a40b19842c6867ea4070c842e552018bb6072c11e51fb8d1a1a2c5c851718c1614e42c29170a3ef013c2494ba18a6614d45d051f587c6111421551bb9f4e0d8477e516f9b42092479d4f0585fe3c128aec6490d05454e30185fb144544de8688530a1af0f541ec837ea1a3129c8dd50c7828204fc34150c38c963f4633f8681029a0c1279cc60b07d21102782c2fd00f53b4e2ca82fd0d013a06031801d03b939f66cf8fd9084e3f426bcced31ae6109c76a4d7580960134176494b9aea388c0d08e7c92533a0471581a11af124563058c268acf14d42ff86730acd228632c822710d11f7e8ae87de8acf07942b348698c061d0634490c28da71b4c3a047bb8c9211f434147318a661e843988547053a15dc17786808f5b19642eb86a18d121a82366c5390d991cd639a871d8f92) (q (ReplayFast.packedGroup 6 0x47741b582cb03f604b4759d1471d651c2e0a884eb0e154ca608a867526dd1c2e98a8151099e1c2c27693290a064b9c257933587ca2bc2994ca0116be2bc459192eb036211148904eb38f02126a385c1510e16053c27683470f161dd439c8a8b1d66140c9738b49022a19d423a84970cbe1a0c35682ef0b6e0b2c13983289d670d1c83c878b0e661e34545868d25ee3acc97f52e9a5d6264a759c5b70b9a0ca4139827d1d664ca45988b9325d226fa994cb230ed24bac586899325d314cc85e470b95164ba428187910e162d2408a8cf303454c3e32f867ea5d3054427692f7068e1e34346907925d206c45988a19160e2e4c29985d9217a26fa974c7910e1606949748a00a5ff197c35652e981662c8a759ca1d12ca273c32e82f106764cfa0a8c15116e125d61b082508e7b054c9b1415182a21cf4987878f0fce1e448bb84cf09d225d42ee930b0d3e18d49b18abe92eb2aa49ae89e88e7b0544267873d09d22dcc9b4878f25fe43ec4ba923b164613dc5a44dd58bba1a924bac4e915e11cf635a93152651105607a811c82a32dc49ac84cf02a24d4c0a89359099e4c2c9744151a6b24dc439e84ad0a12141c6ea8151029e133c20a81b1173a26fc3e387dd20561aec35e84358c72168c2574415850610d4256841509dd10d676e8185064910561f483fd050610942678269086a25d4141826907fa4cd420a49759432449c4df441587fa1a5c61e8ec112ea0c540c685cb19f210540668ef51dc602841e38eb292eb25d476853358506133c0c2817f030625d47ae8d1f019a0284375877326da4c3435187e70d9e146c28e83cd08ad25d634b833d067e20644ba881b0cc64c6221ac4250b7e10d41948185031a3b047768ef519f203341e080a11d67468422b4dd5899e43a45b9473da6e20d349b984ad0506053c1958229064a06340c58185266a09a419681510e7a33ce0d88b5e8e7b33cc75d8dd5019a0a0c16284ef266e0ff43f480a10eaa1b941b3873d05de04c410382f505ca0a54759820d03b14dce9ac84cf25d14dc654593290f6a1fbc3659336a6df0bc413a82caa6d7088c9775359899e1e3c9b59358a6db0bec9a55337899e4cda9b5c7f526d21af43018a24a6d31fd43f393678d7a1aec2cc93658c5e1a7a9b1c33325c12ac6558844515514d861a686c4a6bf16fc195535996e64d64985878f0fce1e448bb8b71157e40be199902ea6bb0ccc9adc22720614d6698a932916e14d5e1418654a687198c9a153518f221e3c8bb87f526a14d5630783b10add4c8e0e5865d0a8d4c3e99184f725ce133c25884af02a60f949875323899e4c8a9a9cb73261643a29a8c6bd0d76169431d8310a69f0cdc3f0534d8c061af29a5c27b214d4d2633386aca68f197c3415345850a07ba793c2271e4d4d0e17d8682a68309ec17d82baa6474c2c991533f83960a72974d32325d212c298ac34d05064c54362532d86ae4cd2994cb73099e2a2c996852109f213ec27492e725ee12bc3c5878f0e721f9c97f869f0cae4ca43178635059604545a452ff8bba4bfa99ec34321594cee523844514a14ce63e389bea66f1f1c4d6533586864bea999c27d242e42b2996d32d15154cc636586a6a0d70cf483547658eca4baa997d24b0d460cf4523532d899e2d7c0d889ad0f8e0cfc89387e70fd21b3c3aa851b06ce125c17782f10d06198c4e7532b87ce1814216532985de1a0a5cccb9914314c9e33186829733078c0f2857517314c963e389b4a64712cc1f38b22a6430c6c32a530384f24c0a98fc6d10b594c7634f931b8e521aea98cd21706514c5e33490668b4f169c25752fd8cb6177c97e53158b7e4c4e195817906454c46044802ca61f13a4554530d8cb6296a985c153157d4c2608681a109220e6c21653078c0241da931c5dd24c54c1609d811aa6071e443c791770fea3c9c2d29076a603079412652ff8bbe264a97ec3410d4d4bee13e8324a5f31e7435d50bd8c0a42f297bc3e707ca2b8297ac4150b954bce0a983110b56458a978c65b0d454bbe0598605049d0b3e13c82cea5db079479d52eb816618148fa52e98a064b9e22f8b48a5cb0f9c059860508554b8e13c830aa5c341f418552df8282048296ec3e90a094b6e10881f2a5b3057c1a952d78b5612da96ac25706c94b4e86284b2a5a309f415e52cf827a046a966c6f30dad4b2e2f58394a593057c8a452c782be4b02962c331044a0c32961c6bb20b2146a960c3ed09c6132a95fc27d0ca94af635192bb8fbe146a95cc7ef0d961a7a95bc5d70cb21a7a95ac093017d48de1f69236a5671954958c37707214abe30686c2a55b19b435d516b8bbe0cfc350503da07a12bc2cd85a322d61a7a955c78f0fea1aea889d11308e94aa681584af0b461ada953c7290d414a963ee902b0d794a8e0e081d8a5430dcc1d9451989ae492c22285190fcd4a7e0cd8474a53b1a848b3830a89cf139c92c529b8c1a0f541ee856ea53306d429852978336395a94ac4eb0d554a4e77a8eed084e35f2948c57503864a3e10981eca51b1f9c34f528ba1ee12ba944c383250f1d7402d52858bd21994355528387aa0f5c33f5281812a10fa93fc5eb071e419a321c78f0c8549762f4925ca4fb024405c527b8cbe47341ee86829b5702cc6d55279868a0d3a93bc13f023549d632f923ca4e7087c2cb527186860ca23d4c21b0609) (ReplayFast.packedGroup 6 0x19841918da71b06150c48242e1808a361c0238dad17ce2f94244814109060f549ee804b05c20b6c340856b24351226a208d7d027a2f9c5f28489288b4f6c08d4489a88235f409e80451b0e011c6d68be717ca0b8c17082db216e122408e5441808a361ca2082e31b4151060238dad17ca51045f393db024612262448654a88301146c39445008e36b417081c3288207c2a22c20f0422363c1b08d92a88708440f854418ad619fa374c6e9023542ee09d90baa87f06f40ec432383ba42cc10c857085130a241148322a51f15d4947856ea87b157c10c9066a877113422489dca873037c20e543781b249f2879c65321e550d62e4822904564082a19c45f096d50c61a686c8a85f085c0f0486d8c0e21b2a16c5e526930d149a45263a4761354931462da54e1ada315c62d0b5e18aa813c535204d50ae09e811ca8531a7c8629188a84f45ac87190eca84b13fc36452478cbe491aa11c13f024143ce26683f921e512361d8848ca29313048a4542189e242baa0fc1ef05c950761f9843aa83715e42f990eca83308541335417822a393291bc4f1246d1cae10480cd013e0994371872aa82b1adc2d28308a827097c11e541185060c8a876c5d521d9503e2018240a0bb0e641ed905ca81b13d4361540b84320782a04c3db0731501e1ed8392a80b17d49c254038b061a12a00c6350c5e18cc32b87390eea0b2c23a82ef092e1a0a9ffcf3f06c94ff634993fb84f619529fcc25f06c94fde1128308a7eb06f40f6479f8f3e1f0a9f9c281020e0af2777c2fb1ddd4fc632d83370d414fbe87086b6a7db051c25553eb82be4fa623192c0a6671a5c99953e7a7c2050408e90c908fa0b7c9ef53e5934e269426989aea7c71654117807aa7c303dc07c93df8cee19520e6c29503994f7608f93db81f203dc32a53d98b5e16f420e53d78aea165a211c4230b6a106a9eac27f050a0c129e9c28904520ca29e8c3bf06de04049da8382a79f034c3b78455084a022238ac7610e2942861ca83910bd642829e6c02f019e1b529e5c5b70b92107a9e4c2b102154e7e1ed85e7273d110e334855e887b10f422140a38146314a9e3c517202d1d761c1875d0dd54f160d88ef4a77b01e403a84aa81474ef406080e101ba03648088449089a37047c18d3b04ba097c03f80a2a77b143c9de93c3829606da9ded10b0c2a4f047c1825d27794f06137821b043a1a1a9dfcfbf06b63e829dbc50f276d4ef6808844913dd4eee1eb83b8a77316bc2de841ea76f01dc0db53b58eba1bea9d9c61720394ec630a8268a75f01e413753ada0d6448c9d5c5d10cb60cf435053a9858a04545c78e68a74f09ec17253a58cce1aca9d1c2030066010c0959146a7430e641c884ab003e1644868539f8a960e4a9b9c0d726e51c063808116a73b03ec32a539b81ce04029ccc55103b94e5e3308558a72b0b5432a46e985c2195236fc6df0dd14e4e99b8100a723154c1ca46ef81d20402051c0b50dde028a9c7c6f302014e3600480a08df31b7c37c538b86e642ac2c183948ddf1b8c37740b580fe02d2044c08901ae02ea8b6d02b20e645b29c4c65105d14e163479385270f1e943a387f322d94e1631b863f27071adc9c0d04906114dfe10a81dca6fb085c0ed537b84ea0bc414e537989a64be29bbc0e12105452e01e914aa6eb154c1cc5373811202b29b8cb5d09a62d4a9b1c463091d4d762368654a6b3117c5ab535793060cfc56751bd89a64032385c70b06c915168de8544a67318ec184532f85ae47128c8c2d706ad1cb606d919101291b7616c81208aff1b74396857ea64b4854247530d844e093a974c089017142ae1e990aaa44b06e40e65121872a10626b9c0db04cd2c5619f8333067a25aa3a1c03d006e1072166c22720f61d0c186415182a2137c5af815109c6139425c84bd059a2c548908b71099e4c3499787dd205635ca890c34324492c560a884e5059a138c26784fd16292e66365833d0d452c565cc87f30fde1da43658b150f8e4482166c2cd16e542fe0f290bea44b1a5c13e86630652170c32a51278d2e4d5a890c99f25d225926b9d34d2276282a5ccd34d225227d258acb15167d2e3e09e81209717036405e4b7b8c1e07ac2ba46ff82061bcc37f4b318c061ada166c2cd09ca05424bac1a11ae51d96333834504fa1ab42db832882a305445aa470b8e321d42166c151059a13d45aa42cd9716138c27f8501097a2dc498a8a8b099e0b343858185244a2d7a166c6c10eca045433a8b7b16622c1c50c83e3016618145c781a726721f943f190c10ed21ce4216839b173225d41664b8f8e0e1b2c99c4b7b83622c8c578912114011d965bd8b2915f24c943b28a0a962b2c549758a24971705445c78b8b0362133c4dc912714254cd61778366a243111489092eaa61708148a3491185060d349af93608e170c9c2df86c482a3133c0a8870b09da2444985933492231c2c985870b12214cde37386f692231e448bb8abf258a26b2486c277065e0c2a385c15109d61c2c0a88691095a133c28384ed068e4d645b98b5f266a053c32f890d15160a0c19485c30caa117425783e5119e233498c490da66a053c0d8846f0f6a19bc3f887f50fee1ce436787550a3a146c1e68af107ca113c4898911121e243425793190c8209f499b8a5aa66b4cd425953598f1e1fd45b986bd26a7180c500533785e2)))) (q (q (ReplayFast.packedGroup 6 0xecaaa3c4df25911ca68268729269948de2319236aa8b0a0c19455438c06097482f86bca4df0f9426a926eaa8317642ed89888d5f1ac42da86aeaa7f0d041118259209a480438fc71f0fd14d3e9f89167269d4fde13b833527ed4f8e2c993e2a7430f649d053198d2e4c6281bc68b206d54be2e2952ea573174495c52a78ba24a9a244c3c909114e3e099938e814b07e405242a5828a0a9290bc697242d486e027921a8e9719bc3a555018ba2540254ec5d115395236198948ca9531a5ca5454cfa206533a8a4c4b9229154f613c93f6aa771834947551d825a54721c1c3d10705520e0989482a8df07e4a375539825e04020e6c20303994e2e1ed938a83bb08640ee550986925422a7fc34529fd4e6610c9398a95f04eca57549b87b6526a912c1f924494f260a293c8a74f0bec9d350278bfa409a05ac0c3016954de10a81da8dbb04fc36e5535841e07ba865c68f21951ece1bb87b2aa67086c86753f5841a4fd2170c04105c115b61e9856caa630f64a2a52a187a64a8285ac3d3216942a601d90a88e971d2c86650378a6a40dc884552fa73a02640b25529865e0974a94552d867a09748f693aaaa570d34a0852b9a57241daa87c2812a1d0a2e878828b02ae0ca2953d2a720ed54a69ff948eaa4f0fb427184c8aa4b53242b75523934e176c5ad85df16c2178457585ab89da4a12216c2530b5610b2a90c16702de038a8c5c21b2315547e16b90b0aa171444a8554db8722536c1ca551d88e2546e0758116aa33010c09686d8a62f076498b81daaa2f16d4220537587b64dd20eec55303b95456074813302010e0e09c849e800f00d43ab86d9000e0e0aa89c0db24f9544600f8394812f026404b85caaa1f09fc016550d8c160fa42f385caaa170f1c202848989120e0a95fc697257d542627693a4aa0f056c0ab90e6aa0b179c79c950381b60252a80c25f22d6438c30e4a9d84ba186a273c65f09cd093e2fc824e95032a0427d8a9ca13717a484d54ffa15a199c2db86b2a9fb1fdc35e54fb8992132c231850aa9f302cc6c454f7a2fe165aa7ad2cb083d106e20d841f0bd615b282cd0590a3d53ce06c9254a9e3118c27f84c4a9df1c243fa54ed8c960b9a9cdc127273553aea3e8654a9d3122c08e54e7827e0b6408d54e58dc65302a71c3b3011e0eda9cec0fd2739538620494dd80fe5372a6fc07500e206daa6ec0c30141536e2f5855887430dbc1d054d987aa01eaa6bc67b01e1535621b8088a4430f540a5847f2441534e1fe8390a9a3020406791b12989524e1ee814b2925533e01381ed050e19529c7c49b271e1df2244c489093153361ed8394a9970f5c1db45518cc61542a64c37307a60e42a63c3d90955531606784070141530e06784092983020405054bf8a0652421d0c3c1074152f60a580d9036d52ee1088304a97316342f18624a96f4f6c08e54b585be1952a59c42508a952c61ea83b2a95f03b408e54ad85a21952a55c219212d52a6331827d1dcd529e009801b00f55296008801900f50ace15982a30ca9528e20680a0a94301bc03882d105420c12a4fd3db29014e361ba8392856b1dbc3b686f50dc64e3408142a582160a9415a8654811f183c2b8408d811a023c2e5549d89025252a4dc55307254e461ed9390a87f0834a1f549985c642c236dc0310db5525e0188133079a1b6aa4ac1410829524e01b80dd00f5524630886c8a91f0cbc3f0548d844a45b2a45c5032215522633782f1231a1ada8d6c377072d46ae8d691aaa90f178c8e551aba3562d3c26b8ae8a35b46b48d5548589de05e483c46df81d24f42052c0a50dbe4892a41c0e9052a040a2a8c551216552060a08481023951fe07487db826604043ed8498a8fb121c07c811ca8f703d48645479886e0eca83ac07320e951de0f780230171073e0fc81b9039d51d610f82170ab151ce21b9254a8e30f4c21b92a098870bec6164bed809601349c44beb97d6310c63c829917d951960628bde9967101c06780a699430a4c0988102993f327c65083c719653176a328c5d189d51be14c9224a8db035c974546b8102027a9bfc5370a7a4dfaa34c0d5018e2f7aa33c2c714552faea338bef05222faaa33c293052a3112a32c20503fe310264fc3cf0796327a386c1b90e195186a3086d6a8c7032c0698bc2a8c31bcc082545f856230b2a28c3d528a1517607491b6985b14dc29e8c2c9863150c6184c03808e010c601544ba8b630e4a258c36a8b7516c28b8515196d516e65785131959516629b853d04320772a2bc45f0961515629b853b0729514e29b853924e6466465c54518a7214ec23f83b6a89f0bbc1b2544d997632d428b8c3ca897144461a4c7f989e2fd414a8c7ea89307bc17452838c8e4a0a616c21703b92fa66168c29052a2fa265ccc3d19020d846394c0d995232e42388c0ca88f087c18254418a6e14e49eec07700ea165a85cc79122ee0c2a84dc6650d652f960ae81590059219679f836885c3010c1708d58864742e424c42e185c2198c85d8d47008a361c19182db1b260b840228d8710ca0a546c186612165241633190ba8adb0dcc1ca4323808e36b4191848b1b8112263ad878086470b840228d87008e36b484d8dc3091201dc03c811f004e0c8c0f84489808e36b40228d872136370c09182e1008e36b40148027076e0c8e0238dad008a361c2b686632066) (ReplayFast.packedGroup 6 0x1c9ab44c64909891d2e112874aa17f088c85f411f827e047a95cc5f52571595e1a39656ab2b0f8caca448d87621234a3d8494ad0f084c0f947d58faa41bc87256858bea43922d3c68d0d6e1fc42d387eead0742a417444e18bda13829c1c603044e4e0a9d2c34927495a063e8878b095d1e8683987a0acff199c1a486acacfb0954314567ba84a16f4a7856798c0a0f8c3db55df87ce577ab17d62f0d8959de3088504aceb41440b6904eace7194cade83f7099959c61c6837eaab75564aad84c4acdf1b2c826566d82ba0fe4266566b8c021ada434c339044a177c434566987da53c2b33c1930332022c0b2566581b202ea526ca4d148556f614295bcacc753c4b19c5bd2c4d2996b199627062e16f4b2a4a4d94ca111c526566189fe4502b2fd48d0e2d59762f286aaac931784b24558fac1a563ab2dc2a70ca95966262817909994c0611182572601595e27290550c92192cb28565588c613fc2665653a0561c5ab28c15f09ca0ca4b27c5c9099559360af904eac9700ec01c82c0ac9318041f19384a5ab1d5496a56478a02524275dc3b10c1e4a3a71cce391d7559163f39248a6d7095c9b555258c0e5492880c5350bfe079488055258b025494833564382a64d442585637ac3a26fc12b8a18a6af58dc9ab456983ca15a2270c4e10d65169e3e890f70b4d1c2e19d954d04ae1c2aa0ad06f2311299e3a287f1282925ce4b98a67067627024b9c33d067e25cab20c175083d58fe1ed9454ac7b3bec7d283611f0158ee1078266ac7354149155637866658d619889c0a0c30d1c0af9060ac6713fc36353af80e64ebab18c501221558b62f6962cac5f184428286c6ac5b13b4b15c3470d6158a60af9022ac4f13fc36156258166366ab11c5e72b35565eacb92ee9b3b3674729819f1db158861f4841cac3f0f9cad5561d84be09744b043af875e4a3ab0dc1b106d158669ce809702c90be626791f2857b09ec08482f90579585e306856e9d9f0974767561587b20e623cdc7950f35584e3e187c10f9a411c8e895bb8eaa56eab08c6650bd2157ab07c25d0bf21872b06c03d0076157aacec1b106d5563eac7959cac17017c016560987da107ab03c145021558162ef916b04ae088c12087e4ac0714d42fe83e70f49580608c846701fd57fe37a876eabfb43d42e08654abf70f4419155f98cc609f490b9270a1eb09fc87a55f78c1e15baafad50f0ca916a62d4863f061157ce1f984c8a6c712849b155f18cc60bec34243858a860e12af7c03700720642af6c4a90942047aaf5c6612ad949c613e9270abd30f3c36c416182c213048739126abcf088ca0955e586ae4cf2af1c3c9064557868b3916aabbf18143d255dd838e08f2ae2c04d009e15d2addc25d0bf25714add930c937326e412b8a12abb7468422a55d9837a0ba2aebc1bd03dd57561a19546a7f345ac89193f8aba7137c0af9420aba303a408155cf8bd6156a9afc283069a4d7ca1853f9867e4fe2ae6c66926311b261a686c8ab97089481855c987e613cc26455c7a30224328f4c029005647a29a0c66326815716113830cab8714d42fe87a4ab83118c32a55bf80560e34ab655bd850e00b2addc19d06d156de2fb95b6ab730e5421155098bda5422804d009080e34ca687cd11080a343a120c71d048156de2238618a7ff0cc49ff93f6ab6b4dcc0c855b38c1a15c2ad8c0ef02150c46347878b0f221f448bb85a9062156be08e82e8ab5b0f641c855ab82a640fa813c39f0ef2409aad4c25f06d1569e21183d3083555c6ab88164ab4b05940778198ab4711041f087a4ab430ffc30e559d888656742ac559f86ee56761ed8390ab370fa420f4f9d80520592689cf9d080e344a84ec5e72139469e03a91a6ab33037c0565597a1ee1c8aacac5e10f49564e10d8266a9cf03d4a7351398bee44e271ccd89033e38e2829c66920a556462d785bd08310dd61ba8396a4170f641ca4ecf8bf2186a727c19901be482a6cbcd971d9e067c72750538bd6419c8298558ab1f07540165577aada55dc1c8558d86ea0e42ac5c3570649562602d877308a9561e26f9420aaf715642ae83d306e617ac1c84a27944e55ec4e555858332560e0a3810a875f013c1d7802cab0308440f744b58e4e12d2a0dc2152add1e7e2e7857928361e7c99152818b7e170c2e49280aaff050408e4a2784be095c513557d86fa11b2abdc25d12d155e601280baaaef55b403c83db2aed441688281eeaaef07642ac46c9a82216fc36455758baa0902878c423083e00f487855738bfa0e7c3bc8568aae30094236556f81b609c2a1ad43521e60caa829c1d520a555b62af943d03b14a2e872845f25161fbaab5d0ed0f6e1f02ab4c22704f2079439dc2c9049a430439d55679e4208e469255658aee186aab1d265017e024c19455619da23a4c0ce8d9aaabf181412b8223263d18ee3d687dd20e640ac32c85d7253a0c3431d85a50d6d151e2eb86590a8d43d6329828121ea1332aaec4df08d52a762fc8a9c88d755645f284c7099211acaadc3f90059556623483f709894b4e1f284d525a64adaaabc02b06f654eaaaac1070325554e30584f308814c7e1f3931f25dd55462fa833b04be5222aa7c5e51359553619d825704464802aa5d3610b7e54aa866c3330d421f74839866f219a1694316554982a61af435d85a50b4618e481f43d787ae)) (q (ReplayFast.packedGroup 6 0x149466257a38a6e14e4bd0c07300e2165abcfc5390a6e5e4410e919900e609c2bcecbe522b15e6e0d88b96af3305b41945797868e2af2bcac61718e55e4e29b853d2a6d5e463238680af1f191c341578d8a6e14f4b99578b84ee197411281cb24021cd414e5789801254e2bc3c3dd0b2d3c7614982951e39592e1a69786a61f128498753338cc6592c999578789f21b1abc2c0e12b255e0e75b8cf9046a3b02bc0c7c713615dfe3d68b50aefb19aca0a577b84ba3da2bbccefb202a145c807577794be2dbc4d88b730f3e2da2bbacf7b1e5208d469857738cf63b9abb8c25d1f01545e2d79516aedf1454289900aaedb095c12f8846aed70ccc3525769ab7a1952bb3c5930b2a01eabb2d00d1b72109c80057639b7a39b40cf8efaa00b404480284271b815d562319754aec3019403084aaaebf182c02780492ebb0fa421f575b8c1a571292cc65f24b15d660cf8ee9084e3bc2babc60b0b6a188aa55c3d5087534862c2856e96f7177c5bd4d11807652aa680cd011a42344416b821103d92cc611185df0c061a2c26a83e50f8e1f943ee87a5205618dc5985173844645ca8eec66f23b95d56025804f092923ae47588e900595d4e1428654aaf719842c1957aaea3057c8aac4df2b91412635d904922a959561af8fb2a60b03b498254d9809e5362a12d6550b7a5092246c463091941ae09f84148da7523c369954c874706c48354251865e48b202dc3a300b5092e12885a50495565e38383e7044e054cb0f84b706be565a821c5ff20855d3e31b87a4ae9b0ce4112974b8c061d0281bc5fb044a178481b574989ea5572ba3c6350d41434e33890d2abeb198c34a85c107f257d2afec6630d2a118c27f95fd2ca95d1626086c2ae8752bcb41574189ca5cfe1a48666a3af089c97791d720615cf62ea956aa1ff14cc2eb90ff0f595cee3d39322a19b19648665381844a0ce43a0c7412e7618d49c0573b8d6e18bc3a057398ba21a82b9bc5e52cfd410e82181e523ae0932b9ac66327ea07b410882baae6708640ed51698bca1ab2726c60322a2448c3a7862f22d136566ca8ecb033e3932b98ce51033e366a880c22304ae4402869c5fd21a55cbe22e84b6a07b117c336903cae5b0f9c259572b8e664deab94c08b00595c9e95584b2ab831a54ae05725844a0cc4184537d8cc600ec01c82bea0d3198c9f9810726fa41a2abdc60d2c2e55ec2b8572387d210ea216c605016610b2b90cd931c96067c764470d808a1c3283dc68f20f55c7e3049144a70f054c9c3516786721f4c8b387aca0f7054c1f395df0e8e1e34b8f470782a60f9c83d870721ee411cb8fc4b70c824552891d16b224645428b0d1610fb95c3e299970eae3b5c7420c44db87da136c20c571d831a1072b8dcf6f0a863c428c1c4df23055c6606d963aae2f0ce4316571587365c4e305843a8487090c066823cae23080c2a352a9a25e4aa2b52d6a515e55c3e2ed90bcae1b053c996564f82be593c938555387e6554a9a9c5f526a55c2eb6d96232456037c13656a3a0564ce2843c4cd0a46132a5bdc22320690ec6b5183b1210e2dec08c9110a6731af435d85a52671577e11395dea70f12c4320873c86230c4425b46ff81ce049c37f52498d1618041f19386a04f19c481350e3a1c64922b84c269067e3d7295ec1b106664af299ec5bf26795c1e31085caae0b1824a06570389b64192919c4f324655c068d39178adcf0f9cb7356ff866248b2b7ec7e50f2a2a72b7dc45f02a612dab7cc58d0c555bde3049196adeb197c94a52c383624b0ab79c4e320a15bc621d96ef87aa0eda836c1b120d944e612e9138a4971b2c92556ed8f321e5c87b902b24a218e435d51978bc6465a9bcc0e104e14a3699b939aa1c7438cb0750e98f3a43a49bc86bd0f1e18bc2cc928cadd702440b256e99b82067c73856e78c024a2a926c5e50cbe4932b72c25d06d15b8e2fa86bcadc30bc4a96470d83f21c32b6fc65f0d555b7633d847d0ca9190e34687c908be190ab14d6b709ca58a2b6dc60b228959163c79644adb3117c8c456d78f2a1d1ab6ac5e70c515b4e07386daabc357848d256d187ca1e92b67d0db287e15c2b28c3472ca10e161e58384ab7f17acadf509d8d2a42729b1c4f126c55b362f39620a647176c99156b789ca0d1c0af83290c965adc81256cb8bce1892b63c12f0db55a2627a84dd2d8e5a24b64c5bd28195b1e2d7940cad8b13e436156c3883e108c9dc83eb299a4512b60c34f0d8d55ee9fa957aad7b0d24b5e56bf89d64a12b5ec4eb0ccd5aee2f4960cad73589c2de84e529e15ade2da86b2ad6b0e042bb925cad6713e48a056b1a08e478a89cc5d322715abe197829cad5b0dcc1c956ab9f4a3e8428a8ec8ad53182c21f476189a6135c4c643a38ec20e8a333c66720a95a9e34782250baa1e9256fc449089a2b7aaa4c44d14795056a0a966a87eb4dccacc83f508814c0e98184b28d5f1374357522da45a4124aa456a5888e2c92b50c4df2d415a8e1d88494a4a7131c264864924a55a86279852cad3f180c30089f6ad3b03bcac1569b89d214b2b4cc0a907de107ab4bc0b32655563e2f186698cd2563ab4ac2272d215a26b4486aa8b03181c2c0856ead27182cb1c55cd84fa5732b45c01b2d155a4618491670d4d5a3e32485b509954a9e2fa92a6ad1b174434f568b80c2042a393c5350bfe) (q (ReplayFast.packedGroup 6 0x14c060864f0ca21c8493e80fe9757518c5d58bad9856035461a4bab80a6193c328816901fe1c845d580c9018e31a25d5d46917b11c8601b853d0a764b82029c053019e32d2244c40d15cd014e5d7805317822f240608bc301922eaca398bb1018206845d584370179014e3908ca306de2ebca318bb300a62f245e180d5177232645db8bad28ca143c2918525178e2f14202847109112eb65d68baf0ca2191c0a4979317764e245da82bf052a519aa32d46328ca2eca390cbaf28c62ecc390847117922f1429294631766050ca32c0c1036d1c86651836f17862f24a318bb30286014c0608ca302fe2f1ca8587211789518ea31946501824ba2bc4c6e30de65e2405057afa66e5302bd6c3c1228d5eae1e29146a9cb539436b4b1198ae2c44601579b81d21b6a8a5c21f229548960259224a3270f3422a91930931301e09b8129180d5e2e996835298af011c0228c568f3f263c5838a4316061e7c5824ca7af16329aa32c0d328c958fe55f922d16a9328e6519531194658fc90448a18bb60ce445056d3824e5b4abcac13d036d2c4616d8b10af1732dc2388c08ae530ce435356918bae1964886560b99925e5465a4ca99962109c6545569827a1052a2dc64f0096013c2485371932a1d844c75311a6e22db2970c0492621489607690e6a33f17042d88418994b03b4a404c9d8a7a14ec01b97289933083c8814c838102033404f4c7f80fe027a637c409014d313e06786d6989701140ff86d6988f1aac0c286ac8017002c04f4c4384724892616cc2d033606745e84c3b8c8e1a0434181472ecd30c60a59178985b2fec0d08bd49847054c26992e098330894b484c0f8b62191c3554be980c6076a5d1c6730bfe55a25cbc07700f20c125c1c0d3232929a65348cc896770ab46164b118a7214f4a214ad188e20c8a535d159235529a662f8563195527b66648ca30a86314246acc31187522165fb945d1849208e2e186512f61046664c811906ad1e8610f85370a72191c93987d92f391d0e99187a127ed046629e8537110a32943238ed303b616c435685b90b825ef44118bed271249ec340868302825ed4a2a87432ece1f64a1c80df01b610fc1a48ca5110a49eca2a86470d065ed40a0853d0a6e3b4c0ed853911aa2e8c5358b3b162232741cf8b8309420464085979b17d1235632386810aee26c452f91df03962b644f647438b82194429b85b1006e4df44a0882111061d0c0e58ad911a9208ebd697bd10460bec17782550c8e22142d886ad065a1aac29b867d252a06141a3944d15a22e5cbc58a689047329432388851da6208441197ab0b2619f43ec944d252a270a5fcc4ed08412b666258bb5080e311a442cbf9110a32942dc85b10c5229c606f9592939b2ef46418407190d22165fc888518860bec538834b15b22732538c34b14e20cfc647488597f232942e1865118fe2214033805f1886303ca83832906560b64bd3805f00ce193c328864d0c8e036c90c818b035616e42d886230cfa14c4a2d8b62981f2fe465297af18fe2214033805f0356193c2e186512f3a036c60c81b106520cac90889c305b203fc607818b13a319f4298488598462fe4ac997af194a14dc62182fb05fe2214426884f143e2744bb38c4e910b2fe417f82fd2f5e329429b8257110a31bc2c98942910b2fe417d97af194a16c48ef8257110a467c6374c2398fe2fe4bd78ca50b8619442d8882318320cac16c919f181f303c0cd8c22a33f0bfc9f14c29976630ac11a8c2898ff31fc5fc85c30ca2467c194815702b6582cbdb9593176630bc11b8c2aaf6f055c0ad960b17f25ebc65286510c8e5edc6219088ac1714f429d80672c15467e63f8bf92f5e32942e18651068630f40b5832b05b25edc033805f233d5edebc281490a6e16c4bdc821f0b264f8c4a1888523be213a63fcbf92f5e32942dc85c30ca216c463f88231042306419582d9233e30ec5fd8c1503420bfcbb38bd501b618a28cfc64f0ca219342d8864702fa486406c80bd2b2647fa63fc6510b860ca460cc8231042541a5fccc7f233e32e25e9cbf917a6067c60a4c17982e306411a8bb0a33f31fc8cf8c3d191e0d74640519faf6e2fb432886472f7e0d2c9be82bf02e2041c0c3919f24215efe8e491a7271231fc5f697af0c8e5efcbe082671ae601cc06f921101da04640c88683095633162908cc4af870f0436d57c1843a3322bdfcbed0ca20c5ca8382e500ce58ea63fc5390a7a5ef4a9a8c7e95b32c546474a718a6e273456c8a7098ff5ef407097b717da5ebc32882e504ce06ac2e186510a6e01ac10e83552a0e0ca4938817d18fe25e45358a7113a2196489157bdaf3a3292bddc32906a95ea60a58682af3b16e42d8862895b32b64bce97a8af7316e42d88624af6f32942dc85b12f1a5e4c31357b58a7214ec24183b6a3db47b43d657b3a2d61c7caa657b1aa0e0ca2bd7c5772f5b3294bd5c5b90b62188a9c4c5390a7a54d49c4519fae32467a618cc311851190e3388642af530cd4622579d974e072c4e64d1184323444bc8c3dd27ad5dde29e853b2f392cf62f985f716793296bc882fb0a6e14e4bbb4c9d994a32742038bc0a52b16c43239294853b09dc19b829caf4b16c4323818103061aca627c1cb189d5e46323979128825e7cbd1868307ba5e940db9452af4f3144639823517955e9632386831972) (ReplayFast.packedGroup 6 0x1c2e8e4806900ce1d2c0db832d002600440b295ef0d522154177870b04ee204a42ac8170cbe2eec035806d0d02247c2cb48138e962eec3858855061241cc3a791ef107e24c436988128e171a644158bd70e16201a45ec65d267d221e40b865f177601ac0368fd1069e471ca7b4855844e08943fe481780ba246a3a5c74b100b1794b7a47b783ca434a3a5d38909ce197c5dd805d002e01ac036891b117a243cb4492350e96236448483b50b2e111c2bc930f1ffa0e7c479474ba46a004c00a801700da1834957917f09f211b41d99091251e0b742ba4717a95a195415090c287ff176c3db423b8c1613cca0e405d906e2154781805d239e08ec400948f22ee1fdcb71423b906e215411383071e06097475d8bbb0c061754198948d280a1c5c3e083e12aea583c1ff823b102e231a11dc037007a2fe202ec855060e20dc781825d00ce01ac11d826f1d762eec301805d0d6a00ec01e83511e123d7c40287c1110e20543a58bd0910f173c2a18ece900b215441b8603205652344024855906e3c0c12e806700d608ec1378ebb0c06017435a803b007a21545ec91cf17ae201c1a888871e123d7c88b854321dd215642a880e98c3197c92d4855906e3c0c12e8ebb0cbe019c035823b04de2154196833b2486496c42c8037007621c42268d0704723c2a42acf030baa20dc111825d00ce01ac11d826f1d76180c3458037007600f442a8f071a063d546308de10396150cab583e1080221645fcc5ed17f1378675d806700d608ec13788371e06097442a80391bc200ec7838bbb0c0621d414a95da90ab3aec02e885522da0d1c5eb485590aa3aea8b6cf03106e5534bda87169e07019c035823b04de3aec5dd8837007600f449d8f0311662f6443e881923be443ebb6971a9e073aec5dd823b127620dc781887d0da62062781c23b106e180c8e7881911361d2e198874a9d773aec11d8067007601ac781826f1e213c0e02e823b129a097441b4ebb80ba08ec4a6883704ba0174781887f1d762072781c06700d608ec137883700ba2534bbd86b5239e22e41a84ebb80ba08ec4a688370c061a2c0338037007a01ac11185d5039609ac49e8f6f1a1a31c433089392d5a1f0c4688401206924e601d803d2c1a15742e6956491ef10247b5489984ee4e0a40bc8370446180c42c88a3240245b438b423b80ba20dc47b88170446180c12b88990d761fcc860824d127245cc8e48039006e00ec01e888b065a3c446f58f6f1a1a31c4814823b018601fc09890390802028437286f5020924e60f1887f0d9a473c4a381e5113d226647b805d0cde22648f3889e913319ac33788f70bca21b443c91cf113123de40b883704ae180c02e88f70cd63aec2f28bbb239200ec4368f11039624e275dc615128e4e1c366954d03c61c5c8e891c291ef20dc40b833b0c2a017435d87f30fde1c74823954d0fc22f5c9c38891868e222a40bc81700ba2074445c5e525fd205e02e881d069220042f2832d106e21b440b91090fde411c3f08347100d017602e883690d300ec01e95ce80bb01744348891269a00dc01e87ef0d96222cb4648918cae1964b5689029117133c21148058ffa445c4024869ab1e0174bdb886904fa3c0c9be832d05de223cb5d880e90d322f4bdb805d10c6196c44588f71122133c4478869254d2246bdb88630cb6017495c888e911701742e885f5002a135487e925f221e4ae444588911d762262bdbd1cf00ba5edc3f786cb2756218abdbd6e300b95ed681596e2ab1f20dc02e85d111522286199974a90d30cb401c8037032e057c58a405d921e00f42ab8837101e0174bda8903067e088c30188690d161eb487f87e50f4e5814200854910c5017643483fd00ba22e441b880f12062284454405d80ba004c00880172b1d5ed632d88629a43181c690486990d2203aba5c2272e9521a6bda8663117a5ab44818659106e0cfc12b886923da22a4177827d26f95ed641b872910c547760f291dcaf6300f42ab86cd12715e9613a90c4aed724ec5e488ccae2f1f74b51d0732d455b4e8bb87f70f695aee12f918d22355ab601d803d0bd6157aaedd18d0d7951a62fa861aa8cf1794b6f54659ede101c68650ed8bea43b29c4cbbb12054e1e01e893d0aae2532970c0432da549be2c2867e8ab7178c2ad4855868e2152316c33d0c59497e1f284d5251546a6021925ea18b14cc8d45071a0e21f22716c5cd0bae1744b06893a9c4317443524cdd8bba49ba634c1a11c5930ae6be8e3103423a124bace7b12ea388260cd387218a5daa60ac179209d12c685c84b0980b50043c54be199ba08d46ee4bd9868a3c0a5ebc8af177622d25e8c8971776227a5e7c5df18311ede29987b70e2e480224ac3b509292f262f586612c192f06331827b2b812eee33296ba97730d8c79f890c976f537421395da8df30f4cb5641cd839a1be4a414bb5815a06425d8d10b255e0ee25d7c5df2e2d2eae2bb973a80a7518c327865100a62eac5fd817b02d203fc3908bd1175603246024bab80a6518c0608bab02f630d406492e917a92eae02980370b82193c2e186510a6e14f429d8647175654dc5d78bb101fe2ed40c181812f4a42142658329176e2f3c5f08bdb17ae0a644338a3114aa2974016833909aa02a44c44bb780a62ebc5d880c9034230725dad463185a30525d8d46302d22f540648c34975f))))) (q (q (q (ReplayFast.packedGroup 6 0x1d54184836504e60bbc9be40678446004c19f85df0022019c9fc86a105de1f749be907304e60c22033c05d00261964481405d80ba00ec01e80110cc615742bb84430bc65ab4111825700260cfc2ef80390d1222cc45185f91272509c3e186310d961c645bd940f0d49017601d803d0022110c2f1825700260cfc2ef805d00ce5784350889b0fd209ec3aa944f26f9019e01d803d0022198c2ae85770886178c31a91e30e8e473c2c191751136159c4a2405d807600f400886630aba15dc12b8013067e17e449c94270f8618d4b5840399172004201bd76d10c62062009c0110cc600e401d91e1085e22d400983311039004e01b842f116a005c44f806b002a07b4424805d12a61c2c4a395b30b061b34009894c806f10bc8ec8848802f473c0084013885e212412e861500ce01ac137842f0022473c02e8953127a173c30a801500d601b400985970c1a4a3c2bb842f109201744a98017246a24d476787c30f9a411c3aa803705de567201bc42f1092004401c803b057247949be4017885e01744a9801700da23b41d996c5126a11247bd4013885e227c035801503da212402e89532b66251c2bc81e51e5d00462178067002200ec035822f0ab601a405d824504de103c2bb80131092253447688d110d2097449e88011039004e2078577048a00ec01e8013006e20844634037848a004c11788cd105e0974207806700d609bc01d803d2e35004e207857700ce01ac117826f007600f4434801310321ff440a825d2e35004e207857710d2019c035822f04de00ec01e8013221e2102009c40f0aee21a42ad80130bf2196c0348037007a5404a9f88e30846112427489308027103c2bb886900ce01ac117826f002201a405d855b0026005400b803b11d624ecbb68801839602cc6bf440f845e09142ad840f100220648ef976a9003103c122855b085e10a4468881d23be2f2449e4429adfa4eaa207c22f00d2156c2178849108e20cc32d85f7284e1ff214dc8b10af222ba123c65b066e5a52122c22f00ce00dc01e806b048e09141379464848b01a4122822f11d20974419424780d2091411788e910660974033822f00d609bc7bd4245848a08bc42385f70ab610bc424865b088e54043fe4245848a1784111824707c620042ad822f085e0a6c223894d0d1241343f295c3255e251214dc067045e01ac1358069002202ec2ad8037053610a411a840f199d0a6e2f0822300ce08bc035826b0c0a0f8c2ad842f007200ec6358de51e16319c14d8299206a56543e187e50c3a1a844a64247906e02cc1234245845e10bc40c8245103920de400855b045e10bc2238445129a2064499865b068213e427a892124c624b2207c039006e005401d8cdb19f6341c14a82491a01091e033822f00d609ac30283e300d2004405d855b085e00e401b803b007a368c6678d811a8a091c6c6842b081e08d414c829b0ece4cc440e442980ce01a400880bb007602cc6c04245888e174c2ad8039007600f4344865b048a1a8434f8429081a3c8c14c8dfa885300e401b803b19b60a6467d4247806e00f46d1840d199d091622385d30c0a0f8c03380691002004405d855b002a01ac3f287dd0ed21e5430e86190aee091c2148bdd073659e4b0b824503de3612123c4470ba600e400a803b00d6091c124967918b2324c5f88c4903da0b5c14a8c7a904b196cb46406980d2200602e822f12a210bc4a9884d0ab64eac3f28795153a15dc01d803d10022504410c6610ab9200602e884d085e254c9d587e50e3a55344104069845e01a44318800901f17449a7480180d208bcbb68818880350043a24069900248d42178067045e01ac1378069080224d2400c6110ab60054035833d246a20042e893ab0fca1fa43ca875506ca0da417782f1036220fc449934f153a22b42bb8837110e585c0f74801a46a156c19e865b045e24cc400822f1266019c035826f0ab601a401c803b036e06c46e882951d6120061b291ed0ea2492cbb5455b845e21f4412825d00ce01ac13780110172156c42f80b31b1d156e02e8883246a019c117887d104a0974035826f00d221c4200c1b7244508be2ad842f101e21fc3448825007a155c2c28875045e21e432c85e70c4217fc42c88010446095c19f960521fe10047b7455b901e156c41291c91002095c7c2455b901e209401d803d0aee156c43a91c91002095cb8d488780d2004c1a69431050653a4173455b807600f42ad4837869a4702407c42f00ba00f42ab880f12a6212449e91c70cba2074369954d03960cec45a871b069a1ccc9bd889e901f00f42ab805d00d2019c035806d101e21344a188871041203e01e8557120620dc8e3880f067a196c369954d039622a438d834d0e664dec4474731a7ee072c839873091e71b342c291c705ae1a02443c65b2f6510be033806b085e221c137442f901e221cbb6842f006e00ec46ccf5d1a1a08e47884887911610be1a4842e90c75db412e87fc90ab192cad74813a3021d2e1f284d122c51c2e1139042885f0d1c44388170cbe1d2c348806900ce004c008801500da06dc38585390c1a45fc116842f2dbe57bc2da81652e8a53c4a56924e885f205c8bf92af0c1a14e432f86910026004400b86a909da13942e583fb085e522c2ba846d05ba4242385c8630e16205c32f874b177601a4035806d09ca598cb2e84ab24d1) (ReplayFast.packedGroup 6 0x241a135c5d10d420cb43358811175e22ac0af9024848b06ec1d0804f009210f428383f3087e183c485423f83760e840278049087a141c1f9843f0c1e242c480804f009206ec21e891d0742141c1f9843f0b7e079c11f862f21ba1fd436782451182113426b8836848b18bc86e87ef208e091442596b7274a20b441393f70ffd091631790dd0fe61c7431a865712321accb5b93a5065a4e0c404885720520a5c122423f8c5e013c02481bb087a247486e87f30f2a1c7432b83a10a0e0fcc21f860b0be216fc0f3841f013a0e94135884b103e17541118259047e186c0e385770af2156449f426b8c5e43743f985d10cb6138441c8867102249c4111826b11561a743a044e18c6a18bc0a784c11032412441c43a58376013c024843d0742141c1f981e7083e1384024804b20c205d40c08355036225d21d0c1bb0742414447d43a192020e941d084d111810e860dd83a51202018402f88c1036e007c0328391104211bc024804f084a012c41f81b11de224a47748e2b02de0e846eb875f0de64e6a41fc82103623bc42038cf69053101c675481d9cda06846de47bf833a35523b3c19b1cd91c560a9935122c50e961d281bb009e01241f4843f0c1e17c4baf891d12261c543f986bc8e2b09ac4854581868e426a135c8390f2a430402f804f00c609ac40885d504b21efc7b885630c350e9648081bb20a20e94205c8fb09a624621d2c049009e06ecb6f81e78b5e16d421f41bb923a079c0dd88c083cf160441483ed29f6057c0a7881d1232241c4089167115506ee48088db0c021604345804f009a007c024806507fa11141f18393107e21048fa8db11b5236145ee8da30ece1da4285840b06de0efc81a87f308de06ec983934d22120e9438a81e6908311140258841105606c47134841888a20fc1fe806100be067c4228841081a06dc76f484580be0064056484180c2017c0db8cf4907f01240258840906f01240258e631b5e067c28e48218092012c7708da5033e396a40ec829003e01941f685ed2241160640e883f0b02218441087ef0d9641344064821a69a20d22c0c83f1202207441488450b02219c41085151092018402f850b106d20862c0890100c2017c426850b104206dc779484d903a20a441f884510ce212623188c120ca20640a7833720892066832815f115516064228901107e2074414804900962064285884110ce1124027865b1092233c2c088cb22122e643f7484988c6012402585eb2c1241940af817502d2365c1a0833710112116480881d0092012c26b84451083398c6d7806100be013c424483f903a21042ee890109ae20fc030805f009e01240258845088a398c6d78849836e5d62422c8a7101a0ce4b8b86a49083236c480883f103a20a4030805f1082118c4609065029e22ac8528810907f24044148849109a22ec422806100be20fa426c27d1202207429b8829009e012c26b884d10b2142c46e90011cd619b423892c290b3198cae0484d903a240426b88291032211628584632c9d207629b8901105201244228663106623bc40e827d1092234c222884b016636c4ae0850a909320a41f6815f29f520764808845106614dc41488ef00c2017c0278049036e06c440e8d790a162f041a94847809e012c423484592022114030805f0092012c9428849129e11247338db3036e067c77a4849803a018c0ec8016908f118c2484845a50a23ba420c50b107f20644108837836e2072419c5e9274920be67184091cb120a62848829120120ae030805f036d2086024804b104120a6030805f036e236c024804b10322074410c5151b62067c732481d809e01247798d7b084e3baa40cc04f00925d9240bd6db2456179c1f4860b0a7614e465194cb070210fcb66943925d1073600896db2456087430583e91e7210ecb1c80db212e191c32784a5218e123a0dcc1b9039910ce21c84330b950afe33182be902b120496f480781b2420a400c13f28fa4e54a2247cb8ed61f2a3fec011216e44d23e6c5e710d91b4e11b8c828abb00bca72438786de0efc1c3455b878e00d406981350dad110e01780c30da910be0a3810b0cc64f241ec867d29b60ddc152440f85fa0b921d9d62f0a0d0c3e175934505cd0b0611c80a4853b032ca60429b878e0f3c7f64281806200bc66a42458baa579a121cb690da62812117c335044a09dc0e5865d0bb61f943f187dd0f4e1c7439990730a9208f4121829d053e0c3c1e5820702625e6a035cedd06c23e52034c0c7019a3342033c2d90586198ca22405d80664c2a01ec66305020b0201dc44d088e2aba01cc5770cfd00de008807b2316087434040178bc616349cb40159fae348c2038fcc802700d420383c72511004601c80110cc600ec01e80151056005c41480131082110c2ae85e3006e1ff442391a50b061d1c42287950be624e2009c039002a20ac00b882900261964af087fc802b005440b80390022473c0364015802a00dc0098333044e00443318e2d00d21eb4350863523c61d1c3ca890f120617e449c4015802a00e4403401580ba095c009833f102e00e4008801500d6019c457865923da0bbc9be827b03da08bc45985f9284e15dcad9829a845f0044177937d04f6205c01c806d869e471a033c05d0446095c009833f00220054035806700d21eb449d91cf03da225c38597b080d300443ee87e920e6)) (q (ReplayFast.packedGroup 6 0x2f723efc51d0fbe1a92770c16d1d813b7e03783048f9f09d4346845f022a1f3c39b936e9d9f09ec17d82be8ad317fc2b44ebb838e0bbc15d44b58d1a12d23e0c5f5044a097c198948d1aaa4e143e095a09d63337c2038dfc9cb333e477184071de9393e10c821f057d38fe0f386289c5b0cf49314e2b873634826fdc3770729379e26580f3021537862f286090c45377e0738ca09bb7030ca354dd7805e03348a34dd181b251ca24ec12d078611c424e45a3819e5302246d1fd0f69091619b82448763118c82784fd076212322cfc5a30b3e5a023aed4c5080e1d726dac9570166261a186c2252d4e1d1c1864bd182be2f424f4c25f04ae27a26d8c5370cc2195221aca230d761af43c784349b5f082cb884dab84f60aea6d4c147298d369610a82ba94471fd451186bc9b03160c6bfc6610d01288e6bf8a2326a535fe3fa87e709a64d9a511ca231b021fd46bf4a239b4a36043fa9109144535fe35d86bd0cda35fa6d2c7f526993606a338da51b0236a4354832d0fea44243a4933910da5e5a6d2c7f51b4936a66c087f5111636969a986bc95a728e44c2932315a53616320830a9b03133c3fa96e30fce36046d191290d761af431785990c061a7c6c24da38fea4ab26c2ca2513ee45c45064d818fea1af426787f50fce16648a993650d7535fe3018a0d22e25a7a6bcc34709dd355611285f504be597caba4d458b5e1b0a699cf3928da588a693d1e30c6a5ce243ec60510f934161998d048b0f0834aeb408d811a02b20f4c1e90b0e4712691c21d041e4712685c3691e7e1f821d8c60f2b8a0ec2682c5d10d4a1f943ee87e9218241ccadd4d0387d250e406d90ab087d340634696d0882f00bc01980350062377466b84171bb533ee1f2928a99ef12849024ceb842e0c12447c447111d339e1cf8daa99c70cb46304cdb8cc219fa66ac74721824c32668c115222641da649c0f12b05320e2a98eb698f71634a434c2785de1a1a3eccc27043a1f62033c13f00cd31aea3782990e2230ee37b80068023004461d4c678022489262cc0112a0d208e00888228f4300443d04c4980225dda5fcc0112ecd2fc600895fc97cb0044ba44bdd802257d25ecc01129b12f5e008976897a30044a1a4bc980224b221d8c01107612eee00895d4975f0044b1443af80220eba5ccc0112b992dee00895bc95a30044aad4aaf802259ca4f3c0112bf12786008955c82c300440b049538022414a4a8c0111c9d11ae008846a929f004487a494d8022551a145c0110515251e008950e928b00448c5494380222f924a0c01121e524fe0089148927b00449d0493b80224c6249cc011264924d600892149267004490b493180224862496c011242124860089136923f0044782491b802243423ecc0110fb1243e008919a8faf00443eb49098022408a483c0112221240e00890e691ef004481048ed8022427a475c011212d00b6008802c80f7004403d48e9825a2b4245ac1671169238e47188e91eea101c7b648e9881a23da471cd0b1a0e101468248d190ce2632467c9e713ba219c4f148cd880e339a463c9e104ae262a45ac16b26da0d5c9b688b501ba038406c80c100de017c03986630d265e749ce9445036a05b44638d65069d231e008936d115e18a42f3862b2dee4504349888b0cc64fd4b99802b04fe0d3c1c990a70caa4b2433e91ab08da11bca459099118e233c01a88cd079239b4021812d09361df43c086f3228e4e6c0fd8dde919f349c7f88fb51e7a36947f58237084e09244ac48cd9f8234cc6da8f43201208dc1248956918f3dc47be8de71c7e0f0c45cc0e7271d22d6331816b116a22e48a086810cfe149484148b9802205ac9b688af116a198c1a98d6510ae085c841867f21a2188c00e85e303b522d60088663116a5d9c18197a8916b4db4457858d003a006400d8061036e5ccc6b28353281a0592454c1e5115122ce11b823319f522c668f82351e3d22be304835687f702641fd48ad8cb24592454d0d321d648a2451c1f325b6084c343489f894214a244dc46908c60eea44bd2a52e71224e30681ee911f17748714297808e0a5a443c0cb2f11091e13b8246910709f4999487f8d122dea43ec68921fd1c36019870c90f3009c83448198d1a577a2e3c5c7103121d62eb90cc90e3177cb9448698a7a5d4a246c4fd0919219e2fe902690c7198c8444007824e001a42fc0e91941216606d80b8850f0a1cb0042bd8cc60af242bc66325a1213633192be9093198c9f948418cc64ff215dc663057520fe27f9754906f198c9cc46458c8a191c32482a4905b1a3498f48278bce5b0a410c66d253d20662db92808eef1a34aaf475f8c165412359c46f27511a76a2a90a08b3b198c842455984ee5aba270c5e32a490e962ea941282071704a97401380220f7410e919a800f039c0814003880e001c37280a10006003400943a186ee533214ec2db24ed0a5e06997ac84d7101c14e42458d96411c13b93f10b3a0c2211fc45f08ee4cac3b487768377012402781bb087a0e8428383f3087e182c48989010376013c024843d0742141c1f981e7052e106448e843f0b7e17c411f824522121fbc365826b003e01941ca89190cca0e9214bc049009e06ec48e843d0742141c1f9843f0b7e17c411f824522121fcc3f786cb04d61e5400f80650722230422685d30c3215dc2bc891924ba) (q (ReplayFast.packedGroup 6 0x3246654ccf99ea030c6bb40c58196034c0628cce9b9336cc0cf8e6696f304d40948dc89597012406b807a953703146d944018a8a2a6c565827915962a6c5bc90490616100494e50f5836606d403d50f38a2a3dea4afc25f04ba257a551ccf91bb22a8c71845c58b66171420f45458f5a19642a250ef84be09744ac495793d209744ab50eb86a601aa869c25521a5439e7518ef50336399a869d20f1b9b0d7c1ad8ec89b8b3e841b08ef48a97152c2f74d419a8237340cf8dc493e31854a1d89f113c902362f7808ca127013c1e9807a9c23067c70850698402416a7a0c04d1e81419e11a80a69aa301046a84ff781ce045a474c04311d13d3e739819f1b853d2e11b8c7e9e83251c01681bd21151ffe12f825d0ffd3bfe77f835f1f953cd602397aa9e670f2c9704ecd86b63b322adc6f30ab53cbe2f3914c9e5b19848334f298296531a36fc4050dbd3c3e1e394d09e070f1c1b7875c920b2414a578d2b26093ac62d885c108393a0e695811a9cf742ec3318d2a9cf3198c15586548aab15541cc4e5d9cba3d2c1008f129cbb080c1038f0e9c1b424c0334dcf9b9e383410481fb1e6538366e78f2d03fe3d3a6e7c1fd0416081c7974cf19e6a07ec7a8411f85b2047a676cced03fa33c26bdd3b5070d35c60a08bd89ac3082caf44d5b850624ca668c66d19a1355e1f295aa9a9b35c473c81a11c3d34b67068e7b033e35824bac975033a066c6a64d2b88fa52d2634cd2b18d2066c6ab4d2b9d0631a46bd400f810201fc6ad4009a36e0024007875c988f0bec93c4ae1a1065ea40db4aa3a51a027a51ec1310db51226206848893bb188413848d9ab3e1952463c8d909d6231a244c489022a29da467ce5d119e34e42028d2a918f197c46c86ab0b5e1b0c29286830cfe087c2bb814905de16c434884f920d21b1482a92852cba139cb44923503565af40da818102d60d1c182827111d652b416b8575017a46b46e788c6919f101c2048ffa918f27744638ce91ef5231e46389e9119e25f4383898c93bb28f44ee8aa32a522b8246cc65f0d22311c46c81491a5a5974355928520aa16bc2d885ed03021b0c36293771002201c0db94a10caa46b46e7898913d23a766c78e8d0342390a6e7cdcf1cbb3fd4698840d201d373e72e8407080a34e2696cd2d11b20524623865f0d2206dc9bb84ed02fe060c272818500e601c406c86ad20f2222c2d785b10b6a16dc36186c5013620046e7867f24e63c0c16894ad26860b5c0f08575116242641bd846d01ca262474e8f291bfa399c7df8c6b1e813a7678a8e5d1d6246dc226954e9cbb369c74e81a11cb93c5669a84071fed3c0ea238765069d392e1bf89469b9f017c03890751dce11e423f82d106fe251c1824ce99b1e109c7b948d9988e23646748d2d8cbe13b40c2907920b933a632f86830d564a142f69614988f197c0b68f0291b3197c46c86c50b5e311a66fccd3084e34b246cc65f0d06052c46c86ab250a41542f69179036e06041a4817d00e2078466f8ff51a623ca46fe97751f42403c14a840d12d9337e46c92850cbe1aac341814b036e01c482a834903c20364060817d0d221a042d893e7030245e466f8dcf21a63d4478a8e4b040233a2869d0d321c7080c1038f10a1a704c46748e5d19ff0f1c0014ce9a5c24e6c1e386f71ff6369c37394e099bf33a466f8d0d1a2a34ac10383c725c1236632f868302961a0493d8691036e06140c1807100be03643569079111639dc2d785b10b6a16dc2cb86c301363b9c23c847f06fe4f5c5bd81c3251d22c646c8cff116143469df8f7a9b9f351c6e781a11b950c2619c82250bbe5d1c18450cd82a644bc83992d72061430e12f895aa14b12848e9476f8ba61e543b184112d6a1862388c34f22fd074e331853927f50746331965a80ab177cba6400b800e1bdc373871103a6074402a800a800310141e380cf08aa1dbc3b687570dc60004a5150a18b8216e421f509f89de11b4abe818906ee107284bc0210171422606c9479086e55e2842c3cf08ad41de2a990a8a0d34f6ca1548b988e222e273bc14b095538268b181532b8d342e1978d0a98d30674634455f8a6e157caf5802703824d726aecd5d1cee067c704506189ba494a7fec0231ff9414e0e181f0a0932a6c08a8b789ad30434494819b033e35a2821c445133d409e68087f2952719bc335866d1525409628b8ea29e33113478c50238a2e37f2810c0db00f540267648fa30a2e3e82800c66b24d939f635a84250a1239f2175c04b009a0baa7fec02105193fc62bc8b049fdb0134109807a9fd711f41744fcd8382077a68cc2770e630cd439848b3916634624f9c5f90bee17cc4f94a19a78e40424f8ca19088e27c278cc44713392ac611c854313512a9e01d8ab1159900ee01d8aa708922a8a757ce8d1d46185c7574d199e3208d468c4d1b846a346a121ca5f1362090c56142c98cde0b227e0c5db24cd3ed62c196ce9efb15dc6134f718c021adc91491090cde2a4a2bfc543079615fa7b6d7330575205e1a38c608d37166c319869b095d07360e688172d253d7e511878f24a13d569d390a91d9d3d0e0a990e89e7f09fc0ed4f3d88c6423a79cce67171e3bd2785c0bf017a008c03881ec9e0f117cacb4f058cc60bec3404f0382d64152779c34d0d8d3bc613d82fb26825d0c9b64eeb84ee0cbc1844ee987ee) (ReplayFast.packedGroup 6 0x14942538693295e185457b8663020e0aa45828d6328a619526b1c6a908da009405f4d5d95d22b6c573886715dd2bdea5781470216008405f86a895bb0234a5781470d2636a49de9075095647645ec929b07ba30ac7578c1d02fa061c8d590950a022b7457b8b058cc60abc3404af79ef64764649867b1b892b7660e88cf0a2a2b7457b8b0503360e7c71d86171cbd353e8d58c1d983a403a615c65f0692324a60ecf810c2e406a4a5c94b1ac606740cd8d4e97bf037c4228036811b1854134808d0a42149427d86930322022461594811aba386c9f08bdf186a067460e4d5d894e149434986151aba3e7430b8e1724393e766ae86151b1a385ea2993e09b1b487c7574d5da12a30f49f04c2b83221f8604486a9985635746b5819f1c2d023630a93bd20ea09c483a808d2c624ef48ec87e109de061432f86a91cfe48448f38ef51f3a3632908c6110d2602528f3d3bd20ea0234b1887e109de197c73f818523cd36eeb8d8f848fc34ef483a808d2c621f84463865f032239fc9b987bf12ae35223f0c08d2c6246ac9de907523b258bc9e1819126e6403c34987bf27ce42547578f810c2e06746dd408da0ea4ef430a8271011a061483a87e1017a4ef48ec869321ce52049f08e1ba12a386c75747e1811a061428293bd23b212e483a832d0fc202f48f34fd18caa1a041508fd08fc31a4ca4092df27c2244442090951d5e27c401d8f67033a089c3f087472182480612e824ea3cf352430b8c2b1e9e357433e83611d21476630a85390a6e5e1cb054e7fa90205046e394a707ba582a046c61520ea4ef413885051d864564046865f1b8e39fc0c8808923b219f46b451d9a12a35747574e7fadbe1734942865f15be06441a4834701123d9c01d87bf1a3230ac28a8f19131d02362828ec322b2023433e86771b8e06440448d4918560d84b90408d9d8641d484a8eaf011a064270dc19d1b650236044850522b21a4c0ce8da10d8235746e391590c2a19840464cd9808a33646868f6f1ea23a340fe8f0e9adf403cbb889f09abb06740cd8d589a9335746b7819d033635226b7cd6f0342386a4abc6152c3a257c26889569c4f18541a391e69c27036c01b47678ece3bea6f8cec91d0a5e0c75c8eb703723762623c345188e47626bbce271aee068473f4d699b8a3dea5bdcdd906c237c22bdc57b1d1924a648f8b7b0d023fb417447678ece3aa23dfce131ad21efc49451fd8b1601ea84ad0951d8147d6753819b1cd50a9e15392a2a3db194c17451e98c2e3e3a8f3d61d1392134c4af437388464f2c1f483d90d3a0dcc21d51e5869e4784767827b03aa5122056c08b015947861a191d9869e3b3c13d9682a3a354c497a51cfaa62467a8e4c423004a0fbca7a4e4b9892130c72551c5897a13ba8e0c15f0a09466e07882ab03b61954015846ca317467c0c48eb09eab097c9f24f3f9eaa0d2a210c5b10b82108215cd0a71e7e0ae2481c6510c9e240a8c0c947214d28be517844d146d392e0ae84c11c9619528b6d16d097a4f0c0c7516da78606626a8c0431aa13b361ec958c9c4b011c0218e249c2735a47094e8b87b20ddca6d4e41805607b2707d46d12e9224e0de88929853383c61486171c82066c7454ec3a0ea4f0a6e3c1411b8d087610e9020965f51448504b039d9a3b0a56fcadf165e2b7c2238b029b8f1a4ca5b41f185c607c25bccb791b8d45961ea83b8a2c70f641c951499eca0d8476d5049843a55ba59ec5f516793a26a5394a502c9241e483843e9b1b3a248248d8ca20709744f85053ac3a1124877479b8f3618727c7ced51ec20d847c74f9d836258727c9c12f2f353e1e32d97389d43008c7504de58bd255b266cc031006a00bc66c4dd385a6440c32a4cf584220b4c8294ccf999e33d26a8c0471aa1371e6f28dc70256374a7b3c615149a1124aa44f579ece0d847c94ccf81a2333a67acccf01aa033467a4cd7806200cc0178cd69d5700947ce4e6f863e1952146c1c305ba0a32614ceab033639ba46ac8d5185226a27a4c29500150a6e1e0829a9d43009c0b2490381fe240a732c53b23d1381e6f28e069c1f3a840cd8e649ac7358c0cf8e0e9bdb39146f64ecd9eae3e1c1af8f489c0f1b6c97080e91c0d3b0e75e8ecd1d8544de30883f1888210f41f883b69c6b010c71a513583363a5a5bcc12f16f144863a684d8888701fc01786d908861b9412c809e9f9b3f340ef853d0ca93e7e01283b69c8b3e5c7228f9f079608249704f5786ba0d847ab444388861bb405a4e35808e011471a4ff19fe22c0a88bc04d041e01ea889c0d92f29350620a8e8c8eaf3b046c7819f1c8515ee760819b1c850e266d08edd033e395a001c407298a000c372857b0eae0e22696cd2d1a81444606780c31b653de601894609a6b36dca6e8d349ed716e43624a9b81a62a6a71ec3c70eb93796098812f024e387269fcde51ef23dac7a48d3f1c793cce7998f3098ff34c463f8db2996732cc04f807f1b4d2a8e6be8cf900fe2a8a810c0492041443ea5280ac9e670f3c6254d439b4e366c6e18ab11b0534fe1058f329a5b34b40ce819b1a7d34b66e381a11a8525d64ba8d2ca1ff3b047ae901386ba3d4217ac2c705e9401e8039013078a3ffa803c3cf0782401a824c1a11c79341e10a821b057133be42096c0999f333c06580d31a0d333e67780cf1d79332e0628ccf019e)))) (q (q (ReplayFast.packedGroup 6 0x64bcf8cb88033023436283170d264e74340861504d200622c5c8cf1ab9006602d808d09ea3aac253852102ca4724ad685252dd6006427d8577293a038c48d858b119e2c4c38bc991130e23444c541d383a60d2a2b0c4d709a22852200ca1b141e13544f2408b863635c202dc05b011a022c30a83dd095639dc33e949d203e05d4a368ccc82071304ab8405b81160234349861507ba12aca20867d293a39dc5bc9075277a15dc0a781030982140425e84c327be495466587170d820c7c4f892472c12108c20d85cd0bd6428c1c0920b2f22407c2b0836d05ba42a40cc8cd7065a354420096ab21c6359c6b4844908a2016a6b3cf7306c23bb2200c40113822c4e12f875693e30234045861507ba12ac081949d0cfa41d473b850124aa407c4eecd6913e209743ab47178a02157e92a83888207022c33b808d0d2618541ee84ab28824e7473b93bd0cfa5274282962f0c22040c6e7871702f2157cb75901f1999157e30886770cfa0f74349832110ae2c4c8e8855f0b2d1c5e1ee842327961c5c755869c820758bc0458677011a1a4c30a83dd095651049ce8e7720ea4ef433e949d020605e427794850d5a27749ee8b132dd633369078dcd0ead2c4e33b8693273a0c7c1a693df1607555c2364103ac5e1414308808b0cee0234349861507ba12aca20939d1cee527438b8eab02065baca66901f1606185446789e90ead2c0e46789888e2f0c5c0cc41038cee14dc2c1939d2dd6040a2bcc0cf01aa032466641038a0a3aacb0c96ef03cd022e046810302ee4ef42bc8dcf011a040c0458ec30d2618548e78717248e130458986630cf605d48678c1d1606359c6da4b13a77a5d84340939d1626053401690d709551c5e83a93bd0af2373c0818ec3011a185428287170cc6197c33d90cf02ea30749f2825f1b6b4254879880f92e6483a38bc6110d0205345ec946d087d15e60468103015b41d405641039d86023434985791b9e203c3609761277a41d438b8199097a14146dd8eab020649f433d86610cc641d49de8615087e0f5481994e304de42cc6da4dbb8d26185462c832104d249f42e591d1087e17ac5ec814d057207846dad0d1116226a46b38dba8e2f05e418b841f0846473c2f687b30696198c38b4d7185420d2a2bcd0751ae245b46b89075277a15e43608ec3011a14140cc84ef0cbe1ab48e685b5029a2f6493e843e9ae315e404683171ae2130425e8d43277a5d843498c490e2f1c5c3404d718af2023418b9075277a1b0434985050206350e331865f0695040e3408103029a2f6421f95132dd6582c9ce4c139b923bd22bccec3011a1a4c30a917f2c5e1b142608501097a130c2d785b922ca5b7cbb093bd20ea304c137837f2382250c7968b130cc619ec7c788cf0af12c4e3408655029a4f52407d62f0d8a12f49dc457993e200ec56f8f671fd215e44078b128fc3233c4588db51a8502360468d7109ea13ec29285210fc21a4c25391cf23ce02248ec867721a6324a8ecd1cf185a47628f3d4af0d5147662118195072a2c140149582a1a703c4211819505521954803c37708d9385e33d94d7054a324c2368301003e246a616c6610bd64e5c07893c90d01157e2f595bf0abd1f866b884a9094e023427385210a4a1a4c3f0948125be51f401480f71b620e548cf884118591f866b8852509f61f8470b4eff884617b4942841f07d60e5270bcd710a4214940c84dcf87da4b726b8d07527864ef430a826f1ae219f433d8e171b8935c630a9075277a09bc9e1808d1b9e51b46b885052582192490b4d71a78618441f48d709b9f41d49e1808d21a6138c0469275277a185483a826f23b24f0c1fe86930a0a58bc3088eff086e02e404a8025004600842f5846d2afe373c7cdc1472b0612ac33183dd0d01373e66791d90d26063c5bc91e10696244418981ed27be38d46988eaf200e373a77fc3e920ea4ef49e18d71887e35c43544e91a0ca108cb04846907b24b2a68aceff1f0933661b08efa84c3336413083611a2a3e6c7878e9099b3336479850d3884636a40c84c2da95e4b7c488901297a730b45e950138696064a6e7cdcf0ab93c8e90790d320253bfe79885631ee5384630b8fe89aef061c2114d678c2e3bfa6a9cd771aa606747084d539ace066c6a94937806a00cc791408d926e14940468521032652bc27d87e1032924de30a93bd20ea09c449b4e7f8d0203c41524937a0ea4f0c9de808d126e415c32f84e51cfe141490a83dd0956051c0c7937323cd485683a93c31b8924de83a93c3126e051ca5784ab07ba371249bc08d126e140483a93c3277a45b404492150cee485e73f86a8a42b41d49e1808d126e14048b68089242a19ec84a90d31b19485683a93c3277a39fc6e24c1387b20e642558661182524de83a93c309de46ac49b52119cee231c1ee8d4f89de353a8f3cb2f1b8e1aa287fc35d1f4924de60e867d1f8a37347c0492f918a234c268892e924f13444dd48c5918a24dc26a89269f3b037c8678063006d3dae01b806304dd39ce6d98ea30342399a40ec81d1d51397e1ae97309c77434c87f4e179b8e1b747b54e0581be00da6e2d0951d5e066c873857b0c2e39ca69ecd631db934c66868d3d0c2e34c26b1d2971d310a36349917f212215d418994cf05192bde6f58e050c2e37f256ec19d1b410236046818b2762023456e84f509f6) (ReplayFast.packedGroup 6 0x42a2046c0f9011a49942bcc05b295e051c00c852d09560f7450740f980321b0c2de85af083e03e214dcb05185a560c014839481f3023400c805b01f2051c1ee852d095503e604680190d8616f426485af2dbe14b46a7408d80b6059c00c86c300b652bc2dc85bd0b7e051c34984c90536484425381b51c2e023433b8fed192649c467791ed2d81023634086612c2a15e202dc0192216016c0468141003203e408e94950112185434986c30b724f8413482aba12a3abc70d8d8d0c2e1ef207cc05b030603e402d82ab011a050408e80212b310aae15580f9811a050400c86930d86047401480f901ee36c49059590855702340a0805b00324abc349910b0d86022408e949522ca16bc2de85b92dbe13249f093db0cc619ec6a7852d03022bdc802901105563e147d4835b1f8d0aae30b8f5b1e9a0a4c525408da7620064885805b011202343548a0f02ea19f4666408d80b6037430a808d0556086c137408d8c2a00640a5805b01ba06049e1816905561b0c253808d0b7e445c32582e906525b02155c05b01ba00640b4910b17164f0c2538bb105563a72407c1751c751f8606480d51b1d1c5e33e8e3a8bdf05e471d41d1819a033c7bd405b80321a4c36185bf0b72016c33181d126da5b04426827d06524e742f793d906ee1f822f7c05b0cc6006436185b90d2607449b685ef2d8216fc13e8329273a359442683010cfa16bc38b931700561f860af846c8e2f19f41ec92b12c2a0acc9cb45ef8032016c0e8936d10ae5b020e8c0190d8616e402d86631b8e1a4c2f793d903a2028e17d80a31d9d074600c86c700b60d0c1a740a383a20ddc05145ef80b600641a186c70bde0bec1a745ef80b60064331868107ba0d0c33186c30b7216bc36392af19de47848f292b128790aae80290ee80b74ec402d40a3a4164e446bf405b80321b0c155805b24824f641ec829b277213a4255814d0146203a155c0190d86016c9ec82ab277217bc27490748bdf442c05e42ab80320aac361805b05364ee40bc86a885571a4c0a0811d005203e407b89f0853716f42d7829b1e52107214dc5272771016e9d8829b0bde19f402d801905565254885817924ca333214dc2ab00321b0c02d86c70b5e5b7c14d45ef80b60064155949522164994507429b83320c5c1a5405b85360f7473b85270556006436186770aee442c0a586c7292a16f42d792af0c2a05ac0da893d0bde165ca05806300b6233c38b405b82ba057c262846900b51c5e45887168bdf1644af5801d21e90a6e00c910b055653cc36394950d8616e42d792af22ca1a4c0b5816d183a3b0c28784a70bde198433d9615053637f46d98f771f7a031c1ad8e44853734c414d900500fe43bc0008d8a8bdf34c434085ef1e5a50bc3f042aba7620aaa3dec19d1b7d0aae00c910b055619dc4688eaf212a37140ce87bd1b81234600c86c30b7a0aac32486612c2a133433b861504d215e22c5c8cf1f4237f47ff8ff502624f422bcc01922162e2c9579165242234c4757850f0a4e020460e829b20210aae00c86c30b72442c2bc82ab1b8e43542a642ab8af2006436185b9055619f46e38dc4855715e40c888d109d600640c786c30b721b1c34986811b8e236400c92af0d8616bc88586150556162a46cc8d906260d2a468c6152ec241d446893af203e00da468c019277a15e436388d10cfa42541618c2891a315e400c910b20ea1a041ee84ab0282162e05e86a88af3006436185b90b5e4abc88591650d8e1a4c30a8b8b1d86143c2538527036a371c046858b0cfa30746988eaf010217bc739829b9a6215e420480a10dd61dcc14d900508a917be33e92b12c2a52b4903458b80323b0c0da85270d8616f4264910b02964abc340893d0aee162a2a6cc691d590aae07197a1017e008caf5408d8952129c7b54019811a00640b782ab011a00640b980ef028e042c2a68da90845153627a84a7084647248e787b3109a0592155c08d003205bc04682ab0122499427d854ba0ea02e2155c019011a03bc0a3810b0cc61a4c15586110a0213ec9de907509562f641ee8b2f087e55f473f42ab855614f429c8019011a03bc0a3810b02e214dc328854b060207bc9e4867d28a254c40b98a688a97198c7b686808557023400c86930c2a350c27a82ab1c2e09a4a9042ab8032023434988d11a8613d436080ef028e042c331817119ae05cc30a86810aee0aac15d86531626152c2f7858309ea162a155c66301de0aac10c8655233655f4081854d2405350e0778f9b2382040c15248d1803202340b388d099af05cc0b8905696175cc47684a69919e27b45348b0a9627195418f961893170f64494c6f9271a10fa02dc929069d00664c5867b0cfa016c27d80190112023425484a70a4a527430a8f9d141f42547a787570c2e304a4c5c08d00b600640ba8525131619dca4e84fb011212a425386151f3a33324c5c08d00b600640ba85250c2a09a44c549f19b62482a4c8ce5f2e41262e79190948033016c046898b0a4a006433d949d0d2626444f89295069e4e7408194ac93e3016c046949d0a4a148400c898b132206648c7834e932313ec93283889317016c29085250332149404684fb24ca527418b838891a352741c44019811a527402d852509f6006493286c10711006602d85250a42066404686c5062e350c02d85210a4a066402d85250c2a)) (q (ReplayFast.packedGroup 6 0x37142408cd6965f1a4c0a08b09a7b63a0a507cc49235527c60678cfe912f17d444b442faa6210ba155c3c1055524f60678c6e925b4b6c4f848ed819a419a449c68d2c0515162eb854490f30b64706483f89a63d0a416c5e510d91f062e987c08ffb19c4ab947bd868621e231dc3330c751e8e5978d308b8b049c7fb458b87d659c22afc60b2e45157609e9178892b20fc5f8440b841a224a175c2eb0ff90dce302882c856f032c2ae42ab819e2eda0b1c32f177105860b181608517172414542a9966a111c584429b9b7a3bec0ce8ea881173ae471b819f1b0d00ee25284a3007619f433d82a92c16307415590511a9e102c045818102ea02ac48f8495288a3712045c2a9007619f415590511a9e0fa4b0584a306e6171414d959b08365dcc0f3808b1a510aae01d867d2c1619ec25282ab0d2a118cb3195c1056e06ec2c5855f0112283a2c5c4630d2a06dc0b5807109963f441fc83f717ad157e33e867b2c161a5473f819102ba283c05d94a1098b3da47088fda855700ec33e8c1d2c160aa425284a31a9e13140c0808902ea02ac6dd82ab11da1a4c23f97732b6635c49888e271a29131601d867d0552353cb05867b094a128c9dc84230b8a131436186c508f25dcca5687a305420c4c73294da898b00ec33e8dba892b1a5c661840b00f6061c0ba83012025110e8d58cc0856f19ec25296dd05aa5112154c03b0cf619f43489259181e5b7c94285b520ba0adc23190512cc61314ae084cb0376200423f816b06fe05741548bd700e224f42af42b7807619ec92c928520ba5b7c2da85af092a303c348867d09460adc0c0937302ea0aac400847908fe5dcc1bf856f03ce0a842218347176a1b1215bc03b0cfa5b7c2d78c0f0d2219ec15b8dbb068e1b0c3628479295a0d3a15bc03b2dbe16d42d782b7297a079c23f8440856f5b7c2da85af092a303c348867b056e10ec6e38440856f1254b6f8c0f0d2219ec23c847f1b7e079a154cbd71fa100ee01d817102fa0aa434a8463215e456424082b71b890aa601d8187007605f465c803b02fa05c41548579053712542518479053646ac5e68d4e853735dc2e282b705350aa601d82a9092b1a446078c2a8887142424a403b807605d4221803b030242bc2c58d430b16110c01d81810d22303c8e693731ace1aa49f38fd920a63d922c5c443215e00ec0c092592c7a4f9412f8f82888700ec0ba803b09020604051d46d0d5100ee2218463125a00ec26297552ab22f74263815f069500ee496844320a2118c05184a5094613fc23f8481007652f40b584cb1d9a162c8818e9c8b173a8c6fe80e90b1500ee0c8815f0c2a35a43de8191029e1a541968ccd015e4954bd193df04e600ec185874922ee1c243fb81a52dc606c45b14ccd8f7a19dc0c881bb0d2a038c03d8d7f20ba392c1a547bd999e1a0460e90950cc2585446787bd0a2a2baa496c44320a2118c34a84a30c2a197c4969663181e5b7c8e68ccd250a34fc0dd939d1a5e16bc2da84c508fe12041bf8cd902d636d266cd255012201c401681c327ad24b62218463099616d4b6f4443814624b48d58d2b1f4a110c0b58cd888873e047d282071c0204c469c84251d52110c0c894bd087a120c40e44439f020334807847f0902400c73680470782110c0cd8dbd297a3bea695c0a3125a46ac6b7492d8d22303cb6f865f0b5e16d44968d2b1ace10eca5e8dc788f636fe6df81909a5724b432f96df181e1a4423c847f03ce34ac6dfd39d1a5e5baa695d6df125a11fc0f38d29a97a0642496d6df0b5e24b4361834713bb0d547f3492dadbe16bc32f8c0f0d22028c24085091dce231c362831303224e74b7589dc82cb0d4c143892d1a55028e8e780a31d225824b3485ed27d605ac1a58bc106a643ac7b440a3884617148e784a524b20594240847d01460d2c18d869d8cee335a18dd1272889028e33180a3288905960b2816b24b252f440e8f551d39059621193cb0b8a4ee48e784a302ca0dcc34e847903223aac18b831b27be42546948f6882cb108c9dc819102ca198433b920b1d560c5c3628dbb8a12335a0b2d1cf094647242e28191273a059418b8d369b6b0d541c44d8d8a123f9a6c5c4a50096511423e8bd6976b11e477394ad29423ff45da4cd999b23e025e6ccc3056f19dc6c542a9a17611f433182b7055219546618bcd27c9362e9ef82a9192535fe33085910d01102e20589009acf545cb6f4d43a35658f269fc691239a5b7c2d893de9a6f01ac7b44d318b8216e42204d2f8d2e4c82694d1e91ead0dceacd93b90b660dca687d275069533be06797ae99af40449d98f82999b4a141ec8eff2c2931a67388ead03423702582cb05201a34dc2038ff8985b45247c84c29a1ba4384a344bb18a7614e42e085b92de12c4e6878409081a3e5a582cb051a5210146974b05881210347f94af7aa8a0d5a534c25d04be25724f8d3f503ea09fc15d493d863e0d4a46cc21500b523466fa8def052237723decd3f06c237b2385d3ef0c39173e2e785d51351016e15c81e080330064885805a8c2f47d477c4579a4623bf207ccefb19f21034771408d86721c2a02dc61504d2016c046818900b602340bd80890af10236046805b00321b0c2dc869302fe051c0c58173295e16fc2d792af1b8a0f7433e8677095603c464984df24e25b04677827b268211b4174802b220a) (q (ReplayFast.packedGroup 6 0x1824525c5e50c510b3605b861300765ae4a458b23157e0cb45aa81b102a60b345004613816e00ec19684970c26146c3efcb71157e30745aa4613816e13fcb1982ea8a37450423c81c3a38e0d2c420834e816f070c309924d0c26118c0e1832d092e02dc426851b16c62d84a918a570cb61a8488687dd16ba40ac8b891291639146e231884d09070cb49f584830fbe06c4536851b1496266456d904d09ae4aea28dc1b12252146c3f78a3f2cde2622536c1b1164a2bcc894844520b11f7e5ba8af514da2c9a05bc613016e1e5e5b18ab916c21f7c3cb8b1c8fbf548c3009381134d02de30987970c2606c405b81c30c263b740c2816b15ca53ea1f6c3ed164e1e5eb79848287db06c45ba8ac308c60cb428d8af50bce4fa41f6814f20e61f4c4d8451b8bba135c22287de87db0fb424b87970a36133cb209064966b40acb51912915652b962da85bd0c51184e0e18613166a0d1c24b8ae5169e06c45d48bb7a69a27ea5d4cb4f16ae1fbc3fa86cb0d9e2edc28d4ae597522d8460a8b1d22e248ac5ae8ae515d530565b0832d091a44a43f783430d964f948268a569753125c51186cf23e6134c60a9129135e1fcc860936b14052cd624b8b6316b22cd426991f313622c263cc86cb0f8d184e0e1832d0c262c242f291f917522ae45a78c2d16b92ea62f291f928ce133c24b8ba912562d4a5d4c5e523f2519c267832d092e48b4486c90d25852c265848ab9245a2d3a584c4a50946125c5848ab711f606c4b5187970a36133c8d5922b18462c6a584d22d15822ea45844c2d8bf64002611c4250bce0e34b4c86270c0e56441aa80bf216a39f2309c1c309460cb424b8ac316c62d6460e861316e930762698c230c6a4af260ad1ab09a648ac592469b8d4a1a6c3514bf18cb6295a5dbc34327ca413452a4ba989a612325bcc66f28292cd61a38b74965f16349034613a8ce0d24276861304852c2655b8aad22e248ac55e8aa515cb437c884438d8bce16345fc80ab071924363358abc90a3179c428483fa7b218a240cc8ad0bae20643f24519860201ea246d0f920c61a8a20bc2f10919070e01d8497082e070c1a38343121a120c5b88b5f15e2296c591865b0a31070e20b803b065a20fc34883490cbe2b9423184e520a2570435592850b5e16d4b0a8fcd03760bac265848108fe053c0ba816b02b205741bf802d17ae070c1a98a8b0aea2dac05f8b0922121fbc82392e3154e5dd44c24b09944e38e2572c03b065a58fc5b9483f865a20fc2418b7116be2bc45918a6d8bba135c22281b10fbd24ae33592c2882f00ec24b9275082e4fac486cb7116e62d7c5aa81b109a6146c3678a22882f49d401d832d12565bcc9f4814f02d6243420b8b72921b2ea45cd8ad7167e06c48948edd0fde0d4c8238bc1121a29b2495d275007620fe5b88b7316be2afc41f8b548d831fbc21a4613a33a19842f182a728ea35fa2ddc5d71351165e2ed8d18845f1f94117973a8b1718042f0822527ee49248bb8637245d120e5f89050854f005c3308557054e4aca219c58d2a222fe220bd045157d104e10a82a687df56640c8438d871a107a1f5c0491c2500ee9d8803a85531204354426184c20aa42248ae4871b0facadc42eb88c65962146d0192022145477e42818ba244c20dccef91cd6067c6dc406bae3a13ba01dc06b2c1600ec0bc8615007601aca2083dd2f463fb429b85b91a2219f40c5818d1902317c6288c2517ee5e9c0dc406b807606140354261889a0aa2109d2bb0d49074e6d08e5703423a62049cbb70d5101ae01d8179166a19dc035803b090211f4049867d094a074c2778691161230b20e9c04b0d2a5704557944480d7024c59a867d21ce15ec03581d3068e440ca45835483a72cd433e803b012615e42bd806b0cee13bcae084ff062602de1a98bc10695024e0498b350cee0f7401d861509da02dc2cb82130902331c23e84a50636074ca2242138076062c59a867d16f202dc0c68ccf09c605e404983fd0c2a439c2bc857b08fe084c1408ec919f23a147768e25040e53041e091b084270f742bc847f08f2165c33b867d1ac624ac773826104261422130d1070c1e0b7494842138c1a478414640b7966a00ec05b84810cee11f410984ed094a331c584831b288a4e9c1a540b7807605e43548b350426086401d818d02f2062c049867d1ad215e423f8df1099e086420b821300e202dca668025017102de71a8b7904c1024e01d84e302f206340c585eb166a160c2c886770cfa12941ee8615016e0e34025847d0902120c03d858b01c60fbc663847d094a2c24a228d8b10d2024c30982ea87df1204597438d87fa19f41f7838d0d510fbe5bc82811dea3b046ec8ec919f23a1471885a3040e010c3728f0f0dea3b8ca418c82871b17ac1c6841d07de02fa1c6c4131ac615e495a85090d261b048e840b7807606342f58b350b2214fc33b84a507ba0fa420e8553071a10cc0258481090601ec21d843d016e16ec6c54433807605e40c6818b166a19f435484331bb23b2467c8eb72f063d247184433966a522c01d81790cee12941ee804900f602dc6b1857908f224ac024843317ae0c541ac4b2f965e1b1a5dbc481198e2eda59ac03b030a2cd25f8cc1509dd2cd601d817916692abeb368aae97bb303c507ca0f19812f3692a8bb9add23bf25dbcb091fcd2ed62319064966b) (ReplayFast.packedGroup 6 0x12c09f891f02411b4e7568f831a76380c7e48fa710be4cdc3694ba99b3e3a5c0d08e54973f49f421e4b9d9fb614447f248b391663dd25becb7d226a38525cdc6790ca90b7e07b82df02452e56b2a8f68971b3f241af8f8296fb066c72a4b41833a066c6a5494f929e429a59ac98f1e3226fa599c6870d061984a044a65a9de068a50dc12d02723872493c03500663ad23d2c1350252391a119c2331e36346c7ac47618ec2249c9b843b581ce5b1a130c2610769144e5328a1b0a22144c76a4083810a020c3d24b178cc64fea119c2331a1208e47864233846e08cc67e4b09825638a2549ca930d75296632c865b14b122a659288a9140516ee2ef85ba94cb286c7ea85151dad22a65a58a8d11522db250dcfdd1fae145c76c4039a0ae00e23eac5f50fa9278e76d8fdf0a263f8a4b9c353128309ec17d96832681131e26584c707e6142a498c5d10bea4e02486c2611739241636a883f867e0ccc4bf46d5935e0cc456046138c26406201cc03917921b523cbc5df27011b562b08ab90ac21e5c5b08b63208a053c0ca8193295e1b523cbc56126ad146618185188ac31584bbc475d8c9219fa381cbf90cfd1b561aa8e0e8aff08142bf46178e061b522b0d76f1dee144477a403980721582241c60324bd00e624187970eba185c5be8b9f173617d487287f30f2a2e7c4e0897321da198c01c475d8eba1e5e19f93e48ebb185c8d58b7d173e19b45c6845f23f625cc4e0875d16660f9cb3587f30fde43dc25b814f032a064c054810702120e3450d89532e1e2e523aecb7d0cda182c1f48f2f0eba286a3afc33f13491d7635d86030d7e1fcc0f190c10d9a45cc85590d88c2f141c309cefd0a26405a2dec78f096d10ce2c98432871b164c1c645618a0e406228dc3531fcd120e2838fc887db2dc426b8af085bb182c16e922a876b2c5c2228b40846b0a5411a896c8633328c206840517850be62b089e309a627aa0e1ced91ca6066c74a416587ba18aa05bc3d9084501ae2f3883e801f01ac0078c0f001e02dc024804b030a05e45e940b780d6003c607806b001e16e432786510c9a16c432384cf031606140bc84ed031a070c0b284a50946522c05b914082cb133c0c5818500d605e4276818d0386003c327864d0c8e0d1c32884a509460be41f58931090205947f342f98b7216c431282eb8cfa32e20e1c03b16be003c327806b0a6e193432383491f9a0d1c6518035094651542dc85390a7600ec24b81c30232522c3618269076a12046678c03197219f446a81ad98a2332410281ad0afd070e48689ad14b62d94aa08d18816f12044988319043a18a2035c0b70946003c2e084a500d65984175848105f2070a18cd0d50c4d0be62dc85b10c8e06140bc8bd3054f0fac31440b780762d7c05b849700d629941a1848280d7003c251806b28aa17042d8971d088501ae00784a328aa17042d8806a816f00ec5af800f0b8202dc01d8497054e13fc17542a7823214e45b591090fea1b3c17c81c38376312205bc03b07da2d7a007c1c3001e4934309400f894602dc00781c30c26598418c8695065a4fac153851b08fe34845b18b6116b65a445ae451b83865d540e186132cc20c640af84630d2a250417593df06e316d42de8622854f005c10a82a68633003c3cb81c383860d1c0e1800f016e09543098b4f2a46269c18c8b632dee522c5ad89fd163a14cc111837286332d84a918b4f065a305458e917116ba4434884865721be0c6457542ddaa0610fa154c1cb26f5070e1b884810c26070ca338179016e1294251865f07d60b720e1c61306e211e40e1800f0551104e8bb94fc86e3003c309914105530cb45a78b63245a2ae20f5c049009e10f2049c1eb0059003e0498347001d024e007809305510b7661886a88553184c00780b718620b748e3914129160c5c86a82a886331a5ca86975f063224ca16ec00f016e184c209851b235635e416e828318621a5c30b837109025dcc173461785061a5c18b861709025dcc17497190f7d185e77c8ea70c2e067448295b51b71146e34b969308f2146a209c0b7186246fa1b8c1b11df10b76007861305ba104c23c83710a371a5ca8696db06324f7a209c61305ba003c05b86970ebe0dc66bc91ab06ae3f9216ec3571b19024e231884d092e2994241400f816e1294049861322f2146c34991410cbe3b9c304962729164354240847f1aa211e4209801728ce133c2f286090d26197cb0c8c2b238e43541a78c471da652b416e826724ea063406096151612354c696894b03620f1c7038ced001e1d74203837115d2382451f4b09954a2ab43efc4451aa5146e049851b0c2709a405b43ed80760cb424b87de8127184c1f6946702f202dc0c284a50946197c1f5809294db182cbae4a4b87ca40da1f6c0b707da30c412a832d0696292c5e0835303620da476d87510e9e13f4365902b20962cd2525c255065a125c52582cd156e25fc2698b0923e5292e1968b57245a2b021f6c61307da0cb424b8b75158630745ac4613816e095401d832d0c25219643297248c272dcc55f82cd83625a8c89940b7816e1a4c3098a6d0599184e05b82cd0c12292c05b851b059b0b3401d8b5e859b0b341a382cd016e1a4c3098a6da38e4504189847927be18aa309c2cd016e00ec196849714ca2dc45aa84d323e61e6487b86cb0d350b3605b8613059a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fcc2bf8cbe85d7129c254864717bd08660c3842081ff05c453540d78b6216e407f8627031a328c1c0919f01ae5b7cb058cc107da2d7a07fc0d70312003c2dc85b107ba18a4a2084aa81af191c06b80ff0d02061ca2f81ac83930c6457840ff85d6062206bc18d0312003c2dc864703921a0459d80d7246a1b1436e80ff1bba064206bc1c90c8e1a0459d80d701ff05d40d640d7831a06242dc85b10c520724b0589131892191c340852d094e003c0c8864f0ca214343d180d70e422f0c07f41c98b7216c43148189094e514a0c6c18b0319003e250800e831b06343238681031208640bc81c8843316e429b85b10a725e4c10c86292f0d07260c68189039214e429d879f001e5bbc2adc26b0a87328c61e8cb518a22fdc6128c810406156ca4141c9997206360bc818c835b328c1c0853713d906360c4867d1676328c1c085c10b6214e429d879f001e5bbc588818d2e3a06b464c8c5d194600d461e8cb517ee30945e5812f1e1d06b658881890cfa16e42d88623194600d41c08537175a582c46a81ad19460e0464f8537137e2c1c5c98c1715b2150c0e48f9317e91e7e662818884d7326462b4189af1e2ecca2f8145110a328c1c085b10a7214f429d818902e203bcad8828f05f6510c135919f28961ac40b78901189200b48d5807d195e31345e38c8b18b6101c160426b976605cc0c4cbb3110a328c1c085c10a6e16c429c8189083a09aca259159032a0abc85d8c0923560c64a33879e84d70624a268c0f0c8e2ecca2f867f043e14e429e826a981f062c5d941899766221465183810b6206248cf91592dbe110a603cc7306be323a5d9c88519460e045e28bb3233e512c6038c0f19560c645754c0f9946240462485b102ea327435880e52356378c65b4c07976645646518381233e22146a58c0f23552ecea268bb302ee30e25fec48b02410b0e2e1865106860b0c1954bd599460e042d8853d1bd92eb6a318bac976714dc323867f289a170c32885b10a7a2ecc1948c5925fe5ccc65d4bb3a89a3102155cca3070230d45d980f918660aac5ea4bfb99460e044e68c87177a2f6c1558c84910b191c341888517f605cc2984bfb995237bc442945f0a1e14e429e86470cfe087c135cc2f05f6510c9828c0717fa306c62f80530c8e19fc5e28ca3006a14e429d914704d61e0423794cb17f60d7c5e98d7318e52fee61b8bfb093a30ca617c6470cfe051485d810b004237c260dcc2f1836066c5ff4df1843e16e42d88bd31ae618a4bd180b89bdf22146518381231605bc6f782fb020e1c849828bd29bdf42ec9b98bd298bf31440fc8c5e910b143c4428c3880132f146518c89190e2ef40048bee9bdb085c98b4de3a36e2fca65dc651195b422c36acb150da9221629881770a1e328c4428cba98b3328c6448bef28ba306a135cbc5194600d41354c07980e378a60fcc59069509aeaf1826b186d2f1665183c7079232b2135cca3006a1b5caf186e3195a307c1358bc49957328c65b8caf17e600245e34ca98a62062c298850f1883063461ccca319760f246518cbb196a2fdc0048bca90cf2d5c5928b6d10ce2d2a608ccbb196a31cc5fb813301aa31047bc48b9a5060ef465d8cab17ee22e46084c2184325e1a604cc391842066c6044a098d7a180c35d866d221228225f1cca917c5378e61b812d17f52ff6022804317f937760448bd2988308040fd8c4093db27b4bd389a89b9b2b94b544dc98c16540c3144dc7890e213249bcfdb0a2e3f82493c035006624dc49385171e49371630f97069aa7468c6a94cf1a73e18aa637cc6f19e12ed62848bb50a15354e28391150a150bb617682e69807300c752494b8f7e252c2028d529b7f187c31080969b773f147e185111f7d357e705819f1abd1ba6a6786e8973b436c92e81d900560e42584cb9d1fc1286e20382348f4b286c3d28b091d8900ee01d80189b73182430585089b6b0474090802701ee507a6cfc1ff1e69363625093469b17197c97f800f0d0535fe8b78f689aef45742484d718b6e476a6b7c60b2a2e18a26b4cde31e8e0a547844d6787860f247f74d63891e353c329893a9aa3080410381fb1e0124e609c81311be5124e249804f1271353e324848e9a97328c5f98c2128ba32da69fc0e7235107d60fa81f3004601c405d4a1b826e286a486c5831e5916262c491fc84c309844864a4d9a7e29326a1c9df1402111c4f74d3f8a1e3d9c99d4d3180e23b7a697d02d229d34b622690708f3711343cd851c8827104c8f14d2b8cc2163c93f49e993d2264a1d6c257136909b613686228127129c4a2408fabee023c1d680929a5317fc9804d1b84d23da268cc5e7083d34563e38dd51311344683791288c1f501404e83e1083d15beb6b960e8a33198c28c43a98c1e0ea42c4856e9a13089c90045198a321a0a67fc91b0cfd20662998818896b117c1f284b499fb41bc8844cf98cb63372176d58105d933b63d686a10bbe26a266cc661280515fe097857e99af00aca584ccd8cc61a02663c6490d01330ebab96a896fb2df476d4c83a2824f02396c72d0bca09a242fc031259a217a637c1fd040e3cc2623c0c5018635f2616c207018e28f2615cca307023ac2081c22b013503f607e81029847081c1048f8a983b085c0ec4c1590ae3aac8c04c03a04a3a1250cca191df906fe0df9536810f02040438cd29787) (ReplayFast.packedGroup 6 0x246e448b98012371a442c0091b8921e60048dbe90e700246a946e980121ba2435c00923d51cb6004872c90a700245cd484d801252d2420c0091cf10b7600482dc904b002458b431b80120c6a411c009296d200e0048e7e9003002473d47cf801221e23d1c0091e79019e00480668f430024649479f801220023b0c00927291cc6004908e8e4300245e046ad80125dca32ac00917ad194600495c08c9f0024a2240978012025a326c0092a05191e004909c8c5f0024a8645cb801221322e1c00929511706004949e8b7300249ce42b380120aca2d8c00929590a9600482a48b4f0024a6b45a1801253aa2cfc00927b515fe00488408ab700249f0454380124f9a29ec00927bd14ee0049126812b002404a40f1801203c229cc009216d14de0049098895f002477344898012172a221c0090ca90b262b381e50aee309c164442196a25a445a94413904a297a200ccfd24750fb62db85bf0c4502ee0918121004201bc05d43eb80121a4c7374339a2123dc4590431996d226c4b878a0485f317d49528e2085eb192c341409b878e026a175c4d11a590b0e3018412855b143c3b042ab8ca62aba153cd8d1b15027604e8c4684930ccc82240a9825602a211ac3311aa908663248e8a8393135486f90dd0c5e0f9431c9645095d000e1e38002835b176c398418d81e6427a07fc0ff0b4d06260188f0e823319d43e740ff8b42167a06bc2f9080102a60fe82f48137101c06794c52342116a029caed2d222bba01fc0ed29d10046462892f235e135c461400980a6026c6518381233e0024024803f0f46013c0088525197a32c45f184051175026e008800902fe133c2e186510a6e16c432380d70d5a05b419488ab01362fb48538e8117d621dc4298881100609e432c8339179d026e06b80110306026c01fc03f19460e048cf80090096013ca2d88f5194e23042028cb4807f00fc029c0091056004201fc0110012516c027804b0a46303447a40098012014c624803f19460e048cf85b10d62110a004c053007e16c43588823002200240a586510c8e129c0da80370152072415d8118815316e40088009094e06d429286c3007e208c48f8353192d014e01f8823002200240a5852722f200440bf8183013614f42d885370ca2429c0ef80530c8e1ab436a409b8cfa2f54155400980125e3a029c651214e30ac651838118c62fbc6228bbd139a08d463c400999460e0404d919f007e16c43588a0f0c8e19fc00887a10b26087c9bc80110136312401f88230a1e191c33f87a12506087c2bb8ca30702467c2d886b1178a193c29b85390a7a02a40ed800900a64d0c982849101fe48d466083191ab903fe6518353192a2efc2448c0080a7328c01a86d521763d746448c8517fe3114029820111d100263288cad001102a6008803f1046026c323867f0f42164c941821f0b621ac429b853d03b605ec6518381233e19340a4864f0ca2191c2ce908d26e61b546e990a1190e318c62a8bdb0492350a04dc6470cfe00443d080732106191c33f821f007e16c435680110ca214dc29e850f02fe208c0c1800903b632b201fc647007e1a0401f80110b7216c459d8623030206b410d9378807f00fc007801119460e0432885390aee19f41ee80130392035c8cf817d0302312415f80a91cee0c642928bb11ab900fe3238683002205f401f80110c8e03840a487032a664ddc2878c38807f4824008817d013600fc328978d057d035e0c28010813700fc2bb801128b206140be8ca30702467c29b809b01520c645768a3f1312477c4ef40a999460e048cf8c6d18fa31346578bc714362fca04dc181002100fe5e280110a7214f43d09283162200fc14782af26860ab4a218c10807f087c00887a10b6205ac0be81852dbe0d2c16188b88023026c07f85370a7a086432880112a6e0aea008c0110312006cac180ff26fe08640c4801100921e8c04d8ca307022fac43080a910e6035c42e919f19460e042e085b1083a00fc0c640d7888a32d2054c011031201243d188610a7221ec02784a122be21aa008c0ff0432026c17580a90022328c1c0919f0b62191c3568a0e81531944bc982ba802303fc32382190d025e7c04d85b10d5a062465183810b82035ca1c841d00224f8c0a080a902ee240a06bc0ff26fe0bac3238219013616c435681890a7214f429d80d7094a051c27796ef1286156a06bc0ff05d6191c10c868103120f74bcf809b0b621ab42dc82a71c0a035c0b990bb17a50bae07f864704321a040c483dd2f3e026c2d886ad0b72194429c853b0a1e128425496ef054e5e4c70282bb17f6208c36a42ab994614dc6478cc917962ac4628426b81be443a10cc0ff031219f42d885b90c4609a20e4c5b90a6e16c429c86470c523084340418d82ee150a08cc6d5191d03fe04d8c071879035e29e853b09de250c0c7409b99460e040c681190432026c0c685b12dbe046407f8cc0813704640c48171028e191c06b84a707d6170c17585c10136319c5e94119831a06248e7818d0312003c08c976117b904662dc85b10232188c0c480d705d606340c885b12dbe19f4bc98651057e307c66083191181046606b979f05de14dc0c484a70a724664175818d0952191c1f5850f0a76003cb77826b2f260954196852d05561e8c66581c91226006459e95db02310726624850d003207246518035189a)) (q (ReplayFast.packedGroup 6 0x532430a850f0a42128425384a9204209aca8b94b10052047424187c51b3234747de8fb7013701fc04d448382f21532140c0250b0a0aa478282810d0e4cbc58a869906963eca140c4df004a1614154862b10da181c8cb8f0503d2451469086990a42128425384a9204209aca8b8281296200a40858eab031d0aa601286cd1a4216141808521094221b43158d232e3207b4a8b8cd6850346740c5834b04f60bec7828825057e187c310920d037e1222012c025050214848a084a9094e12848ce84e909be120c14182a90b161a9c7e487c5867a0cfc4b746a78cc6208c4a0458b8b761a64267832d0686296435387dd205628244e58b58890745048ce869906aa100458a834b1f910fc630583f08803198c4118eee8633062c79f42a98aae4ac46d840258502148425484a709420c6427484df09060aa430583f101b6087405c8371004a5bbcb8942a9a2820d5c96f858b02f20a241548017232e4cf48a142a9899e0aa4200458ba28243541ab897489070a04315867d0a4246ea18cc2810a42450428d4281899e0c049a184e909be481452c82812d661fb447a8b150632162c3e243199032120a140c3010a5e137c27591fb09d2133c9a1920514b221fc1408af514be17741f2833d24c61a9c5a687e509ee0c64593428189d2133c52c85bb207a1a7c87d82810fba13dc8159109164121fe5ac8b5315d229542fd866b0c5b177431647eba60a508c85343018592091c29787eb0cc623d4b59869309be471cb7b868306021e7c1a7834304fa172c3de956308da00ac0ed8d6502e61aa23f5c7eb048e0b2443f85850d0e1ea4315487fadee5acc26f84eb17422d5c5468b4b14ba223c5b34819a4c633740a98ab48fd7091c16496b309be13a426792352dee29643f5881914ee2a0c7168a2a9033133c3f58a5910fe2b9c51f881915d921fe26787eb14b221fc9228a5290ff177426787eb07ca2964344833d24c61a9c4fc8b19168e1f94b8789a28fd72d0c52a8b51150a0cf499487eb11590b2627582c916ea0b2426f84e909d6133c5ab8af3151a0f94337890310fe4cb40a7972690ff0b2427584df16ae133c2748af307ca2a341238a5d16ae21fc5928c7b214a2d9c5a588a38a66223e32e811890ff2d5c3378601260e2de43f987f10fde11749ac87690e7243dc5a5936f261212ca40cc5330231162e2ee85d715f9120e55289df15da206456d442199ee31ec28642c9859214ba154c2a90b16120a154c2a915e910065ac89a5067e1082164c2c9048e137c2008357114621fa3d4d1a70f5121fe54289fb25da2d4a154c5dd151e2da44d88659067e1a9c66e87e3029e1ccc99682a914bd162e86f8a928593091c1648401a4de161436686630c561a1c8d394ba8593137c27591fb09d2133c20082c915ea162c4ef42c987ca177443f82c921fa27ba164c2c9166226aa43fc87f1409100612384df09d647ec2748c7b09ee100457a848393120cfc0294401880217741f2887f09060a0243fca8f16de44044d8458b94ee2bbc56d90bf13110b2630183e50a6a44243f987f10fde45d439c90f710fe48e44bd86410591100650289ff080227e219ac3350b15104e11085bf0b92446412742f9a55a2d0a140cae713462cc44fc42478826091c27584df16ad091e209828105f2223c27484df15fe17742679315158e284c123934314c5223e98a84df099e2adc68289fa8f8b2adc4fd824714a90be620982f909be2d5217cc281082613a417c84df246a133c5748a8516862c6c08a89fb088e1744447960f28021f12209c281082627b24f9caab15c6565c4f549ed89d62dc427484eb099e48d417c8b252d4a2d2cb6c878d0ed24b94501473d8d9205e49af46198686215a209c28105f2104c27492e70c324c5491a873c939b0ccc19e8a388e7b2afc5919597140118665458b4915e248ec08a878b28024912209c4e9099e104c98a82f9246a18645528d0513bd186639e861888270be4209473d8ba248ec922878d0cae18d43ca867f0e7a15dcadb8aac882748d42e8841315ce29dc56d845f022a5b64602942888272734abd8619248a104c32c85f7163d27364f984130c332c644fc844722721f2c97244138ba248ec922878d0cae1e5433f8577153a350c30c42f989f214ba140c4eb09be0a045ab828109be2d5417c828109be133c20996e28e2b2a1488d84138fde1b2c3e389a485f3137c5ac828189d213ac26782f908260a0457983e50e290a064e6828115e127364e689ec8e2b1c5456049039582240c5464281954a054c14049cd8bba0f940e48abf02a641fc19b9343139927b61f281c915162afc481c1532605104e2748af509d62dd417c84cf0bba306456142f989d213ac267841312062bcc5788989067e0be2481c4e909d6286c2678b710ba617d41f2890313da280c35e825d0fe61e5430e91d32d49286e9a990df0d79283e49a85ca882713ac5ba8b73082628149a18a5f08523df4a96441396e613ac2748af516ea2a3c2678a0f14be104c19e93ad0fc61f7467c819b0e7244bc9b786392471283e1f284cf265a053c259878f0fce5e024f6cb4b03922d224e6ca5b039229724e5cb7515ea297c5a689b10cb60d0493149b992be26e2497c5d30bc2272a48fc25d2185240e9a9928a91eb13ec29748e9844e3c9c31f8d0091ab198c34182a10ca123160a9907e8013) (q (ReplayFast.packedGroup 6 0x12c452b866308a22d1400c8675022a1a0c17782cb0e6e11ee82391a5134d114615b8a8704f212dc23d830b0e921e3c24a86930962295c331948b08a21a0c46a8b1d05422d3c22183e72e5d12de19889a6892b092c5af803b08a111ee2588a57029e054c24a8b4e88a30adc543827904962d7c2588a57060e522cb608b1d09fe2d3c0a9841307ce0c2c3ee87490f1e5cb425b84cf0c66199cb9c8b60856f11445b1824b16be23fcb71847b0fe61fbc3fb871d0f2a411c3aa89a70f820ada23dc24b16be5b8c3f9879521da269a228c24b16be12c452b857f08a24d0c23c801888a3092c5af84b114ae11445b082fb26861b0c00c85af054d11464fe824b16be09742fc84b114ae15fc13d95230666584c30d857705f657c400c803b08f611f49a082e92c2e161a125c5ad066618745b182df0c12548c1259627169e1144350424b849612c452b8741150e1e8e782936d2686164c9f64741968a16b4199824b0962295c16281150e2a3942125c5ad0c3a2d8c16f824b150e57844d3424b8b5a18745b1824b05bf1964b7b8b5a857f051c2c38ece849727f419685ad2a461a843f287dd0fd21c7486090730eaa269c12b915106ca0bbc2588a5704f618745b1832d0d2616b43319523134e089411e87d305be071c5a782bf0f460424411819d05d2078c12589fc8c3b16b419995232e9627f22d6c4b114ae5cdc5b044b1934e16b45af832f051e0c1c12f861d16c612c41a582691eb9187611285ad16be0cbca9185f50f821d04575927516c116b634795230c3a12c42f28b63134e4fdc11291772dbe20b45ae85350bf649d427285ad15d60f945a7461d96c2548c9f887dd04ee0cbc83991e313f912c619782770c3a1d243c787d1163a522cb188b45169e117c0a984b709620f94267925915d51f4630e87470d1e548c93a8aeb07c61f445af882d16ba570c11389fc8fa318743a390c113fa02cc684461da7ee269a2a0d52709c62ed2228c7dd0666104e83981531b0a433216fc33322c209cea9186a08227097c4c440ff90b60d1c63080fe811f57dc027808e81ff03fc43f861510b60d1c35a965713ca141c12e81131486263c134833b1eb5044e07f885b022629e44f282830cbe2b9c33683470d220af417d882305d2078c35f898e822703fc573887f10b60d1c16f811308ba117c20982732aa2202c5d7898c882709f4b288ae885bf0b141a386b50b02133c27584e505be2becaa887d52e1a290a089c2c501fe2b9c336887f21ba1fc43f9879510b60d1c08982730f7a0b7c876857704fa0d1c63096571fe2172c236802b06f65cd42b942df98c2263a089c275022509ce6308a4282271a2c8629551135103fe07f8ae710fe19b486e87f1111e104c28786b510b6595c28385e90b9a16dc22f87f70eaa1fd438487f30f2a17d430a8347036209cc0a781a503460104089826912ae3afc30e8c2906d6059c2288453041628f46f442738e722b9c336868b27a649c4193832903be09cc14182df115a4ca408a896d148a302c71990ed0a821f42456ca29218a29ea07fcae710fe19b486e87f1111e104c42d85e90b6e117c39c83470faa053c938832904e60a0c07f88ad1452197453d48ada65228fa209c88f10b6595c573850f0cda21fc86e87f321820d1c35a962b099e1f54b73814f0a0e1ad456d89df04ba104c44ccaf7064d223e42d965715d121fe42d8347111d216e552887f10b60d24447c88b15e121fe5528ae70cda43743f987ef0fee1c743ca90470eaa21fc45f82b7131121fe573866d21ba1fcc3ca90ed1311216e573866d10fe223c52390dd0fe61e5442d90ed12d9216e43f8ae7111e291c33690dd0fee1d543f790470fe61e5438e885b12da0ade2fa85d50662089411a825f258a0e941b2861d06d2080c1e78135056d223e43f946711161394196922d148121fe573832f0cda22644ef486d850620662ab8db1240a0ddcad647eb848e14aa38ac12301ee1faa122c3372d4609143ee87ef20951a2619886888e0f5b8c81686888353411c3658d2681a30f9c30280b326b6089c0a991d70e0e1d1c3a4903f01a243043b4870908c2094cb4b92e5035207ec1e0812923511a768848b6a8d1306c4ad4461f8fd21d543f2871d047a3aec1b245c78cda4b0a2c5d1032c6e27a4222899f04ae27d22bcc5df0d41120e3f080cf088351b4686440b867e45ac12f9124880316dc274959b229a02ac2b685c686330f741b894aa83d3182c22041c9839207a412384a90942148427484df063210042058efd04d22e32205c69702f209a420544019de6120a18cc1c903d2091c29084a109520c6434c89dd00320d2c200440b8af21a744114401939a3f2218cc6990632062ca5793411dde1004349835486333c1417d827b1d9e4db472784010d260d5477783191b0236d2200c2fb04f6198c200882306aa0ba420586c2855319dc90d41c989be07a412384a10b1600642908497099e4b7c15484e9039244fc5a641c98e2a187c0e48ae6855313a454785f50551187e2fa92b90c6633422c5c1e9048e137c250852125be2a2c2748483246a4abc344913f16ee2be45058b8525ee177488089b489072d545b98a1b15e10aa653b8a8524be2a0a140c5dd0bae2c320f4c0250b0a0aa443685b705020a0c0f48687265e4c4a0f4c2a9004a1614436862b0c0e3c140f491451a42) (ReplayFast.packedGroup 6 0x8407680f51bd63a34018819d1b1e3da439d8765084a10dc7bd8f730a2e1d0436e877702420b8c1258c6f0a62091c30a84588eef01bc05c47419efe0f340768deb01ca1d023b2c0f51d1a06746c78021017d1d0623787da8e6f137c29841df8c8a31dc0a087371f063da47a8949d29022054a3e8e8d004e008407b80ed05c620940ce8deb18de363c05f803118ee10dc7bd8f73052e1bdca418f111b62077a39dc0d31ef51cde7b486dd09023e0a322cc77026e04d4094812f1efe3d447218deb260a03b4a5782d50c8a11f4221473580c201d403b90f48e37049c07392e1020207dc37d90930f0a46d47b74667a22231fc8888cb28c3b144480b461ba04637fa2d6c1ab132116760f2825704461cea23dc5e3002e198400d919d165e206476992a288671efc18b8d9686e75e14315402589420094343862b2f0a1284012853106e6072498784f1214a024c67b8b5716ce2c9429985d9135e1ddc5014373894214ba049c093004a1284987801b0a620724579409389420094343978501250b2651f833d00a5024e3158025900a12842ca80930b2643d4b59837305924d0c2c280250aee33dc5ba8b6d22121fcc52e8b670f4e4c8c4d743738b2a024c2c990f5094214c21b5cb7522122db2049c01b0942211c1b996b3123a012c027849108ba13dc2c280930a62133c1b588bb11965df4461436b8942024c29884cf2d66211c48e804b009e124422e858511f648e43c787f5064f4424485409380365acc67b84a1108e0dcc48e804b009e12443298d7705de13dc0d5852328ce24640498603009a012435e87f70eaa0dac1b3825522de0cb419e8d7106ae0d541949343029e217443792d310ed024e41a884b109e20f487e883080370c9c00d80930b2616542c685ad0866498487a81b3009600740278d7709225ccca2386530b3910ce27485ad08f60c9c04985930b2a179c298852901ba43d40d9975f0a1a10cc26d45ad864e024c2f384a90b5a136c05584328b5b0c9c04985950b5a02ac48d45ad88f60c9c04985950b2612a456584a12ebe143446d804f200911ee19380930b2a182430e96d4881f012c354401b80360c9e049858d09d2209a00dc0930b1a179c273919d064e103c025801f0036013427492612d3619f433b920b05d21064141827b0f420d2c23d440f864e024c2ca80ab09d22482193c0930b26165487a84e90126018419396d501ba10ccac8432781ba024c2ca8266812718ac1b884e91a32199c1b884e91a3218ac30d83270302037c2f386230b7e5c7c049864b04ce05a4b1d97bb081d0c9e30d862b06e213a468c85e70c465c7c273871b030216fc2d681690a4a0d5c19386d51f611c7e06f94188e3718ac1b884e91a32037c38d8663012719fc04986808e3718ac1b884e91a32199e031861d81be099a30dc62b06e213a468c80df0c36018c133461b8c560dc42748d1901be14c425484a7222e12842f384191236251410a9397072a00a430d88551da5186e31584e90a62129c1b88d190bce106406f891b042a4e5c1ca8029128a331c250852d2db65c7c27395ed011214341ab92c72e0605bc0ba8d070daa36522d6c6872f0a14c22c0c67b0b6115e6412827b1fd5102e27c840a896f361c1638d58896b167c86444b1a5de0f9c3c48722892b0454059823e88f7599c261819288a318a43ec86228853431c411440b860214aa11ec5df0af21c7c11e4373809647da16fc59f02450b2e66a91e28497092c55c8273068e49041658b6304962ae416f834d150e09ccb2b8b4f0d1a0d1c4fe89a72a462bac1f2910116ba0dcc9e9953b2992102c3b28a568817269c13989fd051e09d417883af16b619946f243af86760eba1b9c2cb16c6092c55c82df069a2a1c13989fd134e0dcc2c08b5b2e7e295c19d827505e20ebeaa6873511790dce1258ab902ae056c1658b6305be0d34543827313fa548cb2b8b4f0d1a269c8808b5d0c1a0d1c267817306e60ebc01584290f1a102c8608a5726d63d048838b1c8853053c259440b85e20cec4fe92d50f210dce1258ab902ae0b7c18f814f05962d8c1a68a8704e6595c5a7868d168a2c0c33a945708be42442e5878b0cca295cbd28b5a85bf0b2c5b1824b157209ccb2b8b4f068e27f44d382570446548c8e38b5f04d217e46328f530eee0cec58e8a57297e5424a7f92fb168a2bac267814f096909ce4d38b6104e62d7c4fe8269067e095c16f89fd0bf20cfc12b82cb16c6092c55c88fd11fe3d4c1a1803b14ae2fc47b184292a5a540420583d1026e0bcc5c142df85962d8c4fe824b15720d345438f5d2dc20d0c52b427396c20cfc1658b6313fa092c55c82df0fda4504b7b8a8716b609cc52b954d03965cac38d427396b614cc543833f13fa095c11182cb16c6092c55c95231202172c1a187bd127e2d3c1b98b1d291609cc58187e516ba430469442cb85962d844d3833f13fa095c111860304962ae4a91934d0e52576c3f98a5705de1c7413e83432bba0aea165c9a705961fcc38e824b157224045d78b4f13fa180ca91822308a22d6c2998d012a9a2baca848a5685970b2cb718b5e88a327f4111824b157224045d78b4f068e180c34595230cca426c92184cf15d61af41f2903b2e9e1fca165d109105a2d7215bc45d0b95092e15b8a8705962d8c1258b5f223611ec3f742cb856e2a1c13c824b16be)))) (q (q (ReplayFast.packedGroup 6 0x4746c794bd1efe11c428887da823b03047c080831d82003472181671bd605a46868f7b024e07cc022c083008a3b02050c0831d82030402280a08183020c77040a181063b0408e8f8101063b046e88d8f02ce37ac0418ec1001a390c09381f31ef5024606e93c2810b51ec400949480cf52bc98290bb08fa2092022c00d1c8603ac07382b51d1900360068deb006204f40018c7722260b846c78f692f2a537c06080dd00ce3dec6868f5102620114746816d230e3e0417194e118de1b940428d611efe150c7c24045827a000c8898f692f2a01cc7bd800d1bd631dca6f80671ea204c46c780dd1a1a01fc060803101d23e0ca3e80450dca53842d194c51bb63e041fe8f6f030a3d744588ca126ea15543798f850dd23cca022c00d1bd631dc7b4800329be019c7a881310dea1bba006c00d1ea231dc0768f6928564c140bd880102fe0b8c6868f7f1f023cc46378139008a0242042c0c3005e0212048c02f00065e5406080d91ef6363c042d1d529c1003663b80ed027a0242001c0031c8600340428f7f026637ac07681391ea2049463b80918216198c3cf8f82810b00340018e4318ee11647608135025e3d446f580ed010a003422c8ec1026a3d440018e43025e37ac076811f21760abc5ca408588fa0a92006c0850af6000c72180a11bd6125c0068091295d02860428f830006390c050813f0062143c63b879f1ef60f340968e8d2a2a03a4a3f86f308de50ac090802705b63cc402284830db6312c0fc8f85106e3c42096cf7b0006390c050906b025a13dc1b240a19ea20284a8a8e8d046202121b2d4f30fc108c6082829302d63d72096c0031c8655a4237813d01ea00347c0850f29d213dc7bd94f319d2464c204811c8143021409680031c8604f47a880a11a1a003428786fb0f0a0e0c7c286f70eb200c424b8c771ef614a41e6849908de55a4a1581211d1a00a411882e1228e31bc87182e30aa214e2118c00d1f02143c04494d5030210947b98f5d08aa011c36f885f07fa3dbca4d90e2825b02846868f7b28da1f82050c6fb0f0a1bdc3738497001a3e040018e430a1e3dec29883cd081204f424c85a308de3502006c08306ca3b02001c08506ca106c6f5800303a210c2001c50f04623e0422c8f7f083637ac7bd8e8d00063dcc006817b1a1a020405086e50efe1272006c4090861000e28782311f0211647bf8529083637ac001800d1ede3a3404883d2801b3dec1e6812d021a542c24c800d06de3a743be8f7329aa1b8c68681d12945000e7bd83cd025a3a3423784711ee605ec68681d10102102405086eb0ee60f4c22a845b1ede109471e800306da0f5c7c2443182f6343220dc2311d1a3e0409380eb1ef6143c08086f70dce11647bf8529079a1f6c23784711ee60f4c7b784050b46343406e94d50fc21cd438d43d3a8e206846c7423184620ad60b38dea84630d947c08f7b056a363c09380e704610ad67bd850f02d253cc686842502ce07446f5812701ce0ad47b983c107a605b47c043d388121154aff8100856b05a4a798431056a3dbc1e9816d083653222bdcf7f08b314947c142b582ce37ac07381271ef6143c15a81691a1a00047c083658a463e0a15ac42529e6363c7c185231f0208c608e81f3a726538208ec1691a1902467bf8c770122390c98290bb104a121c7c1409181063b040b38e8d02863e04237810d025a03ac74e8f831ed213e427b92b52cca02247bd802100fa343408581d1081249c405083530dca0b1438040859d82020e15a8d0d012206ac08e857b0eae390c7c18f7b05aa1cec0218f690c8a020c077817302e23e04204808503ee051407793c902163c4433181f91e620b5c8c8926503e658c4388850316060faa042d05b279222c2041cdeb023a390c7c181ab0eae1cec7bd82d500860ed408e8e431bd6039c0d882b51a1a02440d587571f0615ec7bd82d50e763da463a8c7101063e040bc8f5d06ca3e14a9c86f7010a0ff42038f6f08b20d947c28f5d03ee343478888b1053207e40058f310a7e0b5c7209406810b1b9c3ac80a708aa116c05082310bee0214b9e445987fa101c9ba8f6e86cb08140ff8f111e620c8e16b93f4810704747218deb01ce06c415a8d0d01220bbc0d587571f063dec16a873b18ea31c42678199065a0d943a98409110e54e43b686f708aa116c37385f7127a02842ea8082856b04740d5946d0ead02460d5811d0af638ec04881751a19024608e8e431f0606ac3ab857b012238ec0b88deb01ce05e47c08f511ef60b5439d80430c8a1024b6382f324ca0ad4a5940919ea206ac08e857b0eae0c8c7218f831ef60b54048873b0092010c32290f31f0205cc25e81791bd630547ae8ddf0dee4e8c8a38f11287e31ba191c031005e37ac0b78d0c85ab0f341e083c71efe3dcc7b781df886e11fc950411d9f0606c40ef8f7f023a11bc243848b1ee61d046f580310e760f0c02386450646077c16a8f5118de082c8718f850aa21a0a16ac11d090e116463b9277053a0b5479881ff10a63e123a0cc77260a17be41290ba823b3dec7b481df1efe0f340698459023a04fc7a894af1bd600c40378075024619140d582e31e6231bc02291470dee1d046c7819d1d1a203c0698deb00621b6437281ab1a1a53842f78f808e8337ac32280b90046024474694832ba23c4414781d888b3077c7bf86450356) (ReplayFast.packedGroup 6 0x23920ddc82b03760dda186d1092252239a0ddc30d06b6013c69080490096092c0dd84bd09765aa42858847092e0e1c47887df11ad0e1e495890a86ef5d7c284436d89de06ea1b2c91d1182242c4558811149623ea1adc4cf03750c3627181ba860b0124207411f8c2a017c031825d023d0b563008796858f0b642cf92768583118c34a8db0857f0654b4e8198856b11f437441f9816607e2157c7c90d1a0f94111872685430eb4505424f84ba0ccc2e8868f0bf2089c12786a10c6218d416591e3015e568c3a3424f844e17e434787e50fba4304839824f0b5202bcad142718cc6251c221426f8ba611342b7948e847313d4b6484c8846b1824323423182920c120fcd1390f9607e20ffc501228107e62fb83e3088e10aa0eed165277619fa0e8c7552669073e2e985f904ba1e6a0d7c4d302a606ba0bec3e702f906be83e84130fba40ba0cbc5d5044a0cc4307823482fb0ccc0a984130fba40bcb9c87490c6616f2097c66324e2356c1a182bd0d2e1a9c17d834326da1a5c41280f326820af4331828324e22e642db822b104619a41748377121a161a096d58b06a504ae11283e502a60cc46ab863d0619049649b8edc823b3b7456e8e98822f064c0cb80c581ba06da054c00f11a9029e2cf92ce814b198c34991c722820d3c17d827b1e0a4d0c2c98543095e0ba415f84aa813b095c11e408384ae088c11e403381ea4b3a005c0830066002c6cd804b0d520e2418b88aa810f0f0c3ed40838106364c02f9083009e36b40058d9b02d635ac0258d5902fa351c0438dc08067002c6cd804f1b5a012c6ac803302fa05ac6a38d6b1b8220ac043c50f0a4a36cc6db83c108e251fa019c04b1ab235f409483070016366c0418d9300c2017c031806517ce1aa45dc8389035e06c474481710982351c0188033060a198c15084428067020c6c9804f1b5a01346c3804b1ab22f9c17082d10b62214c33d8dc31b6e07fc23895fa80170274199809d067e021c0198d7d001605a402f8063101249c413380030ffe35c440d409d806635f4005808703065cfc0b4805f00c6027445b927104ce35c4050c9c90005027619880331afa002c04381832e7e207a043c0331afa002c0bd8d47009a361c0258d59003a018c0438c6b0249021e0198d7d001605ec6a3832d0106364c030805f003a018c0328c1d221e360c9208299067e2202005c00b2d16334c0198d7d001605fc6de809d1b4e10340b38d6b010e020c6c9804d1b0e0a3c15882c11b0502760198d7d0016059c6b5808719a6020c6c9804d1b0e007c032809d051e0ac46c1839104720ff4052409dad16002e669832d009e36b40268d870096356400e8d47013a360c00580a11d02077483c8dc30ac615cc43d833d1291028600f8065072a351c0258d59051e001c37b8771009a361c04e8d83024e00cc6be804f1b5a018c170853f0aa6370c0ff8563078a375c2be80030c2a4de2005c04b1ab201346c38cd3013a360c02f801d00c6002c14780a1046e076c001855704e1002e0258d59009a361c04e8d8300163a02050c04b1ab2334c00386f70dce199a04ec23918d5002e0258d59003a018c29f800b024901166bd810080670074031809d024a02740258d590252013c6d6804d1b0e00cc0fc968b1a8e011405086f6813b2a6c147804b1ab202746a380070dee1d6c0188129009e36b40268d87003e367c6e180a71b064e446d380a90a7e0e1a054c01d17d1029e147804b1ab202746a380070dee00c4094804f1b5a01346c381f901430a5c6d9409d851e012c6ac81290106364c0278dad009a361c00f80650562360c050809d19a608e4621870d0e1e0efc3728da729a6029a04ec04b03560272050c1ab0096031404ec16f0d51020e026804b1ab212dc054812d010602846a34083825e334c01780a9009e36b400f8065022e35f404e8083078a0efc6e18da707224e44a6683fd1b0614fc00b811c810702a4026804b1b0e3564095808301d60d746b581711b35045e66980a9009a012c25b8d8703fa3564095806105c205f40b38d9b1ad603ac6e081170dfa0d6c00191790a4a36cc6db83cd279904be0bd8187025e35f209fc35b000504be1ae8d9a815302a4096c28f003a018cb458d47052a04960ec8d82815304940258d59009a361c096873f015104b60278dad1b660f04026804b096e1fec6ac8dc108e236dc6c381fd02560b8414b91471afa149444a844b08a6113c446889d14da2222092cdb3009e36b4025804d05de35646e084711b6e361c0fe812b01520ba439f827b0ff20a5c6be8525105504760268d870096356402f8063096e04746a3968b051e073c38786e511da047e1378002823b0a54050c6ff0b89020e0fe82c72351011614c8006801708e414c800a801b0dc4b894003808a000c0418ec10142003474e80c181b2050c0db40a181063b0400680451d3a11046f580831d8200340228e8d1d3a036400180a1030a4f0c7c08f7f2a2a1bdc37394c31ef502866f5800301063b0400680451d3a390c4038f511eba377c37886f70dfa02842e2846f01063b040068e43008a3a347c18e9d01b2000ca5e81b71efe01dca8e90891ee5028600180831d8200340228e9d1c86201c7a88f83058a0b1c79893f51ef6074478882d5274501167c180c11f0201140508f7301063b040068e430006059c6f58f7b0782)) (q (ReplayFast.packedGroup 6 0x49d452a8ae90b2e09bc5a896f716a908be033832d00962adc273923515d22c6c4d2808387c602cc30282270d1e095c2f0936b05961c8c31f903480cf019c0418b5680cf08bc12989a504822a14167806716b10b3e2ef804b156e0894199868f246a27ec58d82570c0a02cc9b582cb0e46006c31a863f0d961c6481a8ae9281e21c2120c04b156e089434791a50e8e1d1439c802500362d0c57482d516a214cc43a8b59246a2c6c167959503c617f412042d580962adcb7b8c7b16b20b5458d440384be154a117c9a508062d540258ab70d32158c11785548ac7012c55b83330d321eb45a896f70aa9100e0258ab708061d4482386cb0ac5100e4af84028aab15545ac440380962adc12583332c350be62e883331a0a09740d487510f860da412cc5152c1d06a619981a884831b345a9405580962adc3e08054845f092c1208b572dee2d4432c914100962adc47c822f2bc22954542857f0f4611e49a1424180962adc445924116aa2ba44d2844d06623efa04ec5f30edd01562768ae88097015402580839116094a030c663009601548b48252809727ec4d2822316ae0964025806114aa196c1a085670139018600d8ae9004a269413e8b430bbe27ec111805504ae0cfc646806116b219b417c861f20721fcc3e384030481018602a89fb246a2c6cab1962480972d5c02a89fb0496020c02580612356489a025c9fb0496012c5ac408394aa159c5ab83410cb6020c4fd4567838e072c00b8b5084b32d5c4fd89a516aa0964b84805593f6159c5ac8603065a0d1c1a18b5714aa269412b948900aa2a122bec25d0aa515a68d58efb171e39b22b3c9fb068629544d282530fda2a1413a82f1075e5bdc5a8425393f62694126c2570aa502be8ba90c10c1619ac2fd822303ca15a42b38253049a0e6c2bb80af04aa079c31342738cb618b202ac33d0cb626942ef910d00aa2d4a033c75f0afa2d4402a8b5322121fbc365806714aa41344d24067a2121fcc3ca89a51e0a15dc2c690ed16a901564d2833f0afa2d4433086990b0627ec301805504ae393455b81b10d2e0a0c1398589168619b439486bf2bb629540f182ef2be20ba403386188b13128401286852be22d54177952d14a915f63d687dd0af740ac5db456f956e15565ab85552d461f7482587ef208e158e18489a48aab0ccc5ab455384d2000a29cc1c70749146629181c884e303c4b03400b801609c2097c00b025d114600584508a2f002c50744c98016253a25bc00b0a31127600589068907002c2c4447d8016358a235c00b19fd116e00587028073002c01c438d80160e32155c00b0555116600590f088a7002c8c0444b80163812223c00b21e911160058bd08883002c8a540138016004a01bc00b006d10f60058bf88863002c5f2442b80163ba220dc00b0ca9103e0058bc887fb002c5dd43d380162b421e2c00b1ab50efe00589e6875b002c4f04161801605821d0c00b12a50e4e005846a8723002c4a6428b80160a2a1c3c00b29250dde005894286db002c4414365801624fa1adc00b12750c9e0058934861b002c49943058016248211cc00b123507ae005890e8377002c3eb411f8016242204dc00b11ed00b6005802c80f7002c03d406386860186005942d04fa198c14785e707fa1824349806300c211bcb59914111721cc449d85370c9a12bc8d391792dee1c0c33f83a101560e340b982730116019407380070dee1b9c69a8d67271d01960328e688117186c6ec40659c62145c73340638c125b52030c00b04fa18249b086630bce006c8a087cd0b96373c496893f0d2645043668505122a486c16e405f8bea1c2a027d6850d3901362f68196809706c47264049a8ce05e4445401f89be08e2005c00b1226047c41c401d9fb6109c7e9401189aa2312005c1bb0022012c48e800b11de1794b3f8de1061a21842bb88e51122229c3a1880c801706ec025891d0c12465cbad861500c2017c027801f00c6019400e801b004a20141c9910f124a234c4a4839f00163ffa00ec1bb123a1824030801d0bce0c14314401d8376012c48e8609232e007446988c910161794b3f88910cbe21742cb88a4803b018402f806500c6443c00f8393003a076c30a800b10220184182977480170124005804f084e111466f809b1fdd012e00881bb0092002c02588f10166213a025c011009618248cb91410092002c030805f0166210c0f58659036e006c01284f5106220ec922883c8097013c69088e700c2017c026804900960c9c45387ed106a22340f2808b1c6e06dc08a802511b90c9e304919711ca0124005806100be012c19987ad0fba104c46f9705036e23843548c13161606c40a780c902e205d48b38aa2860b45e40f5c049009e4a4c005804b1826067c2138e60802306ec48e975f0092013c19386992d520fcc3058e3f03d6018402584fb002245e418291c52ec50c9e1ad8918861b59fc00e801f250a199427695768377013c02481bb200a0124027843d11b506ee18686b5003606ea186c04f1a42012418696a907e60d6c48c88c111f6437c193435b8092012c445946702f20614354430d809e348435a830d12322244a3384e506c90c360278d21061a1fd436787ef0d961ad41ad80250a1a137c00f80650722211446788c086b71ad41ad86b50d320db495b850b003e01944238391092e155c12588c92082) (q (ReplayFast.packedGroup 6 0x674a408d9b004221641b08002890f001409d41bd800a52bc7e183c31da2011c002856f026e04ee36e8fb2826f37dc09b8fc281db3e3410180ec826f3b440188f8d06c23d7409b91951f1a07f41018f371e3e06f4a4c8fb281db160478f4005827603b4240848b1f763b442b792131f1a37dc7e183c31da204dc23780048277121c09d8e92890f121c0768df709023f0c2458fbb078611bca3f44878902484a09dd4e71f6503b609d80ed090e32442f7811a8b130f347df42d7aa6a42042c3802705ae560a2c0cf8d03fa082c79b90771f9515ee02382e128e23eea217c0cf1f7d01761ec85691da23244086805d028e066c74980ef085e042c33186811c76086610e8b0a80bb37dc1ec85691da204a402181c70ade32442bd867d1f96086433d805d29b6110c37b819b000e3ecc749828f0b020c7c732457b9bee071c7c686b9274630ea2b7c0d31f7d15a62928e76884f05b47494215884a109ca798d9a81e706f407985691f1a547c7d940f38aa2085464880f3299d15a617780210052114ca1f449981a60f0436c9589279e109c6cd42f3826600c41e68c4e83d733bc3774105842a07aa002c03109321f6c3be8781000a1bcc8a382f30209159e10781ea8a8f00a4a3c43418b9620941a94337a50a26a201dc8c720ae00ec2b0424189a20902188c2250662592215bc3e702a641ec31e86310c6e18fc188426d8c16179c136922a847b1d3c34442218a7e12b41a282211586297c19b85d704ee19740a9929c8443297c15b84ad00aa2dd44d8822116e654fc5024221895a01545ba89b10682072c32e853f044215dc2a387930fc633b2110c4ad00aa2dd41a081cb0d2e19741108b2707ce2814111887c844321443178255044208f21a2c15116e90ade29f824315ea297c25689b100aa2dd426a92fd0fca1c74aa68a0482a3090c02ac417285a105c0d6805502a22dcc40b824b14461e3c15b92510acd05461a29057269205446a24417835a15a44488b7314b6015432f8817049633cc511878f068e490c4d681130676494420b845d0a762a2a2b4c1ad068e222c1a38a5b135a231c82b8a0104d24c5483c8e3b15162d941778275075d159ea848112835b18540d645638446409a2aac4632cda002a180c5230601154eb3385b90325116e25b807708b50c06290830089c31794396862889b7134c34d438f89d2136cb04838f015601ea201c615080512ce1aa8edc85d706c417542d785ae36aa216c4b307ca044a184d5a503290b3e1f38e0885930f947044241889a44ac3c3874a83eb198c41141e58a0e142424596a883af03c408541ad923e154a089c0530c2a044c2a9409389f21b0c2d796f480db01b412584f900a6185425089df04ba000c64180e10fd501b64ef805304ba06c428786152916000c56d901f22f2112477a405380a601b44ef8af1012628fc3f68aa5291e45dc3f481d715e609dcb7b865f15da06b44c441d7865e1eb4120409380da014c0eb809315e21fb4052406d81262bbc53b867313be075c57880530c1217fc0368adb04de2b9c8e39627069e02cc1678aef13be29dc0f284ef23563d140fa8dbc84df07943db839f0f5e1ec43b586d1085901b60498aef14ee19cc4ef81d70496014c2ff8af129162b9c0d8811500da2a9413782c915e60b3e2f29349147e09d4178859d13110b26a458699059258c46bc8568859339445c78ed084df024c578805329162b9c53b811515de277c0f2832d11162bcc19e8a3f0e2a24b471b406d80a62bc4183806c83af2bc402989df03ae2a94b598ae7246a2b6cb828f070095075e0298af12d662b9c0498aef13be17fc3f68a7703ca26248e187250f561edc91a8ada80a7024c57789df0bfe2bc457a866b04de2bcc0eb86b7154a1fc434b873900a628fc16491dd10da29da029caf504de2bcc0eb8aa504fa26240498af504de2bcc0eb8aa50d2e2bc419f881900a50a9e1a1840e84df2bc44ef8af501262bbc335888b065a17941378ae7054e0bbc814898884df11bc07f4241adee2bb2049caf10b0a20b43668d2115e653242ab8aed0a6619641208af504de5c14049923500962b9c56d83e7059e28fc3318f0524de0b56a58862b005642c2167c2cf154a1fb408c8a76859f054c13b8337217250ca165cd210b0a198c937868108fe4ef483a830317b109be125882d15e63484a64855715da19644ef81b122462622120c989105a2bcc137824b0482277c69094c90aae2bb42eb86cd03c60b2c573917115b61ca48dc8a3f0e42012a165c66d0d7d09be4ef86cd03c6024c573866d0d7e2622120c82d15e6348453b94c90aae2bb432c89890cde4c6c8b541d784822bc40eb8aed0bae22844ef4241926226220ebc1d70fde4424577866109c1075e82386cb03ae2bcc184898883af075c51f93f71311075e4168aef22121fbc82390f70bd24e9427284cf0096590c32092f2832f33644d540678b22075c9cb404b80aa019c5ac804b0add019e02a806700960d2c1298663032e01545ab804b156e5bdc5a88659134a5784542822f91e602920cbc253032e1f744d2805516ae019c19682d52efd065e0cb857b16b1065e4d28055059e2d5a02ac04b156e08bc5ac8067069229544d293f722ee1fdc8848b53105a2d543e08ae90bda08bc5ac804b156e01540cb422f80962adc32f806713f608bc12589a50692) (ReplayFast.packedGroup 6 0x2d2a0f9c1eb09ee148c0e484eb169607cc267845f255648e20f9c5230a42091c0e486b509be13ac274830108424d0c5878a4913d61aecb29954d132907ae35a85230a42091c26f80250a19077e9b4878f022648e42ee86330c724c720dec34b0daa00120c4d235004a07742c286cd24de23cc16a413b8aea0f5c2b8409b8972026a09bc287005904c6a04862a825b198c2d8934a825311a41bf411b87c61a3c11392eb0c0a1ee2008c5dd07ca0042087c64b0d0102365b78ac313622a3c0468a048203198c22d40838662020a079c6950aa903b62f5838e81a729a415040cf88721932053c693014d03262e8828080f301cc03c84df060901060208c2c81871a5c18d40c1857216346664091974e08845c840818bce106202ec3a709390166241868680af0bd432580130d01014608d812108ce03dc3984035801e1a0a002c059000a15bc768400580a23f0c0028e51006a3f242388fbb00ae366ca6a805c80af032402c403580b200d40b48136806b016402b80511f8600d46fb8e9300ba060c6dd947e80bb04dc02cc05100b236ec909805d1b36001472881a1084d01760288fc30b1201640288fbf242636ec0b680d91d26060c68f808100ba00d46fb80051ca24b840fb80ed029201ea040c0d9276e016202ec0051ca200d46fb81271f72101c0f5405980a23f0c0028e51006a37dc073804300b2525c7df4059800a394401a8df701ce049c08086fb0f0a01447e18059093d01460288ed10ade001472880351bee010c585819b1d263ecca89800300ba0ed402880051f7e3f2458583c1078e3eec0ef8fb880a30304022cfc91f7e001472880351bee039c0938051010250dc0b48d9b1a3e07cc022408180a23efc0028e51006a37dc073812700623b44585951324ca3ecc001843702023eec37b829700bb07ec10382011e6e3e341918f1e80a300147288e9300a2066c76840519d263efc0a580051ca200d46fb80e7024e010c0d08d9b28da2e2c8bc88071a3e10dc0018f8d019e3eec10397c2806b3efc01a80051ca20244749805101b206846cd405180a2366c0488e93000a0684728405180a20244749805d006a05fc7e4852502f636a468f8fb90846233c04080cf078e531457386e3006a14940bd8d1f005e050c0028e510086043c36b81f722f2201c03d800307ba308a028c03502fe01447e183cd1a3e033c7e284091b76024474994c10dd61dcc22a84251d2600d40028e5103422e2c6cd40c18a4a3f2202ec05d1f9102460b3803480bb00d40b38e93000a39440d08d9b00ba13dc5c5405d818200d2028c17b006b00147288ed1012200d47e180051ca23b44094804301de05cc7e2816f1a3e032c58595131f7e000c1e6840906c23e349e48f1f116241a201aced1000a394404880511f723f2401a8fbf0a4205bc3d982bf0186198c0028e511922200c420938b1e3e3eec1e0805c81873f24077800509e2172cb758b0a80a33b440028e51025a3f2401a8fbf0a423f1420283c71da215bc0028e510252010c68f819501de2c2ca89800306c23e344e893c91f9622c4104905a806b00147288ed10186051c7e480051ca23b44094804319223f147df80d301e6192423c84ab1b520ef41ea83dd1f723eec7e58681006a0dbc20280511e3e0814943838481e7324407981311f1903ce7df8fc501e6051c0028e511da204a40218c91027612ac6d483d507ba3ee47dd8fcb100600d4202820b0cc6126415f413b9da2051c0028e511922128c0cd8e9302de0afc3318361100608647ae40f39da203cc7e285151f7d04c62d382a4825b05bc04840f39da2001472880c382e602460cd8e9280a3169c9e440478cf61d8425a4005800a3f22022c16d1f890016002812d1f1a030c74980450a4a120465294811bee04c49108fbb008e3efc07980510122347a079cf8d03fa081c10582031e6e3d747e580f31e3d01460c48f291f7101160228051026f10bc68f4051808a04dc0288fba826f53546cd80c981923efa028c0511f7200140968f8d0186060c0bd8e931bee3f0c7e281390dbe3efa028c005025a3e340618045030605ec7498df71f8601447ae95150df61e1409e8fbf1b7603241c18d9b1f960f6c10e405181aa3efa022cfc3000a014468f817b01863a4c6fb80e9025a3e3409c81371f76011c1e186db040e080c0768f5d1e3e3ee446c853f008904de0618e9301d2001406e812d1f1a04e409e94d50b120b8436d81f7041623ac7e54051825a3e347e1813901863a4c002813d00a23eec245858929d252bc0728df71f7e07ac2038fb90af603b436d4051825a3e347e18139078600bc0238051228e1bdc0618e930dde37dca57846f026d01460618e93010204b402841379f860f0c023802f1f1a04e475940c3825a3e340029569293a059c237848b12723eec0b48d1f286e05b46cd80c31f8a3f0c7df8dbb081208548c940519f7e03b4028412d800a32443cf864b1f661f3c36e82d929ce537c27c812c826b0b6c108829d004e07b2028cf031f7100160029213293a0144652946d031d0146a4e9560800b001409d81bd1f760014768856f1f1a04d42438fc30b12151c21b9471011252bc7dc8fbf1a3e04dc02889f08a8f121c7e185891da200142b782e1295e04da243c1bd1f76527474983d5000a3b440ce94810a8e366a0deced1037a527474984871f1a))))) (q (q (q (ReplayFast.packedGroup 6 0x42b2031c21d021205bc11c818f02be05cc07786630d2e018c30486c3238e5bdc82e951307d60c84236837d091200ac1bd888503ce54dc2828013086634e47fd901b15623caa11cc27d0cc61a5c3288443061a0d6c232823900c64504a4583fb095e221433f423986da198c13e8697047221ac690835705ae0bec2bc409b84fa44b4331869706524f4c2e4809b088508ee04d818c843b0874304827d04761b0c031908b0e3e50b40cc8091238908ee13e908b04760ca210ec27d2116087485685bf0477465c0df4239a6860d5a10ed36d06ad08660638f4a842f13bc10ac091228108360b38863042e429a102c3030212215a101c94103b60d5c14441fd86ca110a0fcc211041a0aea0f5c21b1b4907a66fc82991e41071621e862a8313108c046416389d234ca0b0c0790d0d0516957948b226d046601492ce821f3c7478982991f1104160a48cea807305cc0ad8517007102e60a295b0815f544cbb140a19c3e33847118e2f15623862046c8cf022501e60f98149036a02e2009c4cf0036044c00986cd1a421614a6480790d0e12a4253862b03f2445a03cc4cf0026006c089807909aa012c69086cd233a009404697192aa6564c03980e1230a14c4082867b05a6110a046c0130b0a18aa03cc4cf28ce01e45ba8025169619b400986cd03c6280c35f89ae80f3133ca3380130c0e465c5b38533004a2d2c690801b2e0a45040c4804b0142195c3318a8d02322972009c4cf28ce006c01280791696004c0468b752e0a4504b7b9235009602845b38867151a15dc45186810cc62972046c4cf28ce009403c8b4b011a0714025801b022631ec5b385d916da17ec3388535135e280c2b186ba811b133ca338079164a133ca33802500f22d2c00d811307c61a2c5b686710a6a280c4d786bb0bc242f43f940138026012c267946700f200945a58b6d0ce2023454680af16ea48d4592839f0bfa1de43db8a02815f01e42679467011a2a345b680250d6a0dac3f988a9140602bc4d7408d899e0bf417f808d060a02e621e8372811b133ca33807905f611ec5b38a5d0036044c009804b07ca1a3494c81b50cfa14b431580a104aa26bc5ba8a0322a60cec11183fe8027133ca338079011a0bf417f82fb14ba02e417d82ff05fa4a6433e8371002618aa05cc4cf28ce0bbc1828239087a06ac3ae83710c56132c12a814f02be058c560408d80f2133ca33970516ea071401288a880f3006c08984d5009601e42ca8593088e07cc33e808d2e0a0d5c69b801b0226133c03c85950b26111c182858d281207e203cc08d00f2133c00d811309aa012cb828371021e331c265815f0171043e315808d00f2006c08984d500965c1405c83fd0f5102e61a88fe8811b006c08984d500965c142678025011a3c141b8862b021e086c17f80138172004a087ccc70d0e043c26584a902be1054051c35505cd0236267801b022613540259705233a00942c98595088e07cc29684a90cfa19dc214830f06aa14ec0b083fd097e379c051819080f3133c00d811309aa012ca33857706e218ac04680791e0a0bfc009815f0379004e265875d094e004c0f440b99e0a11ec3158371038a5c14a33801b004a057c20a95b106aa07ac0fe83970406004c05c42038a620f7c22341fd805604a4176864b20b907ae1dd81dd0056192c1764079899e15dc1b8801b0226135402581c5004a07ac1dc90ab113601e42658169119d07ae2bb862b011a086c1778255099e0dc400d811309aa012c0e2970503d6132c32484690eba11acad681f981be233a0f5c4d50096057c9328359003a2c8453f8aad174627ba046c5770c56095426783710036044c26a804b038a5c140128cc70d0e043c2659165029e525492b815f06aa0b9c04681eb22ee1fdc19c41eb86aa007453f8aad219627ba0e2c0250c1613cc11d85292ab20c641db4105a10242c466b8d208027129c29281050026159c0dd8057075a0fb40e241e98996379c324844b0321036e1ae800481730d2c4a8401d803a3682006c8050a4e0724290914116ea137c29381c90a42129c2548497004a07ac5a59359001a15dc2c283f103f22db2006c62b06e200340f480db2e3202e43668f9e83f308742fd856515ca5c520f5c04b0a4e0724267802503d62c920fbccc7099907ce29880910a5d07ae0f586391a2246220f5d41508be2d2a095c06f099e46ac055838d0bce4ee431140d18cda117c95487dd0d4a16642cd928a814313e427d81eb07ca02840688a0d13b65bec0a9879122ee4b144b340d183e604ac27c80a11582182416281f712460344acb832f08ba15fc53041f7856e1734113815308be59f425841f389f613e405081eb165627dc559845f044e355c19889a0825713ec27c80a103d60f940f9812b167e27dc55985d30bf25bec3c6879122ee23a2095c4fb09f207ac05081f7144a276c2fb812b12cd07de27d84f903d602840f9845f03f2565c56b41f3970e2cac5068ac50ba60ada050c7ed04d202820f5cae315ce27ac059845f13e624443f6834d24ca09a44e48d8881231484180852309d213ac26f82470a32024430484fb26c25bdc0f581130c124d845608b670bb2280c15b8b2483d72c045968a151592020c4dd418fa95e10540c740918a3207ac2918521048e137c27583012686481404841eb89be012c29184eb03d613dc0e481f30cda) (ReplayFast.packedGroup 6 0x19b406f86bb08de00ec3f790f70236542418680fe82371fbc87b865f08de00ec4b58a3508be494407f84ed2486519c17f8a3881bf197c15b866d08de1aec3f790f70106117c92880ff0542490a041c03b00950136336868b00760134197827714ce1aec3f7904727ee26a4862845f0095013615b804d00bf00ec025845f24a21e3c6d1404d856e11bc07f84ed0bda58b4a3386b1009a2afc19685cf2d0a1fcc3ca89db04b2550a026c2b708de03fc026962d09da17b435885c700be180c4ed405f8d6a4a2c1f0849709da17b415b846f0076006420f81810a0e184a026c4ed0bda00ecb1694670d62260417f8ac68077491c27294672cae017c01d83551fb500ee02f8019009a1394b2b9741010600ec1254083a50a231c32f801905ae020c56689db130a09a40d882571d79020eb6f85cd250a00640418337137e267c299811b12c9020e06f8a510106273a06fc65f0032165c1268b9280bf1394b2b9741009a00645268aa700be037c13b93f720e6197c0e392851f82093456f8b92838f0064026805f2e822934b2b8aa727ee45dc3fb865f01be13943488261038e118c11683232dc60bb47e6825f29f60d549fb91770fee0b0c78b81cb22522cda161c019001e05ac289824a84bf118c32f869107f20fdc20d917d151508b600c804d2e82293432f9657154e017c13081c708c6139434883932ab2008c20d835304d2162c7b241c7a7ee45dc3fb80ff2dc60cd49568b2881bf2a9c198805f966a037c4c38449132501362729631009a595c82881c72e7e28cc4b58a3b0cda519c00c8a37147628e412f85d50e0e017c196923f145d0136b9f804d038e25ba026d63128ce0cc4b2b9051038e0064116825f009a297c419834905860d4c38a82cd153e505c5bf42cd803206c47a9917b1d9508b60e390510662595c1168a6f171220cc1a482c315160d4c38a9416845b0cc4828822d15160b3441982c2859b071c52d42c386923bc20e3c4e5038e595ca3392850cbe0b5215bc0190495071e15b8277065e13948289657003258c40e3804d123e0b341618960859b0cbc16641c78c2a00641348a2706aa0cbc7a9833327fe4fdc11282ef0e8e41cc38e874f074a0da40e381ab1ad252bc0b88e868667270c4b481b11a150adeb2b8615056d0c8e88496e316d5014e26b8052863719dc2e043118d2a198c39084291ddd08be331822e85ff0cb438342d38282208a129c65f051e094c687924284a7093416982ff250a41e4272818504a6044c22693c484a74a142678b7327ee45dc3fb843504a50c3e29a864285ff0b4c126833b05fe000c12f8ba5161a4fdc1889177166e1fdc916804b0d761394828866d17010bfe1698277067609540d8886485a7093419d8abf04be001400182d30e0e2b52169d01f0cbe1a44942818502f20b4c354811d048e193a169d41b2092436a126c2ff05a60c3c12689da861f5bdc55d42d386760b4a17fc28f060e0bfc687924085ff089417f84cf1dd613943a4878f0096054c21642ff844a519c9428eeb0e8e1d243b4878f05fe2c341878b3725d62872187d48b2c622e04186c7c900950bfe00c803a85cf17a417394c912190b6ea3384ed05b50bb632f86910b060b9c86d853708fe070460e8cd885cf160c2b9943f21b50b6e00c888b0b1a155c902800f277a0f645ce424397561fca116d6d32a7905d602a8ac281270574260886904590066121809305b6006427584e70cbe5afc82e881720ae519cb5e82d702ea5af412196bf0cbe139c2759467102e0b5c34882db0f4241740498429118e06449b9894a85b7090c46381f285af291c5548b0d0b2e264a16ac9ad16ca165c55f42878282120414342d3868e0012121c2432d7a5afc2568699068a338c91696bd048612b420b8805058f06b455f42b981b2074a121c04b04860b4c16384f105710b1e830816b0d5d0ae626e82b902d6415a15cc2c701fe5afc26e82b903020b5435585b5099646b446742d58c920b5426542d384865afc16384dd0d220b4c16b95c9284241840c880ff011207ccb0a894b0cbe170216bd6bf09ba090c16382d709e203fc0f9961502ea415a16ccb131a263e620bac175119d0b5e26e852c85a70b4c83081710d5d0b4e26e973f2d7e0b1c27880ff05a656c415c8de7030e0b561ba88ce85a7051c29842c789ba496215cd0552d1e1ac2121c4dd2e7e595cb5f8242856f15f44ed42a5a84213c407d865085430cb4916404d8f82013407f4297acae0152143c415050352bc0c84247858e10a43dd884c8477463435d40518d8616fc29381b3030a05b4194847d0c9601420f6c721047101d6090812300ea00a401381ed027503ee329828501f60f4a11cd36309be13c4a10803328f614aa10eca0104ae26b2101c3cd2a3107aead394c883cf502c8f88624837f03bc152418f8e4207d206fc44d2085018e0188d3e80230ccc0084039807218ac38b803900c618a42f3827d1ae20ca40af81f3285a13bc042c5610495018e01c8d71215a018c9a188ae80c735c4856827d0652182431585952df21a5c33e8857057602141014039843a08e413e81eb285a1a5c01c832927a616dc2df85c90456099c1f6919701be06fc15d867d10a607cc11d81948073087411c827d021205cc0b7818f00c6079c2c6894106ae42b414481bf057619f44e8803883cf018c1f68f0506ae)) (q (ReplayFast.packedGroup 6 0x133c17b805d00f602ac22c407b85ee032403084d50225017634b807b0a1a025402e420d84fa06d40d9830f265a57940ad815710c608342db8229005a01ec0ed858f07163cb2187c697104a0bec9b6884902ce05ec938812f077e16dc2e4900708390c36267852c860b149401c42f78f8a0324196840f02be026a15ec3531fc90ace87f8efa831f1a5415e818e853f134c02542698036044a10ec15f048508469de8266841734bc9a6407780ee01bc25284b683c7198400d919d0aae005c2c6920507b21a0423d92b10565072e6e5817f1cd904ee0e587930e664c8c2a488bd053e082c1e58a3c823743dc36584da81e3471c04240d38cc6020a042c26900ea000a02cc34d007a0164aa5931512221b1c0b5949d010901d648f821c80b30d34134803d00b21b2439e9491088a4d7c196816b02b602fc0694059869a0a0c134803d00b252fc27f82f72a964c54488832d02d601d400140d39c7201d6b1b82b71372134c08d4059807a0d3448886c502be59da01ec1ad007a592c028403da46a037c01e8059069a0a0caa5891105ee05ac6ba81e300ea034c4fa8a130ffa2882069c26901a6267c69b825720d638e2069c0b31b4101d61348a0b1652034ca7c4059a46a00f45458b49164628041378b6a807b48d406f860d22fe4abc9b08075151600f402c857507362d240258b23140219d424a40599e1603c4048826900b238ec6988211060903c618b826900b208746a440598a4a06d40d994bb00b100f63069361246a037c34986630686172caab8b03027603c49fa803c80a31284028840a823b04745c781d285ff0d0c01c42af8bc20aba17bd2b524ca0caa0b1c4f702c50bb61a1800485d7398c4668e5a84b30a0c19241bd837a0962173c3dd029a01ea138c67904e104ae21183a11bf5006600c812a842f006410b42ad80320ab216dc0190da90b5e00c937081af006406b42d580324712167c0192025063600c818c859b006498842c980325a7a163c01915010b0e00c91aa856f00644e442a58032245a150c01915410a5e00c8a7484ef006454c427380322a52136c01916e9098600c8a0284bf00644ec425980322b3a129c0190695094600c8a2c849b00644bb4243803213ba120c01914f908f600c8994847300644e0422d80322ce2111c019151907b600c8b6683cf006452e41cf803226ba0e3c019158106fe06691b2822f064c0a48116837b0064b1a41a1850a5762028c1a1094213e477980510a51068625084f90a5206140648004832b06040c4410f821e23420bac27b0e420bdc0fc934b295e0ba20a8c195033203f40df411b88663672086ce9f10523a6a07fc60104e5037e0af801e81930064482409da686020e00c81bc80db06c4891405580aa180425084f109be42bc0a78463091e043429581ab14ca1af202ac02500321a542318239246e07b4ae9923309e2137c85780fb0daa053c1528657009e36c406486a10fba41cc556926b0c76293a027c0191649013600c93e48093406430e90108077179c305922b1a0609b200cd275003201344d6804f0092522c026803b28ce2244b9b84cf12de01544c68987059e25f202ac04d0076012c164897e8033013c14b801924ea0124026803b0496012c036824112fd012602680491345013e01d804b009a013c15b80832a120152041c04d009e020c02ac03b00aa25fc128896e810700ecb9b805512fe044c12089ac809f26c4026c083013a013c06f803b0032092c025804d2e6e2dca027c083013a037c183803b00321a64125804b068a08840278a5e81bf00ec0ba409d809200ec02a809d156a197c06f8b492dee5cdc5a3859714a5037e01d8055156a012c00c804d04950276a45803b00961a3402a80190496027455683e713b6088c12b860501be28c4b9b82c681bf0cec1ff824c813b00ec0258331044a0064125927500da204c81840838092100c01d804b01065bfc01d8055157e2ad4518882d0cbe222c16d8abd001e2aec88482430cfd020e2018349111600ec02580552dfe2afa026c33101bd0126348846f056e013407f828f013a179408d853f038e18240f3865f118e01248e380830396138421481b11c3239d40d08d6c81070274448882d056e013404180ff023649d432e8113135605444bf41c782360a3c110808282370a3c08d82db1351054613b830e8237093414782db16d1027607f828f056e013401d809d02a2046c332853f247a41e44cb834704a5046e04183e509a224bc3e4878d16e61c743b1828f089a1dbc20885a50be217cc1c08fb5138e584419d8538813b03fc14782b70106197c91e811b0a7e4a1412684cf02260b9c4d687c907ca26ac226809d0f19046e15b808301fe0a5c08d81c7039e1f243c6878b0f221e9c38e873322ee08f42bb91cd05de0964116898484b319740e5954d0ab2276a11ec28f26462b4c116d48f12c9073e15b808305d6071e32f923d0225046e12689a881ff0adc93a865f0106044c3e484d10f2245dc08d83490362071c12080ff111626b20e3c03b00aa45a44ed81cf157d046e3e4879122ee00ec02a896f146203fe19895ca81bf104c11e404f85b6094a026c2b7009a037c041846f05b616ac17380ff009e41bc3e440df809a20cc267846f2a1203fc1a4803b1116012c9a98cfa80bf417c35d404d856e0134237962d00be03fa026c04d056e) (q (ReplayFast.packedGroup 6 0x3fa2082c05d03ce03fc1968b951dba0174197817b016605a40828259038d03fe09f8f94819f16ec34f4045819e435201ec00f0d0d00c607f82ea800f011401880070a4a05140228007094e19f40dd862b006200f41ab4145ad820d4a022c00705fa129c2234031800e14947f340079d86052c8bc81450cc60a3c33e8031098a003c0a59179297a537c06280450006052c64d8fe91a4a368411b807f04321cac3728d7f0dea0ad40e98e5702ce001c6fc4145829606dc0188d310cf6003c04183c52821035e12b80d6803f0ab400f823881ff20bc206840519c900c601880fe82730ea49aa84aa81ff01140078ec28063052c0db803105f6201c03980e101ba19f41ab80c901fe0efc76140ff815618ac0b680ff0d8605149dc80032c6e26e415b858b237903fe2e18568806319f40a593c300e634c433d82d105b61a5c76186ad03ae06ec40382e10006380c80e8dc1036e0824018807101ba1f3c8088d3b1ce20f3c03f8237024e06fa076c05d12f60cc414b40df81c203646b740d180263e9400183611df606cc0da81c4818f004c80c40b383d20012052d14105960292057c05d02361b0203acd4d1682357a033d0750421018685d93432609015612182c32031007e03082d6802302bc00880b3003e06c4125805500ba268c03a84df0cda44ec4cc823b0fe21fbc3ba86cb0f5a26a4068801b0bd626b444b8f870c6625bc153806701be03b418180c6815f007c1778011016606c4125805500ba02bc22e89a322761fc43f787750d961eb44d480751332031c06f83fd12de11ec9d589ac818f19b40cd882108ee125c1cf819680eb007c0d8824b0022137c059975100ea5722057c0af002202cc00f81b10496015491980c7258e268c4cc896f022619b407f40c7816625fc122896e815f0044059801f0362092c2e5842b09be132c03ac14f01bd007e02e8075003e0d9a03ac0b300ba1d443a786cb2056412a00fc0750166004402e82ef003e26a43d696910fca1f743f487a720561c143aa8daf225244ec1b480af2dc61ed49a68163027205f424d87830ef61c4c37e8265018e0694a8d81a682fb0f441e4854482c71eb43f386cf016e147c06a82650e5e1dcc22b9085078e151200fc05f092e007a02fc6610d05007e02e801f001e001200fc0750496017c0598011003e268c33692c3099e058c263405f80ea02cc008805d08ba118c12589a30cda44ec02f87f10fde1fdc3ba86cb0eaa1eb41b389a905de081c8ae8497016e11cc0898d2b1346117432486811b0245742c689ab092e3b0c25589ad073a11d40a3826325c22dea0b1c14f02be037e124897e80eb0044059805500ba268c336913b00be1fbc36580d1003601d2068c05d1a2a004c48f89ac816f177426b82128167004400f89b0815f26cc4ce83b113790046025801113620174916897f015e26b444b865b05da25ba057c04d0026017402680d1091a077c4d181631331013612580110096013402e811b0fde10d44d840118022013405980df049602dc057897a81bf1fb44bd824b016f037c02e80b7031a046c3aa879923de47cc1778497264e25ba059c9ad00ba38843f48755049601740d896e512b5004606f8011007a48d44d6897f02fa2662008d2351332037c059897f002209a2059c95b016603c41a6897b2d66037c4d18675022a09bc11f8e2b135506863f487f7209506363c887e909b502de02e80b6825f18248ab8628816f02dc978412b903a2e2c3b340df8096007e06f808301be25fc095801f0a1e256c17c808f135904ae00f812b18a6037c1a7897b003e143ca6f812b025e2e3c88f91412c8e26d49bc899b089229a47b0412fa84a05b4b3d412b81be020c331812b014e13fc00f850f00ba00140c28ec3134606ac4bd81150d6639b42888f388257198c27f897b003e1a4c16f84ff036238c408a89a281bf037c055896e81bf037c02cc34d238e016206fc65b003e01744bd81b107464eb43a886cb19da5bdc4d640b78fd21d541d1401f803e037c12540ab82be026e15383430135007e055843109ea137cb82801f246a00ac957966324ca0eec05b895912ba44f44b140b78afa267c4e28ce7136902ae4b08983015607fc3088501049e26fa055c0951306267405580af811e020a055c961044e58dc4df92ef03521c8a04ac34f01e1023e3f6822e80f701740024061855a13544db405d810a017417b80c9065a1f14030807b0bce081434b882505f64db4424808f27a60efc145818d200e1062047c697104a056c0b9816f071a04ac05b95f080f7032403d87c500ba0bdcaf28357045608a428b85071fcd01863e280c900c20cb49b6812f02ce00e2030c7c5019201ec996814f067e25ec4d880c900ba0bdc19f866f011e018426a92f8811f26344c782d721d101ee19680c9010a18248e387c50cc600e445a84510b6e49c202ec0c9067a0cfc196805d007a08548a0807b060a25ba03dc01300f2058494c843d03660aca02ec32d01920bdc3e2805d011e072403d82b31df60bec93b835f265a02bc001408f865a083202ec33d067e25bc19680c9040a09f433184cf05ee1a5c106830d00f6017493895e50b42056c17d934105d206842c381f90a2e1434047858303b501ee0ab955480bb032411582290a2e16dc17b805d00ce01ec200850c80bb03241158229005a145c2df85b70192) (ReplayFast.packedGroup 6 0x8ec028801300ca01e433d867d1a6205345cb803701fd019676380651b2249940748e8f03363922032c19d033e3a3c88e8e4880830104030c1b502f6149412c40418d2605ec048804100c213ec0c8808903260724129866303e60b4c354406182f60724a5780410122004c3b3404182f60244298804102f602440058693003601842a989510cee03fa030c1c901fa03c4129857f069d01060bd809100163a840b78171061202641158eab0d2604fc04b812922c603bcb7581c9292a051c02082272a6e042c07e81510afe018407c80db05b1018657385ad014204540768004808303fc07180b91c75002e0e5806102f6010425e84c30982140427f80750d26057403281cd0016094a032c0610d2601d40bd84ff0a02010426084c3097a05740e681190017198c11b8101001619fc0ee806f06fe082482e406182be0106049805902f6026c18380610a0213fc03a84ad039a0bd4343915d02c64eecb4392c128162ccc12580951806249c020808921aa02ec05f8ccf00061e9471a806500fa3544075819b02aa3b9430b4095ae0208541068329030a132a049c06100ea034c341408583620212030c09300b201d49a18693027e05ec36282d1012a092c16d817b0a0201d40308040812b4ddc07f825304e2214c25c811680c32e2c030409382f6140404a809b1a62420c05e824b008301d4020934301170164041406184a6484a020c6a902f613fc090812300ea03c436e80e500c2024c280818d0d0e4eec0459009234e000c0d88d7d1dca0102049c0f102f613fc03a86a9026a0b8c3438123024e058c01381f080eb04fcb1393bd20ea01d4049826703b5024e03a823501e205ec349867701260c5418e81fc812704fcb139075278601d40bd86930cee07a40a380f1046a0d3c05284e301260b3a03ac13f2c4e41d40e2807484b706c412541c582c60634b1d80fe80eb04fcb1390752c6202f40e69615278603c43499165016a096c0e280ff028219dc12e853d04c60d3c05282db050a094c1bb807484c70fac354425dae8a1aa212dc13f2c4e019a100d0ab087608049c64259836607a40b0424f8c960a0c25a424986aa2df2122c25305b63ec20dcc5070586090c0dc423f82be0d5208cc2db0009039e82882c2807f1a1c01f94cd023235da043c0e708e2144404341af82be1a542718541023e06ba097c4af0a0d0146028801b039a04bc11f8a59022601749318a5305e22a0a11fc1e705e2088a097c1cb00950216097808481bf037c04240a5814a0212063c0c7010903460688084811f023c04240818102021211dc2ff0109078e0f18084807700ec042401980320212009c013010908d611a808480f301e404241c5838a02120b0c161010900360068084842f085c04241318262021211cc3ed01090306060808483cb079404241018202021211bc2cb010900960128084845f373404240cd819a0212115cd19010908a6678808480130024042422790f2021210fc8730109086e6dc8084843335bc04242159ae20212109ccc3010908461b88084841b2b9404240b381660212104c38d010901ae035808482cb059404242079e5e0212102d1970109080eb7c80848403157c04241ff98f602120fdc7cd0109005e00b808483f322d404241e9887a02120efcd210109076eb65808483b35c2c04241d7adb602120e6d6f70109072eb82808483935acc042401b803602120dfc1cd010906f6b6680848377588c04241af8c5e02120d4d4b90109069e8b880848333472c0424197a40a02120c7d1ff01090636366808482fb48ac042417ba28202120bbc58d0109058e2c2808482b3188404241458c16021209fc609010904ce2f380848253178c04241278b2a0212083c59301090416314808481ff18ac04240fb943e088450b40f5892612441d5850881d30484091806f212d035602e81ae8033004c00c4063824e018a066c60b063102ce1f480b2819703ec15540b9843e0b9a05ac3f7025102ce2f382dc815f1e749a6409f89a602ba03fcedd030a3f92021cfb102f205ac00789e2807f15b466c90b4807305dcb108242805f05ac002832d007200fc76e835d1f2a010c0bb816f005e01fcb3380f5013d01fe0ac807f013f51b41c4407f831e49da021c32d007e010c0cc802f1dba01740d88fe7012206f2021c01d2a2600e401f8edd06ba3e5469282b12ace3c8408380cb051e368403f809f0dca1c3c6218f3b053a0e2201fc167005e032201cc03f02ce00e201fcedd06ba3e5405c803985b600be6fc801d065a0a2401780391f2a0d741498edd02d2007402e91432ace093201cc32d003a00bc144805d04360764059824d14e2559a017c25510ae346cbc28038803b000c0218d25046e017400e8fe70a1e02447f28fdb081224f489086ea803b000c0218d25019a00bc07f832d172a3b740038fe10292420c06c8fdb05c2368410c86e50dc21bac37186ed0ee63f9c05a8425003a035417982031bf200fc72b40d59936080410481fb1e423fa479d85510ad64eec67a8536816b0f341708003019a00bc05a825d04b635fc22b82f3040604d420481ca808703fc1968b951dba052406281050cc60a3c1968b951dba03fc001805d0a1e03740038fe10292326c0bd8df9030605a40998fe51d32574407486fb0e9a13647f3879f1cae3f6c02180d5080a525c7e782090882)))) (q (q (ReplayFast.packedGroup 6 0x6c435280050fd2074401a402b810600cc07881cd00762964015817b00160a7c0d880511df604cc048402b805603c401b800b02f65c0414f813f005a04140998217025500ae02c80f1006600ec01b94df04625c040bd8693063e00ac23c808e807708ec0fc83be8003016c010803b0066000401f93bd20ea0d54030808706ad00060a2805b035205f4b0a81130042017c000800d002a03fc117894b00c23aaca65405f8066016c0be8021037208fc01086a880b7019c01fc033000200541aa4021aafe00a40138021233a156c07f803f10b252640c696ef042500feabf919d0ab603fc07b92df00760b94107805b007e3b0a02dd2df007655fc07b82e5233a156c0eb8021295e52540a083ef041e003409c8db4807f14940668446807719f407f803b001a41d4ac9403b8cfa03fc108803b0102044c53888ce806700cc078403b829a0f64255801b03c65852019c03b00ca00cc1a7403b80ca00dc01f800b069e0224a6f8231007600540e681e12e0205ec0488b3305ea016c0b4816b0115016e048821500fa0ca201fc17b006e002c2824033806e002c044827d06865c040fc8215065100c601b824a805b04f4889855d28fa00b40188145041a10fc0f28bfd02be0a0c04a4031805a5e54039813d28fa0314a6f87cf0aba444c28585090902122c0af81af006212ec0c2817f0206057c9e980c300be192c1cc958b016a04da018c15f041a53ea016c13d018a157409f834d014e4b3c08282150c9600a40998229012e0232015c15f02ae056c0b5821b005603c41448509005a0eac03c9113093900ae0b3861902da057c0b58169029e537c190831f006654ac02f85092e0250dc02d81bb0586043c036802b091608ba015c2331cba06ec08981a700be0b1423782e903de00ac1cb88e3006222cc0348be1079a018a019c0330a060d5a019c03302da059c0af816b02d2537c28481cd0d0e00fc6bb805b2e02058c08383790456022a04dc0150112024cb804097830a5e62049c1b504b1022600a81f30496314c00a85050a0e00ec10b8560808b01740f3833b039d005604980151d86006c00681ff0a4a044c05096151609005602280930112525404b801b002600340ff81131b3a58549b98014812f03c434b8507037e08741618fe28113011404986970112093cabf832b0ab616dc0cc408981e22df42838013001a070a00fc0d7003d01160228093028a1a5c1028089037e03340898097013602841218b04814305149b983f50431026e0a286f903be080204bc00d0a5902260498145040a011411d80890036004c04b800d0952044cb0a809b050e03e401882bf03360c5c086409b828a0814b0a869726e6026c0ad831f2b32018411782a901fd026e08986971296093cabf94af28fa00841f7808e8113011404985070076026c0488145040a4dcc4c5811301124b7c056894a8137022404985070076044c96f80450476024404d8157062e561204dc1911b52560c4a580210a95011602285251d85011604980df278600340224093812600dc009800d0a1a4062049d3bd20ea026c0a082670125026e2828ec320ea2f3405e854c81332c140894097820e129c0b040918122090a049c1650955023e29e80fe8117001445888cf00ba08f2044c3b3069a141a043c28328ee0ba2042c21103ed01e619380f480db25c41268979015e2552022c525018d001e02284df000e0ff403640759df60a6c754819b26e60a04736406d806e004c78282bc800f011426f80070002020c0af81610026149414d90d501fd011603a806d09be001c34a807902b20114009831b2ec501e603a867d09be034203ac73700db01b40af800709e20004292852300da05a40b3808d25421304ab484f50d2a05ac00282db00ea04b41a940759fca37e472b8fe11fa6021c7ed406d800e148c278869500ea01b40d9807d000a0e4416d81f5000e148c03a806d000201f41c8808d0112074c00384f506a601d4223806d000e148c03e800502ea0b6a03ac0070a4601d403c807d0722046203ec181011901e603a80070a46149427a93432f163f3c7ed8fe5080a044a03ac0070a46149402083db19b501b6958958d210d01061ba91ad0995001e01b8041075a009c26f8007113e50aa003c3ad00da0e44020807505b609fc00080232cca137caac800708a60aec0b381d512e62ea203ac00500db010400083ad00465994013816b2b0e50ac634404189be14b2000d6a1246a0fcc27984250a1e5d448aa84df246606d48c1816b02ce05a4ab4865300820d4c0038b9f214e07ac16d8fad1f5e3eac0008d16808348d4279975109be01040518007800e14a2020c0cb02da0aaa007c065044601740e6806515120104005803702f614143d687e90eaa00140078659049606c4028836702660bbc10b82c31666065477d4065806e023c045405180160a7c02e86a30fd21d5404240418082016491a808f0105010691a8425001605ec0e6803b0a062a244bd805104e60b1c120827700ca01043e48061038e1e3438e825f2e02553411d825080a30734544897b02f6140c01d800b246a0142032c17b0a0600ec005842504e60b1c120827705420abc12f406182c603fa028c05d0cb2014403689d713a6498c4ea405194f22a449318a96807705ec28181fb007501060788307069d00de0e4804100b248d40bd830100c2) (q (ReplayFast.packedGroup 5 0x2e015800e8003092c34a8001001e00dc0d884630016005c331872100ee011c32781e9005e0ae476e4017801600040078037002e006400e816b030a06049f4804103110076007803708c61a5400282db02be00f404a8057050600d400e403d824e08c414188528033002c1258001001e00dc00b81b10d2a0064002940b1d6e079c14882991d9209c46ec401984a6092c0d88edd001600040078037002e118c34a80490626502c089940910a63adc76481e7052a37640c5818701f1002e014824b03620004007803705921af43fb875500320cb4005803f00620b6c00e807722f1002e0af823900150066002836705de00f200bc0170cc205dc160868103820a8c60e4001849600a40d8800101560114130820b039d000612581b10002537cb3a8ec300c200bc031811d01b22c24841817f030a0062031c31101050186761809d0065000612581b11dba3bf401984fd010600049a1402f805e3b7201cc207030606f2004c1330496467405981970ac20024245856d00721aa202fc4cf01cd016e52c80ce8017002c44c405980160922028c00b01f5013e005812e8093002c0d7404780160d02021c00b044100fe00584b28077002c10f40378016142a01ac00b06ad00ce00583528063002c1aa402d8016141a015c00b0a1100a6005826c804f002c56a40238016281200cc0c10105003e00c800f02da008c634800f003206140bf816d0306435440386d280470064125802318a6002c0c2817f02da15740c1821501fe080c0358107072a00a444c92cf06aa4db412240238032008c0b6855d027a0834121802b0999008e00c824300323f9c1258a19233a050401580470a8602140bc94951f92002c121821d08c60d0416d401984960a34a6f8019049603fc1018049029619dc1c3820920ba026200cc00b004e008c00c802d013603842ae937715c20d54a76402d851a092a00cc0190047002c01383930046456c12581b11dfa03842ae937715c253b411f8c68804f092c01683930046009c8ad80310246002c7f392d918d100c60059559215e03cc0af82db06a6010a016c02d0033092c80c801903623bf4bca8c311a9e2b82016c00b0136146a015c6950c92118c411400f98a6092a005c00f001603c4019802d007600ac0f382f1039a00c401581cf04c206c40f3825704ea0cec1d78363045a1d4c860936a8017002c025802b038e03240a9827902f600b40e68031005600dc005830b0e8e1d143a4878f0e12073c0f6804f054a06c42ed82252e5a068c0d2961f112604440588633059a04ec11b81e6805700dc125802b005b05ec28180328057002c14f80330056198c0e685bb00ba) (ReplayFast.packedGroup 4 0x6c402e809f03421d541b4825502fa044c26b8dd5016e1f7424b902b2d461ed4041934314e5000e125800100ba002c02681b10006027c72681a10eaa0da412a817d0226135c6ea87dd205644ec8848a07034e2842001c001009a002c0a2824b00ba00141a1804b09a6489c10280508003467400184970002002c00b81d7037e02cc0bb802d001215b401c40178002002c0a2801d040a044c00b824b00be012c0d88029086a5bb47af87f10a3a079c15281ed0c661904230844f039e0cec09d401d800200b402a401980663f9a001c0010016005c12581b10032000c77b801f003a079a00fc14500e6038406c80dd201606a40be89291e2a044a00ec00b210606dc7d181431bfe0a4c0028185030240540dd82c2800700b412581b1001611e423f8481003a4f0c76e8c3f016600ac001801f01223bea015c0832c7600d4ac9828305d10076005814500e601c403780830d2e02cc089801d1dba00d4141853b011e09ac6b98e590426153c4c5401d986252f41174019a02e3bf406f93c2802f467400b823b0002198c12d8efd1dba00cc13d804f2685005e000800b002e3f9c01680190aba122c889822e803306ac01781d3086e0364a5e90831aed005e0058017036e45e406f80d9031e08bc01685b3090a011a00bc1090292052c30c93430065))) (q (ReplayFast.packedGroup 3 0x66001800b003e002434a8083003200cc331824700b1007e00480190066000c34a8083003a12e441240198006002c827824b003234f401081248033007400f8000801700240018083003a002c0bc817305aa4db400c40098006000412580092c9a02ac01181ff00b61f74815934d227627e2011c0090022489c011401f830a01ea00ec24b0002002400b800320a20004005824b0012057c207811f2be601d401d9701030204a40988188802f00c47f2400b89c60762004c4cf09ae076408940038006092c000805d000a002c0d881450012012c26980d502361e648f98497040a009c00b803300fd005e9a180428013) (q (ReplayFast.packedGroup 2 0x940008013000a00540068016800b000404981f28007006c00340018006002c0af80830006002c0af8009001e00dc00080a9107e0012005c009001e00dc000800308c64b0402e8011035a044c12580090002014c6ea87e70d9e41b491389ee8013000c00e80090106002c00f801902fe037c0c290830991) (ReplayFast.packedGroup 0 0x80030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34010 : (runProg 6 (evenMask 217) (s34010,get4 s34010 0) p34010).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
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
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h31 h32 h42 h47 h64 h78 h86 h87 h96 h104 h106 h123 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34010 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4126 u86 86),(R Z7827 u47 47),(R u1 Z4 1)⟩,⟨(R u4 Z982 4),(R (R (R Z5273 u42 42) u87 87) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1931,(R Z6198 u31 31),Z1931,Z1931⟩,⟨(R u53 Z2820 53),(R (R Z7169 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z180 1),Z4308,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 Z1271 121),Z5462,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2222,(R (R Z6530 u64 64) u128 128),Z2222,Z2222⟩,⟨(R (R u124 (R Z3100 u123 123) 124) u128 128),Z7303,(R (R u124 (R Z3100 u123 123) 124) u128 128),(R (R u124 (R Z3100 u123 123) 124) u128 128)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z4564 u42 42) u106 106),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u124 Z1435 124),Z5685,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2441,(R Z6812 u104 104),Z2441,Z2441⟩,⟨Z3425,Z7490,Z3425,Z3425⟩⟩,⟨⟨(R u78 Z692 78),(R Z5107 u86 86),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1712,Z5803,Z1712,Z1712⟩,⟨Z2693,(R Z6953 u104 104),Z2693,Z2693⟩,⟨Z3729,(R (R Z7684 u64 64) u128 128),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4186 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,(R Z5303 u87 87),Z1023,Z1023⟩,⟨Z1975,Z6278,Z1975,Z1975⟩,⟨Z2898,(R Z7193 u31 31),Z2898,Z2898⟩⟩,⟨⟨(R Z250 u14 14),Z4366,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1315,Z5501,Z1315,Z1315⟩,⟨(R u124 Z2274 124),Z6622,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R Z3180 u64 64),(R (R Z7385 u47 47) u104 104),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z544 u79 79),Z4606,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1487,(R (R Z5712 u42 42) u106 106),Z1487,Z1487⟩,⟨Z2481,(R (R Z6850 u31 31) u104 104),Z2481,Z2481⟩,⟨Z3536,(R (R (R Z7538 u31 31) u64 64) u128 128),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z716 15),(R Z5146 u86 86),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1787,Z5855,Z1787,Z1787⟩,⟨(R u53 Z2727 53),(R (R (R Z7008 u31 31) u64 64) u128 128),(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3775,(R (R (R Z7722 u64 64) u104 104) u128 128),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4230 u87 87),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1100,Z5355,Z1100,Z1100⟩,⟨(R Z2027 u104 104),Z6350,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u57 Z2928 57),(R Z7235 u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z334,(R (R Z4476 u42 42) u106 106),Z334,Z334⟩,⟨Z1339,(R (R Z5549 u42 42) u106 106),Z1339,Z1339⟩,⟨Z2334,(R (R Z6698 u64 64) u128 128),Z2334,Z2334⟩,⟨Z3257,(R (R Z7433 u64 64) u128 128),Z3257,Z3257⟩⟩,⟨⟨(R u68 Z581 68),Z4690,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1518,Z5749,Z1518,Z1518⟩,⟨Z2575,Z6885,Z2575,Z2575⟩,⟨Z3589,(R (R (R Z7622 u64 64) u104 104) u128 128),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z845 65),(R Z5176 u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1825 4),Z6002,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2747 117),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3826,Z7759,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4272,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u32 Z1200 32),Z5388,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u57 Z2102 57),Z6453,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R (R Z7277 u64 64) u128 128),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u68 Z377 68),Z4528,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1381,Z5659,Z1381,Z1381⟩,⟨Z2382,Z6749,Z2382,Z2382⟩,⟨Z3372,Z7464,Z3372,Z3372⟩⟩,⟨⟨Z644,(R (R Z5066 u86 86) u87 87),Z644,Z644⟩,⟨(R u32 Z1623 32),(R (R Z5772 u42 42) u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2613,(R Z6923 u31 31),Z2613,Z2613⟩,⟨Z3651,(R (R Z7654 u31 31) u104 104),Z3651,Z3651⟩⟩,⟨⟨(R Z916 u86 86),(R Z5249 u87 87),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1871,Z6086,Z1871,Z1871⟩,⟨(R u53 Z2763 53),Z7108,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3875,(R (R (R Z7790 u31 31) u64 64) u128 128),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4136 u86 86),(R Z7833 u104 104),(R u1 Z12 1)⟩,⟨(R u4 Z989 4),(R Z5280 u87 87),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1939,Z6218,Z1939,Z1939⟩,⟨(R u117 Z2834 117),Z7176,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z202 65),Z4324,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1279 121),(R (R Z5467 u42 42) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2230,Z6550,Z2230,Z2230⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7337 u104 104),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4570 u42 42) u106 106),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1469 u31 31),Z5692,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R Z2451 u79 79),Z6824,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3465,(R Z7503 u31 31),Z3465,Z3465⟩⟩,⟨⟨(R u78 Z696 78),(R (R (R Z5128 u42 42) u86 86) u106 106),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R Z1738 u42 42),Z5813,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u124 Z2700 124),(R Z6973 u31 31),(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3735,Z7693,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4194 u87 87),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1067 117),Z5315,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2000,Z6294,Z2000,Z2000⟩,⟨(R (R Z2909 u104 104) u128 128),Z7197,(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R u78 Z263 78),(R (R Z4382 u42 42) u106 106),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1320,Z5528,Z1320,Z1320⟩,⟨(R u124 Z2287 124),(R Z6642 u47 47),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3204,(R (R Z7394 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨(R u4 Z551 4),Z4626,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1498,Z5721,Z1498,Z1498⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z6860 u47 47),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3543,(R (R (R Z7556 u64 64) u104 104) u128 128),Z3543,Z3543⟩⟩,⟨⟨(R (R (R u15 Z731 15) u31 31) u47 47),(R (R (R Z5151 u42 42) u86 86) u106 106),(R (R (R u15 Z731 15) u31 31) u47 47),(R (R (R u15 Z731 15) u31 31) u47 47)⟩,⟨Z1797,Z5871,Z1797,Z1797⟩,⟨(R u53 Z2732 53),(R Z7016 u104 104),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3786,(R (R Z7732 u64 64) u128 128),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4246 u87 87),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1135,Z5361,Z1135,Z1135⟩,⟨Z2038,(R Z6377 u104 104),Z2038,Z2038⟩,⟨(R u121 Z2933 121),Z7244,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4492,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1363 u31 31),Z5564,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2345,(R (R Z6710 u64 64) u128 128),Z2345,Z2345⟩,⟨(R Z3263 u123 123),(R (R Z7443 u64 64) u128 128),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u68 Z589 68),Z4704,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u78 Z1545 78),(R (R Z5757 u42 42) u106 106),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2585,Z6905,Z2585,Z2585⟩,⟨Z3595,(R Z7637 u104 104),Z3595,Z3595⟩⟩,⟨⟨Z877,(R Z5188 u86 86),Z877,Z877⟩,⟨(R u4 Z1833 4),(R Z6018 u47 47),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2751 117),Z7042,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3830,(R (R (R Z7767 u47 47) u64 64) u128 128),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4278,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R (R (R Z1230 u86 86) u87 87) u96 96),Z5402,(R (R (R Z1230 u86 86) u87 87) u96 96),(R (R (R Z1230 u86 86) u87 87) u96 96)⟩,⟨(R u121 Z2126 121),(R Z6470 u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2981 121),(R (R Z7286 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4538,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1391 u123 123),(R (R Z5664 u42 42) u106 106),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u78 Z2389 78),(R (R Z6763 u64 64) u128 128),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3378,Z7470,Z3378,Z3378⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z5072 u86 86) u87 87),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z5778 u42 42) u106 106),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨Z2639,Z6928,Z2639,Z2639⟩,⟨Z3684,(R (R (R Z7659 u31 31) u64 64) u128 128),Z3684,Z3684⟩⟩,⟨⟨Z952,(R Z5254 u87 87),Z952,Z952⟩,⟨(R u117 Z1900 117),Z6110,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2784 117),(R Z7115 u47 47),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3879,(R (R (R Z7796 u31 31) u64 64) u128 128),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4152 u42 42) u86 86) u106 106),(R (R (R (R Z7841 u47 47) u64 64) u104 104) u128 128),(R u65 Z20 65)⟩,⟨(R u68 Z1004 68),(R Z5287 u87 87),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1945,(R (R Z6230 u64 64) u128 128),Z1945,Z1945⟩,⟨(R u117 Z2846 117),(R Z7182 u104 104),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4334,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1299,Z5474,Z1299,Z1299⟩,⟨(R Z2239 u123 123),(R (R Z6568 u64 64) u128 128),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7352 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u15 Z505 15),(R (R Z4575 u42 42) u106 106),(R u15 Z505 15),(R u15 Z505 15)⟩,⟨(R Z1473 u31 31),Z5697,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2465,(R Z6833 u104 104),Z2465,Z2465⟩,⟨Z3493,(R (R Z7511 u64 64) u128 128),Z3493,Z3493⟩⟩,⟨⟨(R u78 Z700 78),(R Z5133 u86 86),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R Z1760 u106 106),Z5837,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u124 Z2707 124),Z6988,(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3741,(R (R Z7702 u31 31) u47 47),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4208 u87 87),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1084,(R (R Z5330 u42 42) u106 106),Z1084,Z1084⟩,⟨Z2016,Z6318,Z2016,Z2016⟩,⟨(R u57 Z2916 57),(R (R Z7201 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u15 Z290 15),Z4402,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1328,Z5538,Z1328,Z1328⟩,⟨(R Z2318 u47 47),(R (R Z6662 u47 47) u104 104),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R Z3208 u128 128),Z7399,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u4 Z560 4),Z4650,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1502 32),Z5734,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R (R Z2506 u104 104) u128 128),(R (R (R Z6873 u64 64) u104 104) u128 128),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3563,(R (R Z7577 u64 64) u128 128),Z3563,Z3563⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R (R (R Z5156 u42 42) u86 86) u106 106),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1808,Z5966,Z1808,Z1808⟩,⟨(R u117 Z2738 117),(R (R Z7024 u47 47) u104 104),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3792,(R (R Z7738 u31 31) u47 47),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4254,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R Z1154 u31 31),Z5369,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2047,(R (R Z6398 u64 64) u128 128),Z2047,Z2047⟩,⟨(R u121 Z2943 121),(R (R Z7256 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4506,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1368,Z5571,Z1368,Z1368⟩,⟨Z2350,Z6727,Z2350,Z2350⟩,⟨Z3339,(R (R Z7452 u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨(R u15 Z614 15),Z4718,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R (R Z1601 u87 87) u96 96),(R (R Z5762 u42 42) u106 106),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2601,Z6910,Z2601,Z2601⟩,⟨Z3615,(R (R Z7642 u64 64) u128 128),Z3615,Z3615⟩⟩,⟨⟨Z889,(R Z5207 u87 87),Z889,Z889⟩,⟨(R u4 Z1838 4),Z6034,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2755 53),Z7070,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3837,(R (R Z7779 u31 31) u47 47),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4286,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R (R Z1234 u86 86) u96 96),Z5417,(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨Z2198,(R (R Z6489 u64 64) u128 128),Z2198,Z2198⟩,⟨(R u57 Z3013 57),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4552,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 Z1395 32),(R (R Z5668 u42 42) u106 106),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2428,Z6782,Z2428,Z2428⟩,⟨Z3412,(R Z7475 u104 104),Z3412,Z3412⟩⟩,⟨⟨(R u78 Z684 78),(R Z5080 u86 86),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u1 Z1666 1),(R (R Z5784 u42 42) u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2661 u123 123),Z6936,(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3692,Z7669,Z3692,Z3692⟩⟩,⟨⟨Z967,(R Z5261 u87 87),Z967,Z967⟩,⟨(R u117 Z1909 117),(R Z6145 u104 104),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2806,(R (R Z7127 u64 64) u128 128),Z2806,Z2806⟩,⟨Z3883,(R Z7804 u104 104),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4174 u86 86),(R (R (R Z7850 u47 47) u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u68 Z1012 68),(R Z5294 u87 87),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1971 u104 104),Z6246,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2880 u64 64),Z7188,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z219 65),Z4350,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1305,Z5486,Z1305,Z1305⟩,⟨(R Z2264 u42 42),(R (R (R Z6598 u31 31) u64 64) u128 128),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3158,(R (R (R Z7369 u31 31) u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z535,(R (R Z4584 u42 42) u106 106),Z535,Z535⟩,⟨Z1478,(R (R Z5708 u42 42) u106 106),Z1478,Z1478⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z6842 u104 104),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3528,(R Z7525 u104 104),Z3528,Z3528⟩⟩,⟨⟨(R u78 Z704 78),(R (R (R Z5138 u42 42) u86 86) u106 106),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R Z1764 u106 106),Z5843,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2721 53),(R Z6998 u47 47),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3759,Z7708,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z4216 u42 42) u87 87) u106 106),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1093,Z5336,Z1093,Z1093⟩,⟨Z2023,Z6334,Z2023,Z2023⟩,⟨(R u57 Z2921 57),(R Z7229 u31 31),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z4418,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1335,(R (R Z5544 u42 42) u106 106),Z1335,Z1335⟩,⟨Z2322,(R Z6678 u47 47),Z2322,Z2322⟩,⟨(R (R Z3233 u31 31) u64 64),(R (R Z7422 u64 64) u128 128),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R u4 Z566 4),Z4674,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1509,Z5741,Z1509,Z1509⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6880 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3575,(R Z7597 u31 31),Z3575,Z3575⟩⟩,⟨⟨(R u1 Z814 1),(R Z5168 u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1816,Z5982,Z1816,Z1816⟩,⟨(R u117 Z2742 117),(R Z7031 u47 47),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3803,(R (R Z7747 u64 64) u128 128),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4266,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1186,(R (R Z5376 u42 42) u106 106),Z1186,Z1186⟩,⟨Z2055,(R Z6425 u104 104),Z2055,Z2055⟩,⟨(R u57 Z2951 57),(R Z7266 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4514 u42 42) u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1373,Z5586,Z1373,Z1373⟩,⟨(R (R Z2374 u14 14) u42 42),Z6740,(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,⟨Z3353,(R Z7457 u31 31),Z3353,Z3353⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z5062 u86 86) u87 87),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R Z1605 u79 79) u87 87),(R (R Z5767 u42 42) u106 106),(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨Z2608,(R (R Z6916 u64 64) u128 128),Z2608,Z2608⟩,⟨Z3635,Z7647,Z3635,Z3635⟩⟩,⟨⟨(R Z911 u86 86),(R Z5220 u87 87),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u68 Z1859 68),Z6054,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2759 53),(R (R Z7081 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3866,(R (R (R Z7784 u31 31) u47 47) u104 104),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4294,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u57 Z1248 57),Z5447,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2216,Z6494,Z2216,Z2216⟩,⟨(R u124 Z3093 124),Z7297,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4559 u42 42) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1423,Z5676,Z1423,Z1423⟩,⟨Z2433,(R (R Z6792 u64 64) u128 128),Z2433,Z2433⟩,⟨Z3418,(R Z7483 u47 47),Z3418,Z3418⟩⟩,⟨⟨(R u78 Z688 78),(R Z5087 u86 86),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u65 Z1698 65),Z5796,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2667,Z6942,Z2667,Z2667⟩,⟨Z3722,(R Z7676 u104 104),Z3722,Z3722⟩⟩,⟨⟨(R u4 Z973 4),(R (R (R Z5268 u42 42) u87 87) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1917 117),Z6170,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2810 53),(R (R (R Z7144 u31 31) u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3910,(R Z7812 u47 47),Z3910,Z3910⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4128 u86 86),(R (R Z7829 u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R u4 Z984 4),(R (R (R Z5275 u42 42) u87 87) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1933,Z6206,Z1933,Z1933⟩,⟨(R u53 Z2821 53),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z181 1),Z4310,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u121 Z1274 121),(R (R Z5464 u42 42) u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2224,Z6538,Z2224,Z2224⟩,⟨(R (R u124 (R Z3101 u123 123) 124) u128 128),(R Z7304 u47 47),(R (R u124 (R Z3101 u123 123) 124) u128 128),(R (R u124 (R Z3101 u123 123) 124) u128 128)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4566 u42 42) u106 106),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u124 Z1436 124),Z5687,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2444,Z6819,Z2444,Z2444⟩,⟨Z3441,(R Z7492 u31 31),Z3441,Z3441⟩⟩,⟨⟨(R u78 Z693 78),(R Z5108 u86 86),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R Z1734 u42 42),Z5806,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u124 Z2694 124),(R (R Z6958 u64 64) u128 128),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3730,(R (R (R Z7686 u47 47) u64 64) u128 128),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4188 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1027 53),(R Z5305 u87 87),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1976 u104 104),Z6286,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z2906 u104 104) u128 128),Z7194,(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩,⟨⟨Z251,Z4374,Z251,Z251⟩,⟨Z1316,Z5521,Z1316,Z1316⟩,⟨(R u124 Z2276 124),(R (R Z6626 u64 64) u128 128),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R Z3181 u64 64),(R (R (R Z7387 u64 64) u104 104) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z545 u79 79),Z4613,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1495,(R (R Z5713 u42 42) u106 106),Z1495,Z1495⟩,⟨Z2484,(R Z6852 u31 31),Z2484,Z2484⟩,⟨Z3538,(R Z7540 u104 104),Z3538,Z3538⟩⟩,⟨⟨(R (R (R u15 Z728 15) u31 31) u47 47),(R (R (R Z5148 u42 42) u86 86) u106 106),(R (R (R u15 Z728 15) u31 31) u47 47),(R (R (R u15 Z728 15) u31 31) u47 47)⟩,⟨Z1788,Z5856,Z1788,Z1788⟩,⟨(R u53 Z2728 53),(R Z7010 u104 104),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3776,(R (R Z7726 u64 64) u128 128),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4232 u87 87),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1101,Z5356,Z1101,Z1101⟩,⟨(R Z2028 u104 104),Z6358,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u57 Z2929 57),(R (R Z7237 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4484,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1340,(R (R Z5550 u42 42) u106 106),Z1340,Z1340⟩,⟨Z2336,(R (R Z6700 u64 64) u128 128),Z2336,Z2336⟩,⟨(R (R Z3258 u123 123) u128 128),(R Z7438 u104 104),(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨(R u68 Z583 68),Z4692,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u78 Z1532 78),(R (R Z5753 u42 42) u106 106),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2576,Z6886,Z2576,Z2576⟩,⟨Z3591,Z7623,Z3591,Z3591⟩⟩,⟨⟨(R u65 Z851 65),(R Z5177 u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1827 4),(R Z6006 u104 104),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2748 117),(R (R Z7036 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3827,(R (R Z7762 u64 64) u128 128),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4274 u42 42) u106 106),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u32 Z1202 32),Z5393,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u121 Z2121 121),Z6454,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7279 u104 104),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R Z384 u104 104),Z4530,(R Z384 u104 104),(R Z384 u104 104)⟩,⟨Z1384,Z5661,Z1384,Z1384⟩,⟨(R u78 Z2383 78),Z6756,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3373,(R (R Z7467 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨Z645,(R (R Z5068 u86 86) u87 87),Z645,Z645⟩,⟨(R u32 (R Z1627 u31 31) 32),(R (R Z5773 u42 42) u106 106),(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨Z2623,Z6924,Z2623,Z2623⟩,⟨Z3675,(R Z7655 u31 31),Z3675,Z3675⟩⟩,⟨⟨Z917,(R Z5250 u87 87),Z917,Z917⟩,⟨(R u53 Z1874 53),(R Z6090 u47 47),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2780 117),(R Z7109 u31 31),(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3876,(R (R Z7791 u31 31) u47 47),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4144 u86 86),(R (R (R Z7836 u64 64) u104 104) u128 128),(R u1 Z13 1)⟩,⟨(R u4 Z990 4),(R Z5281 u87 87),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1941,(R Z6221 u47 47),Z1941,Z1941⟩,⟨(R u117 Z2835 117),Z7178,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z206 65),Z4326,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1280 121),(R (R Z5469 u42 42) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2233,Z6554,Z2233,Z2233⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7340 u47 47),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4572 u42 42) u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1470 u31 31),Z5693,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R Z2452 u79 79),Z6825,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3467,(R Z7506 u104 104),Z3467,Z3467⟩⟩,⟨⟨(R u78 Z697 78),(R Z5129 u86 86),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1741,Z5819,Z1741,Z1741⟩,⟨(R u124 Z2701 124),Z6974,(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3737,Z7695,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4198 u87 87),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1069 117),(R (R Z5317 u42 42) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2001 u47 47),Z6302,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R (R Z2910 u104 104) u128 128),Z7198,(R (R Z2910 u104 104) u128 128),(R (R Z2910 u104 104) u128 128)⟩⟩,⟨⟨(R u78 Z269 78),(R (R Z4384 u42 42) u106 106),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1322,Z5530,Z1322,Z1322⟩,⟨(R Z2290 u106 106),(R (R Z6650 u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3205 u128 128),(R Z7395 u47 47),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u4 Z554 4),Z4628,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1499,Z5723,Z1499,Z1499⟩,⟨(R Z2502 u104 104),(R (R Z6862 u64 64) u128 128),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3546,(R (R Z7563 u64 64) u128 128),Z3546,Z3546⟩⟩,⟨⟨Z758,(R (R (R Z5152 u42 42) u86 86) u106 106),Z758,Z758⟩,⟨Z1802,Z5954,Z1802,Z1802⟩,⟨(R u53 Z2735 53),(R Z7019 u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3787,(R Z7733 u31 31),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4248 u87 87),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1150 u31 31),(R (R Z5363 u42 42) u106 106),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨Z2039,(R Z6378 u104 104),Z2039,Z2039⟩,⟨(R u121 Z2934 121),(R (R Z7247 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z345 4),Z4496,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1364 u31 31),Z5566,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2346,Z6716,Z2346,Z2346⟩,⟨Z3331,(R Z7444 u31 31),Z3331,Z3331⟩⟩,⟨⟨(R u68 Z590 68),Z4706,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z5759 u42 42) u106 106),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2598,Z6907,Z2598,Z2598⟩,⟨Z3596,Z7639,Z3596,Z3596⟩⟩,⟨⟨Z882,(R Z5189 u86 86),Z882,Z882⟩,⟨(R u4 Z1834 4),(R (R Z6026 u64 64) u128 128),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2752 117),(R (R Z7052 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3831,(R (R Z7768 u64 64) u128 128),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4280,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R (R Z1231 u86 86) u87 87),Z5407,(R (R Z1231 u86 86) u87 87),(R (R Z1231 u86 86) u87 87)⟩,⟨(R u121 Z2128 121),(R Z6471 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3010 57),(R Z7287 u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4540,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1392 u123 123),(R (R Z5665 u42 42) u106 106),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u78 Z2390 78),Z6775,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3380,(R Z7471 u47 47),Z3380,Z3380⟩⟩,⟨⟨(R u78 Z681 78),(R Z5074 u86 86),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z5779 u42 42) u106 106),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2649,(R (R Z6931 u64 64) u128 128),Z2649,Z2649⟩,⟨Z3686,(R Z7661 u104 104),Z3686,Z3686⟩⟩,⟨⟨Z958,(R Z5256 u87 87),Z958,Z958⟩,⟨(R u117 Z1903 117),Z6114,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2785 117),(R (R Z7117 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3880,Z7799,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4162 u86 86),(R (R (R Z7842 u64 64) u104 104) u128 128),(R u65 Z21 65)⟩,⟨(R u68 Z1006 68),(R Z5288 u87 87),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1955,(R (R Z6232 u64 64) u128 128),Z1955,Z1955⟩,⟨(R Z2857 u87 87),Z7184,(R Z2857 u87 87),(R Z2857 u87 87)⟩⟩,⟨⟨(R u65 Z213 65),Z4342,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1300,Z5476,Z1300,Z1300⟩,⟨(R Z2240 u123 123),(R (R Z6577 u31 31) u104 104),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7361 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u15 Z506 15),(R (R Z4576 u42 42) u106 106),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1474,Z5700,Z1474,Z1474⟩,⟨Z2467,Z6835,Z2467,Z2467⟩,⟨Z3495,Z7518,Z3495,Z3495⟩⟩,⟨⟨(R u78 Z701 78),(R Z5134 u86 86),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1761,Z5839,Z1761,Z1761⟩,⟨(R u124 Z2709 124),(R (R Z6991 u64 64) u128 128),(R u124 Z2709 124),(R u124 Z2709 124)⟩,⟨Z3749,(R Z7703 u31 31),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4210 u87 87),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1087,Z5331,Z1087,Z1087⟩,⟨Z2018,Z6322,Z2018,Z2018⟩,⟨(R u57 Z2917 57),(R Z7212 u47 47),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u15 Z301 15),Z4406,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1329,Z5540,Z1329,Z1329⟩,⟨(R Z2319 u47 47),(R Z6666 u104 104),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3209,(R Z7402 u31 31),Z3209,Z3209⟩⟩,⟨⟨(R u4 Z561 4),Z4658,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1504 32),Z5736,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6874,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3566,Z7586,Z3566,Z3566⟩⟩,⟨⟨(R u78 Z797 78),(R Z5158 u86 86),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1813,Z5970,Z1813,Z1813⟩,⟨(R u117 Z2739 117),(R (R (R Z7026 u64 64) u104 104) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3797,(R (R (R Z7740 u31 31) u64 64) u128 128),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4256,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1155 u31 31),(R (R Z5373 u42 42) u106 106),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2050,(R (R Z6400 u64 64) u128 128),Z2050,Z2050⟩,⟨(R u121 Z2944 121),(R Z7261 u31 31),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4508,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1369,Z5573,Z1369,Z1369⟩,⟨Z2351,(R (R Z6730 u64 64) u128 128),Z2351,Z2351⟩,⟨Z3341,(R Z7454 u31 31),Z3341,Z3341⟩⟩,⟨⟨(R u15 Z615 15),Z4730,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R (R Z1602 u79 79) u96 96),(R (R Z5763 u42 42) u106 106),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2602,(R Z6911 u104 104),Z2602,Z2602⟩,⟨Z3617,(R Z7643 u31 31),Z3617,Z3617⟩⟩,⟨⟨Z890,(R Z5210 u87 87),Z890,Z890⟩,⟨(R u68 Z1848 68),Z6038,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2756 53),Z7071,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3840,(R (R (R Z7781 u31 31) u64 64) u128 128),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4288,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1235,Z5423,Z1235,Z1235⟩,⟨(R Z2210 u47 47),(R (R Z6490 u64 64) u128 128),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3014 57),(R (R Z7292 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4554 u42 42) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 Z1405 32),(R (R Z5670 u42 42) u106 106),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2429,(R Z6784 u31 31),Z2429,Z2429⟩,⟨Z3413,(R (R Z7476 u47 47) u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z685 78),(R Z5081 u86 86),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u65 Z1689 65),(R (R Z5785 u42 42) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2663 u123 123),(R Z6937 u31 31),(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3696,(R (R Z7672 u64 64) u128 128),Z3696,Z3696⟩⟩,⟨⟨(R Z968 u87 87),(R Z5263 u87 87),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u117 Z1911 117),Z6154,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2807 53),Z7132,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3884,(R (R Z7805 u47 47) u104 104),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4176 u86 86),(R (R Z7851 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u68 Z1013 68),(R Z5296 u87 87),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1972 u104 104),Z6254,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2881 u64 64),Z7190,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z225,Z4354,Z225,Z225⟩,⟨Z1308,Z5488,Z1308,Z1308⟩,⟨(R (R Z2266 u42 42) u60 60),(R (R (R Z6600 u31 31) u64 64) u128 128),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨Z3175,Z7373,Z3175,Z3175⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4586 u42 42) u106 106),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1479,(R (R Z5709 u42 42) u106 106),Z1479,Z1479⟩,⟨(R (R Z2477 u47 47) u64 64),Z6843,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3530,Z7526,Z3530,Z3530⟩⟩,⟨⟨(R u15 Z706 15),(R Z5139 u86 86),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1765,Z5848,Z1765,Z1765⟩,⟨(R u53 Z2724 53),(R (R Z7000 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3761,(R (R Z7711 u64 64) u128 128),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4220 u87 87),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1095,Z5339,Z1095,Z1095⟩,⟨(R Z2024 u104 104),Z6342,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z2922 57),Z7231,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z329 u79 79),Z4472,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1336,(R (R Z5545 u42 42) u106 106),Z1336,Z1336⟩,⟨Z2323,(R (R Z6686 u64 64) u128 128),Z2323,Z2323⟩,⟨(R (R (R Z3234 u31 31) u47 47) u64 64),(R Z7425 u31 31),(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z574 68),Z4678,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1511 32),Z5742,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3577,(R (R (R Z7604 u31 31) u64 64) u128 128),Z3577,Z3577⟩⟩,⟨⟨(R u1 Z823 1),(R Z5170 u86 86),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1817,Z5986,Z1817,Z1817⟩,⟨(R u117 Z2743 117),Z7032,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3806,(R (R Z7753 u64 64) u128 128),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4267,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u32 Z1187 32),(R (R Z5378 u42 42) u106 106),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2056,Z6434,Z2056,Z2056⟩,⟨(R u57 Z2953 57),Z7268,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4516 u42 42) u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1375,(R (R Z5653 u42 42) u106 106),Z1375,Z1375⟩,⟨Z2376,(R Z6742 u104 104),Z2376,Z2376⟩,⟨Z3355,(R (R Z7458 u31 31) u47 47),Z3355,Z3355⟩⟩,⟨⟨(R u78 Z633 78),(R (R (R (R Z5063 u42 42) u86 86) u87 87) u106 106),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1617 32),(R (R Z5768 u42 42) u106 106),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2609,Z6917,Z2609,Z2609⟩,⟨Z3637,(R Z7649 u47 47),Z3637,Z3637⟩⟩,⟨⟨(R Z913 u86 86),(R (R (R Z5225 u42 42) u87 87) u106 106),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u68 Z1860 68),Z6062,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2760 53),Z7087,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3868,(R (R (R (R Z7786 u31 31) u64 64) u104 104) u128 128),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4296,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 Z1265 121),Z5448,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2217,(R Z6509 u104 104),Z2217,Z2217⟩,⟨(R u124 Z3094 124),(R Z7298 u31 31),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4560 u42 42) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u124 Z1424 124),Z5680,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2435,(R Z6800 u104 104),Z2435,Z2435⟩,⟨Z3420,(R (R Z7485 u64 64) u128 128),Z3420,Z3420⟩⟩,⟨⟨(R u78 Z689 78),(R (R (R Z5092 u42 42) u86 86) u106 106),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u65 Z1700 65),Z5798,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2679,(R Z6943 u47 47),Z2679,Z2679⟩,⟨Z3725,(R (R (R Z7677 u64 64) u104 104) u128 128),Z3725,Z3725⟩⟩,⟨⟨(R u4 Z976 4),(R (R (R Z5269 u42 42) u87 87) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1919,Z6174,Z1919,Z1919⟩,⟨(R u53 Z2817 53),(R Z7146 u104 104),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3914,(R (R Z7814 u64 64) u128 128),Z3914,Z3914⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4130 u86 86),(R (R (R Z7831 u47 47) u64 64) u128 128),(R u1 Z9 1)⟩,⟨(R u4 Z986 4),(R (R (R Z5276 u42 42) u87 87) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1935,(R Z6210 u104 104),Z1935,Z1935⟩,⟨(R u53 Z2822 53),(R (R Z7172 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z182 1),Z4312,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u121 Z1276 121),(R (R Z5465 u42 42) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2226,Z6542,Z2226,Z2226⟩,⟨(R u124 (R Z3102 u123 123) 124),(R (R Z7306 u64 64) u128 128),(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R Z4567 u42 42) u106 106),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R Z1441 u96 96),Z5688,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R Z2449 u79 79),Z6821,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3460,(R (R Z7500 u64 64) u128 128),Z3460,Z3460⟩⟩,⟨⟨(R u78 Z694 78),(R Z5111 u86 86),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1735,Z5807,Z1735,Z1735⟩,⟨(R u124 Z2697 124),(R Z6965 u104 104),(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3732,(R (R Z7687 u64 64) u128 128),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4190 u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1032 53),(R Z5308 u87 87),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1977,(R (R Z6290 u64 64) u128 128),Z1977,Z1977⟩,⟨(R Z2907 u128 128),Z7195,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R Z253 u14 14),Z4376,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1317,(R (R Z5522 u42 42) u106 106),Z1317,Z1317⟩,⟨(R u124 Z2278 124),(R Z6630 u104 104),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R Z3182 u64 64),(R (R Z7391 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z546,Z4616,Z546,Z546⟩,⟨Z1496,(R (R Z5715 u42 42) u106 106),Z1496,Z1496⟩,⟨Z2487,(R (R (R Z6855 u31 31) u64 64) u128 128),Z2487,Z2487⟩,⟨Z3539,Z7541,Z3539,Z3539⟩⟩,⟨⟨(R (R (R u15 Z729 15) u31 31) u47 47),(R (R (R Z5149 u42 42) u86 86) u106 106),(R (R (R u15 Z729 15) u31 31) u47 47),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,⟨Z1789,Z5859,Z1789,Z1789⟩,⟨(R u53 Z2729 53),Z7012,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3778,(R (R Z7729 u64 64) u128 128),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4234 u87 87),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1130,Z5357,Z1130,Z1130⟩,⟨Z2032,Z6362,Z2032,Z2032⟩,⟨(R u121 Z2931 121),(R Z7242 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z339 4),Z4488,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1341,Z5557,Z1341,Z1341⟩,⟨Z2342,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2342,Z2342⟩,⟨(R (R Z3259 u123 123) u128 128),Z7439,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨(R u68 Z586 68),Z4694,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1533,(R (R Z5754 u42 42) u106 106),Z1533,Z1533⟩,⟨Z2581,(R Z6895 u104 104),Z2581,Z2581⟩,⟨Z3593,(R (R Z7629 u64 64) u128 128),Z3593,Z3593⟩⟩,⟨⟨Z859,(R Z5183 u86 86),Z859,Z859⟩,⟨(R u4 Z1828 4),Z6010,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2749 117),Z7037,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3828,(R (R Z7765 u64 64) u128 128),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4275 u42 42) u106 106),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1205,Z5399,Z1205,Z1205⟩,⟨(R u121 Z2123 121),(R Z6457 u31 31),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2977 121),(R (R Z7280 u47 47) u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z387,Z4532,Z387,Z387⟩,⟨(R Z1389 u123 123),Z5662,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u78 Z2384 78),(R Z6758 u104 104),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3375,(R Z7468 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z5069 u86 86) u87 87),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R Z5775 u42 42) u106 106),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨Z2634,Z6925,Z2634,Z2634⟩,⟨Z3680,(R (R Z7657 u31 31) u47 47),Z3680,Z3680⟩⟩,⟨⟨Z935,(R Z5251 u87 87),Z935,Z935⟩,⟨(R u53 Z1879 53),(R (R Z6098 u64 64) u128 128),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2781 117),(R Z7112 u104 104),(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3877,(R (R (R Z7793 u31 31) u64 64) u128 128),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4148 u86 86),(R (R Z7837 u47 47) u104 104),(R u1 Z14 1)⟩,⟨(R u68 Z999 68),(R Z5283 u87 87),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1942,(R Z6222 u47 47),Z1942,Z1942⟩,⟨(R u117 Z2843 117),(R Z7179 u31 31),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z207 65),Z4328,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1282,(R (R Z5471 u42 42) u106 106),Z1282,Z1282⟩,⟨(R Z2236 u123 123),(R (R Z6565 u64 64) u128 128),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7342 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z493,(R (R Z4573 u42 42) u106 106),Z493,Z493⟩,⟨(R Z1471 u31 31),Z5694,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R Z2453 u79 79),(R (R Z6828 u64 64) u128 128),(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3489,Z7507,Z3489,Z3489⟩⟩,⟨⟨(R u78 Z698 78),(R Z5130 u86 86),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1744,Z5821,Z1744,Z1744⟩,⟨(R u124 Z2703 124),(R Z6976 u104 104),(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3738,(R (R Z7696 u64 64) u128 128),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4200 u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1070 u86 86) u87 87),Z5325,(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R Z2003 u47 47),Z6306,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R (R Z2911 u104 104) u128 128),(R Z7199 u47 47),(R (R Z2911 u104 104) u128 128),(R (R Z2911 u104 104) u128 128)⟩⟩,⟨⟨(R Z277 u86 86),Z4394,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1325,(R (R Z5532 u42 42) u106 106),Z1325,Z1325⟩,⟨Z2295,(R Z6654 u104 104),Z2295,Z2295⟩,⟨(R Z3206 u128 128),(R (R (R Z7396 u47 47) u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u4 Z555 4),Z4634,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1500,Z5730,Z1500,Z1500⟩,⟨(R (R Z2504 u104 104) u128 128),(R (R Z6868 u64 64) u128 128),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3550,Z7567,Z3550,Z3550⟩⟩,⟨⟨(R u15 Z765 15),(R (R (R Z5153 u42 42) u86 86) u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1803,Z5958,Z1803,Z1803⟩,⟨(R u53 Z2736 53),(R (R Z7021 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3789,(R (R Z7735 u31 31) u104 104),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4250 u87 87),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1151 u31 31),Z5366,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2044,Z6386,Z2044,Z2044⟩,⟨(R u121 Z2939 121),(R Z7248 u31 31),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4498,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1366 u31 31),Z5568,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2347,Z6719,Z2347,Z2347⟩,⟨Z3335,(R Z7447 u104 104),Z3335,Z3335⟩⟩,⟨⟨(R u68 Z592 68),Z4714,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1592,(R (R Z5760 u42 42) u106 106),Z1592,Z1592⟩,⟨Z2599,(R Z6908 u31 31),Z2599,Z2599⟩,⟨Z3613,(R Z7640 u47 47),Z3613,Z3613⟩⟩,⟨⟨Z885,(R Z5192 u86 86),Z885,Z885⟩,⟨(R u4 Z1836 4),(R (R Z6028 u64 64) u128 128),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2753,Z7053,Z2753,Z2753⟩,⟨Z3832,(R Z7772 u31 31),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4282,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R (R (R Z1232 u86 86) u87 87) u96 96),Z5413,(R (R (R Z1232 u86 86) u87 87) u96 96),(R (R (R Z1232 u86 86) u87 87) u96 96)⟩,⟨(R Z2131 u106 106),Z6478,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z3011 57),(R (R Z7289 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4546,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1393 u123 123),(R (R Z5666 u42 42) u106 106),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u78 Z2394 78),Z6780,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3382,(R (R Z7473 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨(R u78 Z682 78),(R Z5076 u86 86),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1659,(R (R Z5781 u42 42) u106 106),Z1659,Z1659⟩,⟨Z2658,Z6932,Z2658,Z2658⟩,⟨Z3690,Z7663,Z3690,Z3690⟩⟩,⟨⟨(R Z964 u87 87),(R Z5257 u87 87),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u117 Z1905 117),Z6126,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2787 117),(R Z7122 u104 104),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3881,Z7801,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4166 u86 86),(R (R Z7845 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u68 Z1008 68),(R Z5290 u87 87),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1967,Z6234,Z1967,Z1967⟩,⟨Z2859,(R Z7185 u47 47),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z214 65),Z4344,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1302,Z5479,Z1302,Z1302⟩,⟨(R Z2241 u123 123),(R Z6586 u31 31),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7366 u31 31),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u15 Z512 15),(R (R Z4582 u42 42) u106 106),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1475,Z5703,Z1475,Z1475⟩,⟨Z2469,(R (R Z6838 u64 64) u128 128),Z2469,Z2469⟩,⟨Z3506,(R (R Z7521 u64 64) u128 128),Z3506,Z3506⟩⟩,⟨⟨(R u78 Z702 78),(R Z5136 u86 86),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R Z1762 u106 106),Z5841,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u124 Z2710 124),(R Z6992 u31 31),(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z3756,(R (R (R Z7704 u31 31) u64 64) u128 128),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4212 u87 87),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1088,Z5332,Z1088,Z1088⟩,⟨Z2020,(R Z6326 u104 104),Z2020,Z2020⟩,⟨(R u57 Z2918 57),Z7220,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z304,Z4414,Z304,Z304⟩,⟨Z1330,(R (R Z5542 u42 42) u106 106),Z1330,Z1330⟩,⟨Z2320,(R (R (R Z6670 u64 64) u104 104) u128 128),Z2320,Z2320⟩,⟨Z3211,Z7403,Z3211,Z3211⟩⟩,⟨⟨(R u4 Z563 4),Z4666,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1505,Z5737,Z1505,Z1505⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6877 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3568,(R (R Z7587 u64 64) u128 128),Z3568,Z3568⟩⟩,⟨⟨(R u78 Z799 78),(R Z5161 u86 86),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1814,Z5974,Z1814,Z1814⟩,⟨(R u117 Z2740 117),Z7027,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3799,Z7744,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4258,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1182,(R (R Z5374 u42 42) u106 106),Z1182,Z1182⟩,⟨Z2052,Z6410,Z2052,Z2052⟩,⟨(R (R u121 Z2945 121) u123 123),(R (R Z7262 u31 31) u47 47),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u4 Z353 4),Z4510,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1370,Z5576,Z1370,Z1370⟩,⟨Z2356,Z6733,Z2356,Z2356⟩,⟨Z3351,(R (R Z7455 u31 31) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R Z624 u14 14),(R (R Z5057 u86 86) u87 87),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R Z5764 u42 42) u106 106),(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨Z2606,Z6913,Z2606,Z2606⟩,⟨Z3619,Z7644,Z3619,Z3619⟩⟩,⟨⟨Z899,(R Z5213 u87 87),Z899,Z899⟩,⟨(R u68 Z1853 68),Z6042,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2757 53),(R Z7073 u31 31),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3854,(R (R Z7782 u31 31) u104 104),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4290,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u57 Z1239 57),Z5429,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2212 u47 47),(R (R Z6491 u64 64) u128 128),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3015 57),Z7293,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4556 u42 42) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1418 u60 60),(R (R Z5671 u42 42) u106 106),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2430,(R Z6787 u104 104),Z2430,Z2430⟩,⟨Z3415,(R (R (R Z7478 u64 64) u104 104) u128 128),Z3415,Z3415⟩⟩,⟨⟨(R u78 Z686 78),(R Z5084 u86 86),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u65 Z1692 65),(R (R Z5788 u42 42) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2665 u123 123),Z6938,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3719,(R Z7674 u104 104),Z3719,Z3719⟩⟩,⟨⟨(R Z969 u87 87),(R Z5264 u87 87),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u117 Z1913 117),Z6162,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2808 53),Z7133,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3885,(R (R (R Z7807 u64 64) u104 104) u128 128),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4182 u86 86),(R (R (R Z7852 u47 47) u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u68 Z1015 68),(R Z5299 u87 87),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1973 u104 104),(R Z6270 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2883 u64 64),Z7191,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z228,Z4356,Z228,Z228⟩,⟨Z1310,Z5492,Z1310,Z1310⟩,⟨(R Z2267 u60 60),Z6602,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3177,(R (R Z7376 u64 64) u128 128),Z3177,Z3177⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4588 u42 42) u106 106),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1484,(R (R Z5710 u42 42) u106 106),Z1484,Z1484⟩,⟨(R (R Z2478 u47 47) u64 64),(R Z6845 u47 47),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3531,Z7527,Z3531,Z3531⟩⟩,⟨⟨(R u15 Z707 15),(R Z5141 u86 86),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1773,Z5849,Z1773,Z1773⟩,⟨(R u53 Z2725 53),(R Z7005 u31 31),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3762,(R Z7719 u104 104),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4224 u87 87),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1098,Z5352,Z1098,Z1098⟩,⟨(R Z2025 u104 104),(R (R Z6346 u64 64) u128 128),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u57 Z2926 57),(R Z7232 u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z332 u79 79) u87 87),(R (R Z4474 u42 42) u106 106),(R (R Z332 u79 79) u87 87),(R (R Z332 u79 79) u87 87)⟩,⟨Z1337,(R (R Z5546 u42 42) u106 106),Z1337,Z1337⟩,⟨Z2325,(R Z6690 u47 47),Z2325,Z2325⟩,⟨(R (R (R Z3235 u31 31) u47 47) u64 64),(R Z7428 u104 104),(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z577 68),Z4686,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1513 32),Z5746,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6883 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3583,Z7608,Z3583,Z3583⟩⟩,⟨⟨(R u65 Z840 65),(R Z5173 u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1818,Z5990,Z1818,Z1818⟩,⟨(R u117 Z2744 117),(R (R Z7033 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3809,(R (R Z7756 u47 47) u104 104),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4268,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u32 Z1191 32),(R (R Z5380 u42 42) u106 106),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2083,Z6442,Z2083,Z2083⟩,⟨(R u57 Z2955 57),(R (R Z7271 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4520,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1378,Z5656,Z1378,Z1378⟩,⟨Z2377,Z6744,Z2377,Z2377⟩,⟨Z3357,(R (R (R Z7460 u31 31) u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z5064 u86 86) u87 87),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 Z1618 32),(R (R Z5769 u42 42) u106 106),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2610,Z6920,Z2610,Z2610⟩,⟨Z3641,(R (R Z7651 u64 64) u128 128),Z3641,Z3641⟩⟩,⟨⟨Z914,(R Z5247 u87 87),Z914,Z914⟩,⟨(R u68 Z1864 68),(R Z6077 u104 104),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2761 53),Z7091,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3873,(R Z7787 u31 31),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z175,Z4298,Z175,Z175⟩,⟨(R u121 Z1268 121),Z5452,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2219,Z6518,Z2219,Z2219⟩,⟨(R u124 Z3098 124),Z7299,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4561 u42 42) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u124 Z1429 124),Z5681,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2438,Z6801,Z2438,Z2438⟩,⟨Z3422,(R (R (R Z7487 u47 47) u64 64) u128 128),Z3422,Z3422⟩⟩,⟨⟨(R u78 Z690 78),(R Z5103 u86 86),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u65 Z1703 65),Z5800,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2689,(R (R Z6945 u64 64) u128 128),Z2689,Z2689⟩,⟨Z3726,Z7678,Z3726,Z3726⟩⟩,⟨⟨(R u4 Z978 4),(R (R (R Z5270 u42 42) u87 87) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1924,Z6182,Z1924,Z1924⟩,⟨(R u53 Z2818 53),(R (R (R Z7162 u64 64) u104 104) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨(R (R Z4122 u86 86) u87 87),(R Z7821 u104 104),(R (R Z4122 u86 86) u87 87),(R (R Z4122 u86 86) u87 87)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4134 u86 86),(R (R Z7832 u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R u4 Z987 4),(R Z5277 u87 87),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1937,Z6214,Z1937,Z1937⟩,⟨(R u117 Z2833 117),Z7173,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u1 Z186 1),Z4314,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 Z1277 121),(R (R Z5466 u42 42) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2228,(R Z6546 u104 104),Z2228,Z2228⟩,⟨(R (R u124 (R Z3103 u123 123) 124) u128 128),(R Z7334 u31 31),(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4568 u42 42) u106 106),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1447,Z5689,Z1447,Z1447⟩,⟨(R Z2450 u79 79),(R Z6823 u104 104),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3462,Z7502,Z3462,Z3462⟩⟩,⟨⟨(R u78 Z695 78),(R Z5127 u86 86),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R Z1736 u42 42),Z5812,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2699,(R (R Z6970 u64 64) u128 128),Z2699,Z2699⟩,⟨Z3733,(R Z7691 u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4192 u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1038 53),(R Z5309 u87 87),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1984,(R (R Z6292 u64 64) u128 128),Z1984,Z1984⟩,⟨(R Z2908 u104 104),(R Z7196 u104 104),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R Z254 u14 14),Z4380,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1319,Z5525,Z1319,Z1319⟩,⟨(R u124 Z2285 124),Z6638,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3183,(R Z7392 u47 47),Z3183,Z3183⟩⟩,⟨⟨(R u4 Z548 4),Z4624,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1497,(R (R Z5716 u42 42) u106 106),Z1497,Z1497⟩,⟨Z2493,Z6859,Z2493,Z2493⟩,⟨Z3540,(R (R Z7545 u64 64) u128 128),Z3540,Z3540⟩⟩,⟨⟨(R (R (R u15 Z730 15) u31 31) u47 47),(R (R (R Z5150 u42 42) u86 86) u106 106),(R (R (R u15 Z730 15) u31 31) u47 47),(R (R (R u15 Z730 15) u31 31) u47 47)⟩,⟨Z1792,Z5862,Z1792,Z1792⟩,⟨(R u53 Z2731 53),(R (R Z7015 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3780,(R (R (R Z7731 u47 47) u64 64) u128 128),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4238 u87 87),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1132,Z5359,Z1132,Z1132⟩,⟨Z2033,Z6370,Z2033,Z2033⟩,⟨(R u121 Z2932 121),Z7243,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4490,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1349,Z5562,Z1349,Z1349⟩,⟨Z2344,(R (R (R Z6708 u47 47) u64 64) u128 128),Z2344,Z2344⟩,⟨(R (R Z3260 u123 123) u128 128),Z7440,(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨(R u68 Z587 68),Z4702,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u78 Z1536 78),(R (R Z5755 u42 42) u106 106),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2582,(R (R Z6900 u64 64) u128 128),Z2582,Z2582⟩,⟨Z3594,(R Z7634 u31 31),Z3594,Z3594⟩⟩,⟨⟨Z864,(R Z5186 u86 86),Z864,Z864⟩,⟨(R u4 Z1831 4),Z6014,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2750 117),Z7038,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3829,(R Z7766 u47 47),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4276 u42 42) u106 106),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R (R (R Z1229 u86 86) u87 87) u96 96),Z5401,(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R (R Z1229 u86 86) u87 87) u96 96)⟩,⟨(R u121 Z2125 121),(R Z6469 u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2979 121),(R (R (R Z7282 u64 64) u104 104) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4536,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1390 u123 123),(R (R Z5663 u42 42) u106 106),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2388,Z6760,Z2388,Z2388⟩,⟨Z3376,Z7469,Z3376,Z3376⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z5071 u86 86) u87 87),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R Z5777 u42 42) u106 106),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨Z2635,(R Z6926 u104 104),Z2635,Z2635⟩,⟨Z3682,(R Z7658 u31 31),Z3682,Z3682⟩⟩,⟨⟨Z943,(R Z5253 u87 87),Z943,Z943⟩,⟨(R u53 Z1885 53),(R (R Z6100 u64 64) u128 128),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2782 117),Z7114,(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3878,(R (R (R (R Z7795 u31 31) u47 47) u64 64) u128 128),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4150 u42 42) u86 86) u106 106),(R (R (R Z7839 u64 64) u104 104) u128 128),(R u1 Z16 1)⟩,⟨(R u68 Z1002 68),(R Z5285 u87 87),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1943,Z6226,Z1943,Z1943⟩,⟨(R u117 Z2844 117),Z7180,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4330 u42 42) u106 106),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1288,(R (R Z5472 u42 42) u106 106),Z1288,Z1288⟩,⟨(R Z2238 u123 123),(R (R Z6566 u64 64) u128 128),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7349,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 Z500 15),(R (R Z4574 u42 42) u106 106),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1472,Z5696,Z1472,Z1472⟩,⟨Z2454,Z6831,Z2454,Z2454⟩,⟨Z3491,Z7508,Z3491,Z3491⟩⟩,⟨⟨(R u78 Z699 78),(R Z5131 u86 86),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1750,Z5833,Z1750,Z1750⟩,⟨(R u124 Z2706 124),(R (R Z6981 u64 64) u128 128),(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3739,(R (R Z7699 u31 31) u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4206 u87 87),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1079,Z5328,Z1079,Z1079⟩,⟨Z2014,Z6310,Z2014,Z2014⟩,⟨(R u57 Z2914 57),Z7200,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z281,Z4398,Z281,Z281⟩,⟨Z1326,Z5535,Z1326,Z1326⟩,⟨(R Z2316 u47 47),(R Z6658 u104 104),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R Z3207 u128 128),(R (R Z7397 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u4 Z557 4),Z4644,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1501 32),Z5732,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R (R Z2505 u104 104) u128 128),(R (R Z6871 u47 47) u104 104),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3551,Z7576,Z3551,Z3551⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R (R (R Z5155 u42 42) u86 86) u106 106),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1805,Z5962,Z1805,Z1805⟩,⟨(R u117 Z2737 117),(R Z7023 u104 104),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3791,(R Z7737 u31 31),Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4252 u87 87),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1153 u31 31),Z5367,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2045,Z6394,Z2045,Z2045⟩,⟨(R u121 Z2942 121),Z7253,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4500,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1367 u31 31),Z5570,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2348,(R Z6725 u104 104),Z2348,Z2348⟩,⟨Z3337,Z7449,Z3337,Z3337⟩⟩,⟨⟨Z599,Z4716,Z599,Z599⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R Z5761 u42 42) u106 106),(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨Z2600,Z6909,Z2600,Z2600⟩,⟨Z3614,Z7641,Z3614,Z3614⟩⟩,⟨⟨Z888,(R Z5204 u87 87),Z888,Z888⟩,⟨(R u4 Z1837 4),Z6030,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2754 53),(R (R Z7067 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3835,(R (R (R Z7775 u31 31) u64 64) u128 128),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4284,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R (R Z1233 u87 87) u96 96),Z5414,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2189,Z6486,Z2189,Z2189⟩,⟨(R u57 Z3012 57),(R Z7290 u47 47),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4548,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1394,(R (R Z5667 u42 42) u106 106),Z1394,Z1394⟩,⟨(R Z2395 u106 106),Z6781,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3384,(R Z7474 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u78 Z683 78),(R (R (R Z5078 u42 42) u86 86) u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u1 Z1663 1),(R (R Z5782 u42 42) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2660 u123 123),Z6934,(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3691,(R (R Z7666 u64 64) u128 128),Z3691,Z3691⟩⟩,⟨⟨(R Z966 u87 87),(R (R (R Z5258 u42 42) u87 87) u106 106),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u117 Z1907 117),Z6130,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2805 u86 86),Z7124,(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3882,(R (R Z7802 u64 64) u128 128),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4170 u86 86),(R (R (R Z7847 u47 47) u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u68 Z1010 68),(R Z5291 u87 87),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1968,Z6238,Z1968,Z1968⟩,⟨Z2878,(R (R Z7187 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z218 65),Z4346,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1303,Z5481,Z1303,Z1303⟩,⟨Z2242,(R (R Z6590 u31 31) u47 47),Z2242,Z2242⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7367 u31 31) u47 47),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z517,(R (R Z4583 u42 42) u106 106),Z517,Z517⟩,⟨Z1476,Z5704,Z1476,Z1476⟩,⟨Z2472,(R Z6839 u31 31),Z2472,Z2472⟩,⟨Z3527,(R Z7522 u31 31),Z3527,Z3527⟩⟩,⟨⟨(R u78 Z703 78),(R Z5137 u86 86),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R Z1763 u106 106),Z5842,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2715,Z6997,Z2715,Z2715⟩,⟨Z3758,(R Z7706 u104 104),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z4214 u42 42) u87 87) u106 106),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1090,Z5333,Z1090,Z1090⟩,⟨Z2021,Z6330,Z2021,Z2021⟩,⟨(R u57 Z2920 57),(R (R Z7226 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z311,Z4416,Z311,Z311⟩,⟨Z1331,(R (R Z5543 u42 42) u106 106),Z1331,Z1331⟩,⟨(R Z2321 u47 47),Z6674,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7410 u64 64) u128 128),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z564 4),Z4668,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1507,Z5739,Z1507,Z1507⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6878 u47 47),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3574,(R (R Z7596 u64 64) u128 128),Z3574,Z3574⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z5165 u86 86),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1815,Z5978,Z1815,Z1815⟩,⟨(R u117 Z2741 117),(R (R Z7030 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3801,(R Z7745 u47 47),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4260,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u32 Z1184 32),(R (R Z5375 u42 42) u106 106),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2053,Z6422,Z2053,Z2053⟩,⟨Z2946,(R (R (R Z7264 u31 31) u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z361 68),Z4512,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1372,Z5582,Z1372,Z1372⟩,⟨Z2362,Z6734,Z2362,Z2362⟩,⟨Z3352,(R Z7456 u31 31),Z3352,Z3352⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z5061 u86 86) u87 87),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R Z5766 u42 42) u106 106),(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨Z2607,(R Z6914 u47 47),Z2607,Z2607⟩,⟨Z3620,(R Z7646 u104 104),Z3620,Z3620⟩⟩,⟨⟨Z905,(R Z5214 u87 87),Z905,Z905⟩,⟨(R u68 Z1854 68),Z6046,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2758 53),Z7078,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3861,(R (R Z7783 u31 31) u104 104),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4292,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u57 Z1242 57),(R (R Z5444 u42 42) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2215 u47 47),(R (R Z6492 u64 64) u128 128),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u124 Z3092 124),Z7295,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4558 u42 42) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1422,Z5673,Z1422,Z1422⟩,⟨Z2432,Z6789,Z2432,Z2432⟩,⟨Z3417,(R (R Z7482 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R u78 Z687 78),(R Z5086 u86 86),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u65 Z1694 65),Z5792,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2666,(R Z6940 u104 104),Z2666,Z2666⟩,⟨Z3721,(R (R Z7675 u47 47) u104 104),Z3721,Z3721⟩⟩,⟨⟨Z970,(R Z5266 u87 87),Z970,Z970⟩,⟨(R u117 Z1914 117),(R (R Z6166 u64 64) u128 128),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2809 53),(R (R Z7136 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3886,(R (R Z7811 u64 64) u128 128),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4184 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1016 68),(R Z5302 u87 87),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1974 u104 104),Z6274,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2892,Z7192,Z2892,Z2892⟩⟩,⟨⟨(R Z249 u14 14),Z4362,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1313,Z5493,Z1313,Z1313⟩,⟨(R (R Z2268 u42 42) u60 60),(R Z6606 u104 104),(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨(R Z3179 u64 64),(R Z7384 u104 104),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z543,Z4598,Z543,Z543⟩,⟨Z1485,(R (R Z5711 u42 42) u106 106),Z1485,Z1485⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z6847 u64 64) u128 128),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3534,(R (R Z7530 u64 64) u128 128),Z3534,Z3534⟩⟩,⟨⟨(R u15 Z710 15),(R Z5144 u86 86),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1782,Z5852,Z1782,Z1782⟩,⟨(R u53 Z2726 53),(R (R Z7006 u31 31) u47 47),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3763,(R Z7721 u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z88,(R Z4226 u87 87),Z88,Z88⟩,⟨Z1099,(R (R Z5353 u42 42) u106 106),Z1099,Z1099⟩,⟨(R Z2026 u104 104),(R (R Z6348 u64 64) u128 128),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u57 Z2927 57),Z7234,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z333 u79 79) u87 87),(R (R Z4475 u42 42) u106 106),(R (R Z333 u79 79) u87 87),(R (R Z333 u79 79) u87 87)⟩,⟨Z1338,(R (R Z5547 u42 42) u106 106),Z1338,Z1338⟩,⟨Z2332,Z6694,Z2332,Z2332⟩,⟨(R (R Z3237 u31 31) u47 47),(R Z7431 u47 47),(R (R Z3237 u31 31) u47 47),(R (R Z3237 u31 31) u47 47)⟩⟩,⟨⟨(R u68 Z580 68),Z4688,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1515 32),Z5748,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2560,Z6884,Z2560,Z2560⟩,⟨Z3585,(R (R Z7611 u64 64) u128 128),Z3585,Z3585⟩⟩,⟨⟨(R u65 Z843 65),(R Z5174 u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1822 4),(R Z5994 u31 31),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2745 117),(R Z7034 u47 47),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3823,(R (R (R Z7758 u64 64) u104 104) u128 128),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4270,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u32 Z1197 32),(R (R Z5381 u42 42) u106 106),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u57 Z2095 57),(R (R Z6446 u64 64) u128 128),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u124 (R u121 Z2973 121) 124),Z7276,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u68 Z372 68),Z4524,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1379,Z5657,Z1379,Z1379⟩,⟨(R u78 Z2378 78),(R (R Z6747 u64 64) u128 128),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3359,(R Z7462 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z5065 u86 86) u87 87),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 Z1620 32),(R (R Z5770 u42 42) u106 106),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2611,Z6922,Z2611,Z2611⟩,⟨Z3644,(R Z7652 u31 31),Z3644,Z3644⟩⟩,⟨⟨(R Z915 u86 86),(R (R (R Z5248 u42 42) u87 87) u106 106),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R Z1865 u104 104),(R Z6078 u104 104),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u53 Z2762 53),Z7103,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3874,(R (R Z7788 u31 31) u47 47),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4306,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1270 121),(R (R Z5454 u42 42) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2220,Z6526,Z2220,Z2220⟩,⟨(R (R u124 (R Z3099 u123 123) 124) u128 128),(R Z7301 u104 104),(R (R u124 (R Z3099 u123 123) 124) u128 128),(R (R u124 (R Z3099 u123 123) 124) u128 128)⟩⟩,⟨⟨Z436,(R (R Z4563 u42 42) u106 106),Z436,Z436⟩,⟨(R u124 Z1430 124),Z5683,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2439,(R (R Z6805 u64 64) u128 128),Z2439,Z2439⟩,⟨Z3424,(R (R Z7488 u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨(R u78 Z691 78),(R (R (R Z5105 u42 42) u86 86) u106 106),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1706,Z5801,Z1706,Z1706⟩,⟨(R Z2692 u60 60),Z6947,(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3727,(R (R Z7681 u64 64) u128 128),Z3727,Z3727⟩⟩,⟨⟨(R u4 Z980 4),(R (R (R Z5272 u42 42) u87 87) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1928,Z6194,Z1928,Z1928⟩,⟨(R u53 Z2819 53),(R (R Z7166 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨(R (R Z4124 u86 86) u87 87),(R (R (R Z7822 u64 64) u104 104) u128 128),(R (R Z4124 u86 86) u87 87),(R (R Z4124 u86 86) u87 87)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34010 ok34010)

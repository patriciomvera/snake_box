import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s29970 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244381) (lf 90117) (lf 90117)) (node (lf 3959775267) (lf 1080983764853276718) (lf 3959775267) (lf 3959775267)) (node (lf 1071978771065127054) (lf 15234875406) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1958059) (lf 8560289131788860375062) (lf 1958059) (lf 1958059))) (node (node (lf 7379454317793767374980) (lf 1089582) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1098979476296319140) (lf 1008908577555300406) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9076798002144061571222) (lf 1022438072832983078) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056437) (lf 101166076067876) (lf 2056437) (lf 2056437))) (node (node (lf 12147925139) (lf 1080966174076698682) (lf 12147925139) (lf 12147925139)) (node (lf 12819308721) (lf 9371954898024021098554) (lf 12819308721) (lf 12819308721)) (node (lf 16980353229) (lf 8191237151226128269324) (lf 16980353229) (lf 16980353229)) (node (lf 1007707) (lf 118760544075846) (lf 1007707) (lf 1007707))) (node (node (lf 4228046863) (lf 1080987064931844192) (lf 4228046863) (lf 4228046863)) (node (lf 1663051) (lf 9150566962934502342742) (lf 1663051) (lf 1663051)) (node (lf 8707908163813707907236) (lf 84672327663636) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3309863))) (node (node (node (lf 1204359) (lf 3359083) (lf 1204359) (lf 1204359)) (node (lf 129753781928076) (lf 12080037940) (lf 129753781928076) (lf 129753781928076)) (node (lf 123709085556937) (lf 124804636344342) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175177933) (lf 8191210137324945391642) (lf 16175177933) (lf 16175177933))) (node (node (lf 1207006482650996740) (lf 139647037456430) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 66524279136309) (lf 17046683702) (lf 66524279136309) (lf 66524279136309)) (node (lf 123709622509721) (lf 124807857881148) (lf 123709622509721) (lf 123709622509721)) (node (lf 8121131061) (lf 118758396592166) (lf 8121131061) (lf 8121131061))) (node (node (lf 5972893719) (lf 14630469637) (lf 5972893719) (lf 5972893719)) (node (lf 1613893) (lf 131955086458956) (lf 1613893) (lf 1613893)) (node (lf 15101321431) (lf 7231799294908138962958) (lf 15101321431) (lf 15101321431)) (node (lf 2089087) (lf 127558113624156) (lf 2089087) (lf 2089087))) (node (node (lf 1351717) (lf 1135039056419192944) (lf 1351717) (lf 1351717)) (node (lf 1679437) (lf 9298239996915272777818) (lf 1679437) (lf 1679437)) (node (lf 9076870067985174806694) (lf 108861583835156) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3211577))) (node (node (node (lf 1351813) (lf 3424633) (lf 1351813) (lf 1351813)) (node (lf 1450129) (lf 9298077846437966217268) (lf 1450129) (lf 1450129)) (node (lf 14698569875) (lf 1022431474957811738) (lf 14698569875) (lf 14698569875)) (node (lf 17114734831) (lf 1044926379994693664) (lf 17114734831) (lf 17114734831))) (node (node (lf 5435957263) (lf 1135006071070359604) (lf 5435957263) (lf 5435957263)) (node (lf 1116994424494424216) (lf 1135033558256894006) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 50033349713947) (lf 1022438075651555408) (lf 50033349713947) (lf 50033349713947)) (node (lf 8523800631) (lf 12348522552) (lf 8523800631) (lf 8523800631))) (node (node (lf 12550627475) (lf 16643981319) (lf 12550627475) (lf 12550627475)) (node (lf 12027736542807803314182) (lf 136353804124246) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 53332555800609) (lf 855761998686978062) (lf 53332555800609) (lf 53332555800609)) (lf 3514795)) (node (node (lf 88859811084653856798556166) (lf 102258474139694) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121510062301381) (lf 9150666050922397696102) (lf 121510062301381) (lf 121510062301381)) (node (lf 132506789404841) (lf 882787994900365334) (lf 132506789404841) (lf 132506789404841)) (lf 3350935))) (node (node (node (lf 598057) (lf 3473791) (lf 598057) (lf 598057)) (node (lf 837768498751226002) (lf 8855419039062914973748) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 119311441748119) (lf 1859616) (lf 119311441748119) (lf 119311441748119)) (node (lf 1085498367919587536) (lf 1044942872669356064) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1812111379) (lf 126452897726518) (lf 1812111379) (lf 1812111379)) (node (lf 173726931304500) (lf 126456320278586) (lf 173726931304500) (lf 173726931304500)) (node (lf 9224371956382669815962) (lf 15571116136) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 13872496543863466033208) (lf 8117540274411494113342) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 2214813719) (lf 1135024762902249558) (lf 2214813719) (lf 2214813719)) (node (lf 5973286981) (lf 126459138850916) (lf 5973286981) (lf 5973286981)) (node (lf 827491) (lf 104463134605326) (lf 827491) (lf 827491)) (lf 3227925)) (node (node (lf 7046832169) (lf 13690830894) (lf 7046832169) (lf 7046832169)) (node (lf 16040730823) (lf 1022413881831981068) (lf 16040730823) (lf 16040730823)) (node (lf 892971) (lf 101165136543766) (lf 892971) (lf 892971)) (lf 3408215)))) (node (node (node (node (lf 548871) (lf 3490145) (lf 548871) (lf 548871)) (node (lf 1400971) (lf 1144037459110920238) (lf 1400971) (lf 1400971)) (node (lf 62127843418129) (lf 1022408384810631188) (lf 62127843418129) (lf 62127843418129)) (node (lf 2056363) (lf 855768595756744730) (lf 2056363) (lf 2056363))) (node (node (lf 9597722763) (lf 119855693643822) (lf 9597722763) (lf 9597722763)) (node (lf 1098979476296204436) (lf 13690830902) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1777753) (lf 1022431476434206768) (lf 1777753) (lf 1777753)) (node (lf 2023651) (lf 118758262374436) (lf 2023651) (lf 2023651))) (node (node (lf 3691192343) (lf 13690830853) (lf 3691192343) (lf 3691192343)) (node (lf 1556656) (lf 8855473085556978401338) (lf 1556656) (lf 1556656)) (node (lf 69825498701915) (lf 114358605185036) (lf 69825498701915) (lf 69825498701915)) (node (lf 2056411) (lf 8191327260602071187536) (lf 2056411) (lf 2056411))) (node (node (lf 10551960982613844508694) (lf 1035953267681312868) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 6107521091) (lf 9298167937122211463254) (lf 6107521091) (lf 6107521091)) (node (lf 57731273252903) (lf 972858889278324756) (lf 57731273252903) (lf 57731273252903)) (lf 3440943))) (node (node (node (lf 1335435) (lf 3375473) (lf 1335435) (lf 1335435)) (node (lf 26941189316623) (lf 1144013269854765108) (lf 26941189316623) (lf 26941189316623)) (node (lf 132506252353737) (lf 124804636573718) (lf 132506252353737) (lf 132506252353737)) (node (lf 1941733) (lf 8191345245313766752282) (lf 1941733) (lf 1941733))) (node (node (lf 1187981) (lf 12080685108) (lf 1187981) (lf 1187981)) (node (lf 66524279119897) (lf 1135024762163740726) (lf 66524279119897) (lf 66524279119897)) (node (lf 136904298930329) (lf 1859644) (lf 136904298930329) (lf 136904298930329)) (node (lf 16980582645) (lf 127554489745446) (lf 16980582645) (lf 16980582645))) (node (node (lf 3825475609) (lf 15033171973) (lf 3825475609) (lf 3825475609)) (node (lf 11953940559313576148996) (lf 9150566957436944203852) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 140202699612375) (lf 8191029986742780477454) (lf 140202699612375) (lf 140202699612375)) (lf 14093884496544365527102)) (node (node (lf 88255274414891845003001860) (lf 1135043453861691397) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535388872717) (lf 8486529217773582450784) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642343) (lf 122055723565076) (lf 66528037642343) (lf 66528037642343)) (lf 3359035))) (node (node (node (lf 188423) (lf 3219847) (lf 188423) (lf 188423)) (node (lf 16174686353) (lf 123157382692916) (lf 16174686353) (lf 16174686353)) (node (lf 48934106587159) (lf 15234973722) (lf 48934106587159) (lf 48934106587159)) (node (lf 2089199) (lf 882806686598234144) (lf 2089199) (lf 2089199))) (node (node (lf 3288604689) (lf 112159246352438) (lf 3288604689) (lf 3288604689)) (node (lf 94905178124558541550665754) (lf 1135043453861691446) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584816600607743361050) (lf 16846028880) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17114800375) (lf 118759604551736) (lf 17114800375) (lf 17114800375))) (node (node (lf 14698373275) (lf 16912449543) (lf 14698373275) (lf 14698373275)) (node (lf 127008023060679) (lf 125358956118106) (lf 127008023060679) (lf 127008023060679)) (node (lf 12986944728738600517664) (lf 990869989521358862) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3211529)) (node (node (lf 1035920284480454790) (lf 119852807667758) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130306155323533) (lf 9372063008604333998182) (lf 130306155323533) (lf 130306155323533)) (node (lf 136904835899561) (lf 1044917583901622294) (lf 136904835899561) (lf 136904835899561)) (lf 3260741))) (node (node (node (lf 1384583) (lf 112159246352389) (lf 1384583) (lf 1384583)) (node (lf 33538930286613) (lf 9371954894725486215220) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804250415303) (lf 124805576097828) (lf 135804250415303) (lf 135804250415303)) (node (lf 1085498367650955440) (lf 13288128544) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 12013707411) (lf 138547391594550) (lf 12013707411) (lf 12013707411)) (node (lf 34638576148527) (lf 139650460008506) (lf 34638576148527) (lf 34638576148527)) (node (lf 68725718605901) (lf 78074720927756) (lf 68725718605901) (lf 68725718605901)) (node (lf 136905641238745) (lf 127556100358206) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 2214780943) (lf 1008926172358901850) (lf 2214780943) (lf 2214780943)) (node (lf 7047159881) (lf 139653278580836) (lf 7047159881) (lf 7047159881)) (node (lf 1859779) (lf 8117504219226196017166) (lf 1859779) (lf 1859779)) (lf 3162391)) (node (node (lf 12416524455) (lf 14362001454) (lf 12416524455) (lf 12416524455)) (node (lf 16040730767) (lf 1022435872064864268) (lf 16040730767) (lf 16040730767)) (node (lf 811083) (lf 8191210135125922136086) (lf 811083) (lf 811083)) (lf 3178841)))) (node (node (node (node (lf 548883) (lf 3424613) (lf 548883) (lf 548883)) (node (lf 11879669901) (lf 1080990361923141678) (lf 11879669901) (lf 11879669901)) (node (lf 15101206733) (lf 1022421578950361108) (lf 15101206733) (lf 15101206733)) (node (lf 7584194661) (lf 1044919782924877850) (lf 7584194661) (lf 7584194661))) (node (node (lf 13624270987) (lf 131950321729582) (lf 13624270987) (lf 13624270987)) (node (lf 34638307680295) (lf 1144026463994478646) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526426882073) (lf 124806918275128) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056371) (lf 101166210285606) (lf 2056371) (lf 2056371))) (node (node (lf 83573018345606) (lf 981896878013235276) (lf 83573018345606) (lf 83573018345606)) (node (lf 5033730115) (lf 9298276008120105762874) (lf 5033730115) (lf 5033730115)) (node (lf 8523620447) (lf 122055186694156) (lf 8523620447) (lf 8523620447)) (node (lf 14020088513050675347516) (lf 120960238452816) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1297089471455625232) (lf 1117018060974129252) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 13758980291) (lf 8412724223781565628506) (lf 13758980291) (lf 13758980291)) (node (lf 131407277777063) (lf 91269397528596) (lf 131407277777063) (lf 131407277777063)) (lf 3244337))) (node (node (node (lf 1597603) (lf 3482023) (lf 1597603) (lf 1597603)) (node (lf 91277957943850287122137102) (lf 8855274923874838855732) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6107619411) (lf 1022439171270885398) (lf 6107619411) (lf 6107619411)) (node (lf 1957999) (lf 127553684439066) (lf 1957999) (lf 1957999))) (node (node (lf 3154255887) (lf 981883683739484212) (lf 3154255887) (lf 3154255887)) (node (lf 11511308765289750265880) (lf 1135026961187029046) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1117012018962432152) (lf 15235317828) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16980549813) (lf 108863462883376) (lf 16980549813) (lf 16980549813))) (node (node (lf 12416393367) (lf 15301910628) (lf 12416393367) (lf 12416393367)) (node (lf 918844288368394372) (lf 9298239989218691383372) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1843297) (lf 6789095451536813932558) (lf 1843297) (lf 1843297)) (lf 1148555360443678942)) (node (node (lf 12148088997) (lf 1144050653854679160) (lf 12148088997) (lf 12148088997)) (node (lf 100344237589254090412032012) (lf 9372081019704308629600) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 66527500738601) (lf 7010456384819777716246) (lf 66527500738601) (lf 66527500738601)) (lf 3506491))) (node (node (node (lf 1237127) (lf 3441021) (lf 1237127) (lf 1237127)) (node (lf 3959873587) (lf 136351522422836) (lf 3959873587) (lf 3959873587)) (node (lf 47834326425623) (lf 124806381305888) (lf 47834326425623) (lf 47834326425623)) (node (lf 13577312605488510992432) (lf 999900278654697504) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11879456911) (lf 1105974) (lf 11879456911) (lf 11879456911)) (node (lf 105015911276699) (lf 8265060181606887161914) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610379350171) (lf 15235481688) (lf 122610379350171) (lf 122610379350171)) (node (lf 17114783959) (lf 12751192124) (lf 17114783959) (lf 17114783959))) (node (node (lf 10403094669) (lf 17046683655) (lf 10403094669) (lf 10403094669)) (node (lf 15503909063) (lf 138553095848026) (lf 15503909063) (lf 15503909063)) (node (lf 123710025212113) (lf 90169483231246) (lf 123710025212113) (lf 123710025212113)) (lf 3326217)) (node (node (lf 2751782949) (lf 139646432886830) (lf 2751782949) (lf 2751782949)) (node (lf 8117504253868195217548) (lf 9372081032898448162936) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9150666052579048063144) (lf 7969741119849947774998) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3227975))) (node (node (node (lf 1384581) (lf 98965106622510) (lf 1384581) (lf 1384581)) (node (lf 101716973740197) (lf 9371972909123995729972) (lf 101716973740197) (lf 101716973740197)) (node (lf 122609976631447) (lf 1044959919126413348) (lf 122609976631447) (lf 122609976631447)) (node (lf 958515) (lf 999920069864292384) (lf 958515) (lf 958515))) (node (node (lf 14161207443) (lf 918836587625283642) (lf 14161207443) (lf 14161207443)) (node (lf 69823216705583) (lf 9298122885732774887482) (lf 69823216705583) (lf 69823216705583)) (node (lf 139103322218715) (lf 936825693675978764) (lf 139103322218715) (lf 139103322218715)) (node (lf 1121531563521933528) (lf 114362363281476) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 6375612431) (lf 1080983766396960858) (lf 6375612431) (lf 6375612431)) (node (lf 15638012103) (lf 139653412798566) (lf 15638012103) (lf 15638012103)) (node (lf 107598678076773038304280644) (lf 8191345238716696985614) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3211553)) (node (node (lf 15637749925) (lf 15435874350) (lf 15637749925) (lf 15637749925)) (node (lf 16040845511) (lf 15234859020) (lf 16040845511) (lf 16040845511)) (node (lf 1958125) (lf 8191246163922941165590) (lf 1958125) (lf 1958125)) (lf 3293529)))) (node (node (node (node (lf 1204357) (lf 3424615) (lf 1204357) (lf 1204357)) (node (lf 96768433094796) (lf 1144046255204073518) (lf 96768433094796) (lf 96768433094796)) (node (lf 16174948553) (lf 1044959918052671508) (lf 16174948553) (lf 16174948553)) (node (lf 7315693645) (lf 96767358402586) (lf 7315693645) (lf 7315693645))) (node (node (lf 1155085) (lf 138547391594542) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407757334) (lf 15301640246) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103972048137830297584074776) (lf 1044959920468590648) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 9224480056518695862450) (lf 8191210143922015158310) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1253401) (lf 1144026464598868044) (lf 1253401) (lf 1253401)) (node (lf 14161584323) (lf 119860458373196) (lf 14161584323) (lf 14161584323)) (node (lf 8523604055) (lf 5682272792713718054926) (lf 8523604055) (lf 8523604055)) (node (lf 139105000128748) (lf 120960775323736) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 11208532131) (lf 1117019160485757030) (lf 11208532131) (lf 11208532131)) (node (lf 1794251) (lf 9371972930014716657754) (lf 1794251) (lf 1794251)) (node (lf 9076870068535266394310) (lf 101165002326036) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3408183))) (node (node (node (lf 303109) (lf 3506547) (lf 303109) (lf 303109)) (node (lf 62125695688721) (lf 112162266251316) (lf 62125695688721) (lf 62125695688721)) (node (lf 14698602707) (lf 124804904779802) (lf 14698602707) (lf 14698602707)) (node (lf 8523735143) (lf 1044925280483049504) (lf 8523735143) (lf 8523735143))) (node (node (lf 1187857) (lf 1035926879268028468) (lf 1187857) (lf 1187857)) (node (lf 16711622837) (lf 1144037459110920246) (lf 16711622837) (lf 16711622837)) (node (lf 51133398278219) (lf 1044959921408114758) (lf 51133398278219) (lf 51133398278219)) (node (lf 8121147479) (lf 122057602613296) (lf 8121147479) (lf 8121147479))) (node (node (lf 14564139161) (lf 15436144742) (lf 14564139161) (lf 14564139161)) (node (lf 1026932878649892996) (lf 119861129461846) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 53332690018385) (lf 8191048001141289992206) (lf 53332690018385) (lf 53332690018385)) (lf 9408965512754617893054)) (node (node (lf 1368103) (lf 963869282075574318) (lf 1368103) (lf 1368103)) (node (lf 114912724082885) (lf 9372026978707803340900) (lf 114912724082885) (lf 114912724082885)) (node (lf 132506789404901) (lf 8559982887014198624278) (lf 132506789404901) (lf 132506789404901)) (lf 3244349))) (node (node (node (lf 598023) (lf 3359103) (lf 598023) (lf 598023)) (node (lf 12148170915) (lf 8265105214304626065460) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038939215052822) (lf 124809065988128) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 132507191877809) (lf 999903577189629984) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14027202705) (lf 123154228576310) (lf 14027202705) (lf 14027202705)) (node (lf 1126004372998013082) (lf 117660227125306) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9224371956933029675210) (lf 15235514460) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 66528305946681) (lf 14496235580) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10335977612) (lf 1035945571099918422) (lf 10335977612) (lf 10335977612)) (node (lf 5436416071) (lf 131956428636256) (lf 5436416071) (lf 5436416071)) (node (lf 123709958095064) (lf 8191183109130111352846) (lf 123709958095064) (lf 123709958095064)) (lf 3293453)) (node (node (lf 3288670245) (lf 1080966172666970158) (lf 3288670245) (lf 3288670245)) (node (lf 8707854109071898083468) (lf 1022401787203895308) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9150666052578913616040) (lf 7674674279463350894614) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3457357))) (node (node (node (lf 1646737) (lf 9060139054) (lf 1646737) (lf 1646737)) (node (lf 134702591025317) (lf 9150666023434607001652) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804653068439) (lf 1022421580158320678) (lf 135804653068439) (lf 135804653068439)) (node (lf 811059) (lf 15570108448) (lf 811059) (lf 811059))) (node (node (lf 1220629) (lf 981886982274367546) (lf 1220629) (lf 1220629)) (node (lf 8523341879) (lf 9298140900131284402234) (lf 8523341879) (lf 8523341879)) (node (lf 16980353243) (lf 91268860657676) (lf 16980353243) (lf 16980353243)) (node (lf 1121531562716496056) (lf 7969930297422576746566) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 6375563287) (lf 1135026961925505114) (lf 6375563287) (lf 6375563287)) (node (lf 14564335817) (lf 138555109113976) (lf 14564335817) (lf 14564335817)) (node (lf 134705812644005) (lf 127552879132686) (lf 134705812644005) (lf 134705812644005)) (lf 3195173)) (node (node (lf 1400875) (lf 17046683694) (lf 1400875) (lf 1400875)) (node (lf 1071978771065159878) (lf 124804099473422) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1941675) (lf 8191327228716233981974) (lf 1941675) (lf 1941675)) (lf 3440987))))) (node (node (node (node (node (lf 548869) (lf 3277149) (lf 548869) (lf 548869)) (node (lf 3959775243) (lf 1117012562409111598) (lf 3959775243) (lf 3959775243)) (node (lf 1071978770662473870) (lf 16845488142) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1859787) (lf 122055857782806) (lf 1859787) (lf 1859787))) (node (node (lf 1138699) (lf 1105966) (lf 1138699) (lf 1138699)) (node (lf 1098979476296319124) (lf 1116994970222805046) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9076770979996205891734) (lf 1044959919260631078) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007267) (lf 936838887815741476) (lf 2007267) (lf 2007267))) (node (node (lf 12147957909) (lf 1080966174210916410) (lf 12147957909) (lf 12147957909)) (node (lf 12752191664) (lf 8855464078357723643962) (lf 12752191664) (lf 12752191664)) (node (lf 1135030266232520908) (lf 107761535320076) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1007675) (lf 8191345269503022563398) (lf 1007675) (lf 1007675))) (node (node (lf 6375530511) (lf 1135030260460388448) (lf 6375530511) (lf 6375530511)) (node (lf 5167996995) (lf 9298140915524447191126) (lf 5167996995) (lf 5167996995)) (node (lf 9003056068993060733092) (lf 738671705165398036) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3326247))) (node (node (node (lf 1335431) (lf 3391851) (lf 1335431) (lf 1335431)) (node (lf 129754184581260) (lf 963869282075590708) (lf 129754184581260) (lf 129754184581260)) (node (lf 132506252353741) (lf 1022407285433204758) (lf 132506252353741) (lf 132506252353741)) (node (lf 1974509) (lf 104463939911706) (lf 1974509) (lf 1974509))) (node (node (lf 1155211) (lf 98964972421172) (lf 1155211) (lf 1155211)) (node (lf 66524279136297) (lf 981902372551442486) (lf 66524279136297) (lf 66524279136297)) (node (lf 136903762043081) (lf 124808529051708) (lf 136903762043081) (lf 136903762043081)) (node (lf 8389566565) (lf 8191345251910836518950) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214797333) (lf 14630821978) (lf 2214797333) (lf 2214797333)) (node (lf 55530505183301) (lf 136353133035596) (lf 55530505183301) (lf 55530505183301)) (node (lf 140202833862871) (lf 7305586271203111387150) (lf 140202833862871) (lf 140202833862871)) (node (lf 14093884496544902529118) (lf 127558247841886) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 55528894308389) (lf 1135039056553410672) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535388921925) (lf 9298276025712291807322) (lf 44535388921925) (lf 44535388921925)) (node (lf 1908841) (lf 114359142055956) (lf 1908841) (lf 1908841)) (lf 3227961))) (node (node (node (lf 1613957) (lf 3449251) (lf 1613957) (lf 1613957)) (node (lf 1974449) (lf 9371864822732938641460) (lf 1974449) (lf 1974449)) (node (lf 981902380672499858) (lf 1022435873004388378) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1974511) (lf 11140382752) (lf 1974511) (lf 1974511))) (node (node (lf 2214731789) (lf 1144013270325116980) (lf 2214731789) (lf 2214731789)) (node (lf 1531963) (lf 1144040757645852726) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357961290) (lf 1022439175163199568) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 7986798679) (lf 8191210153817619808312) (lf 7986798679) (lf 7986798679))) (node (node (lf 14698111123) (lf 16644104312) (lf 14698111123) (lf 14698111123)) (node (lf 98531217821732469624815622) (lf 138552827412566) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 53332555735073) (lf 882783596853854222) (lf 53332555735073) (lf 53332555735073)) (lf 3547567)) (node (node (lf 88859811120682653817520134) (lf 112155286749230) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130306155323589) (lf 9298240003512342544486) (lf 130306155323589) (lf 130306155323589)) (node (lf 136904835915977) (lf 972859988789952534) (lf 136904835915977) (lf 136904835915977)) (lf 3547567))) (node (node (node (lf 79791760605869320014184452) (lf 3506559) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1482805) (lf 9150566944242804670516) (lf 1482805) (lf 1482805)) (node (lf 122610110881991) (lf 2056224) (lf 122610110881991) (lf 122610110881991)) (node (lf 1085498367919587504) (lf 13153894432) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5570256915) (lf 131950321729590) (lf 5570256915) (lf 5570256915)) (node (lf 173731159187514) (lf 131953878499386) (lf 173731159187514) (lf 173731159187514)) (node (lf 1810525) (lf 639588115048153100) (lf 1810525) (lf 1810525)) (node (lf 136905775456473) (lf 118760007204926) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 2214813711) (lf 1144031961552699397) (lf 2214813711) (lf 2214813711)) (node (lf 7047028805) (lf 131956697071716) (lf 7047028805) (lf 7047028805)) (node (lf 843875) (lf 107761669537806) (lf 843875) (lf 843875)) (lf 3277077)) (node (node (lf 7046897705) (lf 1080976068271767598) (lf 7046897705) (lf 7046897705)) (node (lf 14027382927) (lf 1022418279878557708) (lf 14027382927) (lf 14027382927)) (node (lf 909411) (lf 972859988790181910) (lf 909411) (lf 909411)) (lf 3424599)))) (node (node (node (node (lf 155659) (lf 3514795) (lf 155659) (lf 155659)) (node (lf 12550758563) (lf 1117018059967332398) (lf 12550758563) (lf 12550758563)) (node (lf 62128917192777) (lf 1022413882368851988) (lf 62128917192777) (lf 62128917192777)) (node (lf 1663147) (lf 882790193923620890) (lf 1663147) (lf 1663147))) (node (node (lf 10403029131) (lf 119855827861550) (lf 10403029131) (lf 10403029131)) (node (lf 31339772796967) (lf 1026932871938015286) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332287348809) (lf 1022435874480783408) (lf 53332287348809) (lf 53332287348809)) (node (lf 2023635) (lf 122056797306916) (lf 2023635) (lf 2023635))) (node (node (lf 3691175955) (lf 13691297868) (lf 3691175955) (lf 3691175955)) (node (lf 1507504) (lf 9150666026733141884986) (lf 1507504) (lf 1507504)) (node (lf 6510338139) (lf 118756651761676) (lf 6510338139) (lf 6510338139)) (node (lf 2056379) (lf 8560262142076933308496) (lf 2056379) (lf 2056379))) (node (node (lf 10551960982613441822734) (lf 1080989263820882020) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 6107521035) (lf 9371954913417183887446) (lf 6107521035) (lf 6107521035)) (node (lf 108203214782563847118798918) (lf 9932374036) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457327))) (node (node (node (lf 1597579) (lf 3408241) (lf 1597579) (lf 1597579)) (node (lf 34637770711055) (lf 7527109350565335220276) (lf 34637770711055) (lf 34637770711055)) (node (lf 132506252353681) (lf 1022425977131155478) (lf 132506252353681) (lf 132506252353681)) (node (lf 16980484301) (lf 120956614574106) (lf 16980484301) (lf 16980484301))) (node (node (lf 13758505101) (lf 12080021511) (lf 13758505101) (lf 13758505101)) (node (lf 11511025036863824265240) (lf 1144031961552699446) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1117015867454570696) (lf 2056252) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16712114405) (lf 101166881374256) (lf 16712114405) (lf 16712114405))) (node (node (lf 5972959257) (lf 15033475168) (lf 5972959257) (lf 5972959257)) (node (lf 112713432342723) (lf 9371927886321861476428) (lf 112713432342723) (lf 112713432342723)) (node (lf 17114587355) (lf 8559964868217642598414) (lf 17114587355) (lf 17114587355)) (lf 115457101795695841518534718)) (node (node (lf 10773348927599102173188) (lf 1135043454465704056) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 51132727140365) (lf 8855464099248444571744) (lf 51132727140365) (lf 51132727140365)) (node (lf 62129454243881) (lf 127553281785876) (lf 62129454243881) (lf 62129454243881)) (lf 3391803))) (node (node (node (lf 319495) (lf 3375485) (lf 319495) (lf 319495)) (node (lf 1466419) (lf 125356405981236) (lf 1466419) (lf 1466419)) (node (lf 52232775721031) (lf 16845586458) (lf 52232775721031) (lf 52232775721031)) (node (lf 1974385) (lf 891813885987192864) (lf 1974385) (lf 1974385))) (node (node (lf 5436088337) (lf 442373) (lf 5436088337) (lf 5436088337)) (node (lf 94905178124558541550600218) (lf 1144050653250650166) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584825607806998102042) (lf 1022438076188426328) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16712130791) (lf 8191345261806441168952) (lf 16712130791) (lf 16712130791))) (node (node (lf 120409073868947) (lf 16912539772) (lf 120409073868947) (lf 120409073868947)) (node (lf 14430036163) (lf 126458467762266) (lf 14430036163) (lf 14430036163)) (node (lf 12986944728738600452128) (lf 999877188910317582) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3227913)) (node (node (lf 126455112851590) (lf 123151745204270) (lf 126455112851590) (lf 126455112851590)) (node (lf 121509793800333) (lf 9372081023002843512934) (lf 121509793800333) (lf 121509793800333)) (node (lf 136905372803273) (lf 10066591766) (lf 136905372803273) (lf 136905372803273)) (lf 3342661))) (node (node (node (lf 1646727) (lf 1105925) (lf 1646727) (lf 1646727)) (node (lf 31339638464533) (lf 8486529193584326639668) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441649815) (lf 1022424878559035428) (lf 119311441649815) (lf 119311441649815)) (node (lf 1085497268139327664) (lf 13959299104) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14161191059) (lf 138546787041287) (lf 14161191059) (lf 14161191059)) (node (lf 4228341815) (lf 8043744288718243676218) (lf 4228341815) (lf 4228341815)) (node (lf 68725987057741) (lf 7231790286609372577804) (lf 68725987057741) (lf 68725987057741)) (node (lf 136905641238713) (lf 8117459212916736180292) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 4228128791) (lf 1035947769988956250) (lf 4228128791) (lf 4228128791)) (node (lf 13490512069) (lf 131956831289446) (lf 13490512069) (lf 13490512069)) (node (lf 1859747) (lf 114358739402766) (lf 1859747) (lf 1859747)) (lf 3211543)) (node (node (lf 15637749927) (lf 14630469678) (lf 15637749927) (lf 15637749927)) (node (lf 14966939847) (lf 1022438071088152588) (lf 14966939847) (lf 14966939847)) (node (lf 811051) (lf 104463671476246) (lf 811051) (lf 811051)) (lf 3211609)))) (node (node (node (node (lf 548899) (lf 3457381) (lf 548899) (lf 548899)) (node (lf 11879620749) (lf 1135033558256893998) (lf 11879620749) (lf 11879620749)) (node (lf 16174948557) (lf 1022431474555158548) (lf 16174948557) (lf 16174948557)) (node (lf 8389533805) (lf 10335027226) (lf 8389533805) (lf 8389533805))) (node (node (lf 11476885643) (lf 131950455947310) (lf 11476885643) (lf 11476885643)) (node (lf 34638307581975) (lf 14362001462) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769417) (lf 1022425979412856888) (lf 66526963769417) (lf 66526963769417)) (node (lf 1859795) (lf 972868784883204134) (lf 1859795) (lf 1859795))) (node (node (lf 963853893275631750) (lf 1008918475777507404) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 5570601027) (lf 9372062984415078187066) (lf 5570601027) (lf 5570601027)) (node (lf 69825364451415) (lf 127552744914956) (lf 69825364451415) (lf 69825364451415)) (node (lf 14020088513050675216444) (lf 122059750096976) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1335331) (lf 1135032458745249797) (lf 1335331) (lf 1335331)) (node (lf 14698520779) (lf 9298167939321234718810) (lf 14698520779) (lf 14698520779)) (node (lf 128108608413863) (lf 96766955749396) (lf 128108608413863) (lf 128108608413863)) (lf 3260721))) (node (node (node (lf 7158066364012550996100) (lf 3391859) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 91277957943849737030778894) (lf 9150422829054728552500) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 6107586627) (lf 1044959918186889238) (lf 6107586627) (lf 6107586627)) (node (lf 7584211047) (lf 747687700647411744) (lf 7584211047) (lf 7584211047))) (node (node (lf 3154239499) (lf 981883683873701940) (lf 3154239499) (lf 3154239499)) (node (lf 11511308765289616048152) (lf 1144034160575987766) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9150593986187843141784) (lf 1022431477910601798) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16443547829) (lf 114361021104176) (lf 16443547829) (lf 16443547829))) (node (node (lf 14563877015) (lf 15301640199) (lf 14563877015) (lf 14563877015)) (node (lf 8412634141899923931268) (lf 9298276018015710412876) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 53332690051161) (lf 7010456380421731205134) (lf 53332690051161) (lf 53332690051161)) (lf 1148555360443678910)) (node (node (lf 15369314469) (lf 1144052852877934716) (lf 15369314469) (lf 15369314469)) (node (lf 100344827939109294114947084) (lf 9298194966416557129828) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66528037642313) (lf 7231817313704694988822) (lf 66528037642313) (lf 66528037642313)) (lf 3522875))) (node (node (node (lf 1368199) (lf 3473789) (lf 1368199) (lf 1368199)) (node (lf 3691405347) (lf 138550545711156) (lf 3691405347) (lf 3691405347)) (node (lf 52232641372183) (lf 15234203680) (lf 52232641372183) (lf 52232641372183)) (node (lf 13577312605488510795824) (lf 1044936275599491104) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14026940559) (lf 117656670355510) (lf 14026940559) (lf 14026940559)) (node (lf 105015911211163) (lf 8855355991966666555450) (lf 105015911211163) (lf 105015911211163)) (node (lf 121510733439131) (lf 16846094424) (lf 121510733439131) (lf 121510733439131)) (node (lf 16577781975) (lf 13153894460) (lf 16577781975) (lf 16577781975))) (node (node (lf 14832328853) (lf 17046757502) (lf 14832328853) (lf 14832328853)) (node (lf 8486466154191170060422) (lf 139652607492186) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123710025179345) (lf 7305658328797149446158) (lf 123710025179345) (lf 123710025179345)) (lf 3195149)) (node (node (lf 3288670247) (lf 12482723886) (lf 3288670247) (lf 3288670247)) (node (lf 8707800064226900869260) (lf 1022395190134030348) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8855486620552901755048) (lf 8191102048734865047574) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3260743))) (node (node (node (lf 1646725) (lf 3624255493) (lf 1646725) (lf 1646725)) (node (lf 101716973740181) (lf 8855473082258443518004) (lf 101716973740181) (lf 101716973740181)) (node (lf 118211661586583) (lf 15235055652) (lf 118211661586583) (lf 118211661586583)) (node (lf 974931) (lf 14764703776) (lf 974931) (lf 974931))) (node (node (lf 12013756563) (lf 12483338298) (lf 12013756563) (lf 12013756563)) (node (lf 8523341883) (lf 9371909862027747311674) (lf 8523341883) (lf 8523341883)) (node (lf 15101305051) (lf 999876089398689804) (lf 15101305051) (lf 15101305051)) (node (lf 1121531563521933496) (lf 8191345268403510935620) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 6375858209) (lf 1117012563281772634) (lf 6375858209) (lf 6375858209)) (node (lf 14027399365) (lf 136355548954736) (lf 14027399365) (lf 14027399365)) (node (lf 107598678076773038304280612) (lf 120955809267726) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3244321)) (node (node (lf 12416589993) (lf 16107044910) (lf 12416589993) (lf 12416589993)) (node (lf 14966907023) (lf 16845471756) (lf 14966907023) (lf 14966907023)) (node (lf 1941731) (lf 108861718052886) (lf 1941731) (lf 1941731)) (lf 3342681)))) (node (node (node (node (lf 1335429) (lf 3457383) (lf 1335429) (lf 1335429)) (node (lf 129754184630436) (lf 1135043453861691438) (lf 129754184630436) (lf 129754184630436)) (node (lf 16175079633) (lf 15234924564) (lf 16175079633) (lf 16175079633)) (node (lf 8389501005) (lf 7674674281662374150170) (lf 8389501005) (lf 8389501005))) (node (node (lf 1206973497100812292) (lf 138547525812270) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 93696104730988573316399126) (lf 16107044918) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12691900407449987383320) (lf 15235219512) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2007157) (lf 104464745218086) (lf 2007157) (lf 2007157))) (node (node (lf 1677910037) (lf 14362386518) (lf 1677910037) (lf 1677910037)) (node (lf 14161600707) (lf 123158993305676) (lf 14161600707) (lf 14161600707)) (node (lf 123710025195735) (lf 675618011578810382) (lf 123710025195735) (lf 123710025195735)) (node (lf 139105000128732) (lf 122060286967896) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 12013838499) (lf 1135033558861054054) (lf 12013838499) (lf 12013838499)) (node (lf 1663115) (lf 9150621008329054142554) (lf 1663115) (lf 1663115)) (node (lf 9076870068535266394278) (lf 936830091722719252) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424567))) (node (node (node (lf 565253) (lf 3252619) (lf 565253) (lf 565253)) (node (lf 1369121227842846736) (lf 8043699249423435006004) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 14430134467) (lf 1022413882771505178) (lf 14430134467) (lf 14430134467)) (node (lf 7449927727) (lf 11006148640) (lf 7449927727) (lf 7449927727))) (node (node (lf 1140973581) (lf 1080962875541815348) (lf 1140973581) (lf 1140973581)) (node (lf 136901614280873) (lf 1117018059967332406) (lf 136901614280873) (lf 136901614280873)) (node (lf 51133398278171) (lf 15235334214) (lf 51133398278171) (lf 51133398278171)) (node (lf 8121147447) (lf 127555160834096) (lf 8121147447) (lf 8121147447))) (node (node (lf 972878684850667668) (lf 16107217008) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1630279) (lf 123159664394326) (lf 1630279) (lf 1630279)) (node (lf 53332690018337) (lf 84671925010446) (lf 53332690018337) (lf 53332690018337)) (lf 3162371)) (node (node (lf 56628540153895) (lf 1008905279020367918) (lf 56628540153895) (lf 56628540153895)) (node (lf 121510062301387) (lf 9298276031209849946212) (lf 121510062301387) (lf 121510062301387)) (node (lf 136904835916005) (lf 84672461881366) (lf 136904835916005) (lf 136904835916005)) (lf 3277117))) (node (node (node (lf 204817) (lf 3383707) (lf 204817) (lf 204817)) (node (lf 12148170899) (lf 9371909858729212428340) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038389123694614) (lf 124809334456352) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 132507057856721) (lf 12751192096) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 936845489248256140) (lf 123154362794038) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1126002723126591642) (lf 119859250413626) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9224371956933029675162) (lf 16846127196) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 66527500640313) (lf 14764703804) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14765211796) (lf 1080981567239487574) (lf 14765211796) (lf 14765211796)) (node (lf 5973286983) (lf 136354475212896) (lf 5973286983) (lf 5973286983)) (node (lf 123709958095056) (lf 101164599672846) (lf 123709958095056) (lf 123709958095056)) (lf 3326221)) (node (node (lf 3825541157) (lf 1116994970222805038) (lf 3825541157) (lf 3825541157)) (node (lf 14966989003) (lf 124803965255692) (lf 14966989003) (lf 14966989003)) (node (lf 909421) (lf 7969822184643240591382) (lf 909421) (lf 909421)) (lf 3260753))) (node (node (node (lf 1384601) (lf 102263507337262) (lf 1384601) (lf 1384601)) (node (lf 134702591025301) (lf 9372026952319524274228) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116066455) (lf 1022425978204897318) (lf 135804116066455) (lf 135804116066455)) (node (lf 679987) (lf 91270471270436) (lf 679987) (lf 679987))) (node (node (lf 1243006692703223812) (lf 981886982408585274) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 8523341871) (lf 8412724206189379584058) (lf 8523341871) (lf 8523341871)) (node (lf 139103322218701) (lf 96766418878476) (lf 139103322218701) (lf 139103322218701)) (node (lf 1121530463204868280) (lf 8560226107782356140102) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 4228079631) (lf 1144034161180262490) (lf 4228079631) (lf 4228079631)) (node (lf 15638077641) (lf 139654620758136) (lf 15638077641) (lf 15638077641)) (node (lf 128108474179749) (lf 7969669061156398088212) (lf 128108474179749) (lf 128108474179749)) (lf 3227941)) (node (node (lf 3154468899) (lf 1008923970718318638) (lf 3154468899) (lf 3154468899)) (node (lf 999913480043151502) (lf 1022413881966198798) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1958115) (lf 118757322850326) (lf 1958115) (lf 1958115)) (lf 3473755))))) (node (node (node (node (node (lf 90119) (lf 3318163) (lf 90119) (lf 90119)) (node (lf 1400995) (lf 1135026961187029038) (lf 1400995) (lf 1400995)) (node (lf 1712209) (lf 124804502126612) (lf 1712209) (lf 1712209)) (node (lf 1859755) (lf 127553416003606) (lf 1859755) (lf 1859755))) (node (node (lf 1006739467) (lf 117656670355502) (lf 1006739467) (lf 1006739467)) (node (lf 9002839869819446395028) (lf 1135009369000722486) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061472918) (lf 15235072038) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007251) (lf 11006345252) (lf 2007251) (lf 2007251))) (node (node (lf 810731505810817156) (lf 1116994971095728186) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12752191664) (lf 9150611983537613340730) (lf 12752191664) (lf 12752191664)) (node (lf 1826911) (lf 108861046964236) (lf 1826911) (lf 1826911)) (node (lf 2072827) (lf 120959567364166) (lf 2072827) (lf 2072827))) (node (node (lf 6375858199) (lf 1144037459715145824) (lf 6375858199) (lf 6375858199)) (node (lf 6107537483) (lf 9371927891819419615318) (lf 6107537483) (lf 6107537483)) (node (lf 9003074083391570215076) (lf 828743699054985236) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359023))) (node (node (node (lf 1597575) (lf 3457387) (lf 1597575) (lf 1597575)) (node (lf 26941189349415) (lf 1008905279020384308) (lf 26941189349415) (lf 26941189349415)) (node (lf 123709085556881) (lf 1022408384944848918) (lf 123709085556881) (lf 123709085556881)) (node (lf 16980484325) (lf 114359544709146) (lf 16980484325) (lf 16980484325))) (node (node (lf 13758472331) (lf 98965106638900) (lf 13758472331) (lf 13758472331)) (node (lf 66524279136281) (lf 1026938369496236086) (lf 66524279136281) (lf 66524279136281)) (node (lf 136903762043033) (lf 124809065988156) (lf 136903762043033) (lf 136903762043033)) (node (lf 8389566517) (lf 120957419880486) (lf 8389566517) (lf 8389566517))) (node (node (lf 3825410069) (lf 14630469639) (lf 3825410069) (lf 3825410069)) (node (lf 11953832472922519257092) (lf 138552156323916) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 17114603743) (lf 7969669057857863204878) (lf 17114603743) (lf 17114603743)) (lf 14093884496544902529086)) (node (node (lf 10773132748219717271556) (lf 1144046255204073479) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 51132727140427) (lf 9372063002007264231514) (lf 51132727140427) (lf 51132727140427)) (node (lf 62129454243941) (lf 118757188632596) (lf 62129454243941) (lf 62129454243941)) (lf 3277113))) (node (node (node (lf 1105927) (lf 3473785) (lf 1105927) (lf 1105927)) (node (lf 16174686353) (lf 117659824472116) (lf 16174686353) (lf 16174686353)) (node (lf 1761367) (lf 1022438072027676698) (lf 1761367) (lf 1761367)) (node (lf 17114718439) (lf 11811553312) (lf 17114718439) (lf 17114718439))) (node (node (lf 3288473613) (lf 102263507337270) (lf 3288473613) (lf 3288473613)) (node (lf 33539064422427) (lf 1135039055815114806) (lf 33539064422427) (lf 33539064422427)) (node (lf 104576584825608357357961242) (lf 1044959922079203408) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 7986798647) (lf 108863999754296) (lf 7986798647) (lf 7986798647))) (node (node (lf 12550627467) (lf 16912449541) (lf 12550627467) (lf 12550627467)) (node (lf 14430052551) (lf 139652339056726) (lf 14430052551) (lf 14430052551)) (node (lf 53332287299617) (lf 936826793187606542) (lf 53332287299617) (lf 53332287299617)) (lf 3383707)) (node (node (lf 92370185240710) (lf 442414) (lf 92370185240710) (lf 92370185240710)) (node (lf 130306960662733) (lf 9372026979807314968678) (lf 130306960662733) (lf 130306960662733)) (node (lf 136905372803301) (lf 990874387567869974) (lf 136905372803301) (lf 136905372803301)) (lf 3195205))) (node (node (node (lf 1187975) (lf 3539327) (lf 1187975) (lf 1187975)) (node (lf 31339638579237) (lf 9298140896832749518900) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804653084887) (lf 1022408385884373028) (lf 135804653084887) (lf 135804653084887)) (node (lf 8892402629997261095088) (lf 999907975236206624) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10134659219) (lf 131950455947318) (lf 10134659219) (lf 10134659219)) (node (lf 173731159187508) (lf 136351925076026) (lf 173731159187508) (lf 173731159187508)) (node (lf 53332555817037) (lf 7674485122781442850828) (lf 53332555817037) (lf 53332555817037)) (node (lf 136905775456441) (lf 120959030493246) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 4228128795) (lf 1144031961552699399) (lf 4228128795) (lf 4228128795)) (node (lf 5973352521) (lf 136354743648356) (lf 5973352521) (lf 5973352521)) (node (lf 1876195) (lf 8117459183229922230286) (lf 1876195) (lf 1876195)) (lf 3293461)) (node (node (lf 11342766245) (lf 1117004865827602478) (lf 11342766245) (lf 11342766245)) (node (lf 16040845521) (lf 1022425976460066828) (lf 16040845521) (lf 16040845521)) (node (lf 909387) (lf 10066821142) (lf 909387) (lf 909387)) (lf 3490135)))) (node (node (node (node (lf 286731) (lf 3375461) (lf 286731) (lf 286731)) (node (lf 12550758539) (lf 1135032458745249838) (lf 12550758539) (lf 12550758539)) (node (lf 12396644407632368042000) (lf 1022418280415428628) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 9224444023323630321834) (lf 990876586591125530) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10403045515) (lf 123154228576302) (lf 10403045515) (lf 10403045515)) (node (lf 31339772796951) (lf 1117004865827602486) (lf 31339772796951) (lf 31339772796951)) (node (lf 66526963769431) (lf 1022439173015715888) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023603) (lf 127554355527716) (lf 2023603) (lf 2023603))) (node (node (lf 5838921751) (lf 13690830855) (lf 5838921751) (lf 5838921751)) (node (lf 1597507) (lf 9298239979323086733370) (lf 1597507) (lf 1597507)) (node (lf 69825498701911) (lf 8191345237617185357836) (lf 69825498701911) (lf 69825498701911)) (node (lf 2072701) (lf 118761215164496) (lf 2072701) (lf 2072701))) (node (node (lf 6509830169) (lf 1080989263955099748) (lf 6509830169) (lf 6509830169)) (node (lf 12175256454401242972170) (lf 9298239994716249522262) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 108203214782563847118798886) (lf 7674584206371291693076) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3522863))) (node (node (node (lf 1335443) (lf 3441009) (lf 1335443) (lf 1335443)) (node (lf 91277957943850287122169894) (lf 102266661453876) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8855446076609772716176) (lf 1022431474689376278) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2072813) (lf 8560289133987883630618) (lf 2072813) (lf 2072813))) (node (node (lf 1679501) (lf 12080701492) (lf 1679501) (lf 1679501)) (node (lf 11511308765289750364184) (lf 1026940568519524406) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1008925627905540248) (lf 1022435875420307518) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16712114357) (lf 11811651632) (lf 16712114357) (lf 16712114357))) (node (node (lf 5973155865) (lf 15033171975) (lf 5973155865) (lf 5973155865)) (node (lf 125907840311491) (lf 9371954907919625748556) (lf 125907840311491) (lf 125907840311491)) (node (lf 17114587351) (lf 82472901722126) (lf 17114587351) (lf 17114587351)) (lf 140204310257855)) (node (node (lf 12148056227) (lf 1135043453861691399) (lf 12148056227) (lf 12148056227)) (node (lf 51132458639373) (lf 8855473106447699329120) (lf 51132458639373) (lf 51132458639373)) (node (lf 66528037642341) (lf 693636808134836246) (lf 66528037642341) (lf 66528037642341)) (lf 3440955))) (node (node (node (lf 581639) (lf 3391869) (lf 581639) (lf 581639)) (node (lf 3691421747) (lf 126455917625396) (lf 3691421747) (lf 3691421747)) (node (lf 52232775720983) (lf 124805575901216) (lf 52232775720983) (lf 52232775720983)) (node (lf 62129454063665) (lf 936849882931986464) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5436219409) (lf 1089590) (lf 5436219409) (lf 5436219409)) (node (lf 94905178124557991190806554) (lf 1144052852273938486) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122610379350227) (lf 1022439175700070488) (lf 122610379350227) (lf 122610379350227)) (node (lf 16712130775) (lf 120958627840056) (lf 16712130775) (lf 16712130775))) (node (node (lf 120409073868939) (lf 17046683653) (lf 120409073868939) (lf 120409073868939)) (node (lf 15503777987) (lf 131956025983066) (lf 15503777987) (lf 15503777987)) (node (lf 12986944728738332016672) (lf 1044913185855111182) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3260681)) (node (node (lf 126455045701766) (lf 136347495350318) (lf 126455045701766) (lf 126455045701766)) (node (lf 130306960629901) (lf 9298276037806919712880) (lf 130306960629901) (lf 130306960629901)) (node (lf 136905372803241) (lf 90170020102166) (lf 136905372803241) (lf 136905372803241)) (lf 3162439))) (node (node (node (lf 1187973) (lf 119855827861509) (lf 1187973) (lf 1187973)) (node (lf 33538661720085) (lf 8855464075059188760628) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804250415255) (lf 1022431475628900388) (lf 135804250415255) (lf 135804250415255)) (node (lf 974965) (lf 999917870841004064) (lf 974965) (lf 974965))) (node (node (lf 10403111059) (lf 138547525812278) (lf 10403111059) (lf 10403111059)) (node (lf 69823216705591) (lf 8265105217603160948794) (lf 69823216705591) (lf 69823216705591)) (node (lf 1567305453124927564) (lf 8191029985643268849676) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 136905641107641) (lf 108864805060676) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 6375612439) (lf 1035947770123173978) (lf 6375612439) (lf 6375612439)) (node (lf 14027399367) (lf 136354877866086) (lf 14027399367) (lf 14027399367)) (node (lf 1876069) (lf 8191327224318187470862) (lf 1876069) (lf 1876069)) (lf 3227927)) (node (node (lf 11879653541) (lf 15033172014) (lf 11879653541) (lf 11879653541)) (node (lf 13624729743) (lf 1022439170599796748) (lf 13624729743) (lf 13624729743)) (node (lf 614443) (lf 107762206408726) (lf 614443) (lf 614443)) (lf 3227993)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359079) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15906250917) (lf 1144040757645852718) (lf 15906250917) (lf 15906250917)) (node (lf 14027432081) (lf 1022435872601735188) (lf 14027432081) (lf 14027432081)) (node (lf 7584194637) (lf 90170288537626) (lf 7584194637) (lf 7584194637))) (node (node (lf 13624369291) (lf 136348368306222) (lf 13624369291) (lf 13624369291)) (node (lf 93696104730989123407855654) (lf 14630469686) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12691792317210438467608) (lf 1022431476971077688) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1859763) (lf 11140562982) (lf 1859763) (lf 1859763))) (node (node (lf 117657945956486) (lf 1035940073541779532) (lf 117657945956486) (lf 117657945956486)) (node (lf 13356277955) (lf 9372080998813587701818) (lf 13356277955) (lf 13356277955)) (node (lf 6376087639) (lf 8191020979543525720078) (lf 6376087639) (lf 6376087639)) (node (lf 114852565098911132447113276) (lf 127557308317776) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 2617548835) (lf 1080990363332509798) (lf 2617548835) (lf 2617548835)) (node (lf 13758980235) (lf 9371954915616207143002) (lf 13758980235) (lf 13758980235)) (node (lf 131407143297191) (lf 7674674278363839266836) (lf 131407143297191) (lf 131407143297191)) (lf 3424565))) (node (node (node (lf 106501) (lf 3424627) (lf 106501) (lf 106501)) (node (lf 1450033) (lf 9297996781644673400884) (lf 1450033) (lf 1450033)) (node (lf 6107586579) (lf 15234940950) (lf 6107586579) (lf 6107586579)) (node (lf 8523751535) (lf 828752495148040224) (lf 8523751535) (lf 8523751535))) (node (node (lf 9961448974183116652550) (lf 1008905281503756340) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12416622761) (lf 1035951066443415606) (lf 12416622761) (lf 12416622761)) (node (lf 1117015867454455960) (lf 1022435875957178438) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 8523817079) (lf 118759067680816) (lf 8523817079) (lf 8523817079))) (node (node (lf 12416393365) (lf 15301927012) (lf 12416393365) (lf 12416393365)) (node (lf 1026930679425286276) (lf 9372062994310682837068) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 53332690051153) (lf 7231817309306648477710) (lf 53332690051153) (lf 53332690051153)) (lf 1148555360443547838)) (node (node (lf 15369412773) (lf 98959670804526) (lf 15369412773) (lf 15369412773)) (node (lf 100344827939107644646129676) (lf 9371981942711529554020) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 66528037642281) (lf 8117261029244364079126) (lf 66528037642281) (lf 66528037642281)) (lf 3178813))) (node (node (node (lf 1630343) (lf 3506557) (lf 1630343) (lf 1630343)) (node (lf 3691405331) (lf 139650057355316) (lf 3691405331) (lf 3691405331)) (node (lf 103367511432038939215151174) (lf 124807857881120) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13577312604388730732592) (lf 12348489760) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 11879456909) (lf 119855693643830) (lf 11879456909) (lf 11879456909)) (node (lf 1126004372998078634) (lf 9298077849736501100602) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 122610245066907) (lf 1022439175968505948) (lf 122610245066907) (lf 122610245066907)) (node (lf 1144050661371723990) (lf 13288128572) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 14832328845) (lf 981902375571374166) (lf 14832328845) (lf 14832328845)) (node (lf 1646665) (lf 125359358771296) (lf 1646665) (lf 1646665)) (node (lf 123709890961617) (lf 91268994875406) (lf 123709890961617) (lf 123709890961617)) (lf 3244301)) (node (node (lf 3825541159) (lf 963872580610506798) (lf 3825541159) (lf 3825541159)) (node (lf 8707854109071898132620) (lf 1022398488668962828) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9150634525732254580904) (lf 91269531746326) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3342663))) (node (node (node (lf 1253521) (lf 8925921326) (lf 1253521) (lf 1253521)) (node (lf 99517816152213) (lf 9150620987438333214772) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804653068487) (lf 1022418281623388198) (lf 135804653068487) (lf 135804653068487)) (node (lf 974899) (lf 1044957166320730144) (lf 974899) (lf 974899))) (node (node (lf 14161240211) (lf 12483354682) (lf 14161240211) (lf 14161240211)) (node (lf 4228309039) (lf 8265123232001670463546) (lf 4228309039) (lf 4228309039)) (node (lf 139103053766861) (lf 9395503116) (lf 139103053766861) (lf 139103053766861)) (node (lf 1121531563521802424) (lf 120959433146436) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1812127759) (lf 1117012563415990362) (lf 1812127759) (lf 1812127759)) (node (lf 14564270277) (lf 138554572243056) (lf 14564270277) (lf 14564270277)) (node (lf 107598678076771388835266596) (lf 8560289127390813863950) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3277089)) (node (node (lf 15637815465) (lf 16643981358) (lf 15637815465) (lf 15637815465)) (node (lf 16040648847) (lf 1022399588314824718) (lf 16040648847) (lf 16040648847)) (node (lf 2056429) (lf 8117504223624242528278) (lf 2056429) (lf 2056429)) (lf 3359067)))) (node (node (node (node (lf 1597573) (lf 3539303) (lf 1597573) (lf 1597573)) (node (lf 1062946280492531852) (lf 1144050653250650158) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 15101206673) (lf 16845537300) (lf 15101206673) (lf 15101206673)) (node (lf 16175177957) (lf 101165404979226) (lf 16175177957) (lf 16175177957))) (node (node (lf 9887797105876965343236) (lf 139646903238702) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1515577) (lf 16643981366) (lf 1515577) (lf 1515577)) (node (lf 123709622509769) (lf 16845832248) (lf 123709622509769) (lf 123709622509769)) (node (lf 8389599349) (lf 107763280150566) (lf 8389599349) (lf 8389599349))) (node (node (lf 2214797335) (lf 14362001415) (lf 2214797335) (lf 2214797335)) (node (lf 14161633475) (lf 125358016593996) (lf 14161633475) (lf 14161633475)) (node (lf 15101321435) (lf 6789077437138304417806) (lf 15101321435) (lf 15101321435)) (node (lf 139105000063196) (lf 127557845188696) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 12013854883) (lf 1135033558995271782) (lf 12013854883) (lf 12013854883)) (node (lf 14698504387) (lf 9298194960918998990938) (lf 14698504387) (lf 14698504387)) (node (lf 8781695141208057757862) (lf 1044916484390223892) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3473719))) (node (node (node (lf 1155205) (lf 3375481) (lf 1155205) (lf 1155205)) (node (lf 1369155862660448272) (lf 8265060178308352278580) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 14430134419) (lf 124804905009178) (lf 14430134419) (lf 14430134419)) (node (lf 8523735087) (lf 828753594659684384) (lf 8523735087) (lf 8523735087))) (node (node (lf 2214731791) (lf 1116991672560844852) (lf 2214731791) (lf 2214731791)) (node (lf 16711622825) (lf 1144039658134208566) (lf 16711622825) (lf 16711622825)) (node (lf 51133398212635) (lf 16845946950) (lf 51133398212635) (lf 51133398212635)) (node (lf 8523800679) (lf 936849882932019256) (lf 8523800679) (lf 8523800679))) (node (node (lf 1269787) (lf 16107233392) (lf 1269787) (lf 1269787)) (node (lf 56630687899719) (lf 125358687682646) (lf 56630687899719) (lf 56630687899719)) (node (lf 53332689952801) (lf 747675606019473422) (lf 53332689952801) (lf 53332689952801)) (lf 3227907)) (node (node (lf 30239724199971) (lf 1080962874132037678) (lf 30239724199971) (lf 30239724199971)) (node (lf 114912724082829) (lf 9372063007504822370404) (lf 114912724082829) (lf 114912724082829)) (node (lf 128108608659625) (lf 828744798566613014) (lf 128108608659625) (lf 128108608659625)) (lf 3309885))) (node (node (node (lf 335889) (lf 3408255) (lf 335889) (lf 335889)) (node (lf 12550824099) (lf 8265123228703135580212) (lf 12550824099) (lf 12550824099)) (node (lf 122610110882003) (lf 124809468690464) (lf 122610110882003) (lf 122610110882003)) (node (lf 132507057660081) (lf 891820483057057824) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1204243) (lf 125353251864630) (lf 1204243) (lf 1204243)) (node (lf 9224227823600260169882) (lf 123157785346106) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029609626) (lf 15235530846) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 13872496543863466164312) (lf 14898937916) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14765211788) (lf 1080981567373705302) (lf 14765211788) (lf 14765211788)) (node (lf 7047028807) (lf 138553498501216) (lf 7047028807) (lf 7047028807)) (node (lf 123709958062288) (lf 9529950222) (lf 123709958062288) (lf 123709958062288)) (lf 3162383)) (node (node (lf 7046766629) (lf 1135009369000722478) (lf 7046766629) (lf 7046766629)) (node (lf 14027415695) (lf 1022407284762116108) (lf 14027415695) (lf 14027415695)) (node (lf 893027) (lf 8117396137233185439766) (lf 893027) (lf 893027)) (lf 3342673))) (node (node (node (lf 1646745) (lf 102263641554990) (lf 1646745) (lf 1646745)) (node (lf 134702322458773) (lf 9372080995515052818484) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061571270) (lf 1022431475763118118) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 111830139851395718072385586) (lf 96768029491236) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10182836929063844724740) (lf 1008908580038639674) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 17114325179) (lf 8855446063959214129210) (lf 17114325179) (lf 17114325179)) (node (lf 15101305037) (lf 101164465455116) (lf 15101305037) (lf 15101305037)) (node (lf 1024123) (lf 114362497499206) (lf 1024123) (lf 1024123))) (node (node (lf 6375563279) (lf 1035951068658057312) (lf 6375563279) (lf 6375563279)) (node (lf 15638143177) (lf 139654889193596) (lf 15638143177) (lf 15638143177)) (node (lf 9003074085041039229124) (lf 8191029990041315360788) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3260709)) (node (node (lf 3959808043) (lf 1135024762163740718) (lf 3959808043) (lf 3959808043)) (node (lf 1071971074081079438) (lf 1022431474152505358) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 2056431) (lf 8191345243114743496726) (lf 2056431) (lf 2056431)) (lf 3490139))))) (node (node (node (node (node (lf 155655) (lf 3375457) (lf 155655) (lf 155655)) (node (lf 1532075) (lf 1144034160575987758) (lf 1532075) (lf 1532075)) (node (lf 62128917192781) (lf 1022407285298987028) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056395) (lf 828746997589868570) (lf 2056395) (lf 2056395))) (node (node (lf 1812045835) (lf 117656804573230) (lf 1812045835) (lf 1812045835)) (node (lf 1098977826827436180) (lf 1144016568389681206) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9076798001593970114710) (lf 16845684774) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007219) (lf 108862657576996) (lf 2007219) (lf 2007219))) (node (node (lf 1237015) (lf 1135009369605242938) (lf 1237015) (lf 1237015)) (node (lf 1556664) (lf 9371972912422530613306) (lf 1556664) (lf 1556664)) (node (lf 53332690034775) (lf 8191291194421656813580) (lf 53332690034775) (lf 53332690034775)) (node (lf 2089211) (lf 127556637229126) (lf 2089211) (lf 2089211))) (node (node (lf 6375858191) (lf 1035953267547095140) (lf 6375858191) (lf 6375858191)) (node (lf 5167996939) (lf 8855446079352376918102) (lf 5167996939) (lf 5167996939)) (node (lf 1892455) (lf 81367887249428) (lf 1892455) (lf 1892455)) (lf 3408175))) (node (node (node (lf 1204363) (lf 3285391) (lf 1204363) (lf 1204363)) (node (lf 34637904994343) (lf 1135006070465806388) (lf 34637904994343) (lf 34637904994343)) (node (lf 132505178579089) (lf 1022413882503069718) (lf 132505178579089) (lf 132505178579089)) (node (lf 15906676941) (lf 118757591285786) (lf 15906676941) (lf 15906676941))) (node (node (lf 13758472331) (lf 837768495663366196) (lf 13758472331) (lf 13758472331)) (node (lf 66524279119913) (lf 1117010363385823286) (lf 66524279119913) (lf 66524279119913)) (node (lf 136904298930377) (lf 127558583386172) (lf 136904298930377) (lf 136904298930377)) (node (lf 7852564533) (lf 122056931524646) (lf 7852564533) (lf 7852564533))) (node (node (lf 5972893717) (lf 14630838362) (lf 5972893717) (lf 5972893717)) (node (lf 97926681079912863791333380) (lf 139651667968076) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14967070935) (lf 8117243010447808053262) (lf 14967070935) (lf 14967070935)) (lf 14093884496544902398014)) (node (node (lf 10773348921001831055364) (lf 1144046255808168048) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 51132727140421) (lf 9372081016405773746266) (lf 51132727140421) (lf 51132727140421)) (node (lf 66527500755045) (lf 120956211920916) (lf 66527500755045) (lf 66527500755045)) (lf 3309881))) (node (node (node (lf 122887) (lf 3187075) (lf 122887) (lf 122887)) (node (lf 16174686377) (lf 119858847760436) (lf 16174686377) (lf 16174686377)) (node (lf 48934106587207) (lf 1044959918455324698) (lf 48934106587207) (lf 48934106587207)) (node (lf 1958119) (lf 101159096746016) (lf 1958119) (lf 1958119))) (node (node (lf 5435957261) (lf 102263641554998) (lf 5435957261) (lf 5435957261)) (node (lf 94905178124558541550665770) (lf 1144046255204073526) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 104576584825608357357895706) (lf 15235416144) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 7986667575) (lf 114361557975096) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698111115) (lf 16912523388) (lf 14698111115) (lf 14698111115)) (node (lf 15503794375) (lf 123159932829786) (lf 15503794375) (lf 15503794375)) (node (lf 12986944728738600517712) (lf 972855590743441422) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3178761)) (node (node (lf 1035920284480454790) (lf 117653515976750) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 121510062301325) (lf 9298276032309361573990) (lf 121510062301325) (lf 121510062301325)) (node (lf 136904835899593) (lf 999881586956828694) (lf 136904835899593) (lf 136904835899593)) (lf 3227973))) (node (node (node (lf 1253511) (lf 9060139013) (lf 1253511) (lf 1253511)) (node (lf 33538930286629) (lf 9371927873127721943092) (lf 33538930286629) (lf 33538930286629)) (node (lf 122610110881943) (lf 1022418281489170468) (lf 122610110881943) (lf 122610110881943)) (node (lf 1085498367919390896) (lf 1044943972181000224) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10403094675) (lf 136348502523958) (lf 10403094675) (lf 10403094675)) (node (lf 1564735) (lf 138550948364346) (lf 1564735) (lf 1564735)) (node (lf 68725987057755) (lf 8190993956846249820172) (lf 68725987057755) (lf 68725987057755)) (node (lf 136905775325369) (lf 122058542137406) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6375612443) (lf 1144031962157006934) (lf 6375612443) (lf 6375612443)) (node (lf 7047094345) (lf 138553766936676) (lf 7047094345) (lf 7047094345)) (node (lf 1892579) (lf 108861181181966) (lf 1892579) (lf 1892579)) (lf 3326229)) (node (node (lf 11879653543) (lf 1144026463994478638) (lf 11879653543) (lf 11879653543)) (node (lf 14966988943) (lf 1022431474018287628) (lf 14966988943) (lf 14966988943)) (node (lf 909355) (lf 7969849206241004863510) (lf 909355) (lf 909355)) (lf 3539287)))) (node (node (node (node (lf 548875) (lf 3391845) (lf 548875) (lf 548875)) (node (lf 11879669925) (lf 1144039658134208558) (lf 11879669925) (lf 11879669925)) (node (lf 14027432137) (lf 124804502355988) (lf 14027432137) (lf 14027432137)) (node (lf 1941613) (lf 999883785980084250) (lf 1941613) (lf 1941613))) (node (node (lf 11476787339) (lf 123154362794030) (lf 11476787339) (lf 11476787339)) (node (lf 31339772698647) (lf 1135019264605519926) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348761) (lf 15235153968) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056403) (lf 96768163708966) (lf 2056403) (lf 2056403))) (node (node (lf 84023517546404981246148614) (lf 13691314252) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4765294659) (lf 9372026955618059157562) (lf 4765294659) (lf 4765294659)) (node (lf 6510338135) (lf 120955675049996) (lf 6510338135) (lf 6510338135)) (node (lf 14020088513050675347548) (lf 8191345275000580702288) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 6509830161) (lf 1117018059967332359) (lf 6509830161) (lf 6509830161)) (node (lf 1679563) (lf 9372081014206750490710) (lf 1679563) (lf 1679563)) (node (lf 108203214782563297027211302) (lf 90169885884436) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3178801))) (node (node (node (lf 1597587) (lf 3457393) (lf 1597587) (lf 1597587)) (node (lf 91277957943850287122169870) (lf 8264979113515059462196) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1728595) (lf 1022435872735952918) (lf 1728595) (lf 1728595)) (node (lf 1941709) (lf 122056126218266) (lf 1941709) (lf 1941709))) (node (node (lf 1171471) (lf 963869285229969460) (lf 1171471) (lf 1171471)) (node (lf 94300641405253634983526424) (lf 1117012562409111606) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1117015867454570648) (lf 15235268670) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16980549861) (lf 107763951239216) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268893333) (lf 15033491552) (lf 10268893333) (lf 10268893333)) (node (lf 125907840344261) (lf 9371981929517390020684) (lf 125907840344261) (lf 125907840344261)) (node (lf 1144037465621479638) (lf 693632410088325134) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 140203773386943)) (node (node (lf 15369281699) (lf 1144050653250650119) (lf 15369281699) (lf 15369281699)) (node (lf 100344827939109294114947140) (lf 9371981940512506298464) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 66527500738633) (lf 6789095455934860443670) (lf 66527500738633) (lf 66527500738633)) (lf 3473723))) (node (node (node (lf 1171591) (lf 3416479) (lf 1171591) (lf 1171591)) (node (lf 3959857203) (lf 131953475846196) (lf 3959857203) (lf 3959857203)) (node (lf 48934106488855) (lf 124805710135328) (lf 48934106488855) (lf 48934106488855)) (node (lf 13577312605488510992464) (lf 972878680487821344) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9731956877) (lf 442375) (lf 9731956877) (lf 9731956877)) (node (lf 105015911276715) (lf 112162668904506) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610379350219) (lf 1044959922616074328) (lf 122610379350219) (lf 122610379350219)) (node (lf 17114783975) (lf 122058139484216) (lf 17114783975) (lf 17114783975))) (node (node (lf 981886983751221386) (lf 17046741118) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 127008023044291) (lf 136354072559706) (lf 127008023044291) (lf 127008023044291)) (node (lf 123710025212121) (lf 9529720846) (lf 123710025212121) (lf 123710025212121)) (lf 3293449)) (node (node (lf 1384489) (lf 138546787041326) (lf 1384489) (lf 1384489)) (node (lf 8707854109071898132676) (lf 9372081028500401651824) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9150666052579048063176) (lf 7305658333195195957270) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3211591))) (node (node (node (lf 1253509) (lf 98964972404782) (lf 1253509) (lf 1253509)) (node (lf 93091568007182266614972436) (lf 9150611980239078457396) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 122609976631495) (lf 1022438072698765348) (lf 122609976631495) (lf 122609976631495)) (node (lf 958547) (lf 14496235552) (lf 958547) (lf 958547))) (node (node (lf 12013723795) (lf 139647037456438) (lf 12013723795) (lf 12013723795)) (node (lf 4228341807) (lf 8855401027962940342330) (lf 4228341807) (lf 4228341807)) (node (lf 123709890977997) (lf 82472767504396) (lf 123709890977997) (lf 123709890977997)) (node (lf 136904835801273) (lf 8191291225207982391364) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 4228128783) (lf 1080983766262743130) (lf 4228128783) (lf 4228128783)) (node (lf 14564270279) (lf 138553901154406) (lf 14564270279) (lf 14564270279)) (node (lf 57731139018789) (lf 118756785979406) (lf 57731139018789) (lf 57731139018789)) (lf 3490079)) (node (node (lf 12416524453) (lf 15301640238) (lf 12416524453) (lf 12416524453)) (node (lf 14966939791) (lf 1044959917515800588) (lf 14966939791) (lf 14966939791)) (node (lf 109412288176133264657432618) (lf 8117459187627968741398) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3277145)))) (node (node (node (node (lf 1138821) (lf 3408231) (lf 1138821) (lf 1138821)) (node (lf 15906250893) (lf 1135039055815114798) (lf 15906250893) (lf 15906250893)) (node (lf 15101206729) (lf 1022438071625023508) (lf 15101206729) (lf 15101206729)) (node (lf 8389501029) (lf 91269800181786) (lf 8389501029) (lf 8389501029))) (node (node (lf 7453250302387237781643) (lf 136348502523950) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93696104730989123407855638) (lf 15033172022) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12691900403601495359512) (lf 1022435875017654328) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1728691) (lf 8117423167627042734118) (lf 1728691) (lf 1728691))) (node (node (lf 117657878806662) (lf 1135019265344110668) (lf 117657878806662) (lf 117657878806662)) (node (lf 13624713411) (lf 117661435084876) (lf 13624713411) (lf 13624713411)) (node (lf 8523604059) (lf 81373390077966) (lf 8523604059) (lf 8523604059)) (node (lf 1139548161054703836) (lf 8191345279398627213400) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 2885984291) (lf 1080990363466727526) (lf 2885984291) (lf 2885984291)) (node (lf 1663171) (lf 8486529214475047567450) (lf 1663171) (lf 1663171)) (node (lf 135805189808295) (lf 7969822183543728963604) (lf 135805189808295) (lf 135805189808295)) (lf 3359031))) (node (node (node (lf 172037) (lf 3473779) (lf 172037) (lf 172037)) (node (lf 62125695688745) (lf 9371783757939645825076) (lf 62125695688745) (lf 62125695688745)) (node (lf 12470404365078690807826) (lf 16845553686) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7584210991) (lf 90163980304416) (lf 7584210991) (lf 7584210991))) (node (node (lf 79174434898054) (lf 1026919677798285319) (lf 79174434898054) (lf 79174434898054)) (node (lf 12416622745) (lf 1135030259721961526) (lf 12416622745) (lf 12416622745)) (node (lf 1794139) (lf 1022439174492110918) (lf 1794139) (lf 1794139)) (node (lf 8121147495) (lf 120958090969136) (lf 8121147495) (lf 8121147495))) (node (node (lf 14563877013) (lf 15436128358) (lf 14563877013) (lf 14563877013)) (node (lf 1026932878448541828) (lf 9372081008709192351820) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 53332690051105) (lf 8117261024846317568014) (lf 53332690051105) (lf 53332690051105)) (lf 1148555359906676926)) (node (node (lf 8412526037914533249156) (lf 12080021550) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 100344827939109294114897932) (lf 9298240002412830916708) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 108807751488355205353373736) (lf 8191048005539336503318) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3195197))) (node (node (node (lf 204807) (lf 3539325) (lf 204807) (lf 204807)) (node (lf 12550840499) (lf 8043744285419708792884) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038939215151126) (lf 124808529051680) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507192074449) (lf 491552) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14026940557) (lf 119855827861558) (lf 14026940557) (lf 14026940557)) (node (lf 1126004372998078618) (lf 9371864826031473524794) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 122610245001371) (lf 1044959922884509788) (lf 122610245001371) (lf 122610245001371)) (node (lf 2039929) (lf 13959299132) (lf 2039929) (lf 2039929))) (node (node (lf 14832279693) (lf 1008923973335646294) (lf 14832279693) (lf 14832279693)) (node (lf 4899528773) (lf 126458870415456) (lf 4899528773) (lf 4899528773)) (node (lf 1013431976714764496) (lf 96766553096206) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3260685)) (node (node (lf 7046766631) (lf 1008908577555300398) (lf 7046766631) (lf 7046766631)) (node (lf 8707854107422429315212) (lf 1022399588180606988) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9150666052579047833768) (lf 96767089967126) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3162443))) (node (node (node (lf 1384593) (lf 3624255495) (lf 1384593) (lf 1384593)) (node (lf 101716973625493) (lf 9371981916323250487348) (lf 101716973625493) (lf 101716973625493)) (node (lf 122609976533143) (lf 124805710315558) (lf 122609976533143) (lf 122609976533143)) (node (lf 811091) (lf 14898937888) (lf 811091) (lf 811091))) (node (node (lf 7748434236364146507923) (lf 963872583764852794) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823216672815) (lf 9150566947541339553850) (lf 69823216672815) (lf 69823216672815)) (node (lf 14832853197) (lf 90169349013516) (lf 14832853197) (lf 14832853197)) (node (lf 9187586568371679461560) (lf 127556503011396) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 4228079639) (lf 1135026961791287386) (lf 4228079639) (lf 4228079639)) (node (lf 15638012101) (lf 139654083887216) (lf 15638012101) (lf 15638012101)) (node (lf 134705812644037) (lf 122055320911886) (lf 134705812644037) (lf 134705812644037)) (lf 3178789)) (node (node (lf 15637881001) (lf 16912449582) (lf 15637881001) (lf 15637881001)) (node (lf 16040845455) (lf 1022401787338113038) (lf 16040845455) (lf 16040845455)) (node (lf 1941707) (lf 114359276273686) (lf 1941707) (lf 1941707)) (lf 3391835)))) (node (node (node (node (lf 1138823) (lf 3309929) (lf 1138823) (lf 1138823)) (node (lf 129754184630412) (lf 1144052852273938478) (lf 129754184630412) (lf 129754184630412)) (node (lf 16174948497) (lf 1022401787874983958) (lf 16174948497) (lf 16174948497)) (node (lf 16980517101) (lf 10335256602) (lf 16980517101) (lf 16980517101))) (node (node (lf 1207006482449645572) (lf 139646432821255) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 31339772813353) (lf 16912449590) (lf 31339772813353) (lf 31339772813353)) (node (lf 136904298930391) (lf 124807320944700) (lf 136904298930391) (lf 136904298930391)) (node (lf 8121131109) (lf 108862791794726) (lf 8121131109) (lf 8121131109))) (node (node (lf 3825410071) (lf 14362402902) (lf 3825410071) (lf 3825410071)) (node (lf 8338874188302428700867) (lf 126457528238156) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 140202833862875) (lf 7010438366023221690382) (lf 140202833862875) (lf 140202833862875)) (node (lf 1139548161054703836) (lf 122060555403356) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 8338730055520019054755) (lf 1144040758250029158) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698504331) (lf 9371981937213971415130) (lf 14698504331) (lf 14698504331)) (node (lf 9076843046387410583718) (lf 9932603412) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3522871))) (node (node (node (lf 1220741) (lf 3408249) (lf 1220741) (lf 1220741)) (node (lf 1450153) (lf 8855355988668131672116) (lf 1450153) (lf 1450153)) (node (lf 14698569923) (lf 1022421579353014298) (lf 14698569923) (lf 14698569923)) (node (lf 16175194343) (lf 999890383049900064) (lf 16175194343) (lf 16175194343))) (node (node (lf 3288473615) (lf 1135006070465789957) (lf 3288473615) (lf 3288473615)) (node (lf 16711622809) (lf 1117019159478976566) (lf 16711622809) (lf 16711622809)) (node (lf 52232909905947) (lf 1022435876628267088) (lf 52232909905947) (lf 52232909905947)) (node (lf 8523800663) (lf 972878680487854136) (lf 8523800663) (lf 8523800663))) (node (node (lf 6107389979) (lf 16644087928) (lf 6107389979) (lf 6107389979)) (node (lf 12027664485213765386246) (lf 131955757547606) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 53332555800657) (lf 828740400520101902) (lf 53332555800657) (lf 53332555800657)) (lf 3416479)) (node (node (lf 56628540203047) (lf 1144013269854748718) (lf 56628540203047) (lf 56628540203047)) (node (lf 121509793849485) (lf 9372081021903331885156) (lf 121509793849485) (lf 121509793849485)) (node (lf 136905372803303) (lf 855766396733489174) (lf 136905372803303) (lf 136905372803303)) (lf 3326269))) (node (node (node (lf 335897) (lf 3441023) (lf 335897) (lf 335897)) (node (lf 12550824083) (lf 8486484157588052852788) (lf 12550824083) (lf 12550824083)) (node (lf 119311441748167) (lf 127558583386144) (lf 119311441748167) (lf 119311441748167)) (node (lf 132506789224625) (lf 999906875724562464) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1543675923) (lf 126452763508790) (lf 1543675923) (lf 1543675923)) (node (lf 68723570860085) (lf 125356808634426) (lf 68723570860085) (lf 68723570860085)) (node (lf 9224362949183415074970) (lf 16846143582) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 13872496543863466164280) (lf 15570108476) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14765162636) (lf 1135024762768031830) (lf 14765162636) (lf 14765162636)) (node (lf 5436416069) (lf 139653010145376) (lf 5436416069) (lf 5436416069)) (node (lf 123709823844560) (lf 8191210130727875624974) (lf 123709823844560) (lf 123709823844560)) (lf 3195157)) (node (node (lf 3825606697) (lf 1144016568389681198) (lf 3825606697) (lf 3825606697)) (node (lf 14966988999) (lf 1022408384273760268) (lf 14966988999) (lf 14966988999)) (node (lf 893003) (lf 8191183113528157863958) (lf 893003) (lf 893003)) (lf 3342675))) (node (node (node (lf 1646761) (lf 112159246352430) (lf 1646761) (lf 1646761)) (node (lf 828761849185206420) (lf 12482723894) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8191327264458147414166) (lf 1022435873809694758) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023669) (lf 7674674287159932289060) (lf 2023669) (lf 2023669))) (node (node (lf 1243022086067363844) (lf 1026922978548154426) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 17047216314) (lf 9298167921729048674362) (lf 17047216314) (lf 17047216314)) (node (lf 16980386013) (lf 9395732492) (lf 16980386013) (lf 16980386013)) (node (lf 1040507) (lf 8560262136579375169606) (lf 1040507) (lf 1040507))) (node (node (lf 6375858203) (lf 1080987064797626464) (lf 6375858203) (lf 6375858203)) (node (lf 8560262142083443769540) (lf 8265123247394833252438) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9003074085041039229092) (lf 82473304375316) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3309861)) (node (node (lf 3154468875) (lf 1144031961552699438) (lf 3154468875) (lf 3154468875)) (node (lf 1071978771065159822) (lf 1044959917650018318) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1958091) (lf 120956346138646) (lf 1958091) (lf 1958091)) (lf 3539291))))))
set_option maxRecDepth 524288 in
private def p29970 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1904399506b8c86106c33050698c7e166a833c6cd093e1bc2409c831102540de31c858a8e9720ec3a580628fdb018c81b81a4893720ec3f6849aa0cb04c40404769908e1da2831c4a9010120ce42788330cf91d363a68062a0c3417c07d87eb8fd61d7e424875e965b13a4596505f86c2126a82ec7530e91416e3f6883b20b31dcc0c8505589ce415282bc4e909ce244a82ac4e91635414e5a88b5d09ca2c92828c133022110ae2158080a09f093c1288a268f37210c3cd504d8a06057a825c6a72093210c41ac8350cf9411e41d87ec8ebb211c3ae50458d7a18e424184810a0a0cec3958fc90b15410e40d87ae8ea721243a95041809e01541fe503f8486198a81ec3790de140ee121830aa073107c33350378ef21d2281acf3f0f311d363a680fb104e1d8a7cac0631f2a1fba819c24501011dee41d877aa063034c040502f82720202816c249048e0202815c7090c920e6439c868b09b140a680484df0c1a110421f8209204f0814019502584be09747e650238e02094409f8f4f098a40863d987c30ffd401e38386cf0c8a1cca7dec70305da2022410c6c7200d0b5616a87328fc7210c3f145ef8bde193c7de8820a03f04e40f9901d81b2020280dc7c30f653e9e3ce881b9062206a42cc70305da3e9a3d4c3510b311c9642c87a90dfe1c9433a82c6a0331afc28c8722a02f3da44255015870a4042809c4310a0e130a808c703027e142c263500f900e152a806c1491e61402e35e86390e454026301869309bd401e086829a9f8f12bc7e347198c3e1c62802c4070a95400e20983fca0030e3c1e74fff86ee0202793c1bf04653c963858f2505b63c9c12e825f1fa13ff67ca80629e4b1c2c305820b041a3c923d1c83b0f451e9e40287a69ff710c422b4ff98b2617527fbc6210cc13fd631a874485ab1a3416a4ff38c6a1c8a412c8250bdd3fc632087309fdf188c1cc8fe48e3713c438d868509b13f3e3688730909b1c2c34b825d04be3f3c270473f8e7e21327dbc701070a186c7db47458e0212bc3a28fc69fc73f8c3f147f58c5e1fd27f6c2070feb02b410f47458fea1c8c3a2866d10961c3a7f5c85b0fe93f1e38084c7098a17947e34f618e1605341cf8f611fd51ca637f87289fd71c2c106814d05b53fa63218f8690131b0439344af8dfa216442e87450e7e212c3fb84ae8e831d044044f9780c63e5c15944af898e13142ef866f0e1d12ae0768116890b12ac03e84ae88ff1214345847e9fcf18f437f86c105ee1c927f2c6430c193f8e421885e9fc30e6c1cb80329fbf1bfc387878d1fbb1bfc35e86390e49163e2b1858e9fb7159c32383510da616827ecc38f1f753f5e0f581e50afd071e2b3856b038d3f562f7884b10b620823fec7410ff91c7e385871e9fa7213c3fb4fd1873e3f3e1ce80329f9b0e541c880329ec73d8c3fb4fcb8c5a086a7e4c81910bd3f1e33987229f8b15a42b580328fb320c43ec44fb89f618ac38e4fc38ca23f06426884f10553efe79488289f7b216c4144fbb8c5e3e1a7dcc3850dfe3ede42e873f0fee21643a2884b09d21c3c33784c29f6b18d47d9c6ff0e493ec60ce81cc9f5f15943148f868f1b3e8442c47438e861e327d6c58d0f12206642188189f5718042fe82d49047208c2f74f9d8e563e741164fa9815a08827d3c251058d3e960fe825105991c8e37f87229f471fd47d0c85b10951e2e418878a9f3f1bfc0fe82f104661cac7cec78b106221827cdc0e502093e6615880631f2f1e947cac8270e9916460298591038d0a2602081e5033206da13fc27f0d0e0a227c9c05303ce0712075c43909b503a607580e90d313e4612b82d49f1f1a3434b847c9f1b117423286989f1703d426a84429f1300fc09a80809f07164c1b88f829ccf159c2ca860c9cc3079c0f2821a9cbb397473383571cc139761ae83631cb93e1e38582070c1939063238e39871e1832719ce331c82074471c4e3383ae07747194f8380a63e0a7c2c1df05553e0e0e4803106a53e0602a837101013dfe73c864d1cd53df61808e448ef321243bc400f83ca014c0cc81c8800b014c0f381ca8003003c002800100c60cfc3a387cd908e1f327bdc42101013de637e87a90f621d143a0884b0ffa1314263866f0bbe1c527bbc2070442055416d4f758e0a189435787189ee70af415f80809ee31bfc36082f90e553dbe1bd80809edb20d442187ac9e871c2428e8f429ed701d42564f6990b61ea27b3c6ff04a21b041668f410e493d967a685469ec71cfc42e4f618d2e13822e8c5d109c13cc63858f309ebf18b410f4f5d84ae0a1a7adc5650af93d66384839309bd3d5e382862b07261c7c34284de9eab0ae41414f538e0a13e438d4f5186ea1bc27a7c13f05993d3679488069e9704340c44f498e0a1c6a7a3c32d00653d1638484390a4e3d0e1cc84d89e7b1c2421c85270732138279bc6ff1e851eae37f8f3d0e8a212c79b87ab0e7e21747a1c7270e5219b42ed87109e6f0b243388f369e83217479fc84f0f553cf637f87a910b20b2433a87269e77093c1634f398e0a1c6279bc2cb0bc21c4279ac70b05a93cce37f87f50fee1d1439f884b10ba1c3c2ed87229e63081c16c4f2f827e07f4262867b05993cb62f7885d1047213c4114f2b862a0dac35583349e53216c42c4f2789be1a5c16d4f2589be174621f84410065173e2e7807f0ba1) (ReplayFast.packedGroup 6 0x3e96366807b094a1be47d286f4a1df13fc7a450ed88220e3c1fc50eb8d921cc2874c4e5070a207a873c4e521894386357862521c1439609f8e26a1c7093c16650e189f21c5a86fc4eb21bb186c38750db8c5613d438b50bd873242f286cc69d21af186c27490c721ab3e8c38750d38c923f3a868c1630a95433e280862b0e39433623184b2a1971d042a350c98c56140438b50c7886213a4862c385098513be27784d8a1871b24860c6490a4a1cc285ec4f309b142566a7816b1a5941de368852d1e9d41760fa85d2a08b090411f8080a06f03b40885029870a131a811c61b09d63f7a809c47f08fa10f40884fb98a3610e426c4fa983ea3e9635585d29f3f123436e4f9d83fa0b327c5c1f50bad3dde3648f4e87f717fc1fd4f019d4216247804f67862a0d4a7a7c6490e613cee37f90449e5f00d482e48658e1240a242dc6ff1f39213e3858f7690930bbc7974847809e42f210ec5650439210e17590228ba31c242e8457d8aca15f2118c56304611c6e384871a85ab1c1c16a48418c263ee241dc63d1f3d20e63818f4e906f0bb47b348318d164252417c7031e75209e2b19036904b188c83b481f8e02404a40ac62f1f5120461748fa490131bfc404480f88ba3e2a2b8c5610ae1162e2b1858a834f00e40d341a9807206a20d2c03903490c9e01d8326864b00ec192432980760ca204fc035013d026e01a809a813b00d404e40a1806a0282087c049021d03f601b80fc816b011c05a41c1809607020e1c04b038503fe01b80fe835700e40d540fb806e03ea1a0c04d06810d0e0268342867f013419f47278dfe1c9a2c6c5630b19202e427880e8fb7216c40a479790b61e5a3e4c8270f911df6413877c8eaf209c3ab4793904e1e4a3e9c8270fb51f4641387d2802b20ec00a47c790761f1a3b6c83b0ed91d8641d87608f8720ec3e8479f8f861e7a3f2c80b0fc91dbe405876e900b20c441247f3906220ba3efc84310811e5642187948f83210c40844378f8210da3e5c7c10f951f763e087f28faf1f043ee47d58f821f523e2c805103d1ef640287bc8f0320143c0477f900a1dfa3dbc8490f891d4642487b6871b211c1c6473b908e1cea33ec8390cf91d3e41b867c886f1f7c21b438d8fae0e32031c75100c51d263a780628e8f1d24031473d8e8e018a00ac73d00291fde0d085748f671ecc3e188650e550b2e28b82f3027e0b2433d86ff059617b433a85e70e56217442787f709950b1e38182c6859b1c0c16642c98e060b22387c6fd0e1d1c5637e87148e571bfc39544c78e02131a265c7010995130e38084c2898b1c0426244c98e0213222b9c5610ae515d62b08574848b188c122505180a24142848c707212141b6383906ca0d3159c83450a18826428284ec62121393fb63178fec8e331c1438c4ff18e0e3fc2815c52b20553f3e3838fce9f63014c7d8459183ce16427ebc5651fad3e6e01f8f9a9f97081c7e544ab80a212aa27dc70509f503ae38480ea9f231c2c7c84f8383d63e0a0e2c0530389072602981c8839b014c0e6435380aa0d4a39ac7070e691cce38387328e6f1c1c39b47318e0e1cc239cc7070e71072e02981ca89bb1c2426e44db8e12136a16ec70b05b9138638484e089b31c2426c44df8e12137a7abc4f51ead067e2b5819e863f15a418f45a18ace1682089c0510225045e0288116822b014408a40b7809e02da082c03f0209044602881108aff15942bf45838aca160a2cfc5670b3d16762b3859c8b37159c2cd45998ace16620dbc041036d0cce02183328663010c198433780860cda19ac04306690ce6021833885af1c2c16b42d98e160b6216dc70b05b516062b285808b0b15942c2471d8e0a1c7238bc7050e2d2be637e8af89ea31bf47a84dc180823702804c7092011071e02981c69e57010c795473b8e76005285fc1631aad42f605b808f0122183285dce171c86058c6aa50b99af2058c71850b7837e16a475450b5891a37ea859c3530ad20c6c34c50b18c0a08341058699215f10ec21e8032a15b395c76b85451db142ae30290aaa0c3049c01d9060a157180c04b8fc4a1531a0c34486f095f31c043818af8a0731aac2e286f09727144428b8b929ea31c0437f8ba68f531b3432185670b7e1ea210ec56b0c0a06dc10e4245848a40e274ece9d1ded15f63558f510af9429e36684810d0a1bd237dc63d0c72284a37cc6f90cfe1bea852c55f20c7129c83150a3826604c437a50a18c860e3c1ff4e0b894a11fa6e0c069004606da6a1cd431b8205d4705509f9c1a37140ba8d48a13b190c2098666a073190c81c509b9e52203284cc5630c761b140df858c8e4b1bf43925097807a010483b50958d0a118437a50938d46185c388c6fd0e2142262b39088a1231b24836508f9d0a367c1358ec0a11b00fc0208c0f18d209ac648508b8c86106c20047138dfa1c4a79dc1fd1e7542262df86cb20d1421e11a822ca10b190c20d8666a10716fc7d0c63f0cc51c963888fa10e4942062898722a0ff00fc01e8019002e057c0ac907d89a2053a776c45f0d313a7674e85891dd941ee1308698a0f31c0c0fe82e9058d41de1218222a0e700fc0209072a0eb00fc0208f5ca0e70ae413f50718f161eba41ac843085e20d27b6cf6d0cf93eb6290855c846318ec36281bf1f5a08c23c2c85b0f0941be0e88c82a0bb018c82e80a0a0db)) (q (ReplayFast.packedGroup 6 0x176c8e8c66d0e1d4606086829695a71ad488e4823a302208c56951c98ffe1ff480d88632391208e27f8822a02b18b479c48239046138c8e8850115c62c8480a8b58947f473c54d485b8c7a216a411d1d115363dd438084e316ee1b0428091d91ee2217c42e862d23763ce4343869b147e19dc5908b63070a18642638823027a07e416d4a3f8e02130c2f483852092093451f51d98c7a27ca8ebc1a10ae5475632386d306a216628e8d1d11535474e1be85d8a3a31ff44318b77239f0be44044ad3896e2b4a8e6c85d1e7e20e28e5c2fb0e4d472617987290e4e179c33a82cca38f0bec8e051c585be20ba8e0c63d0e51460654d84b709c646028bac2fd22e645d479c51bf8d6e41228ddc6b11e7146e617781fd107146be17781fd0ffe406c41c51a382c23fea8c3c1b5050d452e12882eb235d2b4e5698b74a2933d8c26351478c921cda89cc1bf104144c67f0860c95a72b4c5a650f78d6643da88ec70f0f1a1c9a7d4c2b916170bfc1834ad395a62a6c58582f90d82138c7d4510b808200fc13f4fa9a30e46827a3d0b105b52b4e54d8b0b05f21b045698f47232a442c27e8b211f6e1c9a7a3cad315363d1c34d91c3127624f412b82b923460a0c59f8103021a04547014f4796161bf456984e3153646fc88584fd237645fc49d893d0d9a127c7a3855d223a10747b986f506163ea437c510b85f21b04271850323421c9c430885d0f161cfc4f9870f0c7a3fb42f08235045e058c73b50d38c8e45227d5c6ab22713d1e8a3914a971b17a42614b0b96ee2b4c54d8f471eee450c5c690d316153d1e56982fd17831cd439b868d1f552e86364873496171bf42718b0a971b1b1435d8bc0961746548bf910b15c52b4e54d8f47236e46e45698ba1179e2e3458587fd10c63dc431e8a1696631b2c2d04b0b8862138c261838509fa2cc2569cb4d236e46e47a88f470a9e2a6c5bb84fd15a52c26355913095a7138c8bf91530d8247045848ad3237a2c2c8ca910a95a745fc360918b2386442c8c18aef218e2b4a8e1c6a5149d2c268c38b08a383138c8a991bb237e2dca8ddd1bb09860e1459051bb949e09348dd51bf84ae1ab415c828302a61eca508c63d142146f636591b2a3771a948c14b09898a1ff44318f710bce18e44218b08a37314847a351b78a4a3d1a8dac6c92365462e128918aa3671ab415c86f49e673ccc7e351b184ae0b6a7a3cf4716e946be3ff87fd2036218c41c85e71ee13d1e7a38b4ca35b06d42bf51838d821fe43fe904910c6178c7b84f479e8e460c54d84e316ee0be436091a1027a04fc7988ae29e8f460c2978f470a0546ae7e49098a353191c369859aa2431b140df90991f4f3e9c14a4f47871e0b9c2718a9b224246545bb86c11012468442e893b127a04f409f873f15c61c3c307861716c63ebc0568207102a0fdc1f282db035e025c1e9825f1e8d448617384e315362ddc36088092342217409e813f127624f439f8ae3234627cc527863d0d4a1c3c2f08617040e3fb45b182db046a1aac890885b234f06fc5b551a58ac61b1482451a38e161b3435682b904ae42c4141815305b546862578726a33f17b4263519d85d609448cdc13f059a17b480851998fbe1b82885c13f04a2442a6f3c10d091a379a8cbc117095603bc16b51958d3a2dca8c1d1831699464e12888209d3706fc74d518389c62a6c8c0d18123062b8c324820705a94646364918f8c921cca8c1d183169919f633e8456a31b1a7486f518b849a28c28c4c10d1ff5442e42184c50bd6442a8c1c2fd2305461e09f8ae29eab1ab47aa51858c16087a8c1c4e315362b8c8c0c52d22fe210c0fe89f2a2ff10c459f517d821a1b1c7fd4f799ef20b228bdc133022945e617a82eb13b145de0fe8842a2eb17c42fc82d4a2e719fc3438fab0e6545c67d184c6a2df01d4216516d84ae0a0a8b5c39909b135b66fc81691ad945a63af8746a2cf06d48b2c6290b093d867b0884d05ad458e17e914ca2c3189c19a515f872645028acc14922b14576244829d0dc1456e1038f34a2b30e4c27b84dea2af095c34c51558ffa218c39351538d6a1a7489e515190ba1cfc387514f8c2e1a8c387514d840e3e42277c39309dd44e63659138a2971b2c24f83510dea0afc809514986a20fe28a3c6470d0a19fc1a885990dd211f28a2c3190661450e36786450e614506317913f815a0f5289ecf330986177c2f2870f0f1a1c8a89dc2b90de53f8e7f18456a27316ec897c5990b3e17c47eb912ea26f168c24486dca26b1e3438851218d9616ec37884630b32167c2f88fd7224144ce0a48f24a2631b2c2dd86f10de6122415e8455067616642cf85f1225f07140cc857ea197432c42a512d82d235ca33ec7e50cf944ae32286cf0b4216640f585d8a253129c2e186f0a24f05846f5512583d60712891c8550e1d44860ce81c4a23f3f4c261511d80fa1b3425183452025446e19287cb00c5446631291178d5e1c5a88ac36f06e21bc2889c84707f944463ed883ca21f39bc734844f1b9515f62e3857ca21b0a74140510b8ffa19f2878c62521e1442604680b6a20f1cfc41f5105827212c2881c0ed220304c408850ff883a157287ec1f70ba543ee34f85a70dbd1ece10382da85970bcc3d982caa1f339e473786db1ca943de0da8280a1eb1edc19250f389ee0f3a3b4c10f0ed21cf2878c6af1eb5) (ReplayFast.packedGroup 6 0x1f403d85d28b2f051c0a1803288f718d435a8fb286931acc8d640078092001c696419d9f2a125202cc6291eb5015e1b784b0800f06740268d6708f611ac6b78349000e358c79589330d6615dc2cb8d78800f250468b804d1ace11ec2358d6f08ee35dc222819d0096355400388ab131e22dc2b682891aa215bc1358d791ab61bac92b40079aee1114003805700b2098c07e87670fba12544c7c53b1a9d25061a4804d1ace11ec2358d6f033a012c6aa8f9b04fa09ec35686b31aa2356c4998d63128235e40f58ff892831b6c2b7898e92670c5419a4349809a359c23d846b1ade11dc6bb8445009635541a4837106da0dac0078d791ad6358c6a885390ade22de004805700b2125419485958f921fba23dc47b00fa045223dc47b1ade01346b3804b1aaa3e0c6bc8117033a01346b3802f005a0d4c2ca85970d660cd46b1894112661b6c2b78d5b04f235422cbc04b1aaa495c6ad86db128116560268d67009635542ca867f0d5a3cac35592e31ac64b9c6a8447b809a359c0258d551f0635e40ce813306de044c25880e50d5a3cac37686ab1a2e358c6ad82891aa209ac2b788b688e70e641ff419d809635540268d67180630042cb847308f61a64078819d25d2072403d8110a5d301341a88d668b2f012c6aa804d1ace4ba42cb8c01180603c408b52e9809635540268d671ece358c0078f831aa2160c6bc92e78ade24ca972c1e903913e6e0978f9a88ab10c422a52e3836e0a240f8859aa5c309741058f34a24b16848928598a5bf16140f88f5aa5bb189c1968584a5b718bc11052838d3e4a0a96cc6c9257d4b5e06a80d907a53c960a484f71e494b5632e86590c19213634b884c8ba3182c105820d0ba146668cc885ea5a73dcc04085cd0df14b463608fb2a4eb49d441e52cf87261362966c02d036d4b2e31f85bf0cc14b2630b85a722194b1e30f91baa58b1afc21884e7227919ae81686698cd617c433452c38c42108c33052c18d521c627d1cfa309914afe17e8732a57b1ae4273848d220f1c3c88386dca5770d448ea92b1090e168482881eb005a071295cc13102294ade3ed884aa56b214c3f9864ea56701d40884ba185fa2e82426c4e1073e2132958c3510da611f2840c6bf210141663a59058a55f18a410f52ad8b5a1b72720c5671c8103ae28d80eaa5034a042b944ef8a3613ba955c25b01d20a1a954c6df254f1f7c41652a58c823f3a951d2011f654a862929142a53f147c398529d9f46131294dc13f021a36ea94cc6710cda19bc34d879b0fc60a5c22b829d09121bd294bc635252b1854203864ea527168c948c2350ca14a3e0cc81c4a4db18d435a85ad24da3eca800c41120014a3619083d69e970be47a5510d90c2217c40987df0ae61b7c0d0910ca5171a341405277a4ee2182944c1b50c52086a943c80b1055481e903885ea50b16b42b992810dbd4a0e2d68570a503202c41f527f8c9e14fc36e51d79026475a93ecf291f6549ee12d8101050549e60819044a4ef1fcc32852759e521c8a939c6a505be1c42938cfbf0e451fde19087f6a4df162479051ad8c5246b2936cfbf0c9d49ae84c81bf24d320743cf829aa4cf173484b8080a4cb10b40698402a4c71ba43718698a4c3044c078c0f101de1a6292fc0df01f90f662f885ff07a50f462e98b310bb10f361ec85f707a10efe1e683bf0c19497612e820b05b5496e07e82ab0ecb1e9c3b2523d86ae0c3c07d923d06494966314857ea4af04c40f482c09c730cd419886271c71495606180350092037c3a652538bf2182c1ea465786f610b432d86570c194946030805f00ba416e82d8494a49f09dc08244018c3a17521fdc3fb080149363228738a497151478d47cb864a1d6e3e5875aa493175c03d84b2a48f0364216524580ea12ca780cf011e39490e1e3842c877b0ef4216524189ee457a91fc5f10bfe0f5291ec7cb0ecd48ee3268f229f87184c7e1523986ba1d2a91bc5f70c16086a1e4c6b10e2d0ef61de83c90c1948d609780e5022148ce0ed80390092047c7fe5231871e0f52917c339066212b425880250b92418a3a7c81b0e9d48b62bd8334a45703cc34c522981be03ea913c19b036d48962aa84aca44715e40db52218af6176290fc0fd243b002c04d521b8efe1d6290cc7550135485e07080faa42b03c408b5213862a3d9c2dd8334816b021405a52119f66483e7a082c6a41b07b40db4fc39f861c3a8fbcfe123ed4686273850923413ffe0218ffea4170e3c27e9140a4132d5c2738b4aa40f1f7c36f51538a26454a902c43116a1115635c848d0a0e1152901c5db1f6519d633a82c68f8b0d9466245b78e921f142db48278d7a3f747e48826845f07f41174f6786d63d9a900c7df10bd470e0ca81a4a36f1ca47a6854a9047208c54d84f709f2138c8db82f90d8248045ba91c3223a186c5905201904613448ffc2570f6547f636691fca36f46dc5bb51fd8e16095c35682db0c0a1a628fdc207202a47e634382da8ed703f43af876a9047208c5a651f78c8e18328fac63d0e5547ce0ba8d40a3e31ac412b8f390bf20b6a8dbd175236d47be12691a4a36f14ac8db51ed83ba3ff28f5c2fd05ae0b6434686010e65125e7fe8496a3d31ad439344978fde125a8f3cb3f091a2dca8f2c6bf0e4d478e0768112a3c319cc2f284c2a3bf093414b51dd90c621548edc7290e4e))) (q (q (ReplayFast.packedGroup 6 0x49261be9248a4d71b1493542cb8a2e0b2a7d2c07d1f494f0e32293c2a5a318d496853c78c3e1c729bec1f326f903f609280fc86830d8c1a0530783a24c1a909c3772425208e2828822a74314448e751298d9644a28a5c517229543ee35b90faa04f189c813539583e24e82999c37b2729488e0f89222812f0e5404b532b83de4caa988c12f266548860f89220a38707448e1421d8be60872941c61125054a3e2f99310a49f04d492740b5817602d2408c7031021203e18c880e83cb07949474007808e001a499c36b12654f161ba9242a49b1b3c92651678d66459a9e1c6cf22493cb62b18f2d1fb902569158095029d35660b4816d1ab145468a892d0a727096c9c953c19f9a40940a082daa22f44d496850278a02445a0a3c0ad0aca0e4c43283d70c1a050c0a3832d204d4efe09e88648e27406c42b8712a77b1b247f853bb9ed20b1a96ec6b3036a205496e8209040a00cc12d8101050d4ee61c984f709b94ede9a28598a7634ec45ae861316b2090c30d909d16354ed63608a96a7634ed49d88b54a76b183c30c861716362d74280871ca767131c7b1872aa763183c35787170e322d6430a850116354ebe2ed85e124214eb61be84b4a75742645ab502f83e640ba9d4c37b0cbe4e9e0fa85d8a74b20cc3cc8294a71b14fc9c6536386624d8c19a53a386f212c20d3c04902421d2a0cac195034d1d6e355857e864f018402e80a10eb60c9a9d0c57b036d4e7e0f1939d825a1d2a9cdc6230cc9002601d87c70e960024192539981a244229cbc5f10c02086a7b7c1f51edd024e04a80930c194e5632f8f8aa727096401953918c860e3c310860ca71f186c1c284e9075d40d6128829b206a0b1a9c6c35f074e16562ca8324a7171b4483651578e16455a9c4c50107914e1e3d98f87270b05140a08fc4a7071884850938181a2211a9bfc6850d161bd2418c47f0d9a20c423e537d83de0862922c07924894dee2928ab6a6f33d2435486b114a14dde12b8f549e9714647a55375835e067a8b0d16107a94dce21c852909b13d2e8e78f4b0ede218a053c61324e5025e0538209012d20de0fe8836a6e31a2c34286f0a453046c91444999ffa1fbc24c536f86624d1418b83f8a6db0c5471c536b819641629b4d32706a548ae07a922aa6cb02149b253678d9a12d29b2c0bb01394d8e313857ea6c30c3c99d535f86de02029aec6e70dda03a29adc04d20b14d663eb840ca6af0e8404e535581da05629a9c08726814d461d0833084470dec314865b0bb1086610c85f904450cfe3e6833e8b2b165424a534f861e0cfa9a6c37706694d2e1b88352a69301640db534782721bbc1be84b0a68b0c541b58330a6870dd42565341818e0ea404e533f810e027299ec6d10a5a1cd299dc359067d4ce60fb8080a47b0ea491e53378b8a187433153358ee20642999c0e5022548e60269238a66300640108080a65f005c00f808084f309e41388698a43f1d4c90f47658eca03fa996c31706654cae13881b6a65307dc2ea427b820a09cc13d8698a64f191c2cd522d882212128f1c46707d141561bb922c8e9b00dc3a64341861e16241a043e98266478a1eec3dd07d218323dbc357061e0cfc19287b70f9d414e82a9053168e13ac58c5055a0aa414a992cf750a05486e1f683f50c19027e04f921b238503f6070826b01f94c8e03d807d0b26175a910c37724414c86099846702251e063a487a70555070e025835d0b121d243c081c2a63f00c4016833500fa04123f5c12701f61fac24a531d81da41427b5c0791ed54c6e1cc84dea63300a405b41a983a206540d447d183ee07bc2bf40038fa23ff4001833e9edf03647b7531780760d847fe4817889e30ca405c5731016205a156c12905594c560468fc49887310c2a28c40a623181498853138a8a325a633cc0718ce32441368c0ca6230884607821e980b30140938c58a61f18b43418f38a61b16a45b0530b8752031c050530984d2049407e52fb8eae1eea5d6c567175a16b4537c5a716d529b62b2856714d729ac53785a914d941be97d906f18e14c1e13691c2982b04ac0918c149cc339840e45305819e4c0e04480b6a603010401e8220a5ff3ff436d87a505654bf6043809a981f15942b5920c94f304dc25a4a7594f229d2603d2fd181e099c60352fd84d209ac63452fb83ba075c6324c6b807600e463547ed832a1fb297ad2f50e8d4be606180cb17cd4bde3a587470eaa487e3af921ea5eb1d7c07f52a787960cda8d6c277175533166628545199d3336953865099870dbc8d64c5d9986316462e853918ad330e6668cbf0a76330a666c5450a7a3332609cc150a8a304a979c13906de12d2978c65f21f94bbe0709060a4db18449364bad8aca159c5b98b6d96ca16945b64a798b4a29e25d5c5650ad625025d4cbab175216b45d64bab8b4e16a45d552ed8d121a4c24183df09014bae6708cd10db6326a7cad2e918b63e5462c52e9a5d215142a18ccaa5d333042a08cbea5cf17b426452e38aca15ac0f881b6a4af141c21884c4a48715942b48334843b01b403b80d701b208728d6c5670ad2118c1a9511599a2331c2a28c60a07b0f047fcc37306653e5629f8c569f070dcc19a4f2b8aca159c03580690ba532de06b924298631a24341837b2079263e3448683222925060f781b6916f32dc666844f186122ae2b285670ecf) (ReplayFast.packedGroup 6 0x53d617d8fb2a4230bc431e81fd2421099613285728fa71f4c2065455827e1c0c8dc944b0f5a515426554f384860c22a78c4f71e8953be300821ea59f13dc9675203a4061c3a4fdc51913f553b6196831ea7ef4fd49fb84d8a26f475489b92b0a9d7188c10f54e9828e539e12186010fe953963fb8824a5e712049798486a9c713dc9f9471385be1c4aa70c6111009537e0ad815f0116053aa6ec2ef279d536e0a487b2a9b33b6476f86db1d81535e06991088aff1abc2bf54d58a524a92a69c6d10d31533e7a486850d0e533aa68c4390a521382a67c14909f20b6c30584dea99b052479e54cb808200fc14354c98a561cd2a63c13d1e7953161a886d30c8e4492a61c35122491ce63468738a983215486e53b78c7e16e49db8f5aa97f04fc28b91c909892dfe28c8b7ea97b06fc2c754bb8c7a3ecaa5ccf2908f552de7378dfb02c2389aa5ac6350c2644d293ed27d10953f267e4858e8e271c4c41754b39aba05c472b54b186ea12d2a57c37108fd52b6056815ca7074e0c84e54ab8c42010c01e949ca953024c0a754a7872613dc9b954a59cde528e6b781691bf552862958f4e9f9f14a47e7549f9dba35740c18de48ccb16e4332549d8826526e1c783d2a933104ca4bc38f22814e1e12b8207270e20540d693c0a837506c8925495a8820f5aa49c2352923068410c548f8c8a1662a46c3750671522e11a8654a913010c0208584a90f168c8ea548582f20a5aa41c21902ae09faa40c135020951fe3ec83aea37f158c8df442187aa10841eb4fd19fa251f63018698a8f71b343568257216246c27e8c2591fa151e6279945ea8ef191c2cc547587321372a39c4050aad4db69b683f8a8e30d9c3a551818d8e4602a37c6cb0b3151b6343868d0ded51ae02980550b412136319884ca8d305248ff5467827a47fa2c6c6330b521adc2c645818c521602075c4f3029203aaa32c5e50765518e2d486b70dbd514e2b19452a8c304f4a2fc3990a3a137283dc02f006241ea1cfc39f073a4e4c01981ad0501517635b858aa8b702b492987f4a8b310e434c47d18d66459c1a481b5230e43dc3e88377043202a47c4528d87024a329c4c62b2711515e03e807b0bb14a1e94192870c9d13263d684c928ab17a482454098b3650242d054538d864122666c6110b5a33349eb544589fa02b4a239444a8a31914367859aa89f07e4402544d81ce0412a25c7030ff21ffc824901b0bd60b32a24c3750661511e0819110a88b18bc300923f25b64c040d88424a887149439a4d4d9cea35340c18dc8a88317dc3058220a81b50340a7543f808200f410c543d8372166aa1cc319287110862108334a877459c1a4943986ee0cc2a1bc02f029d50d6915814ea30f1acc8c354338432054413f54318da641a2a17c1510441377e0d682209b87054413b82189a8f370c0c18d469a9335246e281831ce135666ac8e511b7a060c69f4d599ab2377c0b88d1ca22313f45e6c0ad02bd2f0e0df9110909b16a432845d18ba2213416d4bb7979a2edc2d38bc2978f16b45e3542d8d161382a15c799052d4e962b186c5037e4e92942c611250950a69438650a84f44040888103050550961ba8334a84716ec365859aa8430c5c1985359a6b2018aa0fc6ab0b763eac2bf858306d60c543138330a83b04dc082541b80aa0d3c019541980fe12c2a0bc5a51795505620283cc8fb71f6c41451138c0218143059112a82716a45da431d863a110a7c7cf8f2823414424352dfa5be175c7ad51118d6e18cc2d4858d22221b7aa07c3cd07aa010c7e6540d8056110aa05c6b50d7e2d0288fd0810862144c88f885ca3af16b434f861124ee11ec11a886123ae086aa04c3710bb1501e12194058c46199aa01c1fd04a206fc14a822d0f3b1e2c3ce528b8cfe4a2aa00c1631ab94ffe95c8115025e0a0a9fec5e71f654fee35a86c115394fe630b86a30ae53f4634b825b1fa2138226dd3f50b2e136c26e844127ef0e7c01953f5887e0e7426c53f387264fc605693ef8c5e0f5a8b8c38509d245c48a753ed806601549e1431b80620c6c9e153eb8ace24e47e24f7b884602b492983cd0fee2052212c4251ef54fa630885ad10261fcc94183a70c9d4f969f2869709b14f9e13f92370432054426f4f85a4ee11ec11b823910c23e143c5804b008e08ca9f2c4dd09b21a1421f8281035a165a7c2c47b10c2204c941885f0fbe49dc2d686b527c21b7409693170f4a3e129f1c623040e086a9f0c5ad27bf481c23d53dd8c3e41b49edc67f1e7149de31a861108f616b493b4fa7837e3e9c9ecc5a721314eee42585e72775482e208920aa7af1a9c2d693c89fd3188c1cc8fe889df10e4277520d8c5e4b6c906821ea7ab18dc31e8b76a7a718643088b208e3713c428f871d0bee1c6a954d2a90ca14f362d69200901718442d2880b2799480617b93c9240211ea89ad1351f6510ae214842aa7a3145c5a653cfa4e6405c8e253cd8b4a42629e5c24313e54c362d6930ca7930a8435d86de877b035c1de52678b96499a917c375245d47de2b391f69e8f1c2c7a34f3b8ac63cea796c6ff1e5902563038094a2a3184c8a851178c26445a2cac3610b294db61b5936c813f074404f41c383ae070a13dc13504f5000e0268002a4b7049492d51838dfe460a858c70b216142ce02a90b290931c0c424539f86d24e7a92ac11d24a9)) (q (ReplayFast.packedGroup 6 0x513c49083c916b22d1c497892b1636090c311839309ee1fd44f68601277e20da1e4c3c9169a2c84a56952d13e50f2634f856105860bb439086bb04a21c0c1e4921710be21743cd87df20921cfc8a784ed1002411c585829d052e1b8436f812108920da424a52178e420b0caab9216aa9f2dbc9ec89f6aa5f2c942119406a89f002435d82510e0624842b0869f0c32513c5ae8b47290a218442f885d20921cfc21790dd09c64ecc4f65485aa1a27b2a27c6190d3e158435d82510e064b0c5a684f324f2218442f9049085e27cc9d9c1fd124a0e04a80527985da3ef47ee851916d6540c59f521785da1aec7d98fbd0bce1414a4286e10912432620d855c879300241e4492185861c84a988b628817130482443c996ea55745a8431387321474270400985da248423d885d1e7e3f4c1e48313001254bc88c400987920c4c28482ed124211ec42e8f3f10be1f7c35d82512192485c93692ad081614fc9d9869f05da49b493b80cd08f6218440992830c22158442f86bb04a21c0c9f09049054a0a8c00487910982249411d521784a246e44f750c988f621747e98595870a139480843139eea0bb4490847b10be1f7c430881307921aec12887032192485c2b0869f27c24a0c9569049054a0c4c2188594a42f2d5427d8b1ca19324841d09561289d24867ba892097230d240da91670b460ddc36f829d04fe49e42f1492187920bb435d8251124214247de885f0f361f7c5c892170d3e553c590862b219214049c4867f149e0a849e4829521f6168c0dc8b6b015a167c2cd89332aa717fc1eb554f879214247de885d1e7e3f4c9e3952f89c6467290bd0cf16392e461e489210a123ef442e8f3f1fa613948ce49258e0618f40fe8804924318b438e84ff16b22166aa994f28aff4b1c52444f18d623d221e4c3c9172254bc27886af21922c6488c84e30c4a1abc176847b10ba3cfc42f879b0f2a21843f987d90c6a1c3435d82510c2a101c32786530b4615fc7ad81a106420ebc1db85ed018a0b3442c92fd0eaa1d643b087bd05ca0a84350826f052e046c90b44f185da553c5a48921124a13c2aa7c40724da2d22a97c3c92a5e1abc38c8b4caa5f54bc34f8b9107920bb435d8251169a18b438c91bb0cfe291c150954f10be1e6c3ef8295279243ec0dc85a320d22d2aa97c3c91691446e794954e9723446c1e482ed0d7654bc7ba8b90aa5f1a7c93b952f27c12e465c8956189fe547288dc3c9168e2d347abc4ff278d13d635093c889e30bb423d88611026217c35d82510e06158434f927727c249b49419049019a0a94151840b0626446a1e4c2ed0d7613e487083c90c5613d47ab839309aa54040fc81fd2ac655821e4d0e109e20bb4ab0944f2aca18b409e84f91e7a0f22ab2c2ed08f6217479f8251059a20440fc862d2ac7475c4f75561aa16438427c84f10d7609443818b5916c6158434f85111f7a217c824842f263613c4a858b590a223ef442e8f3f027a20444f943c988f6217c3ef86bb07921c5cab0869b05424f5c370848d1679513e176870308f62184409863516aa2c6c9d8856124da4a0c31683a3289e475a956c69f2559558651c8993149513c6278951caabf132c2f68838a7670b342f385ed2765557620d9540aab71a7c30c8572a297145c8a584c6aab30adc2155557853a2c2aaaac62d2375554e39082c305fd55462468546aa9f14447de554d86d21d2aaa5c519170555262f284caaa8f1aec34e9524aa8313ccaa055458a12439a4c9c40724d922fe01c88bf0aea0d244c9554386a2121aaa0c51d0ab5549612882ed275e1c44a929134aa7b54f409c855887df0fbc306553f80ee01d4160553d8ab24e8c2ad553b841e0854306553984ee057aa9bc2ff06114ff69fe82cc860b0bfc18255359f260c2aa99c0e728394b0e12192c2aa630bfca7952c38c4642123a7c63f2585158e2b1874f213152161768251107e20f479f8f290f2e0b34a428fbcaa5f0a7411a830aaa5b04f441bc63d106d51ce36e864f091251caa95c0a5072a0f52957c207255d51e60a49478aa5313cc7a2549190a63f0c409823529224fe2a93c2a123bd44d69d79134aa4b212c2f38f6910b1548e0868dfaaa4349740e6548383fa520aa61c13d0c8e530aa67c4f9299d530e92e94c2aa27190c9c154c38da6530a973c0212a25109e320842689930944380813f28961324973551784861fd43008426a85b14ac1cc942d294103be0778116a9fb188c3315483858e405c38a527d8486545a213c6230486198ca03837b084e0c2a2f1c1b529051776a7e85dd0bc649f4387551f89f25476316871caa3719fca5053e7a9064f9aa8cc5ad250d445e31a9116a87b1914367943ca95b13dca565517a5720c2aa8ac6130e1d544e0338104aa23090c7f64427856e0ad48168081084e199a1a5c34b063d543e25a8482aa1b0bdca5d53e384864f8a897cf5b268a44ba27ac39309ea436c34284d8aa030bb412884d909be141409e95010e4d542e27c93c6aa1304cc9d655078cfe1c625c6c851109641247f58b8ca08720448219098aa0b18d48a855038872149ca7f8f3ca5cf4b9c16655019e820b32a7fc6d306a24ac498e84869edb06fc2c645e98bda17a47b68838a9fb1bf4419904910ba2144901544b85d6094409f944aa9f71ad47f94f639ec64202a7cc35108fd53de2b385cf19c1) (ReplayFast.packedGroup 6 0x240e08147058a217479f8b51028e002412891b913ed0b167de950d0a122812101c63f0cc9051e0a3869d03820bb435d8203058a138c1ce84c1062e186c16444c18c520d2435985a329121b7c5c8829d0bc6090c49e4317858a551c16f831709ee28e221fd4c7106d0e7641f883d0e7e3ca49014317858a551c16f81c10a62002428189b70d765434430881b0406051caa382df149e090c3fa8601062e168c2dc909914990c5eaa382df0982293a162c69d03820bb435d84ed0406051c35d82c5062e10fc8b3943b06320e74a8081f903fa4a2412189e2887f0c5caa382df14710c5e1628203028e551c16f80ad27e6010c18b81b525ba209449e4317862e20dc09e94ac862f4fcc02187090c5226f443894e8858b080c0a3954705be10fc58c8629015a0b1435981b5291220944b892dc84071a740e082ed0d76080c30b83170382080c27784e3229e446c42544ef8406185c2b081470d3a070417686bb04a21c0c27785bd0bd63ef42ee886110be20d49d945eb8a1a3d1458b45dd8d760704101869d028e13bc4f045bd8d3a185c1518b1889df13bc1c9915f27e60dcc19a83192a0207e40fe93cb0fe913be31780ad05da185c151856109de54344308813124a0e041eb94e5169913be15194991401080e34e81c105da1aec10184ed8c360c5a101c43f04062c7427b8b488983104c9cd4203887e1aec101443f83820bb435d813f23410e963219130865f0e64270431789d60b26288911c858b526453042a38a12139c88e4147aa8e0b7c34e81c105da1aec31a847b0c265414430885f09c6139c27587f30fbe080493f85a30c6a051c1a4820393de2c745a481fd0726457c9f9950106e610fc19a41479152291c51c8a4b115a1c248af862f080a051c3298601046a1fd2100c47b10be1f7c936853f2559070600482ed065e11ec42e873f038208040538b5c840300240e08b5d05da0cbc34e82510d7611ec42f879b0976070410082a32a0a138c30988610fe618d4101813d168e24bc4958a4916aa18a440086010c162192101c2ed065e094435d847b10be1e6c25d81c104020a8c309885d1e7e21843f98635059a07e4524880116a9080609f825105da1a7419795050c26070423d885d1e7e21843f98635106e0b340fc89bb10020e920e0c2c5027e0b14176832f08f6217479f8fd304a20b342f681c10cde145c26541c1862e0944176832f08f6217479f82cd0402080c2f585e1059220dc16286bb10be1e6c25d87df00121c0c8248435086610c426082a12792518c14b82950dc216d42d98121038212543ee8782898311ec430881305ca1ee48238015098200ec2d188be862f0944176832f08f6217479f82cd0bc207e441b873f10c21fcc31a927310060c5a260c47b10be1f7c43087f30c6a1aec32786dd27be0d9415284948977012c024829a862f0b14176832f08f6217c35d82510e060c5c34e95050bba138c1d2813d0976057482480ad0ac22c721d2c2ed08f6217479f885f0fbe218440986bb04a21c0c41b82cd0bd64124219843113de4f849369283255a0a949c64317858a04fc26042c585da0cbc23d885d0e7e1aec277869d222e184ca82927309c613b442c813d058a05740ad80ad01520e9458c8a3922ce50ec18b83192a010e9634e82ed222e0b14a8284e30c2611ec43087f30c6a1aec490834922ce50ec08185a3004a0c5c18c8fff0c9e54042de83a51e5a2d2a490c69d05da04f4a8284e30c2611ec42e873f24e6517c523485985da11ec42e8f3f10c21fcc31a8251106e0b340fc8803936e20061a49293251113b6277869d065e0bb4a8284e308f6218431a84ed027a0574056880127d2243415148018d3a0bb409e950509c6517c5a444ed89de1a7419782ed2a0a11ec42e8f3f10c218d41288837059a07e44f793e90546475c317890c85471a74a82847b10be1f7c43088130c6a1aec93b93e124da4a0c95693e9019a0a941519317100613b2277c00909de2d42260c009098113be279800928c2130641b89f6897f06942ba43c984a21c0ca86883710c20f2442f440b8ac2186449243c9a0921304492432f80120bb435d86d704a20f24197840b16ea24ec49e91952a8e177416f84ef1641102e19783c900120bb435d825108162d749d8892f12561a74aa384bf05be2c6c96e8a488bbb186c25f440b8c3a090c842432f8792002435d832f16ba2d64aa382df149252141a488610b4616e44f6881b27550cbe004840b065e2dd449d893d1642551c16f84efa5ba293a197c0090e421aec36b82c3065e1a74aa3921705be217c12187df06160a7436f85a3069219a42118a38865f18745a88b2509e60e4c277842316160f3c2af832f2209102e00486bb0dae0e8442c8b75169a4654aa384f305be293c93c8349036a459ca1d885f0b460ddc8a2839d0fbe1b7c26f9501053a07f49e594328793002417686bb04a21c0c1e485dd16ba2d649d88b550d3a12fc121856116361fd40fc89ed0c7a543441b886110be102c40245dd80120bb435d82510bba200434f892124162c82490c56104a21c0c4908617277e218442f885d1026412439f914f09c612ec41b8f7b13c14efe28b8fbc92432c94a73952e90032c745b184fd084602b491f94068bbb112434f8619097e4b0c5ba44bf89d2447486e85dd097e212c7948f6927f911269618b628793)))) (q (q (q (ReplayFast.packedGroup 6 0x4e5c21584290cc651ac2ea43c98d5a2d6c1e486ad0d0a1a0c340867f048620d49fe4675970247545cd45e78e521c9c2f38674a82313ac8ac8b22a81313a4591483f8c4620fa9fec623128624fc41fc243107d3dee27e8f7aa7eb0bf483652f38d5a1a1433f82b702224bca9f9c623272e199a3b5c0df02361daa9d9cf71159111f6342867f282211f21e4c3c913de1ab45b98b4f0c6a4fcc9d993fb0d5a2b9416686b116f224fc4a18fb310ba1cfc8a784e322654ece9f989ef0d5a2dcc16686b116f2185c1e48b4f0ac21a6c3428a9d27f6541496884e310c24ecc4fa53f393de1ab49e5c2fb13e94a5611c84090ca5405e3608aae87931ab45b989ef0a2e27bc35683c927920b345ad84e7229e212c79493fb1fe50f264f782cd0d5a1ac434d83c927922dcc4a1893f15ca2a744fa82f72a0a13a499c8b22879315845bc8617153a4fec1e489f496c318d439449ef93de1ab45b08b5a93df4f2494a89ef059a1ab4343867f202e532439a933d169e14145a084e70862453c4258feb098a04f409f82d715c9405e356893f12860b3417e8ae513ea2a74128827d169e139c8dc9017229d19f63818251021a1b1c33e5295a52a4f2635686b116f14a564f786ad0d361a1433f8b23252a2d3ca6483990e8614ac27084e3027a43744258f6913ea0bf4572881115394a5635689ef0d3619fc7a790770a0a435c5a050c78a2a431a5b0d2c513df1ab45bd4835861609e49cb42cd859a1acc3568b6488931b04a9242cda52a1acc1668b69153227bc7f3885d0e7e002456f869b0d0620d45b1864308922d5486f8fd91639112635988350891210620d9406906b4a5435982cd16d22a644f78fe700122b7c17b893512621a6c342950509c620d45aa8f431692145c4209339163920d694a869b0d6627bc54c82f70c263f9c42e873f00122b7c35d86850546437c5a4915916390b368b986b315be0b34359929515be27bc34d8a9927922d8c30982510d061a045a491b90f5e406c40d88571eda1c3c5b084e909ce191458e883516a90b36359929513de07f434d8a9927922d8c309825105d21a141cc87430a561384271813d0e1e405c16653c98cfe1acc4f78a990d761a6c8368ff105ce0bf456f8251279252845a453c98a0a51542188b3da0ee2cf29dfcfeb1ed2212213ec4f7015a4904a71837302be09f4081904504314e6e31e94f4a26f1a6c3429136a67318bc99c538f86e207c42ec52bb8c8e4aea9c6c1e50362502299cd445270d095612a8014a6571a1485e530d8a92151c09480cb0f014b2633f8f4ea53f190494f52c58cfe430285ec51d21794ade35b86130b52441a952c6130b1a4adc38752958d661ac45b3517385fa45ca903c6b5240e53ea537cb6314de2dca5b6d30d16d94a4e5ba8b790b5a2d9a5ddc5a90b4a2eea80fc6ab0c821b2480f4f4d9e9a1c9a944c52b1e3549fe36494a0a4f319241fc50198c6a4062936c3f9242f0dbc1a951dd8d9a1bda891c6130b5a4fe4a498654a1cf090ca7550d58c361394339866d21aa439a81cc4e51f6e477439387fd0ce6551280fc61d0b8a4cdc81c857d0cc2407c3794fc7812650d2257c4af1f8e468439487fd0cda176c891521181da480e046814ea2d70dec99c515f9aee05a470151318e7e453a88dc4e7229d445e720911183ce0b923f6c1d10fd9443608a81110d9a03c2869c6a90e2d41e628a90d69fef104c3218ff69f7b51943274f2d8ffa53025c8c36106ca4e3a530c0df0e99285e1c28804941b1594a7b4a018a124b12101c61d0405278e310949c937b066c99549bb8d464b22490c69f221922fe03b85d890e30e1427283b290cb048c3a648598b4e2ee241fc30b0cce0ad4aac483d8d163d3a41ac4fd015a18bc888815d01ce52a2401c6cf291d200617382cc8fbb506416047bf8822156a3dac10d1bd51e0ea9e830a8e8714ac8b5473b8d9e52821a6c34d22491bee12882eb02c20b32332c10d1bfd189631294888bd705b46ff45e38a3610e41cc8f452562155486945dd9ed220422dec6330c9d13be17489be89db20b432744c1815a086225dc743046510fe19085a321e110de17584c88817094483c439d8a464a921c3c6d32a850e0e27f871c862f2d1c2468b3885cb08140e242c9862a0cca162cf3f1fa6557a0e0c10d168506f632183fc828f101c30a865281c718d43274009828e0024071869f16ce038c350869b058a051c0e080090d7618a4a44843f10c2206c3f98a5313ee0d2418b863d0b462c9484c8b6f0b724a545ba40e3858a1c240a381c100121aec21f839d01c613dc317839327e6457c1b99243066a0c649fa950103f20f9430640e38d7600240e08147058a10fc430885f04a20bb43cd84bb073a0b2425b870313ee484441b82e50f6a1efc5b385612092038c1768251128a2c942058383070e10dc0de873a85931aec00481c1028e10fc42f87df0f360bb412882a127920a5437085a30372123416481bf16de2d9c5a1943127ae2dd2164c2a1141a27f49eb90fb059110fe1768fb31f7a543437d850d2a0627f21cec2c5028e002435d885f0fbe0e7421f834922ce1acc2d1837700861b7c14e89f712960c5c93d81fd172245141cf9500887f051c0048a52873b217c3ef81470382002435d82a10dc212344fb843f16850c5e4a592dc837b06f441042c9942e50c450942c58d76) (ReplayFast.packedGroup 6 0x54a2e8b7088ab1ae424886dc886b004c3588b7d07922ddc16686851e862d4c274914f10963fac42887df10a61fcc30b83110d3610d45a28521002a2dc435b863328e510d68638b52802b004c1e480150d762a82211c63f22490e2635b8388871713f43df43898c76162a0cbc1d9032e0692188c3c9059a16b40098b77059a0e2434d83c900260e2c21184350622168c8ea9079168910d62d38b7088470b341e485a700262dc4211801326562d4a211c67f0c7e168c2cc833b07920e2c1c4831100262d7c8c688550e8221443ef87e309d625444a682cd0b6216bc2d182630d3647545a286b9091a143c370930d021a11621c9c623207d0e2616683c90b5a004c5bb83930712004c5a982cd07160f242d385a3002619fc5b88b5f0c7e1664273833b084510ce8ea8b848847453c42887e308aa47545a243938b460e4c3a7801307920b342d68b7687270b341e485a7002616b42118bc487130b341e485a700262dc433f85a328ee0f2416685ad00262ddc359893307110e365af8b45091a432c8a7438b80261ac45be43898732188420990f2862713cc7dc431180262c9c12ac255258a2c6a12ac31306220b3435686b10d0a14c456783890e76414c58c914f027e212c7f58f69098a404412a867b0bda20021c4c5050a16143c58c823d162d0c4e3588b248623004c33f8b270c8a4afa12ac4c508624cf458b423da3aa4ac42f19509070d052e7948fe68027004c28883c900261ad4166814b047a094c1c48b47152a3f9c430885f10361f7c9ec801504a908f60a580130a2e27aa0a5c3c900260b340a58a9713da3f9c28c88611676206ca8193d916ad052e1e4814b00261ad416686850a3208f44f4939b06223d0a11ec3c902960b3430b80130a0a1ad434d86851e860c4ca7f84e3229e212c794939b138a27c417c8fde8297004c28283c9059a1ac44a3894b16ba27dc54f800905ee2b9c1c48b510ba2052c28c8b430bc608f423e43898a2e004a0fdc1fb15b90c4642e84e32261095628b8b4a84a7145c28c8b38847b2dbc19d85a7104d07fe56d84e715b90056290913680271a6c16683c9002a004c13182f3040200244e28a9b03fa3e12009c015002610a41e481fb80122a5a00ac3c903f60b3400a823d03fe2b8a11ec61729f618d42d6886110ba204c3f9873f25064fe43278651229e0c841d381a1080a08d42718acf246e18bc1e741ff802a004c9618adc83f700543588ae70d620f240e0c009153d00563588015059a0f240e08207229a0b9c0fd8b75002610a45ae41fba9f618d48eb88610c5e4fa459241c1802a1ac41e486b513ee472c430881b059a0bec54f954f10ba3f4c3f988130c7a47fc0fd863f038107ee1e486b5059a1acc35686b10d362dd494986110ca24f842b98235053a0684a1941c18d621a0c8ff8623027a3e1c1c084c702922d4200ac23d07920b3400986b5229a081c173872710c200544f681c1085227ca0e0c63523ae4fa431789e0802b1a1ca6d82cd07921ad48a682e70e4e217439f90931fa62184409885f23fe04f410386170586004c34d80150c5e475ca8881c116b1005631e83c9059a185c35a86ff0ac21ac4131869b20a6005458c93e908522d3200ac4e905c21ee45448909121a005440284b907120e2c824825304a900562f681fb03fe132c21984350029080631a91d88383081c40a8f7b008224f499c40138026070418884e70d0e080417382fb05ae05244f5420189d6139c1e485310d6a0b34358868504020e348ac951116990e3627190531216243c89943118d6207041e482cd0d6a27dc17d820116ea004c4a5894709c614c489982a3aa22414a0e0c3c9002608f435889f7238e218440d82cd05f62a7caa7885f0fc61ad4341867f0c8e07047ec81ad164a264c9f18b748383191c54f912506760d445a181c1091a116211ec3c90d6a0b3434d8617223a02c617d82f91389004e1e48013239e217439f88611036002417c85310d6a1c8416686ad0d621a6c3428ae70c2e46348a782a3159e138c56d8f590286274c17f93d915c2540c2428ad9022e379a009c3c9059a2e0442e873f200246348a7801314fe139c1e486b5059a0bcc1008a8913d602c4441827c816352ac49d40139702217439f82cd079240048a784e709c6463442f87df10c21ad417d82010726004c2d38937169624e413e8b1e80270f241668b8110c2217c3ef900110ba1cfc8c6914f09c6139c35a82fb04020e4c2d885a30c2e204c2b08a7f124a004c49d8b4d127a09f4590401383fa0bec1e486b5059a098c34d867f20d206e442d883b016602c411e87910f1e1dec1c68013062212fa1c9c2cd0c2e204c1e486b50ac2098c34d86850dbe1b749fc8571053a04b424981a103b60c8413f90f5159e2b6c571862107263d640a883d6a1eb2494155831121ea1e82800c6b1153d2e061e486b50e4e0bcc53f45e785e6179a4f7c511238d0f265c083c913de1ab4572900110963ca44fa863d05e2144439450018d5a24fc4a193c907920b3434d90df229e2c8c273827d169d2e069e483c913de0b34356868513ea2e048e3885d0e7e453c2739411169d2e064f78511079120d60a1815325e609fa340c2f10e51108e21186210d661a0c3409391213a092488984fd12664002214c6b30d5a1a1434186810cfe188c121943f061609e415a82b727e6)) (q (ReplayFast.packedGroup 6 0x6fc63c82e922b62c02889cde70c0a17cc15c830125c6086a87dcde70dde445210ec8a1043a4b4a6f3c5670aca173c0fb8de70bf6501a87ac37d219543ce0fb8de6a19707d42d850938bf617cc3334fb98aca15a4921833709fa3ee2840cb2d1761307e44e88a127092fde60f8bf702d230e20e3c1e7038d41c634486830de941a632f830aa06701040f69032a07f159c2b4846b06a540d62758b26a0631b6c7cc500396e2169c5bd5001a70a0b6a7fdc4e5174d3fc6a0b8bbe8e2b15942b38714994b1a543418282994700e40ed9058965b328c2738b2c99472e542758b2a979315ac2b48bc898a718dc3198a148e2b29c42d28a768933328c65286fd0a62157c62984e3019604ac38a849910a2111ca294fd58aca159c7e8c07900ee174a5dec56717792f262cb9008977b2ef42d685a517912ef62b2856728262ef27dec64d191d3ee630185650be615a41b983d5066d3e7e93d80a31f893e3e2d38a0c9f0b1bd41be905c9ef703b498a4f43849a0a526f3c37b0b6135ce1bc90309703424c5a449519ce63c4429e8f1e926f39cc78c85451e2124962a185411e1924361bb936e9213142c26348cf8862454a2e6c61b0d3a16a495a90dc8b97172c2e68080919735cc6ff81691ce5216e34e92b690771b4421c84868d670e64359483580d6019c25648278c860154027838f200520862d28ae0900b1914367946a9003019c03584b08fdb42e473c47d18c8617dc1ed86608f9b0dbc1bc83f88f6f16fca3741e983d20712243c05100aa121a3cec68d1f1d1e4617991cb1e823e723c7c05526bd1dde2858511174908ce410879d04651d3e17e873b8a4a451a2c7d2690b1d0b7631d82dc8ae318f42b8472589d24372388c2eb23251ace32484028d63043481a46ad8e1251f4270467d80261c2421c85290da23f44a6845e38d7a1caa2eec68b09aa1cc21dbc56129c10ec61db85df076116c62b385650ba9166e05482188297052c42545718e4a15c4338920e8ae33ecc336872488170bb496842dd85d2102c0df9071045909760fb82c08417097410582dc897f37940b48d5c89733ca47f584310a26552484044918862144c35f913c85ab190417e82d488fb022c01943c9a2aa131a1d1c70928b10c8e9d7913527761c42188c013008200fc14242cd8b424e3c2cd428d8c521f4213ec2fd267907fe6ad8de102d2395200ac04b0fd9004e1d181ff06460c4413e82cd00262d6457184e7229e212c7f58f690a1621244f9401387460c8c166831104fa004c1e482630d3619fc8368ff105ce141400a86bb051a2b744f6825128aa10c421ad07716750a3628286fd09ce453c4258feb1ed20a342968434851b21443ef87e30d7612342188ffb0dc20a345c64435a33a2b6200aca97119e232c27380150a5a2a4a1d1c311086a07fc00982cd0d0a0e8c5a689f30e8614ac1cc84e309c2453c09e884b0bba2a6a1d1c3c90646004c35683a320ee2a542428b39062e043493e8dfa886b004c13e867f04ab528456d41ff86220f2419182cd0c2e1bf413e85610d621a6c1d181ff168e2b744f681fd0c6e09548298b1b229e0e147ea42558b5a185c1c7825509c610d441687c125060c849f844358c6e19443278389846a1014a2d42558c6e16b48a78fc310a608d440993f9034213020ffc69b059a0f2413e831106460e8c2d6861704aa07fc4e9914f0c6e214c7e188130fe608d49fc864f0342101c10c80ad159d095634d86b1059a0f241888323074616b430b801308fa414c8a7885310a2212c409881b0fe61f7c7f59283086a1244327840713c2095458f87b7071111f616683c906220e8c23e44918bca18dc80889ea88fb16b431780ad08fa453c42988130fe64a0c9fc912306420684202944107a511f62d6861709c6139c4f5838f0c6e0f541eb840506424a1a22ac0ad085318bca4a43a3aa36004a1c6c431027e132a188c31106474b14009431180264b243588013062214ac5a843118d6214145ae801306221ac425b827d15ce0f2416685610d364814246867d153d0c462968b4284fb45cc0094015a29e21543a088510fbe1f8c28586170d724af424685af0b62462498686e08027004c3588b7d002a2c9c0568953129e0c44166869b04fa27e45a9832316ee4f541c68b5f09ce52448a7438d802600549058b268647254c4a79516847b1014a4d4015802a10a41d082cd00261ac45be861706220f24356869b0d0a2d7c86f885310a2204c3ef955b0ae2068419183a3086a2d1411e838d16a510d635c8f9e847b08f47a2438da1be212c7f584eb0a1640448b8946715d108f628185271e7a08f40a98b7104fe0a7487d432387920c44166869b00261ac45be8b5f21be214c409955b03421f6427586170d0a0c8c43883b316a60e0421a838d0a4e20d479e438d96be2d14287838c886b3d1426c850507190c8e0098b5f059a004c3588b7d06221a6c86f885310260f24aad8015013206844124197846a086200ac2cd00261ac45be861706220f2434d8b77002a2d7c86f84eb080e214c40987d90fe6556c32a8fbd034208d404c8218802b0b3400986b116fa2ddc21a84e3229e214c42887df002a4f544fc401580260b341e486b116fa185c3f983110d36204c2b883232ab6206c37e8951129a158413186510c9e03340ec83a3100a065c3bb87790f9a1d1c22a8b4526c2) (ReplayFast.packedGroup 6 0xf2c5f48be717c61b6c2a284fd16b5113630285f30ace15ac22681e303ae398463a444d839e159c2b58c9903aa07246414087810e31845398cb114ea29f43e2844d18c2030c01a8cb10aca24cc9ad8cb8889b32c453a8a7d1826021c63080c3006a29cc3e2844d26b6324a609c08718c2026434486830dee29cc6588a7514fa1f142268c130db63ee45ad4c13982632d2043cc6114e632c453a8a7d0f8a15946628087192e304c4998cb49827078c63080c3196201342b28569066e0e84797408798c232c453a8a7d198a31a460980c3006a29cc3e280430a8a32540f18087185632cc02687470ebe17ec3019229185a01447bd83fc98571134658408798c232c453a8a7d0186310c043844d1965021e04380350aca15a491c8755185531a663080c3006a29cc6588a7514fa15942b4833712660e840a98c43010e02743aa8c69247232d42a28cb298d331a40f1931298d72f748d68be298d3078c0ee8c95235a31b262ac5650ace16b42d4898894eb32c42b28569269a29d25fac35b20b129d66588bf514e9314e06480c317c130be095811d185d30f6026804b18f529d653a8c60958729dc8374a75a5d217ec2f9855f21522d6c3308ac319c129ce0958129192d205e6678817197129b62b38a6d14ea172c2d68a7298574d5c19b4a758ace29d45364c2987420cda60fc5fb0aca17cc2b385cf2196199a603c6112a31298608d8a6097f717ec30183fc979f15942b38bce97f30d6c9ce4bf586e6490a5e7c65f20b92f162b2856926992efe32585d2916f33847de8cc6889b1594499444b916e2efc225844d18552efe65a8453185d2ef602880ed08f92ee630185fb07fd2ed6344869300a201542414ba9a4122dba58ac5f30d061c5a589cac316b529e61bc8a78960f0de42594ac38aca159c5d4447d8ad615a401e847c818b021c062809a957b021404d4a718aa612b2507c37107f1263e02581d70e8d0036006809a90b31a543418283181d1c5605e80c917f5172e2d385a516e50a46148816102c62fd20d1c6890d061bcc37a81370b9504be09781a3061504be09781a30e2a090c18847158486159c5618565157a3e3c56543118d1215942b386831f0a1bca148cc2102ea2fe210dc13f0a16139c7bc412f8436216418881a319220a440978715211a087238ac1a30e2a324414888c304391c5634a8c910ace1a0c1408283001e1c52097c1a30d2a1a0c4c78c29025e48d4141412f825e26fa4c7c1a31922159c2b5828f131d04be2b3856b025e263e0e68c76825f068c64882a104c615942b5828f1852263c088807b025e06dc603498f84c6068c64886890aca159c2b585690d0603940768c07187a4b8c0db8ca700fe16246508353207e3cf437b8ba5027e2c4a148c05100a60a42188c31104364c3c3028695143e26fc16f89df183e0b6a188c21b11421a0c0d186950502068430285f3131e087c34a83110d063e7a4c7d30f0aca159c11a8243141e287c50c8b150c2e314ca1493f890b3159c10d8a148e2b48d4148cc29051e31da10dc567191e159c2b581cd1909068e0d18ce1034617ec30285f30522198c42c82b91756086a148c71505220a7430286950ace08d41808f3504862f145638b0f10431b1431d82e928051c561488a710272068c2fd86950be61a0c38a81f310420ae4a6588590cc209241bc88a1010120860f98a7102720b0450c85f314e2068c2fd86610492425c1bc88a11ee51c5614885f3034617ec3318a1885232ef415c87150ad6159415e81b70d0617cc79c898f0c0a1a542b3829106023cd465482df10422c1a58ac5650ace285450c85a5141d29c60d186830d121bc45388ce094f729ec62a4859977a15942b38b7310b22f123e2c7c506d20d9c65f47c58f8a333a53ec5650ad240f253dcc4f0b12317a51bca3719c129de2b3856b25c929c62b2856720062da251bcc850b1232ea4d2c8ef133e06fc450498f8aca159c7f8489d99c232c42b78c7289df306c9778c4889334bbc61d41a38346379c15c92e305231814113c5f30435087630286952001068e1138f2b1faa07dc4558fff1bce0ae49718c6b0aca159c87e898f06f60d5410e85310dde1b5c2b581c90c0a1a542f9868306023cd479c889d052231fc63e8c7b18ca31e46278c77009a04ac065849909de068c50f82e9162913be2778a3683470b7c58381a320b112665668a2905be2a1a148c6830be63ce434a86051e6a15942b3804b05222af45618acd14522a1c30886a3049e0b7c6348ca103a21262148c6830be63ce42b28567134a2ed45df8a710376184c3528290934b1a0c2f98f39134a1a9c3518a7c934b184434185f31e7226940dd8290934b1a543028f350ace2f2c53b8ae105be327c1748a148523012c34185f31e7214c40df8a1f052232cc65a8c5502564daa148c1bf0d2a181479a829113be0b7c4df42918096327c1488498913b1a0c2f98f390aca159c5e289a517722b1c53d918b179e2c3c35382df0c2e31dc65081bb0931089e6f385f3113a089c82082bf0492499a820c5fb0c064102647cb71037e2a8244ec21d0be64212113c5650ace0dec978421d9bce1bbc2b3856b03ee07242b2911305720afc88e90fb06f643f4891821d044e32ba10ec89d0439089e2b2856706f643f432f8227191d448e2b3856b03ee0724642511d8d2a159c5d78a091572))) (q (q (ReplayFast.packedGroup 6 0x238c480918b05be0b744ca86cf218225fc10d94a112dd006601f81c90d4a005c00c801b0c260b9c9e786c90d4a1bf432482fd20ee1cc4a5088fd118a23dc28288f9049a1b1c2738431171a1c3a00dd0c30d920b9c44682fd20ee528443a887b110a222436384e70862132200cc03f0c26005c0e480191102184c17386a5279e18dc00d807105fa071446282a10d762f0c9548ae10b46514200cc2e7112a4f3c17e8904802f192400b85250e6d005e0208043002e19fc3648073184e01c436785d70b06007499e8353007e2f3c0e486a50c920064295902b0732138c1fc870f080a214c42887f30fbe01b45b988e31316234c27a406d8ca6195431b88dd11290066613892b03921a943e28019111225bc3eb897311aa2f0c4b54019925607243528c270e1e212c7f5801916e6256c4c588d3257900660e486a500322db47e140198bca18dc40f8884802f192400b806d016e1cd428294c928864cf401f891b00de00640898071003607140e486a5113210c4453886f111a1ed446c48a7984e22443da88e290df1f1400e80730c2621bc429884b0fe63fac26183810bca3f0c32985a3080a4da41fe489991121ed446a486faa2a1f162738922807f192401f886f11321f14451c6c90e65226601f889903920b9c17e88e90f8a241c12686c91eee07f4a5090770a0a25dc4af843110721b1c086945525321eb2437c03f184e268401f889900de0064437852b0a5a257c08988a311d21ed617a87b4914700fc4bb8019002e0bf44748907029e4a6a437c03f113218dc324873705ce0bf4474890710de450c4cd486f8d8a500a0e4c8b9115e22a445a81c910de00fc46081971186143c32494a10e6622c417e84e70862228c8bb88a69173065c83b88c2915307240cb90c11185072661388bb10de065c461801b00e201cc36786c9039222e445e85d7216e228a266c3df228500fe2b1803f0026532c60091bb0d1a17c483f8730807f22a4037804100e2098c266803f11e63a1413582c11d8123ce2668263121500fe266826300de00fc03888f31b3d1336131856322ea006400b86c90d523ce42f887311e9217cc382801b04c21a64266814f14f90b760fe82dc91bb261c469c5ad0b4e26522b1c94f032f234c466893f0ac6002444082f711a6065c316943f260208d4103893b24ee23fa2b1c8d30ac618b460945639276158c312c235287d158e498819711ba01c4613807311a6189436b85d90d6a220431e803f0d3e18442d692770ca24aa4178882d114e1f042b1857292635554469490b80de01c4479c90b058223ca485c03f0082099c1348d8e91e700fc0208e8104da3662469c197128d158e1338562919b1aa480a457185be15c20cbc881119a234c485803d0082065c479490b8d361a8c5f1893091e7234c49d86130c6a00f40218fe705ee2184a8287f309c6505432948df8b463f0a469c88105f623cc600890b135622a435288d312462fb449548d39276184c31a801b09d22f647ef950511a6531446f48f3910223cc49d861305e24f3c45488cd20e6002449f457185e215c24d5c93b0c6a27bc30980410086218442e87f30e7e242c20390df17ba193c34d89aa93df27bc4404c2989d6101c788493b9276309e01e804110491ede31f87b69827081c980457183fa15c2604c0131eb93006009907497fb09345e9478d9fe61e34a8a4bef8c6a0be48a84bed807e00f4279815e8bcf3da479485110bcd2fa643087f301c52f96009913a97c7010402186270b092f7e31a865094c301245304bdd8d46437a5ecc38509d2447a3b4c0490ed12f5e3398ff297ab101c95a49878b52261a5e9c56120952f3e30786170c2652244c5417d82fa05d46e34bc59a9605e468d4bbd9c6a09b47234ac39c1247cc6df48fda18223f253ec03f007a056253ac1291b2d23fe47f8625120d237646e862511d126ae2d1858312611f5e46a88b1054225ca3e2c8e911820a844d547158c263f7a312c6af0c490dae179824f05be44d2164c36b059108ee114823a8ac709ac6ce444d8d8a158a206c00914590cde63080b9818602f405c92f917a60cdc5eb83e702da2fb219bc0c301720cdc97c83cb17de02f45e981c717be0f8c5f28589081a013c7bd844c881b00042b28567008210344c3444d8172030c05e8bd325f22f641f3816717d910362b78bdc817302f46008089017202da1e5c37b179d0cde0648c530e2a032c644833702da0f9c6464337984e2ef41f38c3b02ce323204ec3591ff9021e1ae8ffc80bf03fc3af9334800332c49e28cb1178a021c000805f199e075c53b8c7e80bf32c453a85650ad24a9c00083cb03ae02740438cb114ea29f4630833718fa151402f433794ee021a02fc05f00ba29dc6048bdf20de2eac131833687970274000805f00ba021c6588a7514fa31846628c1915862eac131844d17de0cde90f9334813b000404391ad158500066688cb114ea29f488a8cb10aca15a46148a75196229f43e2808718561bdc630812b053a32c453e80430aca15a4921833700d60f2c97c8bd50e8e018c3a987d7081a32cc5f3933f188202749b2800117fa113c7bd8c2c97ab00dc01c803518d62f5237bca77187911366588a750aca15a49534087996229d42b28569089a021c37b92a717dd29ce070874c8def32c453a844d010e1a2434186f718c229f42b28569066e) (ReplayFast.packedGroup 6 0x2d8439585db0d822a6a395c86310aa142427391da8bb7284c2ed872b10c614244044a1395821cac28488630bc6284a404c72710121afc64a4ac18a12218c8e045db8e56142443191e90bb6325c56445db8a12218c8f4885509ce176a395c61f0e3a2b04562850910c62d849608a9b0d8208043954ac58a12218c9fd87269583142443191e91582138c42a85db8e4e1ca4404866d0bb61c3c5644ac189c614244318b6110aa2b0464b8c9f0e4e1ca433685db0e1e32545624c9f8a12218c8f24c978a12218c4044ac18a12218c404850910c61ca4271886310aa14242ed8ac123a21c9a560c50910c6178c5604c958f522aa22f1c6390bc51cc62f8873099270e1439284e91f4532461bd842c991f47fc1038257230e18a40da942e942f1c0450b4c8d815a51048a04c8385fa4242621c0350076310a1dac61b076931fe7468e870b1239ea63ec6c90de917162e2834898f733bc685844f1a0931e6364929e98d714640868fe318d531de074941c98eb1aac24f86cd0de21bd42e482bf18ea43fc4914c758d9a127c8094c6d853a1be2635c5191ee10ed601a803b070a13a41da4c698dde0c2a629c2b90615310e20383b098834c1c136877d185b1d8c47f41a384d2496a00bc017034530ae00b8d72843b005c10e4bc9802e2f2233ec0170cf91e3e00b878e984f005c7b04c13802e407a335c0170cd5300600b9338907f005c41f43a5802e0e925fcc0172a2d2fb600b941a884f005c21345d1802e17425f1c01727ed2f3e00b947a9787005c9c3439f802e0e7a212c0170849136e00b84da971b005c9f54a7d802e4fb2215c017085527be00b93e493c7005c9e049bb802e4b724d5c0172725268600b902e9337005c8994995802e3c922cbc0170b2d262e00b8f6e930f005c917497f802e47da4bbc0171e8d25ce00b90ae92df005c858496b802e42aa4afc0172089256e00b90a4929f005c8314947802e409249fc017205924ee00b8fe09263005c7e6492b802e3f12491c0171f0100ce00b80328103005c04048338e0e534a353c5610d4e09344194921802e0de480e491ba12a06040b78dca813b013404e423b85ea44e205fc0bf047500fe127803e921701345fc479d8d2e1e7200ac0390029241e28490388437139410d49058a2a45f2480c69d254923fe08d925e91fb038498448f986ae4d3a47bc257039123d606880b6869710ec1a546b38a561aca479c01322d923c6009915691d3004c93d428780260a1a141c013050520ee294883a91c7004c91148dd802626ea46cc01312412356177945491a7004ca1348c58e022e32461c6a1240123063628fa6917b004c9ff48bba48638e2457c6d325751c4e35287128c3b18749db48a78d3e4a12446c6b527bd1f1635093cc812b180c04a46a980264aaa04ec0cb01390b761d482dc8bc3178472d8e77030e353a2f0c5e11dce05bc6bb45e182e605c46b042c78e7e3cfc12792730bc20b1a0a5c14b21b918c6027805507f61aa4297839907fa190c49e892f00aa013c1fd86a90a5e0e644488631079e254c44688a70a0a402c42e873f115e0094035833512961abc3e24631809e01544a983fb0d5214bc1cc83fd0c62223445385052016218442e873f115e1fcc012806b0662243c20386150c9e168c2d2894b21e224d2457d0df2482243a453c055009e0fec354852f07320ff43238938911b24bc02a804f07f614144a98891114e19b47f988630e8222bc487840709d62232457c69b0e2e252a453c055009e0fec35492410a5d1f1602a804f07f61aa486d852e8d531aa438fcf45124d1aa649788a70d52139448746a9914e24bc4a9804f00aa0fec28286a90f8a0e1445788f48d53229c4a9804f00aa22441fd850511761aa4487894b1f6e22f2354c6a90e3d22f68e788d0917724bc0358067096a24da45cd00b239e238245ace73009e01448968dfe9163058c69348af827e472480847c591e204fca5f91c9233e1f12454d4fb21364a0a453c055009e0e3c448913e9133249c273894a912b1aa4033805500a201ac33f86852a1d22462f885f707f9223602780511bea35a40b4854a91130be417988c6910b1b34241488182de05ac694487b9fee42742098621071e190c2b4856700024d2c19083fd13c64b5c9814875802e3fdc84e81f50826190c1c790a107f24e0c06883711f021a0c34986890b621294851848090df03b4959910887df0fdc1f7428580260a1240fc46722f5201e0988111022a11e407847d787ee4e023e2c2f30ce619ec8e687268b8317047d047b5802e3dca39ec01722d50ca61878357065107be0f78277259a493a39bc35f0076032c09487468c4b00d405d873c8bcb04dc0828013249e0dd425893470dce4d8c18c827a8b0701e403b85d68ac71a745a744c98d3a1a9452842dd81864cfa140c6b9091a4ab2115c7df0f361aec15084f5052a168ca1e421b880e43a42838feb100e55420e4c0130501065e01c91ec80e7005c040902f03ea1bca038c01701b23dbc81786f280db005c0289064808300ac1ca952b1f060f5a01ecb77258e295200bc197129e01b400b801329961a3401e8041287e0c04399806f8be21804110406da216005a021cd791dd208ac754403f8d4a0b7ca41401d8c160f4a00dc6a52a29005e00b85628033184ca6e40178c4a0724613803f002e0b9c00c889105fa)) (q (ReplayFast.packedGroup 6 0x3c3c0b68df486a719243e683529a4701246914d7582da35d203dc07f00f50a1612c8284a19b01e403a84b09f2f0df42eb807b80f612c275ecd371b690c661ba831926c53a0e09c82c09b0718a496f4cc38c92360a5fdccc317f539fe1c793ee9b3704a47cb4d958be618141104d8d8422085c3064d878bee46126c2c5f129dd2906308869f25024ab251ed331265e053a51dca411476139c51e4d83a4ca49e25decbbd1b0636141338d8697772eec6ca8d9b04d63a0a5e3c95f06052eee6ca826904ce36325d9cbbb178e2eca539c12314e5365673f8d9504da3af26a9c04d0096011c6a9492b805224aa85bc23f060533ae01b803b006a33aa855d349244e42aa691c04d1a450d4e1a992789c5b48ac9014e01805650da6e7c5a50b5a2afa6dccdb902c2059c7004db99b7205b4716436f87f60dbc6e7507b86de4332699c38f07f92b0e6998ac29f9b084c8b2492b805a053a07bc0f7125536ce2b4907a9a6b34d40b48db29a3305c468c4dcf8c920ffc1fd839706a534be0248dce95872b0c7e68d2f030236b2710c16102d605b471050b1a69200c40cc9368a15f024c01950ab8ad61a623b2c2690ec918960a28032816b02d43124dcf809a012c6e74e3780a6079c0404bbd977a09a41358e36a14f10c421b50a587e63ac2851cf550d1a46ca850ce451aae05a46eb509b9c8a05846eb4f259236358472d81691bd53ba67748f24818f031c05d8d6aa0ff00dc97a503983c640e253acf9f14e93bf6065907e957b342455e8d6a97174c2c04d80851ac51d760278b8a816b1d7405a4d339f9a34cc0b7816b1a31351617589d099e306c415a827e855f0a3c1574ce599ca3c541ae8efc99cb0d9c1ac8f0699c7339467880c70182338a678ccf101763512672c0c3019602f467250979c26353c0ba8dcaa12b35ac0b48df6a11b013c0678080a0ff02f46b550758a863aca839ce251cd605846fb4a7d8e0e19140498a7c8ecb04943b282b2a0df175c4028080a0cb0d6477f506383b23cba691c0471a45412e06f810ea08b38140b48d78a08305c40b48e009afb05c40b48d7ca07f05a46764dd982c23762043c04d010d017e091805ea07b0d543c0503986d24bfa817c0d708591cde3af8736a05b11dc08b50258d563d6a811c44f12b1407e2f9860307a5407600982750d313a4674881d31d55400e0cc8f929ca339440ea8e3ea00309a4170447188e24852651c12919453ffe099878e9fe3078ca384fe38aa20f146b44c6b8d7e31aa3cec25f0f39270e17d82f913853f8615081bf1d190a96152829702421b82699cdb11c1205a46994fcd9f9a05ec0b281771a353f36561816302c2347a0becbc502fa05840b38d28978b3f340be8bc49f9b34bc6d681831c1d1f2e830800b00221f2a681cfcd1fc2343c1d38d029fc30ea41d58ef49f9b3bc468483ad1e213f2e346868722753f161b9842c9f7b1b1c21884e9086d10fe24f8fac875f18543f987d9075e10fc3274fb992623eea7d3c6a520453e8e218851509893e862b286290c190dde8d58fe6851b459c1a490f7051a0ddc15b895e9857013c6154f9f824e04ac0968d849f1f00dc97b4f858332164402983770af654ec498932c82fb058c0be4d37820e427c0b081691a6d3e0e2a28e249ee7093c7b94f8185d20bc45484b958a8a368a5c5c0d101012e168c8852e96ff2e145bf8b8b0a2a2e52763ce551d9215147634f7b871e191c1fe4c758a4231d27b9c24d15013dc602981eb01011136126844c9edf45247b84b019602429a7b0d07715b13d7e7b28b609ebb053c01482609e8f107420b80809e5717dc2f8804f00aa100a580c6cd08fe2c04378835121f92dfe28b8b7e9e4b492c7894e319c3238943268e30970b1444287850b17092c063668b009dd314f429d8f0c960352bc3784ab985f20bec4da4a87950e2c0455c82e914112a1e54389d705ee2a02543c2f105da272a4efc2f505de0bec54349c193be0be44e04e8d8d820a52743d29911a93a062d18c6c9a7336dc0b48d389cc301fc03d84ac8b6f15bc1b185b69c7328b41268a7e90f70b9c184487590ea21eca8944498d4a0b7c2244de78a222d823d5c2f30f5512be1798511027e12ba40cc2b9060d162e0ef9058888f1ae440c87df237e162c22386dc807b00f46f348a78c7652f201ece6122ea2dec74084f123e2054c479829d181206847ba86bb1c7245d401e88a716d13a0671c917514a9398636b8e3926f245d452a825723e2054c7aa4e478d3e1f043ef85730dbe068414e81c89c733dd471c4ac7840e3d7a4d3cac71522101c55c49859232269c20389848cab185420386549c7323348ba8b691c7245d45bd4e398c5a45d41c18b5f1c6a433c5508b2716ee186435d82a10b5a4f5c4538407108a06843f9948b1f9538d610393c7048647ec0aa8f5e9bcf45d45504d9d88c612126cbc38509ca24226b9cfd7038935a603e916e999f224433345bd8c2a101c2de4cc585d200fa508c6390c6a284265ac20526e932ce18c83349963072412c81c49943037c9844c9f82420d6c2278494992f1ad42848722992b0b6c92e869504be0e92163c2df058d1f2e9a083a90f95309e0a48c26958b15943558698958314242ed87270e521ff48f0475b8c521d6a509c1372685202617891f48bb7142443185db0e4d1cae36585bb0d561bca2edc50910c6) (q (ReplayFast.packedGroup 6 0x17969e285e494eb048c53a417d827a05f2257c4e7095d02fe0e980be90772fec5dc467d8236412a0cac1d103290e461c894ec8b9320ec33e41b38b9206ca1a5c397069535260da938c80e30de4038423385ea08ca46ec6b711b90dae352836a8b9b18cc2e64bed8da62fb21cfc013073d2f0e3178bc293c7182c4f14d279e3e39cc0b38e2a8f9b352469387cc9c1b390c6ea81691aa9349e0b681711a4d37be8298cd89b8b27b44fb84e713d536ee0268dee8bfb17f43038402833f07c40cf4db5913224ba0fdcb5b03f62d7a5fbcef717ee3aba6bac0ad20a5341e1be86e309613406789923b1d71261e4c38f0f1a1a0ea47794cc39f6a3efc5ef4987930e34041d38d06930f0eac1d68eee8f9b35c473881691bf91efe0a4852e87370b4417f41b383661d6a04ad2710ca5017602e9143012a04dc7bb8649219a4e8c258836f0f9a0e6c05b47318e6238a40b3816d1b691cc67068dc502f239c238ec71d1c26372c0bc8e768e3b261c0b081671c0512ce7a4871d0cfe1cc21cac1511ca502568bd8d75015a02546ba805d2286192c7bb8dba812b01741ca87bf072a35d404a80d500ba450c383864b1e9e1924259867f0d12156c99982170426211c92c8b6d1a5512ce7a78689228612cc6614efd82e205b469640959aea192c1ca80951dfa01748a1864b02aa3e5c718478382aa394a04ac395012a48b43258395012a12cc02e8782812b01746ba83952286192c2ad9249260a02526ddcdbb260a0dba77ec3c71b7538b60d785849aeb0e546ba8e2d00ba35d41ca87bf8f7e12126bacd751dfa4e640ac4efd80ba450c1ca864b06de36ec0af4d758c960e546ba84b300ba36ec3c14d7580ba450c1ca8d4d9e9e1a24324870706de43346ba4cc3a48a330a695cd2b1a9937266e58e770306353a6dccdb91b9112ce1bc84b29b770de42aa84b29b57076c0ea8e7a916f22dc74f4d23824604a46cc49879b7605b471743959eee01764c3805d02a236ac4c3805d02a604dc1ca84b12746348a1cacdab130e01740a980e7026e04141ca8a13095a39861bc83cc872b1b2428f8553094e0f341ca90f1101e23c40a74dab9b56261c730808d0a4a3dac05b4e6180ba261c0738137020a004c36487070c96192429585251cc23dac2568e5d0f1e0df45fd83fd063a3f3225fc4bf1cad38ce17e915a9c5b13f42424d2386ea0f321ded0451cf1017629284850a4a01721a0cce51dfa416204ace49208a42843268fca80bb02541bc805d01b704e4256405d812a017432583790c921c1c1de405d930e02541f383790d921b5c8f187070c963dac2568e5d07be046409c83a1071e19242958e2d25b2057c7f183c11f8e024c306830b0dd2053c888953b01ba07fc06d805d212a2ef46c58ef124b5036e0ff8ceb1a460d0406d904506c6078c7978f9919de0a3c67c43419c662ef41a05095817a030c6744e2d8d0622ac37948b7851e37ca18dc267013d036e6b181691bd9025604a89870e0e192c1be84ad115622dc377831b0e5e036c18584d71b19036e39786c90dd21c1c915808b06fa053c16880db260a498c859831d07f922de04a86e906fa1b244c387070c9612b445588cd06361cbc17e815f09a2140c3178fc689ab1354a06431b8dde0c1a06dc6c90dd21c1c91582d124c60c6c2214095930e02540aa94970a5602544c388cd21b64c148f19053119502562958987119a1b248c7809505fa1aac700942501b60e3c31783d281b7436c0af40958d921bcc15e89870e0e463c32482fd0602025445b8e2d01b5410688483fc812b1bcc04a81390f1e0ff49cc9203116e48aa7e5d0951cd5261e29289869de339546e5828f1c852fde3268ef0930f1c1c3258485130e0de4256864902722fdc1dec30b062208441de4bf7930e0de4256813702b1261e4c3930522f6394a4c3c987071e18bc0ac8a1307a50a461488bf69c6f18bc10f4df7823a04a46f04da39c0a375c3268df68be317c4aa949879b56192c82085530a9e129c254815b02ba4c144c38da3047e3f2a4c3c6c90dde1ba4185830701aa1cbc4c38e369f974c146d180d5129e084c9738fcb212f0ae40e45041a2f614ac466850320a6057498288b09f9b1bcc074827a9c6f03541808e3700e63f34379806900aa0f424b4c913122e13944bc49139226260c27489689eff1cbc3064e259ad638940ba8df69e4310c446a407381aa01ca718ce491c6205848398d370c9a381275ecebd1c26372c0bb8e5a9a2733ec689864d1a113af675e8e2302d636ea75ec165224d35866b08d929b5714942424da39c923dfc75e864d217112ce6b484b29ac336ac3268da29a87058c6b04d359e223adc3268f209a43350c69a816302c234827bfce491c62058c6b54ebda17e38c2729ce53212d39761bc842c9ca7394c69d81691b75394e0b181611a59392e06880729a6f426c70c48b19d7a34dc458909e9c933dfc7224e299c5205846fe4e3d89ee3f1a1a0ce5d00c61d243ea87a7056638f47298e4b06823922661c6490e0e0dbc42380b70bee00ac3e69217198535d642380b70bee00ac9364d2ba08235d4695401d8bf20072878d3c5079d0e561e6802b072a458286dc4d10a0539d61e78157203d37be0248dee879f17cc30183ce9c2317cc30183d681ef1a5434980f6935726ac1414dc99b9239d40bc8e10945728ac2038a2e9beb) (ReplayFast.packedGroup 6 0x6fc55944cb8862132a6bac13d192535c634e95149abf2d3c0048a94948316b45204bb7aaaa291a5d9cbb3176d170e32383470b8651ba69cc69d0db934564af8c529a1b04c493041c183822de2684c6b5297533ce11a94fc99cf08ac3d64cd58d561bc264fc1b5283d324600991bd2252314c254895e8fb71a8c56f44478fb62132115c24d04550a2ea31828b088d2ef634686f497773a049d2482f9fa2174c491837b07f520261788809105d26ae32394228fa33d0474945b7824616da05acec30fa237a2023c04701691f461478e9884071f440de417782ee080c72c498782f238240c28dac83d307a4a9a48fd806e45a447e493783aa077c74748cfa12a02ec6a7482586e24c8c7b844d580020c8480f40f581ea1352406cbbd0a8a2eea3dfcb43091a2de2132c265162d1eae572848d15b11c5e69c8b748dd729142468a508a7323cc70089aa855b0ab429c46e59f06384a32fccf50a8a3422156cee9055914e67748e6e89b7384c29d8e2e82ef080c0bb44b98972252a10fcd85266e087a25cc4eb121d1106468810d123d10561b183571dfd080e1018e211b6e05cc6d843f581b2197c64843ed8dd61b9434c42ad9cee14e4735417982f205fc6df4265891a2c8a0bdce131a9e05ec72d420382ca05846f441439dce05ac70141139afa345203bc11300ee1a0c2f9871716fe14bc49b8cd482272f2403bc11320821efc101811300ee23345ad8143007a1ad437f899b278e446409e8b4716b22cec9d88b55086253ec2b0869f1ff216b425c885f05a2481c46c880d20920994524414382263f1403bc14300ee266c5bf40778f7e01dc101c15b02ba4c44982817c80ef050c4cd87bf022610547388f170256080c03b83a109b6054468680c303221dc43a980a084073c5c738812b04c6095c1018151262234346fe844101861b5c15c819103923b2c3b981e50f463a8c14782ac8407095c78b8f55088101de78b8e710256136c0a893111a1a37f406181910ee21dcc3a99047193e3c0c1018e711a1a030c686870b040e026c05080851ae24e641f183f524360fb410c89870c5201da101d3111a1a39c4412939907c6080c6fa930b1de51d6e10390e689b7057c98284ab0f9910560a1899b09b6054482987bf26220514385838f082a0f3491f925326d9105620a80b717f51cc6679903f19cd195e6af8de902d2396226dc15f0286266c6ba414382861efc26d815b26221cc226dc7bf028651d47b343fd8486314a0a1c1430f7e044c700892b0f560ff4056862f1376057c02080e700650ff65bf90531e2e110415c88e907fa537a220cb5b16be2d7475f88cf16750ff607392031049050e3df811303f60ff415c8143073e27ba1fec7bf07321364342811303f6136c10283fd035e38b43ad881528710ff6102839909b2110434586850e12427c9bf83fd0de20af415f815f0152195c491930507f5427e05694e3263e057a3d5c13d02261eac820cb5f0a322cea7fcc69f0b5a18d4a7d920710c20a743f9929106053f1646681fa9f131a945f7400380061dd23dfc7bf133614ba716c6291c593d9e6ba815c8f7f1efc297931b0882044c0fd815b07fb1a2c9bf91b3057e041203bc2c91ece0ff4820807722113d9e7fc8fc500ef00c403b81b68f7f1efc09e811315ba2d7c4f68837152d1eae5ae8add16be1eac5ae8add05be292277cc1e324713afe18b8b4e9c1f3c646ff844f1e0905de70781771b8d107e34e8a9c8833106420f8f88904b4c443e642038592080c7b3411382262092749c2f11f3920962978532843f090c3118825043e4df410281b69bc7105420787b497d30dcc1eb48bf97d22d82089c1130a7d01e603c88be96171a9452a49c3880e270a26ec35d1df1067e0cf83d08227044c26e80d9161607cc2078f8917992c2e4cd8b0a9a8b3afc749828f1bc513764cd953682270e6408984dd07ce056c9888e528227427c6b48143215e14cc1f381131e4927066a289c0a06b40d45be5039825a40e2859c9f5091a27a2857c99b05fd427e4cd9530a0830ccc164807920813d8e1798f6295a71a745694f6385f6277236fc6b524ea1b7a49bce1120a5132e31a8f63099524965a2848d16f514fe29f89368a6714cc49245b783ba16da739c205006524967398f190a763c7a29fc9251cde14fc7354fef8e123fba299c5331cee150478d45338a6614dc737509b9a9606046e34fe58c463f92825c00916ed41162fb85ff0ccd3e065ba84eb16412c4e5898a0c9def190c2098ef7213937261798dc895af279c7c08ad697cf00041d683a717cd3fd65a784e51645307e2fd85f3183e1982708c001064202b47084fc78c8250127dfc3e71ca5381e6f98e050b1237526d7c92b1c0203b48574d319b5e34c40b48e069f2f34b41148dd49dd70d641af8eea9e930df41bc86689cc30dd47304cb980020d8c1ab8cb88e270bbc3894f0f8d6a1a849d082a123313bf63508a529def4e041fe4eef809e01541fd4ea59e0a49bc7524e4b8d4a2922714c2ef007d20267a088089b930bec4ec4d3989ce2d324c4ca37131125460278e4a8a6b254429a8e6b0a6e3c4a29ac5350a8639da68cc6131fe92f161f38ac28beb17d430383d282fb05f45e28d3902da346266ccc4b02c230da58acb1517732ee466c4bfb9b923bf48af45eb9e3e17ac7394bb99792414a020c0a50081)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5c2fd8155038e0e4c536412f866e1a2418885fb06021ccc07e8499044e04bc0ac84d10a5e440c976412f8bf60f2c10983930ad103f62f986831e720c441138001064204bc14880fd02ae054c73a821d181e040c474895f0a0625ac00b80010642149c1f9848506fd0876188812f05ba03f61488859194a03f20e3cca718be32646388c19188e02e40e381db11f904be10e8311044e13bc19b8301195e331c34485fb0e6604bc2f98661043a15a410984d5134e37222b4cce1002e000419086950aca159c44e828704da29aa277c0170d1215942b390f50b9e4454180906d03f503f600b85fb0be603f224cc0d906f22682225c3e712d50f3e8799068862317ec2f980f7002e159c2b285cf1cb217ec2f990690ccd03de33180f6844f089c18883cb0be641ac07b43118be6421407b4227852217ec2f982268523005c2fd85650ace501c2e742278cc203de00b80f7141903f63308b0e81ef005c2b2856716da005c2b2856714dd0356489896920ae13ac48840a58896247a04fc1db1b35005e11386890d06035437983cb002e027c027883a802f089c344868301aa1bcc1e5809f06fa0c4414880a5002e000419083cf1629029634a8283039204dc8194017844e1a2434180d50de60f2c18885f3013e0004190860301fa4b5c1e9801724ce04cc052815501ed03f61138c0f05221a2434180d50de60f2c2f98f39013e159c2b585690932129409b8503242e165c07e4499844e1a2434180d50de6027c1be893f06210a4611386890d060354379809f06fa0c44254893e81ab089c04f86890d0604e437781f301aa46b414880d914ee01c43c78001064215942b3889d13110a4615c86830be63ce406a84990522000419083cf25ce2ee2148c09f01aa46b43418139044e1a2424f84a712a24c446ca81510521126606a8337a35a0b760ab8d9481ab0ae42f9809f044e07cc09c80010642180c24c80d525ae0f3c1bc8c2b00db01b40fbc3011e49035624c8227181e17cc341809f1e7207cc37781390dae1a246ca80d50f1e1bdc16e837900e230ac0368c61066e13bc923892f0c9612e40fb44ef8aa62fea24cc2270932303c0568d948933089c04f86ef0bf60e4c16e847d86f2155492342dd813e089c6078d95260a20ea136cca9183609b4639422785ba1a2434182270de50b76634809e83ef000401d8c6f182e16dc66b41c7824604a460640fd824200046308cc718e6306c6248c9b03b61cdc07e409f813e41c2090c1c71879027e23e813505ba11f404f86890aca159c34186f1186207dc87e841900a2013c148409f88fa46b409a812100020c842f985670ad615a424c80e7289a098c97284ef079e3e548698151125e2f240199053010633046378beb19020ea404f44ef88fa054c24cc49908fa46b46ca449988fa048400083210be6055c1e7900921a637ba23ec47d044e0f2c85442278c0a0ae45d5822688fb04840008321182a12641e78f9509de11f43e58be7163511f6000892f17921b5c2f9847d21a603748298c05199513be24c900900020c841e781210dae164c46690528933126415c8155251d126609085fb0c0a1a5424c830105b644544518a87182112662779093182a1b5c34486830de244540fb88ab1faa46cc53b892317561bdc24c87ee89df02e462b80cd18a10b7615c944c82431a2434186f502421a242b285f30ace1a0c3788c310796421487e41218d121a0c37a84ef0242054c2af4121981613bc29882b9235a30542b3856b1f360cdc09092e51d262f6c5f082dd060230840b58161187d308661181d118492f6e000803b0e8e41643a98c5718724d4c5ed4c0b89de055c2af4be1989a074462742dd800200ec0c890590ee231943a98be119120b7461d44ef8a6213bc6104c05a0c2305a277c55f02aa1b5c298800109de33423f7cc050dae000401d8ffd20b21fbc82f8c58893300046328c8b0932302a090cc2f02413056000835f06c232fa602cc1518091f2e36b80011996330460b87cb17d530860008cd106c21b5c0008cd1198e306c3e58bf098231b5c0008cad18224bbc61f412198b204846104e93809601246124c6583b2074c6324e9180d601942164e81890a01da738c369034d39662fd85f31cb2198a2d8c06b00d216c272cd0f30ccd0a160f282850389393e1c283c8926f047c0948dca80f3173c03c85d912460dec7bd413b890a04ec49f41c1a2f22a6a0bdc1c115cd05be49b8e9082cb05ec0b781651a7538be38582d31efd36f66bf81691a2d06de6c282191b0e3ebc0db4d3f939a271c24689ca9a63190c30683db0ccd34766988d1d1a7e05d46de4d1d82c6058468e46e58dca389a704d1e716b1100633484010ccd120ea1284829b130d9c1b29064938724cca4d49a7950e270c4d34c458d6a4a8c3704a7594ea3c32043c1d7010d2c3e5068c6714d92b5e1348da4957f42544678cf494eb193478e465f8cbe342a412c6b50d822092240c67f0d0a1202508ca111fba1af47e448258d7a2afa2c9c001182e31149778cca88d311a47764583904a164c2c14a1994ea3e7c6c449a795ae2a1c4d38407161e0ba450c4d899c9e049609281291b11380625284a30101120e49984829beb26f416d4dada61e36b26f4c20512e536de1b2819c9b5b081c3168d851b0e1832462c4310a0e23123c6c6b50d3a1e326beca07173e) (ReplayFast.packedGroup 6 0x168c8ea8b2e88331aeca9343cf89fa13fc27183cf083220c45928831070a2b9c54f813f229520c64188b21159e04fc18c48318a2e211a20cc4fd164e13fc5be83cf09c62ddc5748aa111fa141428a855d168a1014418841916f61aec41d8437085e4ac2418c417083a20c43da8fa505fe2f1a47ec13f070a131c3ff901b102227e2423c12f1f6e28fa20ac6830de90f3e27984fd09fe14c42718847082a23f41e7487b8c6a214c42587f31e52194c7da823510f50f3e49a891316ea4f4454d83cf16e5244e28b8935070a18d488f891327f604bc3918a9f128a25245bc885f0542093417c81c70f361f7c6228e8d111a0a5c07e83c906d2075c2d1810702c204f40ce90f91d7a27dc11c8f7c91fb4fec10088fd0e4621744a6873f164a2c8c6b88b20929b0804391894d1f6e2dd24a6c385025e27dc17d9467079124061298b43025e2cfa20ac84709fe13f429884e3082923f612b85050aba132c18588f3039222ae08181ed1e8d10565be8b2716ee25345bd841921ba214442587df1fd6431c5a2812d16e21b4c4559487082922ae00982570bf625dc2178d74908f211c48084f309fa13fc27189351156244c28b84fd09fe138c4b48a9b13e61b0417c824d2396208c430885f0aba206c3cd8499106223f24b4c385025e27dc54f82fb0d8209348e5886110be217440d879b1fa6126426394c311f9244e28b8912915724d412988aa926b2c9451c8b211f122a22455c913126a04bc3528a9b22fe22ac862493593ee2a7c5a186c1239610c442e8fd32189244e527812f14a5211e4898207087e31d420e84170a4220c407b87b5108e0a1c16d4831883a105c1a887b51061244e48084f309fe3d4427e891196fa2c9c52a8aa1168a1a94863824d0862145436387f9234a2f4c3f18b7116122da2480d0a302a647fa47ecb6f163e04bc5b548f19abe2b6a16ec2dd16e5233e3fc86c9253119e631b8678917b14942ae48ab849a460a33cc1fd237219e450b489da97220a242cd10917f5211e076903722023e9241dc5cd16e120cea6b8bfa902f0c0479a4001800238ba403c0011a6111a600084689003000468643ed80020fb23f7c00120391f5e0008ef68f9700046c6473780023fba37bc0011fc91bce0008dae8d5b000471e46a980023f3234cc00114f91a560008fb88d2700047c24689800231da341c001100d19ce00087d687df00041f74667800254ea331c00110650e8e00083a28cc3000488643a580020e92306c0011fb1024e00080928c0b00049c0460380023fa22fdc00111e117ce000922a8b6f000490d43dd80020f7213cc00104f109ee000827a8b6300049ae45a780024b52078c00101e1165e00086a8877f00041df45938002211a074c00101d115ae0008fba8ad300047c6456780023e1a2b2c0010c19154600086988a2701d4069811517f513be1c28f6e89ab18d4a7d93b289970ad415b8f46893342640df85a318da3a32243c50509c6208c5f7951510963ca4a7d8aae89032d345238f891529112e0df8e0c88331a745bd437f8cda5452188c31106fd10565508b7b09ea2952204c2f925a10f3e30d82f915a50f2e28b8e4e8173188c10380b886ff2e3c28a8ba686c74f8c12182071bea0c2a1a0c2f9139104b634e951510a21f7c42987f30c26216c48085cd109a518c02581d3081204b219bc517025d0a2e34e951510a21f7c37e86330b520a2c480412d825a36da18cc5171a310c4628b954a85bb2a6c8258ae2855f0abc6a3817102da3492157cd6d1cd90a96264951482f305dc0bc89871c4236c2148c173130d0a1e3438bbc82cb0b9c0b2426d8a26132a101c20307f503ce12680f2844f03bc45e417982ce05e210ec099119d005e08f8016824b04b409241f386c210520e3c69d1df9055e3428318825f13a47db8ff30cda0e143398f2d09850486003834081fb1aec15240f789022c02079c2f71fc102e63858c94814b03cc7ae401783aa0aba000c001002e159c11380b900a601542d880a518b629ec4be930f133a13ac7088914814b02e405280b9002e16c40288c33009e05a45ff40b980023844000822716290296010801f002e15945c689430b4e24d2000c001014a005c033806b096a00045da80170b62015402980510ace334461a8a37204632ea052c00100aa014400b86890d2602e42438801014902e600b80010b620154028806b0aca153c2a88c1f176a02e448f881718aa2eb44c840b9976a005c2d8805500a215942b3895d131a265c2e58816800317cc3418f3901fa000407b8227002e02e453c83cb002e04bc09081f3083104be00b812f162502e6000815701710486975812f16b502e634a86830d2603f4344800102a61ab411384d50a05000609080fd01ee08740e380010076318460d8ce117e202e409183631b2a303c131921f131e29dc642421d90b236520e3c0170bf6180c1e58a0f219504be66e8c610a763342090c6950d061a4c07e868902aa1ab41138121078e4c3c2814121844e03f407b812f042604842fd85f30cc104be1098121042615a2090c695050e005c87a83cb18ba09b452440f781fa089c2fd85f3024203dc00b85650ace0f3c2e741218bf617cc333801716263374663853d18c103f618880fd025e04840ab81531b2a303c474844a824304bc1888ca501fa4a3c1e5885918ce32941ef8cb90242)) (q (ReplayFast.packedGroup 6 0xb545af41fb83f623345ad803f15ba27b417d82070c5a3dd45aa91d71c6a2d620fdc03f15ba27b417d863d276224bc5ae81fb16b20a34271899b168e414c28b872910c2204c3f98207015a1fd440a8235034207943298405228248fc1e6894713c62f0c1908cb51c9615d45aa428d83f62d645ae803f15ba24bc54b8bef1c961a8c12b828d16a907ee5ae803f15ba27b417d93b1125e07ec27182a30a0605242e8850515a62d6ca6d86230eb6090c34680a906c60c2c2be87b4854700fc56e89ed05f61c8438593b1125e26543108b470a2e2b4c5ad838f08263fdc43a87d72596168c297847508c611dc2378f3b16ad07ee01f8add125e266c0fd813d05461b0a0fdc92f007e2b744cd8b470546145c4f6863d007e2b74a888a9709de2c6a01fc57f16be0aa45ac8a970816217439f8f3f0c6a0b0c0fd88cd16ba218401f8a490e0627b40fe88110dba2d548a783b709c612f41cf8b468dbb15fc5af82a916b22a5c205886110360b0c0fd803f14920d2464f85a3275515fe21a8a9716b61aec128803f1492004c80a8b5d0d3a27b426f8b570d9e450c2829077167652847908b4689bf10d45ad8a9705d609441548b590b52410c93584df021a2cea26fc03f149204f409f85c9168d10d61548b59007e29241b5d1b5064741dc02e42cb80ba46d2154c2cb16be41dc1658b5f152e0bac12882a9064600fc524892f167604343c8842716ae2c6c3678fbd29422d1a191c92f0d3a1a8c5ad8c1316a90b2e165803f07fa2922165c721058607ea154cb5d0afe00fe21a8b5f007e2cec35f82f3049e098c16582a916b900fe21a82c3007e137a165c43505863f1201fc03f086a2d7c179824f04c60aa672582df064500fe01f8b5705522d6421a8b5f0d6a1ea45ad42a9886a2d7c9da843516be18d4161836b09bd00fe222843516be0bcc9d88929125a18e435e803f16b23ed41b5886110be2d7440d87f30fbe23345ad86a10b521634426946301c61b740e980cd055236da01fc2cb168e27b421a8b5f05e64ec47a2950b09c600fc5ae42cb886a2d7c35e863905860b2c16f84df9f8a2d7221ad077152e2cec175843516ae137c5ac8a97049e04343c8ca970c820e4c2d1926b13d910d626f8b59152e190480382e713da10d45a38fcf16761e443cc8f3f238a542c5ae443589be2d644f681fd200e0b9c54b824f10721eb43cd84350f2304343888419037242245ad44dfa762137c4668b5d13da4f3c26f85c385ce464226fc4df152e2d6c4f6824f0542170c5ab85a92241170e5ad89ed03fa093c67391c510722d74a8f8b4689bf0bac54b439f925e0ae4474839f09be2d7c8da937300ba0ff45ac44df952e24bc15c88e9073e27bc28282510d82170c34b84df027a1e444f645c385da094449782b911d20e7c4f780131eaa040c2e186cd0745170e3908505125e2cec45e8b570b8612b403b48bd8bc6217c3cd823b13d91f9613e8b5b0d3a192454b8b3b0fca2d1c28a90d70c1a2c6a3f2cb5b05fa14ac815924d09c60a2c5ab45e78a220bcc16f85e7058e212c42e8f368d8705740ad9305246a22c2358c1fd0d8606fc35845ef8ac216b42f745498ffa1d043f2925723461522455c24f237121ee713885982c635ba243c259090d20ee0f28cb08787082473943b987860ee42b2436f8d3a441a1a9d399061500ae1b780b7005602441a9471584021264866854f22f6189642c871c840318940bf849f09e6080438a84a9094e153c41d84fd22f6017437e870d10f624445a9487b8572095c62993770392054c0f6875d02f920ee312817f093e13cc10084890e1a138c27e883b10f62c5c4808b38907718d441d487b8c6a2fbc3378c6a840313cc312817f0a9e1c545d0849f09122a6c5a68b3f16ee08048bf8c6a908f3454523483b95122a545ec8a928e2b430c312817f0952129c4af95368ceb3b9c72d816d1bd519ae4ef89c085231a8c5b14179a28a2b120bbc177052205e2312c4990952129c2aa893f18d219aa2e6c2070f660554a754563883622f2265c41b1f590d0617d834089334b0c0bf43638eb605541b14487835a0722240c6ab0b7618a4897428395120024567417f850605fc27f84f316a10f3e56d89eb1c52291a0bfc28302fe13cc5a6417f850605fc83b84f309c6430c5a78a9516720a2c9508b4a850705fc14184fd09fe138c59290c316f241dc54f86bb168610c428a810d218a1fe43cd87e3120a1d3c573825105d610dc36c8296850705fc2408283153641dc8ca84fd079e2cfc5718fbd16410f3e17e882317810a0e0bf907702fe120424384fd09c6184c29290c1254215742028283079e132426584991539132e2e68a4d15c21c4c4f8449995ca3ef45a042838d1a132c945830b11560a0a243c2fd23d60c248cb93991e491206861817e879f2b3c51c8a89198a27820bfc4ff09e60f3c0bf8b5088130504312417f879e13cc5a6883b079e13cc27184090902158ca8a884b1e52214c3f986130c6a406424385050aba101432785a309320b9c0bf8173030a178470992111b951266a8a884b1e5211ec38a8674890f53ec5b082f315ed12067d48480881320ec1e784f309c610242b184e32a2a184c2438bef0aba101443d86b5155d102654a848105f22fbc20491bd0ce2218442f89eb1696206c3cd849890770f3c2798b52889b09345dd844c9063) (ReplayFast.packedGroup 6 0xf448888220827714ac7bb852b01660014191813b228641dca5083990d16136438a8ab509be272a09dc52b06460c0429890770c925284a1683990d160d4c25583ff080613641b692cf02a604ec92342238a7e42b427182df1f8618dc4da40b38166088ca6a82490059088e0598249044614c41ce8f5726f6106c2b192a10055088e00280b305ce2a7c96390cf152a00fc11787ff2036088c4e2422f8b2a2a22111c1fd027e438c51040b38166233454f40b395360c8c05981c9a0ee149411140b3807e41dc54d82e7060200140e48611045e2a6c02e82e7060200140e486150c1e1c1c4e78ac915522a3c246850f1e363b64764872f0ce60e3c6b785650cce1f2c05991111d12342c18d8ea083932a6c0e4907700ba08bc5648aa9091a143c78d8e6f0a562ac409f8e2706a612ac6b78169216908be83b805d1eea2aec552848d0a1e3c6c2958aad0436433c54541c9953608d40e489cf159218dc2d68651105a1f7c14090771551072683b8a9b03922a9c28789cd0c6e1c1c11a822f0ca2051c2d18dcf151a51443159116845f27340fe8235105620a47e98f3f0f0a08bc057828d155e04fc42490e309c64de20e4c56d153616b40e4887310ee41dc4e38d3f00ba1ae476c8f1d1cde3b2452093a70252063c13381db207907262d6869f046a18dc328882d105620a43e087df1e7e1e142b981a1046a18dc11780af050207f483b828d154604fc8dc90e304960724511428d8c9214ac01680d908e5001617e800514fd095637a86f90d36237a111c05d068d079e1ce871500f3106c292855a800b090c002830105fa430c83b88cd0d922b8c02e86f50df21a6c2d1823515ce274c14686371f86139c12a400584860012016c52b285a12ac312400580f20c0417e8235005a001457081e7062a088a1a3c4990ab10c563628231037e276c4ec869d0b52184c3198fc30ca2138c41685590fbe0e7a118ce431d4e059c0b88e1706a63552111c235044641dc11889d915de06fc2878ea68463184c319805d055a14cc202851309c6194c312882b044e1cfc387801b0d3a28ca111cafd16b6275c309810683cf149417e8301064601e401680050e5e1cb40f3824115c21c1c83b8223273202dc33983f3004e18a408b85cf1de2381c086816113aa06fc70b422395c208c440f81150956045c03e802f1f164da41118f00846338347788fcb037e276c4eb89d913aa150c1454223a1761fb42c481bf1d8a1b6c4ed41e795c21c1c99983e703ce48d440f8a1904460f7c83b881f1e0204542558d6921761fb41c781d70b1206fc1b487cb1ace011c6824223a46a148c38a834683cf2b841ef81ff1c1a0ef42c488b6805b0bf418091430c8a1b3c23181e710065144a9a802d205a394ca50892a83cf07d436786452286118c12081e70c52088ca2b89231121079e17e830100f2079c36786452286118c3838231072a160c1b893a7062a0f341ea83eb0f950f568a183d5246a4d5481643d5a286149425f81ff1c1a3f2c1478dcd04ce13ba1e6c707077f0fac33343158c8a1c1c0568315071e199a18ac3bf0d9e191419182fd0e0e510411083d30aee0c5435683c301d205621dfc3cd07aa15eca20439584621b3c322914308c61c3417e870727861684016820503ca159411083bf00fa04443c1839508150efe0f2820504421c1c2b2802d05fa0efca108447099e14942814447881648d4a0e81511a423894458855f0a7e0e9c568440ba9be135c0ad43bf840a0efc64642318c8a450c38384cd278608141ed856483cf1b3c322914308c61c1c00981e728a216841b893a7081609fc2cb81c9246a09643148585062a08c2205c1e728a21b3c32285a106e206d49d342318d32394a0f3c1e71075041e2238f6c80f3090c17e80790d9e2b84002872d06020b9c08382311eea173c20585cb0afa2c0a205cdb906a634aa118c23516222774586844b0b5202bc118410780f21b4433f832306020bf41738107246a12ac8bd9015081501e67a782fd064601e412187070e5e11bc7ba951d09f218b430286f30aea515c2bf9077022d15fe01681e928a22b8457187ed0afb16a42d28b048aeb41dc08a446f80f2207c17382fd06020c8c1219235020e102c83b84aa88172774586863716221aec11a815b02b205fc57f8213015a09fc56a8a35028e549c3cb8828868f12ac0ad407985fa2b9417e830108162b84191824308de52849508f7522861914231857d00fa01fc1a391250b325554495898b00f234742ba8e248afb450c7ba8707274e44aca2883eb07be079ca9a81e5222224ac6588e671a3a38943158575854213be5158a3088eb043485a446f961a41dc02e8af1021a42d49508afe88c7034405b83f300524492205c2fd13a606fc2c38005046a0b9c22580af273208c47a785a307e6390c70381611c2d0c8e17e8051009e014c402832315c221f422588c686470c04173840b08c611bc46688ed05be22948da903b06462392237c80508c6239c470804f00a201ac81d88e51f1616a41de4463900a24e444181fd04a21b140df863b05521e243c3879b1e7e0a6c7ce8053009e1bec0ba8d3c8817014402784be873f122469c42a9860e0c2c1739086807f07ec5af803f15ba45d4146c03f15ba07ec5af828d0547192496c428d807e2b741468b5916ba07ec3f28b5e851b00fc56e820703f6))) (q (q (ReplayFast.packedGroup 6 0x34dc046815519f502360728dd71a6e42840b68eb902a6364c06f83e71d66088c1108049011a3aec0b78864811b039469b81531b26023407290a11bae05b475c83e71d6608840cd80df24521d7c3b881910a62151475a81390dde41eca588eb1247a3aba0b7c1dd03ae39f40f28e8e8233039498290a0811b039469b82af04aa3aac0728d3721420abc6eb816d1d720f9c7598223011a088402780490336046483a8cfb1d6e054c2688d930a723ab465087630eae48cc7fe8e7d02de078c0cc8ebb272a4c2c75742af806e00d46c9815119f509560728dd702da3ae4850822103363aac1f38eb3044601246518e7d20b207940b7422386b24292072c0e51d7205c40b38d5710de3862072c0e503d3440418540e583d23ad401380ed1c32058c6ab83e71d661514072811500ea02da072ceb506ca03946c980dd088a1faa0f4c81f03d1088606583e71d6507a60998eb902ce40dc70c419b823a048c6eb92351b25046608c8eb902ce14dc70c81551d6d04661f38eb320ea151475b8eb502aa207c69b40c7818e2af40638b8a82272e546d241079f961514a5140978c1a081c40a8097035e00c4056862f0bfe041c27e8420820f17fc04b925d1fda4e649708207102a06640d7819b006202b41d0813b020e45041ec815320aa24cc19a942519c6354c03e8355102e044450c803f1c1a0ef40eb8f2f0cbd041e7f68207102e0bf47f68659040e20540f680ad0c5e1c2c720840f07ca0f842e98107066a39fa083c207102a3fb40f680d90102354c4ca80ad0742054c1e08ceb17f604cc118803f020e0874050875502263c6c767939f1e45044e288850b1af9041e6888cf50a76342a04bcfed132a02b4317813b040e48344f18695020e025ca88814527323e4c019832d07a60f5c110815322b6205c17e81130d0a07a2089c32d19d618bc1e983a1040e1c2c1618f5b06f6262c720834b07ca0f8408c8d8316fe12ac69786d71ab2527c39881131ca2352c71f8e651cbe02ec1ab8f99051e371a089c0c30226028497d900084431a5c0f4c3e10721025e7f6813b2a2202b4103920d0d2a18bc3858f310f660c04343815d02b23e6c082941d00fa0a1c04b83c11c824b7a04bc62f07b20cb401980970ce61c7209dc25f02821eca083c9e31f5e02b427e85f102ba0cb420440cd8c8e3f6c2b28fd705c902ce2a78498814b148424f90c880f3118422f843b087a10e422e868f09461b342528951093e11141fc85f70c160e3c79c88bb20a6140c7888eb71e0a3bd46ff8dbb1dd6033447c803b0f9e1f543a98079039e018c08d811f1b4e3b3415d941c80f31294251908d2616343a016cd55051e34b2002c02b0d9252841738323000a02cc0158301005a430c21a402d919a090c01689eb014a01e438b801901eb0dac52340a5919a2d4203cc243005a27ac3648235169a18dc00c825500ba128c2528846805b14c4466802d1b8a27dc285813f04a23de416f89b7044227ca016c50b027e09440fe91b90f621ff401688430cde04ec7d19077168500b612891b90f5a142c36484e720ee2d0c363810d240a3a1a015d0770056041c01680b3000a0c8c5a186c7021a481403c84e3014a00fc3df850f08ae1f844fb8fd31e7e21245a840a58a4a4a8424c85551a9901e6015802d0646029403c81c916e902960158107005a2d0c90280b3021a1b1c324800504a200fc24287bf0a1e14cc29f84570e5a0f7c3f3879f0e2206e42d08f191b8a08ec5d4402baa3a0c8c01582fd060200140838485007e02cc12882e709c6433c1ca813d06a624ac0a981e92aaa029485982651f3a1ec43fe85951d7d029605284ab027a00fc3838d45055e1cb407a85510d360e7c1118b170b2a1ffc80d881113d10e7e59c8a47021a376c1348d7a872b00fc1ca9235044e04540ac807d0486084c81786e51d8e42b409f8a47101a2b5a1cac395027e3afca5b4395807e52dc3728fbf09b500ae29284fb1eae4a841a384b3219a11f40154371852e1b6422b431baa0e3d3a083c52b020d0c560868418820f041c18a82430c92528435984730d160db49679246862b4e64a164107805a0c0438d810720762dd2083c3230a3e0d1ca94805c805b041c83b8241005908be324942d0bba1d0a0f3c5052511041e0f38243169a0c8c00280b303ce08bc16f864920ee27ac11a86130392017418a8a6314ae2974083810d091a143c85a8a5f1e3639bc25586cf08c621ea18ac227169e2ce423a803e845f41dc72b822f2732387c0b08de501a202dc0138116845f395ca00831484471b1c85341e7844608bc01f832303cd0c5670f84ab097d08be111800501660c8c173822e851b1454790422f827e094401f822f1f3a406c42b81c9232a1c945908525071508be0e489f28447001405982e709ce07d44fa86bb0d3a10dc218907713d107d628584e704a207f4421866f0277142c273813f277e3e7442587b10e1e1ff42ef901081670014059813b03ea088c1218a9b152a139c285813f045e139c4e6869d2a2a212c83b8feb24ae271a117d3bf1096107ca8a4223848600fc54d8323039103c6078905083eb0c8c0fa82431536072454b4221a36a090411f8e0100b907d60598005060241dc0fa8243153507d629886c90e0e08d4325805d236a1bd437c86491eee1a6c35585a303ea088c1ed83df07ea0dec33387cb0c5e) (ReplayFast.packedGroup 6 0x36d402a804f0d6619244ab880512fa019c0298021003e01446ff8f05023e3a942298b0700ba1b8c78f89810e660f6c32d88b10002053a090c12120ee247a090c70d088a013c02a8835023e1acc44c411f80aa014470740c1823e05ba021c1bd127a010c0de805500a6013c02880c10c62138c0908bfb1c1a394c48d8505027a0cd4268815316c20c9c297885d11221cfc10181d70f1a006c18c897526ee22ca101c8951e71075e1ca889a8243013c02a80511f9604847bd89848243014c0278051134a3832060c04300aa014c027805117f63834ab08505018226cc28e852112f6259c45088ef134a06fc7bd8331123243644d840c1a41601440278bfb0a4214740298e0d2ac2394c09e82030c6a00540608229110e21fc5ec888a8183013c0288f250c26246c5fd850516c221843f98fcb00a638342988055011a2f7c18085a303ae0d9c060812f10da235c7788df70241030602780150182014c022805110d223249ac8df71de1080e28e852112f2258413683852416245a021c1bd00aa013c1fd839f0406010c033806500a6013c028806900d61924295852d070e28f45618e25000a02341e68407162e23241d4887e879b014c027805112ae236c44783a9821a3e5a1cfc04300ce0194028806900d6240c777852b0a5a25c44ae8a3d253623921cac99d037e23b21c8c05500a601447838f01089e381a021c20305fa0e7c1c8839f05fa010c402897d1dde1924295852d0e6625b41c389590d92245410d899880870bf4021839500a63a6a1cfc2fd00860e544028053132e3a6c449404385fa2394402806900d621e432487330d92175c0214395872a0e7c17a88e4873f0e54173880500d201ac2e185d705ea010e4028053009e239c02188e0872b0b9c44983919dde1924295852d0a4a1ccc1c3888b110e223c364887f0436225a101c5251ddd010e2d48042837b06f402780511e4906f602a804f037a14141fd41bd837a254c02780550c86001466741bd87220b9c413804f00aa06f41cc8203128647a44a5890f1f6e249a101c04f00aa080c321889100a601a40358f750baa4f6c2d04391904e01543db804f037a0e64466894b121e249c7db88b8870f01540278d3286a723ec46b883711150cd6010801f20f90cc602a8053133e191c59843299286123448f43279fb614ba12ec3ed04b90c8e36288a68577189c81242b182ba54cc0af40cda9663b7203cc6d30c8e3f6c8ea946b03d60df403c84a105623d1c040908b07f20344822407980f20e1c09991d5275a191c8ea8fdb03d601e41c381330dd2033461585fd018d03361fc86070cc101e68ea8fdb03d6191c06693ad08c201e46158bfa819b1184347864700ea04e406683f907f617dc2c940cd9c164754834868f0d0a4754a2b8d69071e189c06640798d0a01e41fd42b1a3aa3f6c0f586d30c8e51ac24f90ed0942474c7a383f9121a17dc45781e50d0a1612050c2511042028489042af8afa2b82135c63b04d50a9e31782050ac908263178565041237a2147c6c709ce2312135c6c5037e163a12ac50b277d088e28487fb10c22f5c261422182fe155a10ec1290192162a0e8ce551c3a059c767419b9cb6350c71140f1a042165206cc08f07dd031e078846d22f502862d18cf2810f095c84b406d8abe156c2b49346802b35746a780551ace014c6aa80511a5a047400a80871aa237042b680c719d242549738d1702be02846b1830f01b2075c0e983271af202341d083a91ad601b41fa85551add036602a8d671ac60d5c02892551a59028602a8d6700a63554003857b1af2075c1ae8f2f07420282063c015010e35440298d55015a084c04681d3019207440288d2d00aa359c0508d6306ae2982050c02500d60cc2043c0871a2e0054973408780a635540288c411a5900560298d5500a234b400a8d17010e4254064808d042631046a8408784c6014469680151a2e23fc3b187c90eae1d7c01b811d00aa359c0298d55004a001c0438d790142354410e874720aa358c0cd80531aaa074c04680d91ab601546b3821319d2031c03693a90dde35ba10ec0551ace00941ab82228143098c0288d2d002a345c47f87630efa014c8e18d54802b098c0288d2d023a03646ad80551ace014c6aa802500d609dc6a88221043a33a48e180150ef60d5c3aa8d6326a20282110d095043b05440d4c0511ca5036602980511a5a00b411082550352036468b41a980a234b40d481511a9e058469d41a999d200d411080551ace009410e826b06ba0d5c6bc8d6320aa4d346a8856d035109ae12a805300a200b46aa81d51a5a047c003878084ab095468b82691ab9095613192e68443014469680551ace019c0358445089e114c6b78d7714e2014469680551ace113c6b7844500a600b46aa81d5023e019c03582210f4a12c436b82b0844741546b1422180aa359c6b5805300a200b44338d2d1aaa075408f809d1a9d07469738d168353014c6aa81d100a234b408f802d0442345c973826303521de43d082aa844309ac06cc76b0cf901b60e7822103a6356c046837b01b201b2110c35b03aa001c10e8d4f024600d43a38753243a1d320cdc56d065105be0ea828f0ed102360468e44823304acaa640e58ee60a9c24d408d81ca42846eb816d1d720f9c75982230442066c0468eb720ea04640c88cfb0eea0eac3e9408d81ca)) (q (ReplayFast.packedGroup 6 0x184c27184fd00822d4c1b583ce81eb27ac31b80f516a2184c1c780ad0c5e0e54271870f10a6204c3f9839f00d62d242d692830c9e0c8411e439f96a20b0c30983ce872b482c07a8b5113d607f431b82c30c261bf4056862f00320e541c88b4900d60f3a07ac0ad0c5e4e242809119012e434c5a48adb169e184438189eb072a18dc0fe83908033138c30986fd0e1a414c31780ad070e2b6c4f5804103fa18dc5a983950032291c07a806b169e0e445a44395880a48c21c8cc07251a17ba1c7c6a30d4a2d240358a4684a72d4452386a515b60b7c1c78b530d8223c41768041296a2d3405289eb04a620221c7cb51148e0b7c17589eb238a1ebc80d881b10ae029c5a686410726168c84c8b4b0b722e021c3c1bb070e025c05dd16301762d4a1c3c2070c5e3dd4466803d16922d3c04b914d258e0b9c8eb8b4c837706ec04b40bb96a2323c5a486170d46081c1a9886110ba204c39f914f09c6414c05680bb102a1fdc2f8435386a600fa020cb51007e179c52382c306a621843f988f100820d242e2806b193e168c5a68b190b7a2d2a020c03f16a2179c52382c306a6217439f88f1057223a45a4914f09c6414c056862f0082053c0ae4353a7422a521a3c52100f10cf6291914280f30d4403c433586ca0da477d40d38c0217e40698592866718f43404331846a051a104c0e92901000600082088443000411040b3800202ca194c001068d025e0008096839300040e4417f800205fa167c00109310aee00087148403000410040b9800202e2153c0011d010a1e0008c9084e300046f14077800201da136c0010de50986000940e80e70004039420380022f1a0fdc0011e8d07ce0008c2683af00044904071800201c20dec0010e7906ee0008c008353000441f418980020e920c0c00117f105be0008426824300042e8411f80022f8a06ac001179d02ee0008bc2812b00042124081800210aa035c001137501a6000899a80cf00044bf4065800225ca02ac00112dd014e000895e80a300044ad404f8002253a023c00112750116000893080670004019404380020202012c0010f69008e92b84c7070a2c5a010c001071e3904153834d0785007e0b68d40802b18d404a40018002007c01080430822008c00a8045025e243a00ac015027a06a200ac023008a184c0218405000218d400f80d50d7e3fcc43087f30ca600840129479002a222a022c0210086106c49e402580021c8417f802106a6147400f8001009e014444486568047008c4a54015809e005406a801f0042010c02a805300a23e5c1148ea71d3e154c2278ea080475584010401f8002145c00085190a0a008400f804f00a225542798f2b0f9a0e0c0114021803e000402280210176234400f891f00020be4360801f008a1c84297802100ce23340218069080a013c028810d1a5200944b6899d0bb64684273874121a1009600f804500021c842978051021a014c6e981bf1116000417c85e310ba3f4c42f87e300a2007c02287210a5e01540868df1067a014c6e981bf0376013c6948021120a43a4244848f008e33b400f804500021c84297802100ce2334021889b10fe139c1e38024808b00fc1cc80d500ce233400f804300aa013c0288835008a01ac25c8403023e1344729404582de0354021806700d213dc20981811272000428686bf0dae010c202804500a218e4805812110c22174431848b127a1fcc39f874110d6184c00d80e30a9622b42d5818f00ca0ae46cd8ddc8303010c20984f7003e20d4000816f01aa143435f806700d2101449c893d2016184c430885f10c61fcc3f1876f01c6168c468844105f206042a08189027a4dc47ac418180a601446e8858908b105be03388cd1295035600f891e80cf007c48f800101aa007c35f8505007e0ca40338043160e10140278051002a37ec0b481811e9a153206ac01f007e0ca40338043160e00042888f1a803f014400f804f17f500860fd8000803f010c1f283db01aa06a400f94f1004215ac0a740d58a4206a4293816f01aa436c45a41a9809e06a20b7c043219e225438c8e9082433d9439140bb8a1a14244aa40698c8e01a2035c6431d2101a602a80531661008e27180430822252c011871f123d019602a804f089e05a46b2402580aa014428c8dfd1e06113c78b40018002254c02a8021003e013c02885250e761acc17e814f02f9008e274890e8003254c000804300aa013c83b86b30046104c0328503106a187c8dd8dc1119a247c035880500d217540128333007e24e402a80531e023a741c88c7f091a15bc5b240658086008c2098055009e1acc99280008047015402786b320ee192400088050e0e010c033806500420094034806b085a32dc1d083bb07820f1441a84430aca0484011906f02de02ec4cb40238e0e008401186c9158a1aac39982cf050e1614138826082df048441a804300ca01ac21683a100aa014c15d8f01007e02ec8f3412180860194035842d074201a42e9893d106a02ee48f804f002a01540288c7b006a02ec9b287551272015402980511d3a381c780839103e616ac0d340018086019402a804f00d6000483b86b3024210b486789831346258402e8899023d048602a804f0d6641dc0008043080a104c9e3804f002a014448b898312c225e406a90e90a0e37fc7f58169201d000683b81210e1a010c02a804f0d66) (q (ReplayFast.packedGroup 6 0x1442d68b1d01422c9435a86130b46015451c82fb0ae211ec567885f040e1c2c3cd8a890276093415082950372029c92c85810cfe4d142cf40a78c5206bc03340a1810e01444668b230b5a3dd458e40879512021c56781fd05e2028402a80510c6a1bfc36080091fce20dc591886110ba233415c873f164a184c0538cc30342327c11a9097163a1a5c1db914f27ce12f400c408781420154028864b04ae2a243608fe710be323c58e93d31c8e2c8c4668087164a0684053c6cb1fce218440993f909022c72050c0550dfe014451c8a890d82230c7f38b2310c2217c42e86cb119a1fcc39f8b250036184c05384e301c62b3c2408069080a2c7400c905317fa10c458b849f0abd015658f80a100aa2b3c02880f3164a184c58f86bd0dfe192c2d185a50b522c7459186ab023e28e43528a89049a06fc17b8fe714223f7c42f84e30f3647bc034829b20a611448338b16823f2c7c02885a5163a01546478ace80ab01440798b250c262c7c2b88a39023e168c2d28054823f028458f40f3963e01444668b230b5202861bb8a8880a303cc4668b2316424b1c51c8051163e047c593803d0c822b3c54482eb054202844f0411f951203cc4668b2316424b1c51c8051163e0be412682a11eea2c7446089e081e703cc9618b2081e72c84079803f164a014458f811f19062c9c54486bd05f24e84430881b13c20ddc45385a3067605bc00c850320a64684752813d2a41047e01f8b25159e060400c850320a612bc09f8b271c56047c2558a890cca2c5a0c0cacf01e600fc5928b21030228e42f38b270a564ef20c0cb2107fa03ce01f8b25164603cc08f8b27050600fc0288b1f164a2c8c079811f164e144434e86b7164205bc00c90531e6604f405c416f8c062c8208fcb210c824e2c7e78a8905ce0bf400c89e103ea2b3a079c03f162e12141328a89021a37ec7378117022a12ac01380751c4e02dc42c405586922c72028cb2100a20154079803f068e132a079c9e1023e2c9c288863d01e5052e271806920a503ce08f8b2700aa03cc5918a390d4247542d186df053a40ea08fd07700ab015459386cf162e28e40798b231512093483693f505ce2b3c4f0810d08321e6479f91c523722c9407ad51f003101560798b231472015401f82651e1e2a2202ac63f108101465908051258e2c92028c0f31646015456780f500a22c9a07ac055159e004c07a86d30c3a2c74386839d02961a5c12d8259151205bc27190530a52047a0b7c39d007e18fc8a7884b1fd63da48ce8fcf0031052e01f870d0cc60e8c217801920a604fc88d850b2539015600980f50da6187458e80f3164601549fa8b2680ab1b4c00982570746006402a86170d6a145c7c882e70e4e521c46c40f582962c9c07a80f316462a240049469159d052e07a80f30d9e4a7c01f848504ca079c7a740f5962e006421880f316461a7407a8b271402124401f84e30836157c24489e10c7a31ac54440f58e1a03cc36790c1007e1214829850304ca3c62027c6690abe0924123804e81e718fc2df8392817752fc33d82f3233501460048a8880831394015c385080e0eba00cca95003200ac129804116a602ec5a6805106d62d3a028c02b00a20064129804116a641dc36b8b39062e12141139522817701045a98641003200ac129805116a205bc1c98b1920a6168c30d83fd169e1aec1b79077062d014654a804116a601440e48b4c80a30064015825300822d4c32081a8808300ac00c8a9511e2094c02083fd169901064f5863d00322b6c0fe802b00822a5412988f105720bb496888610f160a1c1a982a88057547400c80bb119a00ac4788b52805702ec80a867f13d6006456d8bb7049e18b47ba8b49119a2d3c3828051007e2a5415082e911822d2c3229143200e00ac8678b1901e62d34a0385c107be201c17285a081e7186431b85ad080e08ac27640bb80a2006456d8503152a094c05d8b4f01ea06045a640bb8032014456d804116a62a5412980bb169a42440028c528177006456d8051047a140a028c01909fe01445a988f104022d42028cb5100a208045a7405180a22d341ce82ba80a3138c325817f0912017442d833d1695006600c8f75169223345a7803d13d6014405d8b4d05f649da05dc05104860232028c019046a01445a68719278e1a1c2e64051803201447ba8b49119a2d3c01e8a4713d61f1454a4051803227ac009938916322a540288b5305ee233496390ef169e2d3401f89931eea2d22028d17500332d4400c8c8f16921a8c12b89eb01762a540288b4f07fa425c1438b4d0342202c5a5405193d600648b18b530c7a2a5405d838716322d446478b490d46453417382571a12052c43088dd27d22d2c5a686470351006609d820716a2025c54a801916a60bf416a92e122b63cc45a6868d028a1cd401986490e764cf45c2834d20a62ce45a7828b169500664f58a47152a0bd41268019169e3424150885f0f361f7c20c80f31d1a13d40868b4b0372168c8d48b388033291c54a86c113d618f417a824d16a2025c58c861b0d4a0e3c5a692d12a0a0064430885f09c61fcc3cd8395061608d411f82410ca610140284395853a0af415f829703f6043421f8b38871f188c121908316963e9c842803e86a706fc5a54019948e1a941c78b5306a6217439f80192a290e3e309801905460f3a11ec2c316a2) (ReplayFast.packedGroup 6 0xe843ea813082d7395c07080e50aba12740998edd039e52cc0b3875d1c3e023488181df1d8104c69b0933b1da60c34a2440e581c20394082c559083605fa072c555246a4c740ad40c98192030c05e8ead19fe05ac6ae40e181c212ac72b80e5103e42b470f8163048d039607092b9020a3b541f981051daa04c476c81a11cae0384124800726220392098c1051daa478c70f8e5702c60fcc6ae4105903e03849888ed906b6395c02680e104924ae4072cd9f01ca3b62074cec103b60412072ce57006e04ac82c8ec11cae04ac0c880e500bd038672b8249088a119c23b8ed91daa04ac026835b246a367c01b80e101d233fc0989251033904160828e8482633b641ad804d1cae04ac29890ad0a823b6c0f383e7026235741d083c126ca3b4c3aa87c70479079e85683e7019904c67608d9f006e3b641fa8edf29b2078c24b40e988ce3b6423b8ed51cae092407490ad0a820f9c76d8d5d02aa058c70f40e99db20d6c72b812b088a416a070d2351b3e119c76c84771daa0d6c72b812b088a038424a87eb0fd2004419f40e183ce04c491a8d9f08ce3b6423b8ed506b6013472b8249215a150406b8edb037a055476f8e1f01c203a404681e110c903a609880d7037a3b7c6cf821301d23a120f3d235220605620d0c36507be3b5a066cd5d1cae3b040b184bf019a387c07693211db2395c0468085006a077c064902d1daa242c90c419782fe15620b5ccab0422085c1ee415787ce3b72082cec1195607540ef81e31d2a3ab40f38ede813f00e41ba8e57049232ac0248157026e12c436b81611c3e039c2f281051d82098c04f41579b3e0dd472b811d009206841248cab04a604e49a384b11dbe055c37386ed032e4d8c2a8876302d6058447f8ed11c3e098c1688db284a7367c0d08ec1211e48cc6164249819602f476b824787ce357211ec30f06ae0c92115c64b1ad108160f080c914c1079e82a802f0d25077636586d3096106be9b384ac8113022447a41a986f248920c0c85310c20dfc7f9416f99de33a40b48cf482971bd425480530615047e0048b7c81e714541c640e38a16143c59c40a194d2101c52140678fa20cca020c2051bbd00f6323834c801355540048097014218b401e8635119a038c7ba80670296010417388251f6621843f98b6d252e0152033d51d001218b44278687202901060048f750c5a081c09d870503420a240a582e7023e019ca8e803d014200247ba88cd012e533c382815501e636b411a80412816330a0a5d15b244e26f485b411f8b463dd4144811f2029019e92e8066823f19fc99340f5898e0e1402a40f38c2a0152020c63517be330c41688290cda1af43e08f290ae61ca428b8fdb172d00f601e8009801203cc02080a10c5a006457484f9119a038c8708b7b16d227e42d686110e0618dc0fe80f500aa101c327882d1e8a1f7c1408b4481eb18440569241080a0e42020c0f300120284316870114aa2ba44668b7b0082015428080ad204e2da44fc8aa10c2218dc0fe8ccd07120e42020c8cd16f6028431680e3049e1c041c2840701ea2da44fc86370082052a07ac61501ea27e2079d51d119a558401f80a10a0213e400c80550e020e14079811f14a2093c7ba8b6513ea18dc0fe83b702971ebc8dc411f81422334ab0803f09f20064280805501e600fc280805509f2006410d8f75167a00fc280805509f2006410d84070c2a0e14380907713d203d631b81fd0bdd03ce572821b1ec103a60ee8a72805703a42f98158801323340048ae500122944a8f95610032028401f824f05e6379c42e8f3f237227d2004c02b1ea61abc00480a10b5a00ac31680e301e6218440987f325064a5c19094e300a903ce28894fa805718b400c802b01c61a7c05085ad0c2218d464b850910c222a440987f3064215cc94b81a100aa140422a402b8032028431a862d01c6325c00c8861005600260048ade8057028431a862d204e446402a84e30056038a004c0091531028631680a101c70e0c01f40a787260deca0340a18142029c3908243202a4f1ca7986870b9a0bfa053c0a1258218b438280a727ba3dd418d872d0c82090c1c9940706f60f7c403820508464ca418540a7a9e600f417f40a181ea142c4668b732a3a138c2808055070a0284571803d0d6a2a6c17c83c9027a47ea050d51d0a0201542ca87ff203655544f988ab149d021e074810480ab0154593808720ee2c5a043c051010e2c94050803f0a1e184c02a8b27088a01744f08a8905ea029c56793cf03ea28e400c91b504ca4a22053c055164e01440508087164a192454482fd0296401c58f88a305162c8a050c055164e278402890c30e764a8459182e705fa2c7c5448acf0b520434128926a810f278402a803d159e07f44668b230d722c9c5448251010e00fc38d80190a2a10c442188d509c61a842788a38810f015459384451512043401e8acf119a2c8c028805d04ca143c85a92890956439400c405593c2014402a80870b4602845928613014e2c8c0718a3905f61a942b88acf01e62c7408f814b2a0a2a2208fc6ab0d9644a43959067283e3eac15e9345216103ce02880a1164a184c0718a390ae22b3c35282fb010e168c02a86ff15121b041268fe72a0a217c2718bd300d2006421891d5162d038e02a80a716461b2c04385a317c9029e02880870b4616b458e8349010e))))) (q (q (q (ReplayFast.packedGroup 6 0xb3e0048ab0859b002455442c980122812163c00913f90b060048b3285530024578429580122e8a146c00917050a2e0048b9c850f00244fb428380122ada140c009176109ee00489ce84f30024566427380122e22135c009159109960048a1a84c300245e8425d8012287a12dc009171d09660048bca84ab002459b425380122e9a127c009144d09260048a64848f0024281423d80122de2119c009153d08860048b66843f00245ba421d80122dba10bc009168508460048a5283d7002457340878e12021a0f3c36706d213720e3c15102f9068e0f38a5503461b447a781e714aa14b40d1c00914a61bf45288a210d7628b40f38a55038e291408681a3003207ac01f84850dd6143c2958df903df12ac90a832e83d700240e38a530dfa288451686bb0346006408682eb04a2147c8a189b7149a07f431d81bf04d608cc19d80af0d65079e528840d1441077e35c848d0a910136026804908b507762878f0882eb1904053903b048a05d20ecc4e7027e142c12a884b2a2a19bc33891af0989052e30a814a83a71c040d141cf8c6a227432741c58a2e00620dec34b006506de2a7817e835f1ae4350824f0519050e0d781431ced06be0c281731b95068e12882eb034506b616387990831068e21885e901e610c4a25419b8c6e4a52020d4470c5e02b404a804104c105ee09b80528017002c90c417996b63ed4560901682eb0adc15a804282cb05940cd414b870a1394203947f044501fe0bc833880eb4b840db405789d20152018c05700ea046c070817b040e38dc56392af043205d40d68031244e26f403f814b0a0500c6103870b05b615442f981a3093e129c221814b006225020d6c6ed061505ee08d82b100e905d6373830a81c305240904075840e4abc10c8075137a0b6c07094eb1c6e2b1c110814901ef07bc826407581c2015c10394eb1c6e2b1c07b8221023601d207bc219040e49748ff82db036e07c4a3640e180ae038437c805702ea081ca7592af043226f40bd820705b6440c19480f700ed05ee10392af043226f416d94eb1c6e2b1c0bf817a81c34abc10c81f106f6081ca7585d302ea38dc5638d870e16046c91382db065235a4070825d061503860d180e100ed068e26985028343054c03b411b98a6015a032ca6715660a845d24057861605d410394eb1c6e2b1c6c292af04321c2c9be89bd05b6440c0d080570b9e046c0a4814502be068c74181ad04f2019428190cd057644245d98d2a834705240d1411b84324abc6c28ac7040e38dca75817526fa26f416d805722061b5408d82c9291a11fa08dc17504324abc6c28d87158e081c71b94eb26fa26f416d81a100ae1b54345867f0e16052409d814502be068c7418469035a046a0d1c3290a05015e0f28057059906866e181350581015e36981a10272474c02b859c83430ca40bd807682eb361417e8174833b48d40af407582f601a40af923520a6513403a91090f9905ee0a4850282eb1ce48ad416b826a51320abd081165a3fec59b4131826204ce2748018826305ec5be408182fe157a027c4e32076029415f82bd009e02049a38126809f0afc040804e824f0b3c2af40bb9582217479f85db0ffa02ea091c55502fd04763648cd482370c7c019410584a207f431d81bf2132410c935881d02ea12ea065c24306160afc32082431f8e53f406580d70379037e06f81a2813f02b404f40fb824e1252074c2f50d61032e15c80ca80031a3c000403d806200f2072c35b0669034e30480d281c347547ed81eb06a201e43238403038a1b4c8098075263103363b3882e8197090c10f402d805a356a064c1450065027e317804517d2450204ec2eb05ea274a031c2fb05ea2b2a010c62f004100ee0568219191a10a41b98052802f032c04f803b1dae018c6f280171b3e037c08d80371cae12fc9cc808d07e603ec76a8763013a074c0ec8e9503ca3a1204fc0631bca387c0b08e5680db4c140ac403b9cae018c6f284bf02da055a00bce57002e387c03181611bc9005e00b8ed90196018c6f28e57023a012407381531db615040a88cff006a030c25f83e727323b5c046836507560874760924f20c63a1200bce5700c63794070803b1da60dd406580cd0aa63b5c72b80c90a9e04dc0318de5023a0124655815101ce203c67f82b1006a098c03685e509623b0407486d7013e341c0ee928b1dbe003c1b38e950e921e9c00b409f86ea04dc258801300c6379465586a90fde484c7428ed506b2027a036c0cb01ce018c232851b0bf6480c25f403b9cae018c6f28105019603342a98ed70a9e3b6c1d3835f0076395c064853100c6379408e8049195633fc0ae82b1002612fc9cc808d043a3b04139806d1dbe078479740cd807e04dc0658e571956039476d85431dae0de425681af096a117406685b104f5033609b8e5701ca3b6c2a18ed706f206bc06584b5024633fc15883e7002601c4066412380c6379472b810582a20382072ce5700c637940a980e182c2387a065c0631bca395c0b68edc80c7038403180e50196157401f40cb81ca0384082803f00c7018c72b80e11dba14f429b853b1dae3b6c76c81330351032606580c91dad018e0708edd1cae039476c853b00c600fa072ce5701c23b7498e81671c3d018e2228e5701c214c40728ed70aba032c2358ed5009a0d6491a8d9f006e048c0b5935900c6) (ReplayFast.packedGroup 6 0x3c721408998c6443c041c3f1077d01be1be817a809701240f18ff11ce239ac0eb8e6e8053372c01c821319de030c01a8c37041e0854121824101f624dc00b80050c4a19cc0038d2d010a026c3aa87590ea61ef43b881910a6200a40cc8dd503aa1d2c1aa805305fe0b0c8008d7f026e041c1f2806e8053005c07d8039042a30dc12086250ce6394c1098cef1b96030c696808501361d543b080830052012c01983970ccd020e06e80e7261235fa025c0fb126e372c01c821319de030c10a8c37048218943398d2d010a026c3a9877103221d643de8755000e00d400b800501061d2c1aa805305fe0b0c8008d7f026e0f94083402981f624dc6e58039042633bc0618215186e090431286731a5a021404d87530ee2064429887551ca6001c01a8243000a0c04014809301061d2c1aa805305fe05341f883e519ca14bc2c883270095020e0f181d51c0a16446ea406f86aa30dc1ef842d1be60ee41ab8dec80b7400c778404b9f4a3e2a01cc0fb002e0c0411f824302aa0b0c025800700b601bc09480bd0072020c6c7826920021ee43b080fe810748d40b48dcc8073005c01c826703b60b843dc87a30ef61d2c15981a50356470c1aa86d70b5e064c2b685d92a6a3aa2037c0171aa2099c17087b90ef606948e181932a6a355202dc0171c76099c17087b90ef606948e181932a6a390a025c155040e0c0438582c30486090407d8017000a4e6405b808905b605fc0378027010602446d58faf0096016c072826705c205643dc92350f461dec15591c31de2030c67c40e59c76030c67b404b9b5607440ff8e3b1c2a33dc73d8035009604a4346868702c2059c6e68e8b0e8e0f9c07790510222105423b945701c907fe13382e10f721eec3bd87572386026c67c41d18ea61d4404d82e104ce33da0d2c26703b606920aac00505fd03ee180824b19fa39540ff81d10112356c0b18e1d23c60c047648e55051207440ff824b19fa4e646ad8155017a3b342a081910ee6411c07684ab246a40b42228d991d8a0d6c07d424b8602327472a826503fe074440f8ec71d92150476683e71ab6058c70e83db07ca092c16990370b4e3f8c2b2424b86023b1c0e88e551d9215047668c9d07ce356c0b18e1d09a20f940ff826d0cba3f8c81b41d19caa3b3c0e88171049507fe6f08e5503fe05849cc8e1c84cb0c0472a80c3051206443b8875304c90a2669192351bed099697e809b1c3a0214125d3991ab508ee6de8d8a80f32dfc03c94f884734e64184406da46a21bc03642378d4a28b2114ce551cde40e473c40e18a0a03845bf41bd8a2227ea0c5c33d007d04762dd811c830738b40de417f9f26497417f4143828619d20a8ce4d1bb2386a0a5c32509d213ac52e4145a3fe23dc6e18c0882671c9400c4001887a011400040f18292091a03ac15f0d5a0562031c5a300af2f5486f403d81e220e2011c2351fda00f401184e300d20d2c160403d8046138c03482351fda00f41a58294807b008c274823c804704ec11a8fed0046099413582c10c6e08dc11c82f5007a2d6c3a7947902f2098414a813d0d820f2a01ecfed0582185417682f10586101c01e8295201a052409082fd0a0a098400b88bf03ce3d7c17181190f7100f67f682c1080e1854161803d05fa3cc409e81510ff61f64438809900ea0c0a01ec50b080e0bb4130801703ce3d7c0a582e3031a4c5c3dd4023846a3fb402b8a510d4a006c4258feb1e5204cc01e89e5151a2ca417a9505166a1d3c17e8b5b1e62142c09e933d004500f602b8a510036212c79481331fd621443cd813b00c61d3c12f82fd1c662d6c79892e1049604f40a2803313ea054499e803d16822e6c11d8aae82a30e14484406380ae2944352806302a22734a828a1c82a3018c11a805714a2006c429884b1e5204cc42a87411fd61fcc3ec8637046e08e40a8813b02f207a40bf830b119654fc88441798d8602cc0f4871c82a3184c5ad81790eee310c2038ba5135e193c2a58547218e0da40c14133a8f240345ad82e705fa379c5bd4109a55e0a2202bd14d05ce323c11a916302a214145bd863500ae1ca41358a9910ba3fb4a3486a30e7e2a34099951480af08d48b1815116f645341738c8f25a2217439f810904ca282c7f69469229e015c5014109a29a0b9c11a91630a0a2dec968885d02122d6c7e991ff027a3fb4a348ff501ea00620a8d1ff02364c140a8835111e504268b18b7b0a0a14c411c914d05ce47fc09e826305864b44360885f10c61e6c3b7818b02121dc43a882e1002d062e7a58521168104260c881090252062c114829886a347fc8818bfa80c74f2c0318a1c83cf14448db4075a29a4df403a40e59b12079c0728f0a869b20cc38e42d989ce006216bce9710463a6212fc68d1c65082e2d285bd1f822f720dbc10d0d4e50aa0bfc1550eb60aec0db817f0942127402980308307063424b40d784160b6416b8601041a097c5f6406181ae0de4012405f80c209a43b2849300bd007e0c1801e8697502400c4347942606820ebc13703ad0c463848682801300241884131801204c207bc00901ed0cfe00484d4867b00243df433980123e0219ac0091ec50cce004903482af00240ab432f8012436a192c00914750c7e0049052863700245c9430f80122be2186c009209d0bc600489a885db00244d642e5801223aa16ac0091509)) (q (ReplayFast.packedGroup 6 0x3b9208bc011022d044e0088113022f2ae451482f5137d044e26480110266212c794847b14a9043e04b8054820f000c68041058c6a145c36f40ff869608f207dc881213503e691a81c681df358403340ed803e05cc0c38d1a81d707c45df40e98a1a4b4442f879b10c2206c3608377037e0c8c326829b089e3d7a073c5690a5d01d60568074800b090c00240e582ea001206fc64b032d013e02780048103192c04040dda5860012065c0cb0009029e0538004817302e400240d98802001206bc39300090336834800481931cdc00240c78dee0012061cf4900090306a028004817b192c72e40bb8c961d9a05bcc7900090296a79800481374f8c00240958c963522049c189000902461ce8004811f4ef400240498c960122045c2450009022684e8004810f190c00240858c820012041c623000901f632585ce80df106c00240678cd2001202fc05f00ce145c00c851101d600fa033c01113f1017e008806713fe143c504805f28f2281a02fc51700bd019e0e294790379017e28a89fe80b7097450e8a09142a279c309869d0c6616a402b4059826a021a028c2f30175001e0528006803f061400f404b8c2a066a024c123196d00e6384831e8043191c010403780b242aa002c017043e00dc16f8005027e12dc0248a9b0052293c4f98027056a0adc4088b73232a1eb480d86bb0fbe215c01c8133012a0142024c21f006e0014161803f153607040fa89f2806f01245bb803715c6087c00284e70e9e00fa01bc04b00b62b8c3a782a305fa2a6c97089f305ea017c5b5924d278600dc4118d9d1c123b8201bd2e12786035c1a7803680bf2a6c17a8587037e073416b405b80922dda025c04916ee001428a850b00962bf413e8b8680971d3c571404995360124527804b000a145c10f91cf08923edc57181bb00a1012e10f8a4f05f2001401f8449120e2b8c04b805080932a6c36082f9000a087c024803f095e4684a338ae28093087c54d86c1000a145c8e7885f1f6e1f7c028821f004e46545b984110073049c8ae8028806f05040644035806a049a002c21f007200dc54d8019167e012400282dd15c61cec28f82e722862dac4f980e9020a0b7c2d185cb149e0d245b140498072087c01b8e09090a2cfc5b98a9b021a001457182eb035a293c1138dfa807300e4002c005003100e601c927f003100e601c8019006e2a6c024810d0a3a2ddc0f785191c05012601b8b3e80732a6c00c8037043e2cfc5718b77007e1b1c12884492742293c42f885d0f361cfc3888039193e469c4f94039967e2ddc28c821f0dfa0a445b18561229e4124271842f00724c6a01bc019153600dca94821f007e2ddc0028ae305ba179c0138a4e807304f403389f2806f54a401f821f006e2b8c29489f324fe00e409e85c92772293c19c87128073087c5b9803715c627cca94803f1022406c42b918d294e014201bc52905fa07ca01ac41d082e0094014402d853a122463e40298616000c183402798a6000c40c401184be0bf48c7400f831e366a004c2bb0011003612382a6801723cc17f4007893e14840cb400580d2052441181208007002c01c800500064e6447a8027011e0bfc08b870b05b6085406c85b70f39000e01c800b200603ec00b8005000e003c016800305fe031c98e820f23f1000e00b80fb001600e48018007001e00b40019235001a084c0ac400d802e03ec00592351b1609a41808037000e00e4006803504262afc114400d8016001417f84ab0072400c7ed8213002e03ec00592351b1609a418080371cde001c01c900303da2afc0ce801104520d8c0664003802e03ec00580392006001c007802d060204a405e816302e2000c01b8269001a00a481c81d5217608c47548035801603b401c9003000a0bfc81b84ab073611c481682d300fa11e42a8821311c615e40ce8363033e191c82e400d81f200e400580050602389c78d82ff11e6084c0ce800505fe02cc04b832e8007002c0068003246a3692006c0fb001600e480181d5246a3642001c00f02e2058c05e80fb0252005c00580392006001c016800d1b0236a40768155206e12ac81684451b420d6c01a8003032100d616985410226369c1ed85a707ca3f8c2b3402d8e161c246318c87025202f40b1817103aa312c66f80ed029e478c0458cd317e600a401a8c1d2622054c23b8cdb197a15045fa402984d2017c83f4011806e0494721822903aa15ec731836120fd003e07d8d4f0252001c005803903da005c1208213157e33a40f28d5503aa003c6b38fff1ade48d468b826900be3e3a007c0fb007207946aa81d5042633a455f82431a9e04a400b800d1a2e09a490f87a1000e3e3c159835d06ae1b5c6bc92211ac5003691a800b807207b407d8017060209041098215005218940078169002219cc0058abf02de0ef40f281e3006a012449b8e0d005a037c11d800d1ace012c6b783692061012e09b878e801b00d477c81c30eaa0032008cc0327323362005c029001e05a412086250072085410980fb126e005c1808673157e05bc0f28e0d005a075406f823b00de020c6b78d6703aa00d4024835b089e03043a5800a801f090431280290072085410980fb126e07b400b830118c6016c67a8673006a2afc6a7808501361d543e187610eda32846c5804b1cf201bc7378089021e00440418e6906b6242c1a181d50b0e) (ReplayFast.packedGroup 6 0xcbc7184015805e005406382b9004a02ac158402f802a04e406184b0802b04e400a84b106ea4e8c02a93471a0600bc1139305077a3f2c0fb809a805f04e43ee80158572005403082b0802b00e415c86ed0dce005402a805d268e34d401f8025094e01cc5fb9449005e507403f8cc9075602a4689407f80fe0c241cd815a80e74d1c72483ad074e344c0678d6b199220040b48da280730ae400a813900e600fa00ac05500ba4d1c2988407090a3dac06d80bd0dce1bb415c8355185214d42828039046a3c4402a84070c2a0ccc00a86c1046500e629a8055080e14c47248d3520ea3c5418f803906221a246d1820501dd00962538024818f036c061c0ad1cc101d631780748183047c01ec1c9007e072401e907700ba0304061822b022a14ac10b818b0a1e37e4062c10d0465030e06081c9007a02e483b805d0a56085c0c581dc818349fc01ec019039241dc01e85150a1609ca01ec1c920ee01540608273059a0aa412880c305d207f401e40c3a0ee0b1c060c1c900aa185406082d5050643a43fd87ff203619e413d40c180aa0e140f582eb0d8e043404181d3047a233c07940a7863e03d2045c24701ea04f43614087800a021c060808b014e035c01280cc817302e405fc52b017e4b3a05cc0b9004502fe295883c817300fc2038054816f4c1407c40b39e620c241839103273207da050c2e71e620b9c11c82e71236440c1834073894e1bb437380730561026e326808c80e3017406f406f87320c4c279806f0a3a54f4014401fa732007a037c51d2a8201bc06f84a92a82107485e86850d1601c420b947921860094182409185f60be413d408fa622054c0be402d8d8e00b434d81d2805b10c409f8f770a0a46441738251058a1e643f09181005a2412042c217050e10c428288d50d8e08ca041c515027e10c435c825103a6043417582c50f321f841b8407b847a07245ad801900222b940ec89f480f3149403c4067800a019a03cc0910652023c00280c3220a00a2011c0230a3e00148a180b70122021419480c300f601bc06c40238a5601e4a16401f803e008a03cc079007e020c049c34d0559020e25580851f9d01e60428fcf01961212032c4c90e1d016e300860b01a60fe200fc0ed003e347c0b88dbe801f003c82c402381f6195a006c207058604ec006826323fe3e4412b800311a605140f28017011a0b843dc87bb0ec21e4c0148dc300464c14706823b017e23fc6964023840e3e440018fed028a51a4647811b2a7202cc07b400d8022016c01182070192025c18f8065007e1444011809b03ca1c2c10380830276031c05c8093070204f4970800d05ce3f6c41283c90031019608f810f0992008c04b805b00ca43744258feb00f200fc05c813d022d01e6103802301910196271806902ad016e06e8023812e0284062802300b651e40a480690242138c282801b10aa1d0402a803f0022101c2a394cd1249016e04b80c509920284008802301e2016c59580650266004455988510f361f7c27a94630b462e7c50382f5062a10ca02dc05b027a025c06284c90142008c0788079021e14c4008872509d241e46498853109610bc3ec8feb076a40a4096850516e222bc5a240798022055c00d885310a2212c3ec87df1fd63e8c03c8c93076a40a46cb842f0a0a038409688af175d01e65488b17054213d4a31883080b7025c06284c90022008c078813b1e62000c087872509d241e402d8853109605e43ec8feb076a40a46cb81e90a0a01e40968bae80b73cc400187b324ba184c008813b0e4a13a41c28853109621547f5874102f202340f4871d0a0a130c33b805b298a14ba02dc01110363ec402d8637142e08942c68dd5175e058480240f180222dea011c0c50992184c04b863501e2008c173900d1e6204f417c8a8d155e145c27487448047008c8068f31027a03fca828319155d008e0018023011903c6062810f01e20b9c8068337068103c606284c9021e11ec42e873f2a2a138c0348132818b08f407880c528f202843508109020a042407880c5014203f4a3c801881fb16cc2d686b50d4214c428b94fb10be1e543cd87df0dc208cc12682f923023a3407e8419092a042c3f887eb0efe0654137410981420a841194105820a223417c82ce81e3004408f40c58142004404b80c501e2044c0ab825304aa0a041c2821b0c2a101c12d81190246096413c84f5108a1f643f983b30caa026411a821902123f6a091c0110b7a20b43ef84f504f1046600882550502094c10d825b0b4616a48ea82588227025c02a803f012e03140898f31063604f419f885d1fa6045e6cb80188227025c062831f0c6a025c05080c501e21ad41738fb310c21f6430a8407039e005c62186350d6a3ecc42f879b0b6a16cc16182e30f720c6c0f3818f1ebe04640d3841905c903c60088261052a0b045ad8635070a139411187f30046051a062c01129b6052480681210d0e1a341738505007e031413082c104d6185420386c100460052062c11f00aa11ec43087f313264a5c11085a30b5218a4897821c8143084452880a128f2044c08740a194a2004404b82c3002e0b843dd8757022e031405080f0818b184c5288011029201a409084e30a0a2b4c52a40a18c26052c6b8885310961f647f58f2908f6299c52180a114d20e1400183b31b2e031404640f1812e4034798814b01e2))) (q (q (ReplayFast.packedGroup 6 0x6c510408b810a010403d94f100aa13ac31a851103021fcc044c33106110216019801880ef14c427b807680df05441f38d1c80830104014405186d204ac24b40418122014422286bf00f6379c42f879b001a0ae414e80410466477c1084051806601bc16782cd29e20142037c07b1bce217c3cd800d05720a7401986c100de09c492082c904920a347a181b9037e3f6c145406f8d8201ec6f3885f0f3621843f9800d05720a740198055252e168c0288249051a3d0c8ea828b037e0b22028c051001a0afc042806f0699021695c90371e7901be03d85310a4e0f9c95c8017065e394a028c07b00aa101c28885311e26149c95c8017065e41ca019c06f0066145c25b833500f614c42ed87fd010a04fc028803b014d0216037803303d501ee03d800c800f001c006406f801a01bc03dc03f000e00d60068015006901be05085db0ffa14c405980030a2e3fb402dc4b7063e022a019c51700f6471c42e8fd3010a005425b812f00aa01fc194803f09ce1cfca8a866f098617b4338869b063204f400d911b095e21843c5800d011249740198a4b00de189c6b989aa80670054194801724ba003415c88e926ee46c404780b70bf2083402d83e3293600cc19689c2811301c4516822702ed021628b807b238e217439f812f00aa0034042803f095e139c18c801b2a2a04f40448a2d00221f6a044c00d01aa025a042c521071501fe00a804f0822049a03dc517025e015403d89d30166000c7f6407b8a2e04bc02a813f00760c62037c635148a26dc5268a2105ee06fc074822c80db00ec02a405380de0062006c00d00a601b4038816480db014c006807100da3af2029c00d00a601c411c40538052440c00680711e4901060628216807702b4271815d02be00ec0b580288077138c029807b288e2f3401d81010362010203dc027001a021403d805480a70214271831f179a040c01d82770051011615c848711d2027c008862f015a01141eb8cb30026040c01d805304ea1fd4304855102ba1b3403f408580de138c7a28016800b0014585400b800a002a041c00501c101fe002834680fb00140d0407b800a04c203cc0050cd501de002807680eb00145504073800a2742038c00505fd01ae002889e80cf00145794065800a27fa030c00514b50176002896480b300144b1404f800a14ba024c0051555010e0028a06807b00145cf4039800a047a01bc005173100be0028a54805b00145b4402b800a2ba2012c0051689008e0028b70803f00144fc4017800a005403b4011857206d41a481b304fe171c081804300a6166a002d0770022005c01180cb0032007c002833d042e022402a90e90ff21f8c4828232803f005c03c803e8023005c03c803f0022005c0524011802e001404480550c3641dc01180cb002201e4123848505b20b9c00f81a31e321eac9e790b2803f039400bc01720ee00ac113801f004a00fc02e8092804b41dc038801f805600942958307267a017480382b503961cec8c8803f00f6004c0088707005a1a0c00f8dfb1dc63a8414982ef138900b64e987ab15c23a840df8a7e804b0724397872d000614ac01580110a5a0174165807b007e023400f802514ea3c34203805500d6130404a807c804b14b402e802b044e0b2c008852b00f6007c012402b805a00bc01b802b0c9214ac359847306da0122015c037005a00bc27180bf00aa1854008803d00de02e4324852b0d6611cc015833b04560db40d182a500a60b7c429821913a6206c3f981e50c6e193c2d1945115c216a41918a82806f00b40179305015e138c05f80550c2a004401e806f01721c1c1cc86490a5643ac26482a5007e068c42982df0f161fcc4e9863700ae194c2d1823504320794a288ae1055e16a47d08a8303f20274793402f845e00b6008802d20ee07ac00c8217005e01ec041827b035e093a017c30d0e42004406080ad00ba1c1c364919100561cbc042869b0dea082403a402da0ee00bc03d803700720b7c00c81d9137200b44da40398032004456c8011046e139c008951514fe38e41474037805e01ec8c8800305ce41dc0e4805d00220c3c01b8aed15ea28bc4e98a8108621a947b986c7089a2b8408e830b15f60a740db403785be296452e802d144900be0e49077007e00bc16f86d70022068a017c6d70c260044017801909ce019442a81df00222b62017c50f0a162baa015d19121d6000c6c2402587ce529200fc03f03161eac18b81d9216500765e28176802b00a4004c00902724d1c00a8009268e019c004801d02720de40d484ad0aa6013c693401d801204e400e801f06f206a42568553009e0fa42f5401f80124d1c033401d801204e49a38015a746019a004d347002a04e40d4801d090a153c279805d22f600240838142803b04e400a81a900ba4d1c37386ed003a1c2c40080b3000639246d18e3102da0b440a48d010a9e039a00ec139002a06a49a3801d09e613f4100854f004a030400f800301a2178200fc1c51a01007615c82bd0dda1b9c09c801503524d1c06d8375003e13dc056862f003a17d401583d325b60c7401b401f8dda1b9c00a82470e12200401780030072134400f403980060ae402c870902b205dc26787cb07ee2b0a017c6e70dda00541238709100204e40d49347007200bc6804039827200540d486e70dda091c3848801268e368c0b68e48805f) (ReplayFast.packedGroup 4 0x16c00c4003800e00fc20380b3000604ec004800f001a14142858031007a0264051820b076200dc19086ab03050056003803f00120014309800f001a1b5c030805900ba1a9400d885310aa1fcc3a0801500ce025c041806500aa18dc025840700ae194c2a3854b03c2014200ac005001e01240048613198a0192003c007006900160028009807600cc02a803f09d2014a002c00d004e001401f800d00520afc15e844500120102002c005088a184c007800d0a620054015809700aa005c12394db003e1a1c346863700c61bc2015c02f005601d4662801e808307ec04040058d46003c002802d801e0034008802c806713ac036400f810a01ec019800f002a01da007c0550162003c03d86350112010403d882b10521cfc79490df0cda3ed2007c07b080e010427580330c2614c431a800d0dae0b9c00a85111bce079c7af8181117e217c42e818d031e0da43ec87f30b461e6c3f1873f1886051c86f801b03c21a6c337866d0ce21bc4346868b009a125c007918114420ae41138f55073201f403784e0809b013448e4033808201ec00686cd01160b9c01992d110c221743f9873f00d201542758407252e437c2d1869b0de212242888f5e80d353c404240338066006404580710872022c173807b1bce217439f8041001a01a40a491fd09c6)) (q (ReplayFast.packedGroup 3 0x4415c88e90026003c9bb800b04fe3d54678828500f21a4434686970042005c00c801b09461294101401b801a4774442834501d500660069051022202ec8ee4017801a0ae401f800f0092089c02780e3016900560228bcc8013015400680030572121c002800f0012531401240098006001c01f800f005a082c01140038012000c309800f0055000e001800f005d000e003803f012e015420380a1002a0024002800f001a1b5c352801b10a6214442588550fb21e6c7f5874118865334001806b00be01cc02185470a96093481490d502562e440c78161092e0a7c14b4003800e00fc02a86130c6e015c2d191d50006) (q (ReplayFast.packedGroup 1 0x121c00888e9000e00140238009015a18bc00a84f70016040c91a815323fe01c41018177003a2b0c03f83d307ee1b34000832b0905002e006801509ee) (ReplayFast.packedGroup 0 0x808700190006000800f0071000600680030572)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29970 : (runProg 6 (evenMask 217) (s29970,get4 s29970 0) p29970).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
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
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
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
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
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
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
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
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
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
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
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
  intro h15 h42 h64 h78 h80 h86 h87 h91 h94 h96 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29970 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3745,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u53 Z1041 53),(R Z5288 u87 87),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u103 Z2028 103),(R (R Z6098 u64 64) u128 128),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 Z2745 117),Z7290,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z174 68),(R (R (R Z4214 u42 42) u87 87) u106 106),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1336 u94 94),(R Z5424 u91 91),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2238,Z6434,Z2238,Z2238⟩,⟨(R u121 Z2931 121),(R (R Z7521 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z472 78),Z4406,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u96 Z1637 96),Z5571,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u78 Z2394 78),Z6860,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7826 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u15 Z722 15),Z4660,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1871,Z5793,Z1871,Z1871⟩,⟨Z2609,(R (R Z7067 u64 64) u128 128),Z2609,Z2609⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3801,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u86 Z1127 86) u94 94),(R (R (R Z5317 u42 42) u91 91) u106 106),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨Z2067,(R Z6174 u80 80),Z2067,Z2067⟩,⟨(R u117 Z2782 117),Z7367,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),(R Z4252 u87 87),(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨Z1398,(R (R (R Z5472 u42 42) u91 91) u106 106),Z1398,Z1398⟩,⟨Z2275,(R Z6542 u94 94),Z2275,Z2275⟩,⟨(R u57 Z2950 57),(R (R Z7626 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4557 u42 42) u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1712,(R (R Z5668 u42 42) u106 106),Z1712,Z1712⟩,⟨(R u103 Z2432 103),Z6909,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3211,(R (R Z7851 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z864,Z4714,Z864,Z864⟩,⟨Z1924,Z5833,Z1924,Z1924⟩,⟨Z2665,(R (R Z7157 u64 64) u128 128),Z2665,Z2665⟩,Z3582⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3860,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u96 (R u86 Z1222 86) 96),Z5361,(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨(R u121 Z2128 121),Z6270,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2834 117),(R Z7421 u80 80),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4306,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1444 u91 91),(R Z5501 u91 91),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2313,Z6658,Z2313,Z2313⟩,⟨(R u57 Z3012 57),(R (R (R Z7696 u64 64) u94 94) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4579 u42 42) u106 106),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1788 u39 39),(R (R Z5758 u42 42) u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2467,(R Z6937 u80 80),Z2467,Z2467⟩,Z3337⟩,⟨⟨Z940,(R (R Z5208 u87 87) u91 91),Z940,Z940⟩,⟨Z1961,Z5863,Z1961,Z1961⟩,⟨Z2699,(R Z7194 u80 80),Z2699,Z2699⟩,Z3613⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3884,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1282 u91 91),Z5393,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2219,(R (R (R Z6346 u64 64) u80 80) u128 128),Z2219,Z2219⟩,⟨(R Z2906 u128 128),(R Z7466 u80 80),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4352 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1521 u14 14) u22 22) u32 32),(R (R Z5546 u42 42) u106 106),(R (R (R Z1521 u14 14) u22 22) u32 32),(R (R (R Z1521 u14 14) u22 22) u32 32)⟩,⟨Z2347,(R (R Z6710 u64 64) u128 128),Z2347,Z2347⟩,⟨(R Z3075 u64 64),Z7787,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u15 Z706 15),Z4616,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u4 Z1833 4),(R (R Z5774 u42 42) u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7008 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3415⟩,⟨⟨(R u4 Z989 4),(R (R (R Z5248 u42 42) u87 87) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u103 Z2009 103),Z5982,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u53 Z2725 53),(R (R Z7247 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3762,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z5297 u87 87),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2046,Z6118,Z2046,Z2046⟩,⟨(R u117 Z2750 117),(R Z7298 u80 80),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4222 u87 87),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1340 u94 94),(R (R (R Z5444 u42 42) u91 91) u106 106),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2242,Z6470,Z2242,Z2242⟩,⟨(R u121 Z2936 121),(R (R Z7560 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u15 Z499 15),(R (R Z4473 u42 42) u106 106),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),Z5577,(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128)⟩,⟨Z2404,(R (R Z6873 u64 64) u128 128),Z2404,Z2404⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7834,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u15 Z728 15),Z4676,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u53 Z1888 53),Z5800,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2623,(R Z7077 u80 80),Z2623,Z2623⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3826,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1135,(R Z5326 u91 91),Z1135,Z1135⟩,⟨Z2073,(R Z6194 u94 94),Z2073,Z2073⟩,⟨(R u117 (R u86 Z2786 86) 117),Z7392,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),(R (R Z4274 u42 42) u106 106),(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨Z1410,(R Z5479 u91 91),Z1410,Z1410⟩,⟨Z2287,(R (R (R Z6566 u64 64) u94 94) u128 128),Z2287,Z2287⟩,⟨(R u121 Z2973 121),(R (R Z7632 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4561 u42 42) u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1736 u42 42),Z5684,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2439,Z6914,Z2439,Z2439⟩,(R Z3235 u64 64)⟩,⟨⟨Z888,Z4721,Z888,Z888⟩,⟨Z1937,Z5838,Z1937,Z1937⟩,⟨Z2671,(R (R Z7171 u64 64) u128 128),Z2671,Z2671⟩,Z3589⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3868,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u96 Z1228 96),(R (R Z5375 u42 42) u106 106),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2193,(R (R Z6290 u64 64) u128 128),Z2193,Z2193⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7436 u80 80),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4324 u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1470,(R Z5506 u91 91),Z1470,Z1470⟩,⟨Z2320,(R (R Z6672 u64 64) u128 128),Z2320,Z2320⟩,⟨(R u121 Z3026 121),(R (R Z7726 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4583 u42 42) u106 106),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1799,(R (R Z5762 u42 42) u106 106),Z1799,Z1799⟩,⟨(R Z2477 u64 64),(R Z6942 u80 80),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3352⟩,⟨⟨(R Z967 u91 91),(R (R Z5214 u87 87) u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1966,Z5867,Z1966,Z1966⟩,⟨Z2707,(R Z7200 u80 80),Z2707,Z2707⟩,Z3637⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3926,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1300,Z5402,Z1300,Z1300⟩,⟨Z2223,(R Z6362 u94 94),Z2223,Z2223⟩,⟨(R Z2910 u128 128),(R (R (R Z7473 u64 64) u80 80) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4362 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1564,(R (R Z5550 u42 42) u106 106),Z1564,Z1564⟩,⟨Z2356,(R (R Z6730 u64 64) u128 128),Z2356,Z2356⟩,⟨Z3092,(R (R Z7796 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z710 15),Z4624,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u4 Z1838 4),(R (R Z5778 u42 42) u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7023,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3422⟩,⟨⟨(R u68 Z1004 68),(R (R (R Z5268 u42 42) u87 87) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u103 Z2013 103),Z6010,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u53 Z2731 53),Z7262,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3778,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u86 Z1105 86),(R Z5303 u87 87),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u103 Z2058 103),Z6134,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u53 Z2754 53),(R Z7305 u80 80),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4238 u87 87),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1352,(R Z5453 u91 91),Z1352,Z1352⟩,⟨Z2252,(R Z6494 u94 94),Z2252,Z2252⟩,⟨(R u121 Z2941 121),(R (R Z7587 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4484,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u1 Z1666 1),Z5584,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u15 Z2411 15),(R (R Z6882 u64 64) u128 128),(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R Z3180 u64 64),(R (R Z7839 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4684,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u117 Z1903 117),Z5817,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2646,(R (R Z7106 u64 64) u128 128),Z2646,Z2646⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3830,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1154,Z5336,Z1154,Z1154⟩,⟨(R u57 Z2095 57),Z6222,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2806,(R (R Z7397 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z289 15),Z4282,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R Z1419 u32 32),(R Z5486 u91 91),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2292 u106 106),(R (R Z6626 u64 64) u128 128),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z2979 121),(R (R Z7672 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4566 u42 42) u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1760 u106 106),Z5703,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2454,Z6921,Z2454,Z2454⟩,(R Z3258 u128 128)⟩,⟨⟨(R u86 Z901 86),Z4728,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1946,Z5852,Z1946,Z1946⟩,⟨Z2681,Z7179,Z2681,Z2681⟩,Z3595⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3876,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u57 Z1248 57),(R (R Z5379 u42 42) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2204,(R Z6302 u80 80),Z2204,Z2204⟩,⟨(R Z2881 u64 64),(R Z7441 u80 80),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4332 u42 42) u91 91) u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1485,Z5525,Z1485,Z1485⟩,⟨Z2325,(R (R Z6686 u64 64) u128 128),Z2325,Z2325⟩,⟨(R u121 Z3037 121),(R (R (R Z7740 u64 64) u94 94) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4587 u42 42) u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u103 Z1808 103),(R (R Z5766 u42 42) u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2482,(R (R Z6958 u64 64) u128 128),Z2482,Z2482⟩,Z3359⟩,⟨⟨(R u4 Z973 4),(R (R Z5221 u87 87) u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1972,Z5872,Z1972,Z1972⟩,⟨Z2714,Z7222,Z2714,Z2714⟩,Z3645⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4192 u87 87),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1316,Z5407,Z1316,Z1316⟩,⟨Z2228,Z6394,Z2228,Z2228⟩,⟨(R u57 Z2918 57),(R Z7483 u80 80),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4376,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1568,Z5557,Z1568,Z1568⟩,⟨Z2377,(R Z6787 u80 80),Z2377,Z2377⟩,⟨(R Z3099 u128 128),(R (R Z7807 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u15 Z714 15),Z4636,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u68 Z1854 68),(R (R Z5782 u42 42) u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2581,Z7031,Z2581,Z2581⟩,Z3470⟩,⟨⟨(R u68 Z1012 68),(R (R (R Z5272 u42 42) u87 87) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u103 Z2020 103),(R (R Z6026 u64 64) u128 128),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u117 Z2737 117),Z7275,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3787,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u86 Z1123 86) u94 94),(R Z5309 u87 87),(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨(R u103 Z2062 103),Z6162,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u53 Z2759 53),(R (R Z7342 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z228,(R Z4246 u87 87),Z228,Z228⟩,⟨Z1366,(R (R (R Z5467 u42 42) u91 91) u106 106),Z1366,Z1366⟩,⟨Z2267,Z6526,Z2267,Z2267⟩,⟨(R u121 Z2945 121),Z7602,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z546,Z4512,Z546,Z546⟩,⟨(R u65 Z1694 65),(R (R Z5664 u42 42) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u15 Z2420 15),Z6901,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R (R Z3206 u94 94) u128 128),(R (R Z7845 u64 64) u128 128),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R u65 Z840 65),Z4700,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5827,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2660,(R (R Z7127 u64 64) u128 128),Z2660,Z2660⟩,Z3574⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3840,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1192,(R (R Z5353 u42 42) u106 106),Z1192,Z1192⟩,⟨(R u121 Z2121 121),(R Z6234 u80 80),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2817 53),(R Z7409 u80 80),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z334,Z4294,Z334,Z334⟩,⟨(R u96 Z1433 96),(R Z5493 u91 91),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2300,Z6646,Z2300,Z2300⟩,⟨(R u57 Z3002 57),(R (R Z7686 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4572 u42 42) u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1764 u106 106),(R (R Z5753 u42 42) u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2459,Z6929,Z2459,Z2459⟩,Z3263⟩,⟨⟨Z917,(R Z5199 u87 87),Z917,Z917⟩,⟨Z1951,Z5859,Z1951,Z1951⟩,⟨Z2693,Z7186,Z2693,Z2693⟩,Z3601⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3880,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u121 Z1270 121),Z5383,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2214,(R Z6330 u80 80),Z2214,Z2214⟩,⟨Z2895,(R Z7458 u80 80),Z2895,Z2895⟩⟩,⟨⟨(R u68 Z379 68),(R Z4342 u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1497 u94 94),(R (R Z5542 u42 42) u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2342,(R (R Z6698 u64 64) u128 128),Z2342,Z2342⟩,⟨Z3068,(R (R (R Z7762 u64 64) u94 94) u128 128),Z3068,Z3068⟩⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),Z4604,(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨(R u4 Z1825 4),(R (R Z5770 u42 42) u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6989,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3378⟩,⟨⟨(R u4 Z982 4),(R Z5231 u87 87),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1976,Z5966,Z1976,Z1976⟩,⟨Z2718,Z7242,Z2718,Z2718⟩,Z3675⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4196 u87 87) u91 91),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1329,Z5412,Z1329,Z1329⟩,⟨Z2234,Z6414,Z2234,Z2234⟩,⟨(R u57 Z2927 57),(R (R (R Z7488 u64 64) u80 80) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z440,Z4390,Z440,Z440⟩,⟨(R u15 Z1572 15),Z5564,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u78 Z2384 78),(R (R Z6817 u64 64) u128 128),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R Z3103 u128 128),Z7818,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u15 Z718 15),Z4644,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u68 Z1862 68),(R (R Z5786 u42 42) u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2601,(R (R Z7036 u64 64) u128 128),Z2601,Z2601⟩,Z3489⟩,⟨⟨Z1023,(R (R (R Z5276 u42 42) u87 87) u106 106),Z1023,Z1023⟩,⟨(R u103 Z2024 103),(R Z6042 u80 80),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2741 117),Z7284,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3746,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u53 Z1043 53),(R Z5289 u87 87),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u103 Z2029 103),(R (R Z6100 u64 64) u128 128),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 Z2747 117),(R (R Z7291 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z175,(R (R (R Z4216 u42 42) u87 87) u106 106),Z175,Z175⟩,⟨(R Z1337 u94 94),(R Z5428 u91 91),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2239,Z6442,Z2239,Z2239⟩,⟨(R u121 Z2932 121),(R Z7525 u94 94),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z478 78),Z4408,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u96 (R (R Z1653 u80 80) u94 94) 96),Z5573,(R u96 (R (R Z1653 u80 80) u94 94) 96),(R u96 (R (R Z1653 u80 80) u94 94) 96)⟩,⟨(R Z2395 u106 106),(R (R Z6862 u64 64) u128 128),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7827,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 Z723 15),Z4668,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u53 Z1877 53),Z5794,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2610,(R Z7068 u80 80),Z2610,Z2610⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3803,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u86 Z1128 86) u94 94),(R Z5318 u91 91),(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨Z2070,Z6178,Z2070,Z2070⟩,⟨(R u117 (R u86 Z2783 86) 117),(R (R Z7369 u64 64) u128 128),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),(R Z4254 u91 91),(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨Z1403,(R Z5473 u91 91),Z1403,Z1403⟩,⟨Z2276,(R Z6546 u94 94),Z2276,Z2276⟩,⟨(R u57 Z2951 57),Z7627,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4558 u42 42) u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1724,(R (R Z5669 u42 42) u106 106),Z1724,Z1724⟩,⟨Z2433,Z6910,Z2433,Z2433⟩,⟨(R Z3232 u64 64),(R (R Z7852 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z879,Z4716,Z879,Z879⟩,⟨Z1925,Z5835,Z1925,Z1925⟩,⟨Z2666,(R (R Z7162 u64 64) u128 128),Z2666,Z2666⟩,Z3583⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3861,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u96 (R u86 Z1223 86) 96),Z5362,(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨(R Z2131 u106 106),Z6274,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R (R (R Z7422 u64 64) u80 80) u128 128),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4310,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1447,(R Z5502 u91 91),Z1447,Z1447⟩,⟨Z2316,Z6662,Z2316,Z2316⟩,⟨(R u57 Z3013 57),Z7702,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4580 u42 42) u106 106),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1789,(R (R Z5759 u42 42) u106 106),Z1789,Z1789⟩,⟨Z2469,(R Z6938 u80 80),Z2469,Z2469⟩,Z3339⟩,⟨⟨Z941,(R (R Z5210 u87 87) u91 91),Z941,Z941⟩,⟨Z1962,Z5864,Z1962,Z1962⟩,⟨Z2700,(R Z7197 u80 80),Z2700,Z2700⟩,Z3620⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3885,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1288,Z5394,Z1288,Z1288⟩,⟨Z2220,(R (R (R Z6348 u64 64) u80 80) u128 128),Z2220,Z2220⟩,⟨(R Z2907 u128 128),(R (R (R Z7467 u64 64) u80 80) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4354 u91 91),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R Z1524 u14 14) u22 22) u32 32),(R (R Z5547 u42 42) u106 106),(R (R (R Z1524 u14 14) u22 22) u32 32),(R (R (R Z1524 u14 14) u22 22) u32 32)⟩,⟨Z2348,(R Z6716 u80 80),Z2348,Z2348⟩,⟨Z3086,(R (R Z7790 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z707 15),Z4617,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u4 Z1834 4),(R (R Z5775 u42 42) u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7015 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3417⟩,⟨⟨(R u4 Z990 4),(R Z5254 u87 87),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u103 Z2010 103),Z5986,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u53 Z2726 53),(R Z7252 u94 94),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3763,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1067 117),(R Z5300 u87 87),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2047,Z6122,Z2047,Z2047⟩,⟨(R u117 Z2751 117),(R Z7299 u80 80),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4224 u87 87),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1343,(R Z5448 u91 91),Z1343,Z1343⟩,⟨Z2247,Z6474,Z2247,Z2247⟩,⟨(R u121 Z2937 121),(R (R Z7565 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 Z505 15),(R (R Z4474 u42 42) u106 106),(R u15 Z505 15),(R u15 Z505 15)⟩,⟨(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),Z5581,(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128)⟩,⟨(R u15 Z2405 15),(R (R Z6877 u64 64) u128 128),(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7835,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u15 Z731 15),Z4678,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u53 Z1891 53),Z5801,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2634,(R (R (R Z7081 u64 64) u80 80) u128 128),Z2634,Z2634⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3827,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1146,Z5328,Z1146,Z1146⟩,⟨Z2076,Z6206,Z2076,Z2076⟩,⟨(R u117 Z2787 117),(R (R Z7394 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u78 Z269 78),(R (R Z4275 u42 42) u106 106),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R Z1415 u32 32),(R Z5480 u91 91),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2289 u106 106),(R (R (R Z6568 u64 64) u94 94) u128 128),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z2974 121),(R (R Z7642 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4562 u42 42) u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1739,Z5686,Z1739,Z1739⟩,⟨(R u103 Z2441 103),Z6915,(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3237⟩,⟨⟨(R Z890 u22 22),Z4722,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1939,Z5839,Z1939,Z1939⟩,⟨Z2673,(R (R Z7172 u64 64) u128 128),Z2673,Z2673⟩,Z3591⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3873,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1235,(R (R Z5376 u42 42) u106 106),Z1235,Z1235⟩,⟨Z2194,(R (R Z6292 u64 64) u128 128),Z2194,Z2194⟩,⟨Z2859,(R Z7437 u80 80),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z352 4),(R (R (R Z4329 u42 42) u91 91) u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1471,(R Z5507 u91 91),Z1471,Z1471⟩,⟨Z2321,Z6674,Z2321,Z2321⟩,⟨(R u121 Z3027 121),Z7727,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z644,(R (R Z4584 u42 42) u106 106),Z644,Z644⟩,⟨(R u103 Z1802 103),(R (R Z5763 u42 42) u106 106),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R Z2478 u64 64),(R Z6943 u80 80),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3353⟩,⟨⟨(R (R Z968 u87 87) u91 91),(R (R Z5215 u87 87) u91 91),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z1968,Z5868,Z1968,Z1968⟩,⟨Z2709,(R (R (R Z7201 u64 64) u80 80) u128 128),Z2709,Z2709⟩,Z3641⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z3934 u42 42) u106 106),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1302,Z5403,Z1302,Z1302⟩,⟨Z2224,Z6370,Z2224,Z2224⟩,⟨(R Z2911 u128 128),(R (R (R Z7478 u64 64) u80 80) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4363 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u15 Z1565 15),Z5551,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2362,Z6740,Z2362,Z2362⟩,⟨Z3093,Z7799,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z711 15),Z4630,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u68 Z1848 68),(R (R Z5779 u42 42) u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7026 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3424⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z5269 u42 42) u87 87) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u103 Z2014 103),Z6014,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u53 Z2732 53),(R (R Z7264 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3780,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u86 Z1114 86),(R Z5305 u87 87),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u103 Z2059 103),Z6146,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u53 Z2755 53),(R (R (R Z7306 u64 64) u80 80) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4240 u87 87),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1358,(R (R (R Z5464 u42 42) u91 91) u106 106),Z1358,Z1358⟩,⟨Z2259,Z6506,Z2259,Z2259⟩,⟨(R u121 Z2942 121),(R Z7592 u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4488,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u1 Z1668 1),Z5585,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2413,(R (R Z6883 u64 64) u128 128),Z2413,Z2413⟩,⟨(R Z3181 u64 64),(R (R Z7841 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z811,Z4685,Z811,Z811⟩,⟨(R u117 Z1905 117),Z5821,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2649,(R (R Z7117 u64 64) u128 128),Z2649,Z2649⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3835,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1155,Z5337,Z1155,Z1155⟩,⟨(R u57 Z2100 57),Z6226,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u53 Z2807 53),(R Z7398 u80 80),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u15 Z295 15),Z4284,(R u15 Z295 15),(R u15 Z295 15)⟩,⟨(R Z1420 u32 32),(R Z5487 u91 91),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2293,Z6630,Z2293,Z2293⟩,⟨(R u121 Z2981 121),(R (R Z7677 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4567 u42 42) u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1761,Z5705,Z1761,Z1761⟩,⟨Z2455,Z6923,Z2455,Z2455⟩,(R Z3259 u128 128)⟩,⟨⟨(R u86 Z903 86),Z4732,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1948,Z5855,Z1948,Z1948⟩,⟨Z2683,Z7180,Z2683,Z2683⟩,Z3596⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3877,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u57 Z1250 57),(R (R Z5380 u42 42) u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2207,(R (R Z6310 u80 80) u94 94),Z2207,Z2207⟩,⟨(R Z2883 u64 64),(R Z7442 u80 80),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4334 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1487,Z5528,Z1487,Z1487⟩,⟨Z2328,(R (R Z6688 u64 64) u128 128),Z2328,Z2328⟩,⟨(R u121 Z3039 121),(R (R (R Z7747 u64 64) u94 94) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z4588 u42 42) u106 106),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1815,(R (R Z5767 u42 42) u106 106),Z1815,Z1815⟩,⟨Z2485,Z6964,Z2485,Z2485⟩,Z3373⟩,⟨⟨(R u4 Z976 4),(R (R (R Z5225 u42 42) u87 87) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1973,Z5954,Z1973,Z1973⟩,⟨Z2715,Z7224,Z2715,Z2715⟩,Z3647⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4193 u87 87) u91 91),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1317,Z5408,Z1317,Z1317⟩,⟨Z2230,(R (R Z6398 u64 64) u128 128),Z2230,Z2230⟩,⟨(R u57 Z2921 57),(R (R (R Z7485 u64 64) u80 80) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4382 u42 42) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u15 Z1569 15),Z5558,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u78 Z2378 78),(R Z6790 u80 80),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R Z3100 u128 128),Z7812,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u15 Z715 15),Z4638,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u68 Z1857 68),(R (R Z5783 u42 42) u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2582,(R (R Z7033 u64 64) u128 128),Z2582,Z2582⟩,Z3471⟩,⟨⟨(R u68 Z1013 68),(R (R (R Z5273 u42 42) u87 87) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u103 Z2021 103),(R (R Z6028 u64 64) u128 128),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2738 117),(R (R Z7277 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3789,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u86 Z1124 86) u94 94),(R Z5310 u87 87),(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨(R u103 Z2064 103),(R (R Z6166 u64 64) u128 128),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u53 Z2761 53),Z7347,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),(R Z4248 u87 87),(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨Z1367,(R (R (R Z5469 u42 42) u91 91) u106 106),Z1367,Z1367⟩,⟨(R Z2268 u42 42),(R (R Z6530 u64 64) u128 128),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z2946,(R (R Z7604 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4554 u42 42) u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u65 Z1700 65),(R (R Z5665 u42 42) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2428,(R Z6902 u80 80),Z2428,Z2428⟩,⟨(R (R Z3207 u94 94) u128 128),(R (R Z7847 u64 64) u128 128),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨(R u65 Z845 65),Z4702,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5829,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2661,(R Z7131 u94 94),Z2661,Z2661⟩,Z3575⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3854,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R Z1203 u22 22) u32 32),Z5355,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u121 Z2123 121),Z6246,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2819 53),(R (R (R Z7410 u64 64) u80 80) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4298,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1435,(R Z5496 u91 91),Z1435,Z1435⟩,⟨Z2302,(R (R Z6650 u64 64) u128 128),Z2302,Z2302⟩,⟨(R u57 Z3003 57),(R (R Z7687 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z595 u80 80),(R (R Z4574 u42 42) u106 106),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1765,(R (R Z5754 u42 42) u106 106),Z1765,Z1765⟩,⟨Z2461,(R (R Z6931 u64 64) u128 128),Z2461,Z2461⟩,Z3317⟩,⟨⟨Z926,(R Z5201 u87 87),Z926,Z926⟩,⟨Z1952,Z5860,Z1952,Z1952⟩,⟨Z2694,(R (R Z7187 u64 64) u128 128),Z2694,Z2694⟩,Z3602⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3881,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u121 Z1271 121),Z5389,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2215,(R Z6334 u80 80),Z2215,Z2215⟩,⟨Z2897,(R (R (R Z7460 u64 64) u80 80) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R Z384 u80 80),(R Z4344 u91 91),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R Z1498 u94 94),(R (R Z5543 u42 42) u106 106),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2344,(R (R Z6700 u64 64) u128 128),Z2344,Z2344⟩,⟨Z3072,(R (R (R Z7765 u64 64) u94 94) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u94 94),Z4606,(R (R (R u78 Z701 78) u80 80) u94 94),(R (R (R u78 Z701 78) u80 80) u94 94)⟩,⟨(R u4 Z1827 4),(R (R Z5771 u42 42) u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R (R Z2504 u80 80) u128 128),(R (R Z6991 u64 64) u128 128),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3380⟩,⟨⟨(R u4 Z984 4),(R Z5232 u87 87),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u103 Z2005 103),(R Z5970 u80 80),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u53 Z2721 53),Z7243,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3692⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4198 u87 87),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1330,Z5414,Z1330,Z1330⟩,⟨Z2235,Z6422,Z2235,Z2235⟩,⟨(R u57 Z2928 57),(R (R Z7500 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4392,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u15 Z1573 15),Z5566,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2388,(R (R Z6828 u64 64) u128 128),Z2388,Z2388⟩,⟨(R Z3104 u128 128),Z7821,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u15 Z719 15),Z4648,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u68 Z1863 68),(R (R Z5787 u42 42) u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2602,Z7048,Z2602,Z2602⟩,Z3491⟩,⟨⟨(R u53 Z1036 53),(R Z5278 u87 87),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u103 Z2025 103),Z6054,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 Z2742 117),(R (R Z7286 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3756,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z5290 u87 87),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2030,(R Z6110 u80 80),Z2030,Z2030⟩,⟨(R u117 Z2748 117),(R (R Z7292 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4218 u87 87),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1338,(R Z5429 u91 91),Z1338,Z1338⟩,⟨Z2240,(R (R Z6446 u64 64) u128 128),Z2240,Z2240⟩,⟨(R u121 Z2933 121),(R (R (R Z7530 u64 64) u94 94) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z490 u106 106),Z4410,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z5574,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2401,(R (R Z6868 u64 64) u128 128),Z2401,Z2401⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7829 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u15 Z724 15),Z4672,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u53 Z1879 53),Z5795,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2611,(R Z7071 u80 80),Z2611,Z2611⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3806,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1130,(R Z5320 u91 91),Z1130,Z1130⟩,⟨Z2071,Z6182,Z2071,Z2071⟩,⟨(R u117 Z2784 117),(R (R Z7387 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4256 u91 91),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1404,(R Z5475 u91 91),Z1404,Z1404⟩,⟨Z2278,(R Z6550 u94 94),Z2278,Z2278⟩,⟨(R u57 Z2953 57),(R (R Z7629 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4559 u42 42) u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1734 u42 42),(R (R Z5670 u42 42) u106 106),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u103 Z2435 103),Z6912,(R u103 Z2435 103),(R u103 Z2435 103)⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z885 u22 22),Z4719,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1926,Z5836,Z1926,Z1926⟩,⟨Z2667,(R (R Z7166 u64 64) u128 128),Z2667,Z2667⟩,Z3585⟩⟩,⟨⟨⟨Z88,Z3862,Z88,Z88⟩,⟨(R u86 Z1224 86),(R (R Z5373 u42 42) u106 106),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2189,Z6278,Z2189,Z2189⟩,⟨(R u117 Z2843 117),(R (R (R Z7433 u64 64) u80 80) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4314 u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1455,(R Z5504 u91 91),Z1455,Z1455⟩,⟨Z2318,Z6666,Z2318,Z2318⟩,⟨(R u57 Z3014 57),(R (R Z7717 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4581 u42 42) u106 106),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u103 Z1796 103),(R (R Z5760 u42 42) u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2472,(R Z6940 u80 80),Z2472,Z2472⟩,Z3341⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R (R (R (R Z5212 u42 42) u87 87) u91 91) u106 106),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z1964,Z5865,Z1964,Z1964⟩,⟨Z2703,(R Z7198 u80 80),Z2703,Z2703⟩,Z3633⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3886,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1290,Z5395,Z1290,Z1290⟩,⟨Z2221,Z6350,Z2221,Z2221⟩,⟨Z2908,(R Z7471 u80 80),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z415 65),(R Z4356 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1526 u14 14) u22 22) u32 32),(R (R Z5548 u42 42) u106 106),(R (R (R Z1526 u14 14) u22 22) u32 32),(R (R (R Z1526 u14 14) u22 22) u32 32)⟩,⟨Z2350,Z6725,Z2350,Z2350⟩,⟨Z3087,(R (R Z7793 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z708 15),Z4619,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u4 Z1836 4),(R (R Z5776 u42 42) u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7018,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3418⟩,⟨⟨(R u68 Z999 68),(R Z5255 u87 87),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u103 Z2011 103),Z6002,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u53 Z2728 53),(R (R (R Z7256 u64 64) u94 94) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3775,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1069 117),(R Z5301 u87 87),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2052 u39 39),Z6126,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u117 Z2752 117),(R Z7303 u80 80),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4226 u87 87),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1344,(R Z5451 u91 91),Z1344,Z1344⟩,⟨Z2248,Z6482,Z2248,Z2248⟩,⟨(R u121 Z2938 121),(R (R Z7566 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u15 Z512 15),(R (R Z4475 u42 42) u106 106),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1659,Z5582,Z1659,Z1659⟩,⟨Z2407,Z6878,Z2407,Z2407⟩,⟨Z3158,(R (R Z7836 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u15 Z765 15),Z4680,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1893 u39 39),Z5812,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨Z2635,Z7089,Z2635,Z2635⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3828,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1151,(R (R Z5330 u42 42) u106 106),Z1151,Z1151⟩,⟨Z2082,Z6210,Z2082,Z2082⟩,⟨(R u117 (R u86 Z2788 86) 117),Z7395,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),(R (R Z4276 u42 42) u106 106),(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨(R Z1417 u32 32),(R Z5482 u91 91),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R Z2290 u106 106),Z6582,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z2976 121),(R (R (R Z7651 u64 64) u94 94) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4563 u42 42) u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1744,Z5692,Z1744,Z1744⟩,⟨(R u103 Z2444 103),(R (R Z6916 u64 64) u128 128),(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3256⟩,⟨⟨(R u86 Z895 86),Z4723,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1942,Z5843,Z1942,Z1942⟩,⟨Z2677,(R Z7173 u80 80),Z2677,Z2677⟩,Z3593⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3874,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u57 Z1239 57),(R (R Z5377 u42 42) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2196,(R Z6294 u80 80),Z2196,Z2196⟩,⟨Z2878,(R Z7438 u80 80),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4330 u42 42) u91 91) u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1473,(R Z5508 u91 91),Z1473,Z1473⟩,⟨Z2322,Z6678,Z2322,Z2322⟩,⟨(R u121 Z3028 121),(R (R Z7729 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z645,(R (R Z4585 u42 42) u106 106),Z645,Z645⟩,⟨(R u103 Z1803 103),(R (R Z5764 u42 42) u106 106),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R Z2479 u64 64),(R Z6944 u80 80),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3355⟩,⟨⟨(R (R Z969 u87 87) u91 91),(R (R Z5219 u87 87) u91 91),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z1970,Z5869,Z1970,Z1970⟩,⟨Z2710,(R (R Z7214 u64 64) u128 128),Z2710,Z2710⟩,Z3642⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3942,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1305,Z5404,Z1305,Z1305⟩,⟨Z2225,Z6378,Z2225,Z2225⟩,⟨(R u57 Z2914 57),(R Z7480 u80 80),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4364 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1566,Z5552,Z1566,Z1566⟩,⟨(R (R Z2370 u14 14) u42 42),Z6761,(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨Z3094,(R (R Z7802 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z712 15),Z4632,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u68 Z1851 68),(R (R Z5780 u42 42) u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2560,Z7028,Z2560,Z2560⟩,Z3425⟩,⟨⟨(R u68 Z1008 68),(R (R (R Z5270 u42 42) u87 87) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u103 Z2016 103),Z6018,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u53 Z2735 53),(R (R Z7271 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3784,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u86 Z1115 86),(R Z5306 u87 87),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u103 Z2060 103),Z6150,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u53 Z2756 53),(R (R Z7319 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4242 u87 87),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1363,(R (R (R Z5465 u42 42) u91 91) u106 106),Z1363,Z1363⟩,⟨(R Z2264 u42 42),Z6510,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z2943 121),(R (R (R Z7596 u64 64) u94 94) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4496,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u65 Z1689 65),Z5586,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u15 Z2414 15),Z6898,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3183,(R (R Z7842 u64 64) u128 128),Z3183,Z3183⟩⟩,⟨⟨(R u1 Z814 1),Z4694,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1907 117),Z5822,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2658,Z7122,Z2658,Z2658⟩,Z3566⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3837,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1182,Z5338,Z1182,Z1182⟩,⟨(R u57 Z2102 57),(R (R Z6230 u64 64) u128 128),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 Z2808 53),(R Z7400 u80 80),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z304 u39 39),Z4286,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u96 Z1431 96),(R Z5489 u91 91),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2294 u106 106),Z6634,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u57 Z3000 57),(R (R Z7681 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4568 u42 42) u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1762 u106 106),Z5706,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2456,Z6924,Z2456,Z2456⟩,(R Z3260 u128 128)⟩,⟨⟨(R u86 Z908 86),(R (R Z5193 u87 87) u91 91),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1949,Z5856,Z1949,Z1949⟩,⟨Z2684,Z7184,Z2684,Z2684⟩,Z3598⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3878,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u57 Z1251 57),(R (R Z5381 u42 42) u106 106),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2210,(R Z6322 u80 80),Z2210,Z2210⟩,⟨(R Z2885 u64 64),(R (R (R Z7443 u64 64) u80 80) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4338 u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1495 u94 94),Z5530,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2334,Z6690,Z2334,Z2334⟩,⟨(R Z3050 u91 91),(R (R (R Z7753 u64 64) u94 94) u128 128),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u78 Z687 78),Z4592,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1818,(R (R Z5768 u42 42) u106 106),Z1818,Z1818⟩,⟨Z2491,(R (R Z6970 u64 64) u128 128),Z2491,Z2491⟩,Z3375⟩,⟨⟨(R u4 Z978 4),(R Z5226 u87 87),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1974,Z5958,Z1974,Z1974⟩,⟨Z2716,(R (R Z7226 u64 64) u128 128),Z2716,Z2716⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4194 u87 87) u91 91),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1322,Z5409,Z1322,Z1322⟩,⟨Z2232,Z6406,Z2232,Z2232⟩,⟨(R u57 Z2922 57),(R Z7486 u80 80),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4384 u42 42) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u15 Z1570 15),Z5559,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2382,(R (R (R Z6792 u64 64) u80 80) u128 128),Z2382,Z2382⟩,⟨(R Z3101 u128 128),(R (R Z7814 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u15 Z716 15),Z4640,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u68 Z1859 68),(R (R Z5784 u42 42) u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2585,Z7034,Z2585,Z2585⟩,Z3472⟩,⟨⟨(R u68 Z1015 68),(R (R (R Z5274 u42 42) u87 87) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u103 Z2022 103),Z6034,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2739 117),Z7279,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3792,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z1125 86),(R Z5311 u87 87),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u103 Z2065 103),(R (R Z6168 u64 64) u128 128),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u117 Z2780 117),(R (R Z7352 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4250 u87 87),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1394,(R (R (R Z5470 u42 42) u91 91) u106 106),Z1394,Z1394⟩,⟨Z2273,(R (R Z6532 u64 64) u128 128),Z2273,Z2273⟩,⟨(R u57 Z2947 57),(R (R Z7611 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4555 u42 42) u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u65 Z1703 65),(R (R Z5666 u42 42) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u103 Z2429 103),Z6906,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨(R (R Z3208 u94 94) u128 128),(R (R Z7848 u64 64) u128 128),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨(R u65 Z851 65),Z4704,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1914 117),Z5830,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2662,(R Z7135 u94 94),Z2662,Z2662⟩,Z3577⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3858,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R Z1208 u22 22) u32 32),Z5356,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R u121 Z2125 121),(R Z6254 u94 94),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2821 53),(R Z7412 u80 80),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4302,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1438 96),(R Z5498 u91 91),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2304,(R (R Z6652 u64 64) u128 128),Z2304,Z2304⟩,⟨(R u57 Z3010 57),(R Z7691 u94 94),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z599,(R (R Z4576 u42 42) u106 106),Z599,Z599⟩,⟨Z1773,(R (R Z5755 u42 42) u106 106),Z1773,Z1773⟩,⟨Z2463,(R Z6933 u80 80),Z2463,Z2463⟩,Z3321⟩,⟨⟨Z928,(R Z5204 u87 87),Z928,Z928⟩,⟨Z1954,Z5861,Z1954,Z1954⟩,⟨Z2696,(R Z7191 u80 80),Z2696,Z2696⟩,Z3603⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3882,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u121 Z1279 121),Z5390,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2216,(R Z6338 u80 80),Z2216,Z2216⟩,⟨Z2901,(R Z7461 u80 80),Z2901,Z2901⟩⟩,⟨⟨Z387,(R Z4346 u91 91),Z387,Z387⟩,⟨Z1499,(R (R Z5544 u42 42) u106 106),Z1499,Z1499⟩,⟨Z2345,(R (R Z6706 u64 64) u128 128),Z2345,Z2345⟩,⟨(R Z3073 u64 64),(R (R (R Z7767 u64 64) u94 94) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u94 94),Z4608,(R (R (R u78 Z702 78) u80 80) u94 94),(R (R (R u78 Z702 78) u80 80) u94 94)⟩,⟨(R u4 Z1828 4),(R (R Z5772 u42 42) u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R (R Z2505 u80 80) u128 128),(R (R (R Z7000 u64 64) u94 94) u128 128),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3382⟩,⟨⟨(R u4 Z986 4),(R Z5233 u87 87),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u103 Z2007 103),Z5974,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u53 Z2722 53),Z7244,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3696⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4200 u87 87),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1334,Z5417,Z1334,Z1334⟩,⟨Z2236,Z6426,Z2236,Z2236⟩,⟨(R u57 Z2929 57),(R (R Z7511 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z464 u42 42),Z4394,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u96 Z1583 96),Z5568,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u78 Z2389 78),(R (R Z6838 u64 64) u128 128),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7822 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 Z720 15),Z4656,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u68 Z1864 68),(R (R Z5788 u42 42) u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2607,Z7050,Z2607,Z2607⟩,Z3493⟩,⟨⟨(R u53 Z1038 53),(R Z5283 u87 87),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z2026 103),Z6078,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 Z2743 117),Z7287,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3758,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z5291 u87 87),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2044,Z6114,Z2044,Z2044⟩,⟨(R u117 Z2749 117),(R Z7296 u80 80),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4220 u87 87),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1339 u94 94),(R Z5430 u91 91),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2241,(R (R Z6448 u64 64) u128 128),Z2241,Z2241⟩,⟨(R u121 Z2934 121),(R (R Z7551 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z493,Z4414,Z493,Z493⟩,⟨(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),Z5576,(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128)⟩,⟨Z2402,Z6871,Z2402,Z2402⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7832 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u15 Z725 15),Z4674,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u53 Z1881 53),Z5798,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2613,(R (R Z7072 u80 80) u94 94),Z2613,Z2613⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3823,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1134,(R Z5325 u91 91),Z1134,Z1134⟩,⟨Z2072,Z6186,Z2072,Z2072⟩,⟨(R u117 Z2785 117),(R (R Z7391 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u86 Z264 86),Z4258,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1409,(R Z5478 u91 91),Z1409,Z1409⟩,⟨Z2285,(R Z6562 u94 94),Z2285,Z2285⟩,⟨(R u57 Z2955 57),(R (R Z7631 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4560 u42 42) u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1735,(R (R Z5671 u42 42) u106 106),Z1735,Z1735⟩,⟨(R u103 Z2438 103),Z6913,(R u103 Z2438 103),(R u103 Z2438 103)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z887 u22 22),Z4720,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1935,Z5837,Z1935,Z1935⟩,⟨Z2668,(R (R Z7169 u64 64) u128 128),Z2668,Z2668⟩,Z3586⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3866,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u96 Z1226 96),(R (R Z5374 u42 42) u106 106),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2191,Z6286,Z2191,Z2191⟩,⟨(R u117 (R u103 Z2844 103) 117),(R (R Z7434 u80 80) u94 94),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4316 u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1469,(R Z5505 u91 91),Z1469,Z1469⟩,⟨Z2319,(R (R Z6670 u64 64) u128 128),Z2319,Z2319⟩,⟨(R u57 Z3015 57),(R (R Z7722 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4582 u42 42) u106 106),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u103 Z1797 103),(R (R Z5761 u42 42) u106 106),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R Z2475 u64 64),(R Z6941 u80 80),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3351⟩,⟨⟨(R Z966 u87 87),(R (R Z5213 u87 87) u91 91),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1965,Z5866,Z1965,Z1965⟩,⟨Z2706,(R Z7199 u80 80),Z2706,Z2706⟩,Z3635⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z3914 u91 91),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1299,Z5396,Z1299,Z1299⟩,⟨Z2222,Z6358,Z2222,Z2222⟩,⟨(R Z2909 u128 128),(R Z7472 u80 80),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4360 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1553,(R (R Z5549 u42 42) u106 106),Z1553,Z1553⟩,⟨Z2351,Z6728,Z2351,Z2351⟩,⟨Z3088,(R (R Z7795 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R u15 Z709 15),Z4620,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u4 Z1837 4),(R (R Z5777 u42 42) u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7021 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3420⟩,⟨⟨(R u68 Z1002 68),(R Z5257 u87 87),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u103 Z2012 103),Z6006,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u53 Z2729 53),Z7260,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3776,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u86 Z1103 86),(R Z5302 u87 87),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u103 Z2057 103),(R Z6130 u94 94),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2753,(R Z7304 u80 80),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z213 65),(R Z4228 u87 87),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1349,(R Z5452 u91 91),Z1349,Z1349⟩,⟨Z2249,(R (R Z6490 u64 64) u128 128),Z2249,Z2249⟩,⟨(R u121 Z2940 121),(R (R Z7577 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z517,(R (R Z4476 u42 42) u106 106),Z517,Z517⟩,⟨(R u1 Z1663 1),Z5583,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u15 Z2408 15),(R (R Z6880 u64 64) u128 128),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R Z3179 u64 64),Z7837,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u15 Z767 15),Z4683,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5816,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2639,(R (R Z7094 u64 64) u128 128),Z2639,Z2639⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3829,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1153,Z5333,Z1153,Z1153⟩,⟨Z2083,Z6214,Z2083,Z2083⟩,⟨(R u117 (R u86 Z2789 86) 117),(R (R Z7396 u64 64) u128 128),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨Z281,Z4278,Z281,Z281⟩,⟨Z1418,(R Z5485 u91 91),Z1418,Z1418⟩,⟨(R Z2291 u106 106),(R (R Z6598 u64 64) u128 128),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z2977 121),(R (R Z7666 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4564 u42 42) u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1750,Z5701,Z1750,Z1750⟩,⟨(R Z2450 u79 79),(R Z6917 u80 80),(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3257⟩,⟨⟨(R u86 Z897 86),Z4727,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1945,Z5846,Z1945,Z1945⟩,⟨Z2680,Z7177,Z2680,Z2680⟩,Z3594⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3875,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u57 Z1242 57),(R (R Z5378 u42 42) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2198,(R Z6298 u80 80),Z2198,Z2198⟩,⟨(R Z2880 u64 64),(R Z7439 u80 80),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4331 u42 42) u91 91) u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1484,(R (R Z5522 u42 42) u106 106),Z1484,Z1484⟩,⟨Z2323,Z6682,Z2323,Z2323⟩,⟨(R u121 Z3036 121),(R (R Z7731 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4586 u42 42) u106 106),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1805,(R (R Z5765 u42 42) u106 106),Z1805,Z1805⟩,⟨Z2481,(R (R (R Z6945 u64 64) u80 80) u128 128),Z2481,Z2481⟩,Z3357⟩,⟨⟨Z970,(R (R Z5220 u87 87) u91 91),Z970,Z970⟩,⟨Z1971,Z5871,Z1971,Z1971⟩,⟨Z2713,Z7220,Z2713,Z2713⟩,Z3644⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4190 u87 87),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1312,Z5405,Z1312,Z1312⟩,⟨Z2226,Z6386,Z2226,Z2226⟩,⟨(R u57 Z2917 57),(R (R (R Z7482 u64 64) u80 80) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4368 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u15 Z1567 15),Z5555,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2376,(R (R Z6763 u64 64) u128 128),Z2376,Z2376⟩,⟨Z3098,Z7805,Z3098,Z3098⟩⟩,⟨⟨(R u15 Z713 15),Z4634,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u68 Z1853 68),(R (R Z5781 u42 42) u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2576,(R (R Z7030 u64 64) u128 128),Z2576,Z2576⟩,Z3465⟩,⟨⟨(R u68 Z1010 68),(R (R (R Z5271 u42 42) u87 87) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u103 Z2018 103),Z6022,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u53 Z2736 53),Z7274,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3786,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 Z1118 86),(R Z5308 u87 87),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u103 Z2061 103),Z6154,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u53 Z2758 53),(R (R Z7331 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z225,(R Z4244 u87 87),Z225,Z225⟩,⟨Z1364,(R (R (R Z5466 u42 42) u91 91) u106 106),Z1364,Z1364⟩,⟨(R Z2266 u42 42),Z6514,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z2944 121),Z7601,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4508,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u65 Z1692 65),(R (R Z5663 u42 42) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u15 Z2417 15),(R (R Z6900 u64 64) u128 128),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R Z3205 u128 128),Z7843,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u1 Z817 1),Z4696,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5823,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2659,Z7123,Z2659,Z2659⟩,Z3572⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3839,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1189,Z5339,Z1189,Z1189⟩,⟨(R Z2105 u42 42),(R (R Z6232 u64 64) u128 128),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u53 Z2810 53),(R (R Z7401 u80 80) u94 94),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z4291,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨(R u96 Z1432 96),(R Z5492 u91 91),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2295,Z6642,Z2295,Z2295⟩,⟨(R u57 Z3001 57),(R (R Z7684 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4570 u42 42) u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1763 u106 106),Z5707,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2458,Z6928,Z2458,Z2458⟩,(R Z3261 u128 128)⟩,⟨⟨Z914,(R (R (R Z5198 u42 42) u87 87) u106 106),Z914,Z914⟩,⟨Z1950,Z5858,Z1950,Z1950⟩,⟨Z2692,Z7185,Z2692,Z2692⟩,Z3599⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3879,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u121 Z1268 121),Z5382,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2212,(R Z6326 u80 80),Z2212,Z2212⟩,⟨Z2891,(R (R (R (R Z7452 u64 64) u80 80) u94 94) u128 128),Z2891,Z2891⟩⟩,⟨⟨(R u68 Z373 68),(R Z4340 u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1496 u94 94),Z5531,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2336,Z6694,Z2336,Z2336⟩,⟨Z3052,(R (R (R Z7758 u64 64) u94 94) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u78 Z696 78),Z4596,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u4 Z1822 4),(R (R Z5769 u42 42) u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2502 u80 80),(R (R Z6981 u64 64) u128 128),(R Z2502 u80 80),(R Z2502 u80 80)⟩,Z3376⟩,⟨⟨(R u4 Z980 4),(R Z5228 u87 87),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1975,Z5962,Z1975,Z1975⟩,⟨Z2717,(R (R Z7237 u64 64) u128 128),Z2717,Z2717⟩,Z3661⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4195 u87 87) u91 91),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1328,Z5411,Z1328,Z1328⟩,⟨Z2233,(R Z6410 u94 94),Z2233,Z2233⟩,⟨(R u57 Z2926 57),(R (R (R Z7487 u64 64) u80 80) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z436,Z4386,Z436,Z436⟩,⟨Z1571,Z5563,Z1571,Z1571⟩,⟨(R u78 Z2383 78),(R (R Z6805 u64 64) u128 128),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3102,(R (R Z7817 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u15 Z717 15),Z4642,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u68 Z1860 68),(R (R Z5785 u42 42) u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2600,(R (R Z7035 u64 64) u128 128),Z2600,Z2600⟩,Z3488⟩,⟨⟨(R u68 Z1016 68),(R (R (R Z5275 u42 42) u87 87) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u103 Z2023 103),Z6038,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 Z2740 117),(R (R Z7282 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3799,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u86 Z1126 86) u94 94),(R Z5312 u87 87),(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨(R u103 Z2066 103),Z6170,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u117 Z2781 117),(R (R (R Z7361 u64 64) u94 94) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),(R Z4251 u87 87),(R (R Z253 u14 14) u22 22),(R (R Z253 u14 14) u22 22)⟩,⟨Z1396,(R (R (R Z5471 u42 42) u91 91) u106 106),Z1396,Z1396⟩,⟨Z2274,(R Z6534 u94 94),Z2274,Z2274⟩,⟨(R u57 Z2948 57),(R (R Z7617 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4556 u42 42) u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1706,(R (R Z5667 u42 42) u106 106),Z1706,Z1706⟩,⟨Z2430,Z6908,Z2430,Z2430⟩,⟨(R Z3209 u94 94),(R (R Z7850 u64 64) u128 128),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z859,Z4708,Z859,Z859⟩,⟨(R u117 Z1917 117),Z5831,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2663,(R (R (R Z7136 u64 64) u94 94) u128 128),Z2663,Z2663⟩,Z3579⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3859,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u96 (R u86 Z1219 86) 96),Z5359,(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨(R u121 Z2126 121),Z6258,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2833 117),(R Z7420 u80 80),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4305,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1439 96),(R Z5500 u91 91),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2308,Z6654,Z2308,Z2308⟩,⟨(R u57 Z3011 57),(R Z7692 u94 94),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z4578 u42 42) u106 106),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R Z1787 u39 39),(R (R Z5757 u42 42) u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2465,(R Z6935 u80 80),Z2465,Z2465⟩,Z3331⟩,⟨⟨Z935,(R Z5207 u87 87),Z935,Z935⟩,⟨Z1959,Z5862,Z1959,Z1959⟩,⟨Z2697,(R Z7193 u80 80),Z2697,Z2697⟩,Z3604⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3883,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u121 Z1280 121),Z5392,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2217,(R Z6342 u80 80),Z2217,Z2217⟩,⟨Z2904,(R Z7465 u80 80),Z2904,Z2904⟩⟩,⟨⟨(R u1 Z389 1),(R Z4350 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1507,(R (R Z5545 u42 42) u106 106),Z1507,Z1507⟩,⟨Z2346,(R (R Z6708 u64 64) u128 128),Z2346,Z2346⟩,⟨(R Z3074 u64 64),(R (R (R Z7768 u64 64) u94 94) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u94 94),Z4614,(R (R (R u78 Z704 78) u80 80) u94 94),(R (R (R u78 Z704 78) u80 80) u94 94)⟩,⟨(R u4 Z1831 4),(R (R Z5773 u42 42) u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R (R Z2506 u80 80) u128 128),Z7006,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,Z3413⟩,⟨⟨(R u4 Z987 4),(R Z5234 u87 87),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u103 Z2008 103),Z5978,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2724 53),Z7245,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3706⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4208 u87 87),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1335 u94 94),(R (R (R Z5421 u42 42) u91 91) u106 106),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2237,Z6430,Z2237,Z2237⟩,⟨(R u121 Z2930 121),Z7516,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4398,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),Z5570,(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨(R u78 Z2390 78),(R (R (R Z6847 u64 64) u94 94) u128 128),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7825,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u15 Z721 15),Z4658,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1865,Z5789,Z1865,Z1865⟩,⟨Z2608,(R (R Z7052 u64 64) u128 128),Z2608,Z2608⟩,Z3495⟩,⟨⟨(R u53 Z1039 53),(R Z5284 u87 87),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u103 Z2027 103),Z6094,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 Z2744 117),(R (R Z7289 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3741⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29970 ok29970)

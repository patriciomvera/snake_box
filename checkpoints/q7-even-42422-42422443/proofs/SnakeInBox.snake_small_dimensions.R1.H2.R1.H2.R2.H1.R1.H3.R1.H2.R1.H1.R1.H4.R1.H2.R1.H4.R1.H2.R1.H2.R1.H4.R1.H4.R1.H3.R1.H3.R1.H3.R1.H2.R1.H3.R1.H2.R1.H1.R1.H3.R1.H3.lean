import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s34865 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3359035) (lf 7674539165976971395084) (lf 155655)) (node (lf 1351717) (lf 112155823800325) (lf 7231979452087373643814) (lf 1351717)) (node (lf 4228325425) (lf 125351037141036) (lf 4228325425) (lf 4228325425)) (node (lf 15101304993) (lf 1144037459110920276) (lf 15101304993) (lf 15101304993))) (node (node (lf 9597722763) (lf 3408231) (lf 6936669404126758780942) (lf 9597722763)) (node (lf 90673421238059478307651620) (lf 1135024762902249558) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027399365) (lf 9298122879135705120814) (lf 14027399365) (lf 14027399365)) (node (lf 811083) (lf 1022418280012775438) (lf 811083) (lf 811083))) (node (node (lf 14161191059) (lf 113258757996572) (lf 8117423157731438084116) (lf 14161191059)) (node (lf 93091568025198314593222676) (lf 1008901980485435420) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16040714383) (lf 8265060179407863906358) (lf 16040714383) (lf 16040714383)) (node (lf 958515) (lf 1022420480244023328) (lf 958515) (lf 958515))) (node (node (lf 10403070090) (lf 1144009971924451374) (lf 7010609509406131847194) (lf 10403070090)) (node (lf 9224227824150620029098) (lf 1135024762163740700) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12691760790363645214744) (lf 8486529196882861523002) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3178761) (lf 1022425979681292348) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597579) (lf 3162439) (lf 6936714439023520940044) (lf 1597579)) (node (lf 56628540153895) (lf 1135019265209892940) (lf 8117423177522647384120) (lf 56628540153895)) (node (lf 11806195463340117327904) (lf 1035953265466703916) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 1876069) (lf 9371981935014948159574) (lf 1876069) (lf 1876069))) (node (node (lf 80999653353768227677749252) (lf 3391859) (lf 6789149494732342476814) (lf 80999653353768227677749252)) (node (lf 105015240155307) (lf 1026943869403299936) (lf 105015240155307) (lf 105015240155307)) (node (lf 927853687049044106) (lf 837768492777685044) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056363) (lf 1022408384810631188) (lf 2056363) (lf 2056363))) (node (node (lf 83418980732527781374738436) (lf 138546786828293) (lf 6051252714582900473878) (lf 83418980732527781374738436)) (node (lf 34638441930791) (lf 1144013269854748700) (lf 34638441930791) (lf 34638441930791)) (node (lf 14027432137) (lf 8412679167994082541622) (lf 14027432137) (lf 14027432137)) (node (lf 8389566517) (lf 1130506871569350692) (lf 8389566517) (lf 8389566517))) (node (node (lf 33537319477269) (lf 1144013269854748677) (lf 7231862355198526914592) (lf 33537319477269)) (node (lf 4094074925) (lf 1144052852273938460) (lf 4094074925) (lf 4094074925)) (node (lf 53332555817037) (lf 1144026463994544204) (lf 53332555817037) (lf 53332555817037)) (node (lf 3277077) (lf 1022425980218163268) (lf 3277077) (lf 3277077)))) (node (node (node (lf 188423) (lf 3260753) (lf 7231970430594467725324) (lf 188423)) (node (lf 7046766631) (lf 1135020364117164037) (lf 7046766631) (lf 7046766631)) (node (lf 8412634141899923931268) (lf 819750795733286958) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 65427989127207) (lf 9371981942711529554020) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 927820697673220230) (lf 3359103) (lf 5903633724897170210836) (lf 927820697673220230)) (node (lf 3288719405) (lf 1135033558256893957) (lf 3288719405) (lf 3288719405)) (node (lf 112713566560397) (lf 963869282075836468) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 1022413882503069718) (lf 1957999) (lf 1957999))) (node (node (lf 963870386017198214) (lf 117656670355500) (lf 7010591492808599076886) (lf 963870386017198214)) (node (lf 101717107859607) (lf 1008908577555300380) (lf 101717107859607) (lf 101717107859607)) (node (lf 48933972369477) (lf 9372080996614564446262) (lf 48933972369477) (lf 48933972369477)) (node (lf 2056315) (lf 1022431475763118118) (lf 2056315) (lf 2056315))) (node (node (lf 2214780943) (lf 1008906381149601846) (lf 7010609512704666730528) (lf 2214780943)) (node (lf 1564735) (lf 837769590141796396) (lf 1564735) (lf 1564735)) (node (lf 51132995575837) (lf 9298194953222417596492) (lf 51132995575837) (lf 51132995575837)) (node (lf 3522847) (lf 5903597691702104670220) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1253511) (lf 3359067) (lf 6936642382528994508814) (lf 1253511)) (node (lf 15637881001) (lf 126452763508820) (lf 15637881001) (lf 15637881001)) (node (lf 8486466157489704943750) (lf 918829987535618094) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1908967) (lf 1022424876948422668) (lf 1908967) (lf 1908967))) (node (node (lf 10805715087) (lf 139647037456389) (lf 7010483405318030360596) (lf 10805715087)) (node (lf 12148170899) (lf 5637505052) (lf 12148170899) (lf 12148170899)) (node (lf 44535523106831) (lf 9298185932829023305780) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040714415) (lf 1022408385213284378) (lf 16040714415) (lf 16040714415))) (node (node (lf 14563877015) (lf 837765197128482862) (lf 6789122479731647971354) (lf 14563877015)) (node (lf 833265998702641304) (lf 113255738097692) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 12618104419557713788950) (lf 102260621869114) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 14093884496544902529086) (lf 1130524464560963632) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6509830173) (lf 102263641817146) (lf 8117540257918819696672) (lf 6509830173)) (node (lf 8523341883) (lf 1135009369000722476) (lf 8523341883) (lf 8523341883)) (node (lf 17047486678) (lf 9298167932724164952142) (lf 17047486678) (lf 17047486678)) (node (lf 3408175) (lf 7969660049559096819724) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 548899) (lf 3506491) (lf 6125039685380314759180) (lf 548899)) (node (lf 55528894308389) (lf 963882479503720524) (lf 8117396151526836600880) (lf 55528894308389)) (node (lf 516145) (lf 1008923970718318636) (lf 516145) (lf 516145)) (node (lf 123709890961617) (lf 1144040757645852756) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 10403045515) (lf 3539303) (lf 7674539167076483022862) (lf 10403045515)) (node (lf 1433647) (lf 125351037190149) (lf 1433647) (lf 1433647)) (node (lf 15638077641) (lf 1135002771931217966) (lf 15638077641) (lf 15638077641)) (node (lf 1958125) (lf 1022421578547707918) (lf 1958125) (lf 1958125))) (node (node (lf 12013756563) (lf 117656670355484) (lf 8117540251321749930004) (lf 12013756563)) (node (lf 103915996995733) (lf 1144009971319816220) (lf 103915996995733) (lf 103915996995733)) (node (lf 12396644407632502292552) (lf 7896134305132256542774) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 811059) (lf 1022424878290599968) (lf 811059) (lf 811059))) (node (node (lf 102264984453258) (lf 918833288956182580) (lf 7674701303260138422298) (lf 102264984453258)) (node (lf 9224227823600260169882) (lf 126450683035676) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14564384969) (lf 9371981919621785370682) (lf 14564384969) (lf 14564384969)) (node (lf 3293449) (lf 1022435875286089788) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7158066364012550996100) (lf 3342663) (lf 8117315066942334484492) (lf 7158066364012550996100)) (node (lf 88859811120682653817520134) (lf 1144026463994478599) (lf 8117423179721670639676) (lf 88859811120682653817520134)) (node (lf 14161584323) (lf 1144040757645852716) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076773038304280644) (lf 1035953265466703962) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 918813498284261508) (lf 3539315) (lf 8117360104038119899150) (lf 918813498284261508)) (node (lf 105015240155279) (lf 1135030260460388448) (lf 105015240155279) (lf 105015240155279)) (node (lf 51132727140421) (lf 7600977391653600460852) (lf 51132727140421) (lf 51132727140421)) (node (lf 8389501029) (lf 1022421578950361108) (lf 8389501029) (lf 8389501029))) (node (node (lf 810731505810817156) (lf 139646432673797) (lf 6936696430122569564182) (lf 810731505810817156)) (node (lf 30239992635415) (lf 100061195714588) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101206673) (lf 1008906378532306998) (lf 15101206673) (lf 15101206673)) (node (lf 8523800679) (lf 1022425978070679588) (lf 8523800679) (lf 8523800679))) (node (node (lf 51131384602653) (lf 837769595174993974) (lf 7231871362397781671968) (lf 51131384602653)) (node (lf 8389107757) (lf 1026916379263352876) (lf 8389107757) (lf 8389107757)) (node (lf 68725718605909) (lf 8486466156383682871372) (lf 68725718605909) (lf 68725718605909)) (node (lf 3326231) (lf 1022438074846249028) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1237127) (lf 3424597) (lf 7969849200743446724620) (lf 1237127)) (node (lf 3825606697) (lf 1144027564110495822) (lf 3825606697) (lf 3825606697)) (node (lf 56630687899719) (lf 7527109347266800336942) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214782563297027211302) (lf 1022395190134030348) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1187857) (lf 3473791) (lf 6125012668180596998164) (lf 1187857)) (node (lf 11879702697) (lf 1144040757645852677) (lf 11879702697) (lf 11879702697)) (node (lf 121510062301325) (lf 1135006070466052148) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523735119) (lf 1130506870629826582) (lf 8523735119) (lf 8523735119))) (node (node (lf 2214797335) (lf 125351036813317) (lf 7010609507207108591638) (lf 2214797335)) (node (lf 855785096552530070) (lf 1144016568389681180) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 51133264076821) (lf 918836584605384762) (lf 51133264076821) (lf 51133264076821)) (node (lf 1007675) (lf 1044959919260631078) (lf 1007675) (lf 1007675))) (node (node (lf 4228079639) (lf 1135007170581987382) (lf 7231979448788838760480) (lf 4228079639)) (node (lf 8523341883) (lf 963870381587218476) (lf 8523341883) (lf 8523341883)) (node (lf 138553499295948) (lf 113255738146894) (lf 138553499295948) (lf 138553499295948)) (node (lf 3195173) (lf 8117206980551277395980) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1253509) (lf 3490139) (lf 5903633721598635327502) (lf 1253509)) (node (lf 3959808043) (lf 138547525812308) (lf 3959808043) (lf 3959808043)) (node (lf 5973286983) (lf 927837186790375470) (lf 5973286983) (lf 5973286983)) (node (lf 15638241449) (lf 1022431474018287628) (lf 15638241449) (lf 15638241449))) (node (node (lf 11879456909) (lf 95666437472284) (lf 8117288049742616723476) (lf 11879456909)) (node (lf 12550824099) (lf 125351036813340) (lf 12550824099) (lf 12550824099)) (node (lf 12322920481182758551622) (lf 9372080995515052818484) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 15906709713) (lf 1130506870898262042) (lf 15906709713) (lf 15906709713))) (node (node (lf 12416458905) (lf 95666572001326) (lf 7305631313796454940698) (lf 12416458905)) (node (lf 94905178124558541550665754) (lf 1144027563506122780) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564384967) (lf 1144016568389894202) (lf 14564384967) (lf 14564384967)) (node (lf 1040509) (lf 1022421581366280248) (lf 1040509) (lf 1040509))) (node (node (lf 15033704592) (lf 1026922978682372154) (lf 6936768495413189017636) (lf 15033704592)) (node (lf 8523341871) (lf 112156226453548) (lf 8523341871) (lf 8523341871)) (node (lf 1843297) (lf 117653784674388) (lf 1843297) (lf 1843297)) (node (lf 3309873) (lf 6124994649384040972300) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1335429) (lf 3408193) (lf 7010483400919983849484) (lf 1335429)) (node (lf 125906229436579) (lf 1008918475643289676) (lf 8117423173124600873008) (lf 125906229436579)) (node (lf 499769) (lf 123151745499180) (lf 499769) (lf 499769)) (node (lf 1013430876934635680) (lf 1035945568885227606) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 13624369291) (lf 3359083) (lf 6493974567954688507918) (lf 13624369291)) (node (lf 34637904994319) (lf 126452897726554) (lf 34637904994319) (lf 34637904994319)) (node (lf 6107537483) (lf 9371954891426951331886) (lf 6107537483) (lf 6107537483)) (node (lf 1941675) (lf 1022425976594284558) (lf 1941675) (lf 1941675))) (node (node (lf 29139004465171) (lf 9060433948) (lf 6789095455934860443670) (lf 29139004465171)) (node (lf 103915996881045) (lf 927840484519739420) (lf 103915996881045) (lf 103915996881045)) (node (lf 12396644407632368042000) (lf 9371873831031705026614) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2056403) (lf 1130517866417356832) (lf 2056403) (lf 2056403))) (node (node (lf 51129505521691) (lf 98964972716084) (lf 8117459189826991996954) (lf 51129505521691)) (node (lf 4094124061) (lf 1035951066443415580) (lf 4094124061) (lf 4094124061)) (node (lf 1008925627905540248) (lf 9298086866831360507980) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3260685) (lf 1044959920737026108) (lf 3260685) (lf 3260685)))) (node (node (node (lf 303109) (lf 3490125) (lf 7969786150348663422988) (lf 303109)) (node (lf 6715398561535624495238) (lf 963883578881130574) (lf 8117504244514963456060) (lf 6715398561535624495238)) (node (lf 8338874188302428700867) (lf 810743596075876398) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130307766132933) (lf 1144040757645852762) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 3154255887) (lf 3219847) (lf 8117414147233648443406) (lf 3154255887)) (node (lf 105015105872015) (lf 1035953267547095140) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939109294114947140) (lf 8265060178308352278580) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389500973) (lf 1022435872601735188) (lf 8389500973) (lf 8389500973))) (node (node (lf 98966248267908) (lf 98964972404780) (lf 7674566193072293806102) (lf 98966248267908)) (node (lf 93696104730989123407855638) (lf 1026920777309929500) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6107603027) (lf 1144014369366687798) (lf 6107603027) (lf 6107603027)) (node (lf 7986798647) (lf 1022418281623388198) (lf 7986798647) (lf 7986798647))) (node (node (lf 51131384569869) (lf 927841587856785462) (lf 7231916398394055458848) (lf 51131384569869)) (node (lf 68723570810909) (lf 837768490630152236) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725718605853) (lf 1026932871938129996) (lf 68725718605853) (lf 68725718605853)) (node (lf 3473693) (lf 1022435875957178438) (lf 3473693) (lf 3473693)))) (node (node (node (lf 335889) (lf 3424599) (lf 7674737324360576057356) (lf 335889)) (node (lf 11879653543) (lf 6040485893) (lf 11879653543) (lf 11879653543)) (node (lf 98531217821735768226848774) (lf 837765194242801710) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1071983720075411622) (lf 1022401787203895308) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 5435957263) (lf 3277185) (lf 7674539170375017906196) (lf 5435957263)) (node (lf 3691421747) (lf 1144052852743716988) (lf 3691421747) (lf 3691421747)) (node (lf 130306960629901) (lf 9371909858729212428340) (lf 130306960629901) (lf 130306960629901)) (node (lf 2089199) (lf 1022425977131155478) (lf 2089199) (lf 2089199))) (node (node (lf 3825410069) (lf 138546786959365) (lf 7969849206241004863510) (lf 3825410069)) (node (lf 1515577) (lf 112156226453532) (lf 1515577) (lf 1515577)) (node (lf 102762974726248130400632852) (lf 9298077849736501100602) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2072701) (lf 1130506872374657072) (lf 2072701) (lf 2072701))) (node (node (lf 1288063580436119566) (lf 918836587491065914) (lf 8117423164328507850784) (lf 1288063580436119566)) (node (lf 516143) (lf 1035927976698888236) (lf 516143) (lf 516143)) (node (lf 16913244364) (lf 963883575995449422) (lf 16913244364) (lf 16913244364)) (node (lf 3309863) (lf 6124985642184786214924) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1384593) (lf 3514795) (lf 7010438366023221690382) (lf 1384593)) (node (lf 12550758539) (lf 139647037456468) (lf 12550758539) (lf 12550758539)) (node (lf 7047028805) (lf 963865983540953134) (lf 7047028805) (lf 7047028805)) (node (lf 909421) (lf 1044959917515800588) (lf 909421) (lf 909421))) (node (node (lf 14027202705) (lf 100064484048924) (lf 8117315071340380995604) (lf 14027202705)) (node (lf 29140480991253) (lf 810743593928343580) (lf 29140480991253) (lf 29140480991253)) (node (lf 114912858300559) (lf 8264979114614571089974) (lf 114912858300559) (lf 114912858300559)) (node (lf 130857723298000) (lf 1022438072027676698) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 1269787) (lf 1008901983103090734) (lf 8560009910810986151962) (lf 1269787)) (node (lf 105016045559987) (lf 125351037141020) (lf 105016045559987) (lf 105016045559987)) (node (lf 14430134423) (lf 1026922976333479994) (lf 14430134423) (lf 14430134423)) (node (lf 3162371) (lf 1022431476971077688) (lf 3162371) (lf 3162371))) (node (node (lf 2885984291) (lf 1035930177937129530) (lf 6936804524210208047140) (lf 2885984291)) (node (lf 140200551833775) (lf 113255335444524) (lf 140200551833775) (lf 140200551833775)) (node (lf 6510321697) (lf 123151745499220) (lf 6510321697) (lf 6510321697)) (node (lf 3522869) (lf 7674521151578461880332) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 8117288045344570212364) (lf 1335431)) (node (lf 8412526037914533249156) (lf 1026932874287022156) (lf 8117504237917893689392) (lf 8412526037914533249156)) (node (lf 3825606689) (lf 139646433181740) (lf 3825606689) (lf 3825606689)) (node (lf 1876195) (lf 9371954913417183887446) (lf 1876195) (lf 1876195))) (node (node (lf 42333143932939) (lf 3539307) (lf 7231844330904412749838) (lf 42333143932939)) (node (lf 91277957943850287122169870) (lf 139646433181701) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13758980291) (lf 7527091336166825705524) (lf 13758980291) (lf 13758980291)) (node (lf 1958059) (lf 1044959917650018318) (lf 1958059) (lf 1958059))) (node (node (lf 46731190542357) (lf 125353386082332) (lf 7305604289999667413014) (lf 46731190542357)) (node (lf 846776247694688404) (lf 1008905279020367900) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 114912858316945) (lf 1135007169977679926) (lf 114912858316945) (lf 114912858316945)) (node (lf 1728691) (lf 1044959918857977888) (lf 1728691) (lf 1728691))) (node (node (lf 33537051025421) (lf 1035926879268028468) (lf 8560280126788628873242) (lf 33537051025421)) (node (lf 68723570860085) (lf 1135032458745249820) (lf 68723570860085) (lf 68723570860085)) (node (lf 104576584816600607743361050) (lf 1008918473160163404) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3244303) (lf 1130517868430622782) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1351813) (lf 3457359) (lf 7231952416195958210572) (lf 1351813)) (node (lf 8486322024707295297670) (lf 1008919575154917454) (lf 8117540277710028996676) (lf 8486322024707295297670)) (node (lf 55530505183301) (lf 9371756733043346669614) (lf 55530505183301) (lf 55530505183301)) (node (lf 1062977070778040484) (lf 9298194964217533874272) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 96216999387275) (lf 3441021) (lf 8117450176030667472910) (lf 96216999387275)) (node (lf 8781505959783715651726) (lf 1135032459483644004) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912724082885) (lf 9371864822732938641460) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941709) (lf 1022405086409916438) (lf 1941709) (lf 1941709))) (node (node (lf 118209782145171) (lf 112155286667269) (lf 8117306065240637866006) (lf 118209782145171)) (node (lf 101717107957927) (lf 927843783054671900) (lf 101717107957927) (lf 101717107957927)) (node (lf 6107586579) (lf 8486529194683838267446) (lf 6107586579) (lf 6107586579)) (node (lf 1900728) (lf 1130507971215212582) (lf 1900728) (lf 1900728))) (node (node (lf 85837127663781805736230924) (lf 963870384875814966) (lf 7305739403486046912544) (lf 85837127663781805736230924)) (node (lf 138551150198964) (lf 1026919677798285356) (lf 138551150198964) (lf 138551150198964)) (node (lf 68725987057741) (lf 9298167931624653324364) (lf 68725987057741) (lf 68725987057741)) (node (lf 3408159) (lf 1044959922079203408) (lf 3408159) (lf 3408159)))) (node (node (node (lf 598057) (lf 3211609) (lf 8117540246923703418892) (lf 598057)) (node (lf 12416524453) (lf 123154362794068) (lf 12416524453) (lf 12416524453)) (node (lf 7896134315035445444742) (lf 9371783754641110941742) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1621353597059530792) (lf 1022413881831981068) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 3288604689) (lf 95666437472263) (lf 6125039689778361270292) (lf 3288604689)) (node (lf 3691405331) (lf 100059182366748) (lf 3691405331) (lf 3691405331)) (node (lf 8707854109071898132620) (lf 1144013269855060020) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040911055) (lf 1022435872735952918) (lf 16040911055) (lf 16040911055))) (node (node (lf 5973155865) (lf 139646903238700) (lf 8117504223624242528278) (lf 5973155865)) (node (lf 12416639145) (lf 1135019264605519900) (lf 12416639145) (lf 12416639145)) (node (lf 1761367) (lf 8265069188806141919290) (lf 1761367) (lf 1761367)) (node (lf 139105000063164) (lf 1130511270421233712) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 270365) (lf 102263507550266) (lf 8117450185926272122912) (lf 270365)) (node (lf 4228341815) (lf 102260621656108) (lf 4228341815) (lf 4228341815)) (node (lf 17114603727) (lf 1026933971449757774) (lf 17114603727) (lf 17114603727)) (node (lf 3457325) (lf 7010429357724455305228) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1646761) (lf 3457381) (lf 8117243010447808053262) (lf 1646761)) (node (lf 26941055082509) (lf 1026938371710943318) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490512069) (lf 1135002771931168814) (lf 13490512069) (lf 13490512069)) (node (lf 909411) (lf 1022405085873045518) (lf 909411) (lf 909411))) (node (node (lf 1812127763) (lf 112159112134684) (lf 7010609506107596963860) (lf 1812127763)) (node (lf 33538661720085) (lf 927837185984806940) (lf 33538661720085) (lf 33538661720085)) (node (lf 131405666967695) (lf 7600977392753112088630) (lf 131405666967695) (lf 131405666967695)) (node (lf 130857454665904) (lf 1022413883174158368) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 6107389979) (lf 1135002772535476270) (lf 8117315074638915878938) (lf 6107389979)) (node (lf 103916399648923) (lf 117653784674332) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332287348821) (lf 8412724206189379584058) (lf 53332287348821) (lf 53332287348821)) (node (lf 3449251) (lf 1044959920468590648) (lf 3449251) (lf 3449251))) (node (node (lf 12013838499) (lf 1144016568860000314) (lf 8117360117232259432486) (lf 12013838499)) (node (lf 139650796044462) (lf 1144027563506122796) (lf 139650796044462) (lf 139650796044462)) (node (lf 6510223393) (lf 139646433181780) (lf 6510223393) (lf 6510223393)) (node (lf 3473719) (lf 6125012663782550487052) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 155659) (lf 3391803) (lf 7969687071156861091852) (lf 155659)) (node (lf 55528357404707) (lf 112159112200268) (lf 8117423167627042734118) (lf 55528357404707)) (node (lf 4228325409) (lf 126450682986540) (lf 4228325409) (lf 4228325409)) (node (lf 15101272273) (lf 1135032458745249876) (lf 15101272273) (lf 15101272273))) (node (node (lf 10403029131) (lf 3424615) (lf 7010456380421731205134) (lf 10403029131)) (node (lf 90673421238059478307651596) (lf 1144031962157006934) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14564270277) (lf 9371909855430677545006) (lf 14564270277) (lf 14564270277)) (node (lf 811051) (lf 1130504671069667342) (lf 811051) (lf 811051))) (node (node (lf 10403111059) (lf 5637373957) (lf 8117450179329202356244) (lf 10403111059)) (node (lf 103916265447603) (lf 1026916379263352860) (lf 103916265447603) (lf 103916265447603)) (node (lf 8781587041621250719886) (lf 8412634131997808754742) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 974931) (lf 1130506871300915232) (lf 974931) (lf 974931))) (node (node (lf 12483518610) (lf 819754097153851444) (lf 7674692296060883664922) (lf 12483518610)) (node (lf 9224227824150620029082) (lf 1144031961552699420) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12691792317210438467608) (lf 9298185936127558189114) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3211529) (lf 1130512370738184252) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335443) (lf 3211591) (lf 7010501415318493364236) (lf 1335443)) (node (lf 56628540203047) (lf 1135019265344110668) (lf 7674728341350577111096) (lf 56628540203047)) (node (lf 4765294659) (lf 1135032458745249836) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 1026943867054456922) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 81000833945388945089052676) (lf 3424627) (lf 7305658328797149446158) (lf 81000833945388945089052676)) (node (lf 97318524510351) (lf 1035951068523839584) (lf 97318524510351) (lf 97318524510351)) (node (lf 1679437) (lf 8264979113515059462196) (lf 1679437) (lf 1679437)) (node (lf 1663147) (lf 1022413882368851988) (lf 1663147) (lf 1663147))) (node (node (lf 83418980840614172431630340) (lf 138547391594524) (lf 6125039690877872898070) (lf 83418980840614172431630340)) (node (lf 34638441930775) (lf 837769590141796380) (lf 34638441930775) (lf 34638441930775)) (node (lf 15101206733) (lf 8486466144289054965814) (lf 15101206733) (lf 15101206733)) (node (lf 7852564565) (lf 1022421580024102948) (lf 7852564565) (lf 7852564565))) (node (node (lf 51129505521685) (lf 1144013270325116980) (lf 6494001599448057430048) (lf 51129505521685)) (node (lf 4094074909) (lf 819750793317302316) (lf 4094074909) (lf 4094074909)) (node (lf 68725987057755) (lf 963882476483821644) (lf 68725987057755) (lf 68725987057755)) (node (lf 3326229) (lf 1130512371275055172) (lf 3326229) (lf 3326229)))) (node (node (node (lf 319495) (lf 3342673) (lf 7674692288364302270476) (lf 319495)) (node (lf 3288670245) (lf 1135020364721520718) (lf 3288670245) (lf 3288670245)) (node (lf 1026930679425286276) (lf 8412535048407959912494) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 57731273252903) (lf 9372081021903331885156) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7600842263877932630150) (lf 3383707) (lf 7969669061156398088212) (lf 7600842263877932630150)) (node (lf 3288719401) (lf 1135033558861054054) (lf 3288719401) (lf 3288719401)) (node (lf 121509793849485) (lf 98962086985780) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523735143) (lf 1022418280549646358) (lf 8523735143) (lf 8523735143))) (node (node (lf 963870385950048390) (lf 6040158213) (lf 7305739397988488773654) (lf 963870385950048390)) (node (lf 105015642841255) (lf 1026922976333217820) (lf 105015642841255) (lf 105015642841255)) (node (lf 51132995625029) (lf 7600977394952135344186) (lf 51132995625029) (lf 51132995625029)) (node (lf 1024123) (lf 1130517866820010022) (lf 1024123) (lf 1024123))) (node (node (lf 4228128791) (lf 1026920779524898870) (lf 7674692299359418548256) (lf 4228128791)) (node (lf 4228341815) (lf 918834384642424876) (lf 4228341815) (lf 4228341815)) (node (lf 68725718556701) (lf 9371981929517390020684) (lf 68725718556701) (lf 68725718556701)) (node (lf 3359011) (lf 7010402336126691033100) (lf 3359011) (lf 3359011)))) (node (node (node (lf 1384583) (lf 3391835) (lf 7010429358823966933006) (lf 1384583)) (node (lf 1400875) (lf 126452897726548) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 9371864819434403758126) (lf 1646665) (lf 1646665)) (node (lf 15638257865) (lf 1130511268005314572) (lf 15638257865) (lf 15638257865))) (node (node (lf 11879456911) (lf 2953019397) (lf 7231844334202947633172) (lf 11879456911)) (node (lf 12550856883) (lf 117653515894812) (lf 12550856883) (lf 12550856883)) (node (lf 61028331806735) (lf 9371972909123995729972) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040927441) (lf 1022413882771505178) (lf 16040927441) (lf 16040927441))) (node (node (lf 10805780629) (lf 918829990421299246) (lf 6936696432321592819738) (lf 10805780629)) (node (lf 1531963) (lf 1008919572671741980) (lf 1531963) (lf 1531963)) (node (lf 12618104419007622332438) (lf 1008908577555513402) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17114718399) (lf 1044959919931719728) (lf 17114718399) (lf 17114718399))) (node (node (lf 10805772432) (lf 1008908580038639674) (lf 8560280130087163756576) (lf 10805772432)) (node (lf 4228309039) (lf 1144016568389681196) (lf 4228309039) (lf 4228309039)) (node (lf 17047486670) (lf 9371954909019137376334) (lf 17047486670) (lf 17047486670)) (node (lf 3440943) (lf 8117234002149041668108) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522875) (lf 6493974566855176880140) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 112156226453509) (lf 8117414165925346115632) (lf 55528894341157)) (node (lf 516129) (lf 1026938369496236076) (lf 516129) (lf 516129)) (node (lf 123709890961569) (lf 1144052852273938516) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 11476787339) (lf 3211625) (lf 8117261024846317568014) (lf 11476787339)) (node (lf 26941189349415) (lf 125353251864666) (lf 26941189349415) (lf 26941189349415)) (node (lf 15638143177) (lf 1144009971320176686) (lf 15638143177) (lf 15638143177)) (node (lf 1941731) (lf 1130507969604599822) (lf 1941731) (lf 1941731))) (node (node (lf 14161240211) (lf 117656804573212) (lf 5903651740395191353366) (lf 14161240211)) (node (lf 103916265447589) (lf 819754091852234780) (lf 103916265447589) (lf 103916265447589)) (node (lf 101553310987325458780586000) (lf 927841584836886582) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 679987) (lf 1022425977802244128) (lf 679987) (lf 679987))) (node (node (lf 18143888236565) (lf 927840488210939956) (lf 7969849208440028119066) (lf 18143888236565)) (node (lf 1548349) (lf 138546787336220) (lf 1548349) (lf 1548349)) (node (lf 14564384921) (lf 9372080998813587701818) (lf 14564384921) (lf 14564384921)) (node (lf 3326217) (lf 1130522266342981692) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1089541) (lf 3375437) (lf 7010555458514021908492) (lf 1089541)) (node (lf 88859811120685952419553286) (lf 1144026464598868044) (lf 7969876248729490063420) (lf 88859811120685952419553286)) (node (lf 13624729795) (lf 1144052852273938476) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076773038304280612) (lf 1135032458745249882) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 112159649513604) (lf 3252619) (lf 7010591488410552565774) (lf 112159649513604)) (node (lf 131404458762415) (lf 1144037459580928096) (lf 131404458762415) (lf 131404458762415)) (node (lf 44535388872717) (lf 918833285667848244) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693645) (lf 1022424877485293588) (lf 7315693645) (lf 7315693645))) (node (node (lf 83572884127876) (lf 139646903238684) (lf 7010483406417541988374) (lf 83572884127876)) (node (lf 34638307581975) (lf 963870381587218460) (lf 34638307581975) (lf 34638307581975)) (node (lf 8265082710607389065360) (lf 1026920777310224438) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8523800663) (lf 1022431475628900388) (lf 8523800663) (lf 8523800663))) (node (node (lf 33537050976269) (lf 918834388467810358) (lf 6789194540624220913696) (lf 33537050976269)) (node (lf 8389107741) (lf 1135002771930857516) (lf 8389107741) (lf 8389107741)) (node (lf 51133398294557) (lf 9298122895628379537484) (lf 51133398294557) (lf 51133398294557)) (node (lf 3375389) (lf 1044959921273897028) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1368199) (lf 3473749) (lf 8117423153333391573004) (lf 1368199)) (node (lf 7046832169) (lf 117653516222469) (lf 7046832169) (lf 7046832169)) (node (lf 56630687948871) (lf 7600896323561772761134) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108608413863) (lf 1130481581190922252) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1140973581) (lf 3506559) (lf 6789095454835348815892) (lf 1140973581)) (node (lf 11879702673) (lf 1144040758115811430) (lf 11879702673) (lf 11879702673)) (node (lf 130306155323533) (lf 1144013269855010868) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735087) (lf 1022421579084578838) (lf 8523735087) (lf 8523735087))) (node (node (lf 3825410071) (lf 125353251864620) (lf 8117414151631694954518) (lf 3825410071)) (node (lf 828762948696850582) (lf 927853678659469340) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 48933972254741) (lf 8265060181606887161914) (lf 48933972254741) (lf 48933972254741)) (node (lf 2072827) (lf 1022418282294476848) (lf 2072827) (lf 2072827))) (node (node (lf 4228079631) (lf 1135007170716205110) (lf 7305766425083811184672) (lf 4228079631)) (node (lf 4228309039) (lf 100061598367788) (lf 4228309039) (lf 4228309039)) (node (lf 15034196172) (lf 1008919572671791182) (lf 15034196172) (lf 15034196172)) (node (lf 3162407) (lf 5534689831825006821388) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1384581) (lf 3539291) (lf 6493929531958414721038) (lf 1384581)) (node (lf 12550791339) (lf 139646433132549) (lf 12550791339) (lf 12550791339)) (node (lf 7047028807) (lf 8265069182209072152622) (lf 7047028807) (lf 7047028807)) (node (lf 15638241481) (lf 1022435872064864268) (lf 15638241481) (lf 15638241481))) (node (node (lf 14026940557) (lf 95666571690012) (lf 7010501419716539875348) (lf 14026940557)) (node (lf 12550824083) (lf 126450682658844) (lf 12550824083) (lf 12550824083)) (node (lf 12322920481182758551566) (lf 7527109351664846848054) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 15906709681) (lf 1022421579353014298) (lf 15906709681) (lf 15906709681))) (node (node (lf 14563942553) (lf 963865986829303854) (lf 7674566195271317061658) (lf 14563942553)) (node (lf 94905178124558541550600218) (lf 117653516222492) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564384919) (lf 963872580879171642) (lf 14564384919) (lf 14564384919)) (node (lf 1040481) (lf 1130507972423172152) (lf 1040481) (lf 1040481))) (node (node (lf 123156108083344) (lf 1035930175722176517) (lf 7231916400593078714404) (lf 123156108083344)) (node (lf 105015911309487) (lf 1008918473160097836) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332555800657) (lf 1008923970718318676) (lf 53332555800657) (lf 53332555800657)) (node (lf 3375413) (lf 7010438364923710062604) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1597573) (lf 3440961) (lf 7231844329804901122060) (lf 1597573)) (node (lf 125906229469349) (lf 1008918475777507404) (lf 7305793455477668479024) (lf 125906229469349)) (node (lf 4094042145) (lf 125351037190188) (lf 4094042145) (lf 4094042145)) (node (lf 827491) (lf 1135024762163773526) (lf 827491) (lf 827491))) (node (node (lf 7453250302387237781643) (lf 3391851) (lf 6789122473134578204686) (lf 7453250302387237781643)) (node (lf 34637770711055) (lf 138546787336197) (lf 34637770711055) (lf 34637770711055)) (node (lf 6107553867) (lf 9298185929530488422446) (lf 6107553867) (lf 6107553867)) (node (lf 1958115) (lf 1022431474152505358) (lf 1958115) (lf 1958115))) (node (node (lf 46731190509587) (lf 123154228576284) (lf 6936669408524805292054) (lf 46731190509587)) (node (lf 846777897163571364) (lf 98961684070428) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 114912858317001) (lf 963870381587464246) (lf 114912858317001) (lf 114912858317001)) (node (lf 2056371) (lf 1022435873407041568) (lf 2056371) (lf 2056371))) (node (node (lf 15944730714125) (lf 1008905281503756340) (lf 7969930273233320935450) (lf 15944730714125)) (node (lf 8389107771) (lf 1135030259721961500) (lf 8389107771) (lf 8389107771)) (node (lf 12765696388745191374922) (lf 9371873843126332932172) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3326221) (lf 1130531062436134972) (lf 3326221) (lf 3326221)))) (node (node (node (lf 565253) (lf 3539277) (lf 8117360102938608271372) (lf 565253)) (node (lf 8486285992611741450374) (lf 963883579015348302) (lf 8117540273311982485564) (lf 8486285992611741450374)) (node (lf 1613893) (lf 810743596478529582) (lf 1613893) (lf 1613893)) (node (lf 130307766132901) (lf 1144052852273938522) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 5301723147) (lf 3375485) (lf 7231979438893234110478) (lf 5301723147)) (node (lf 7010555477762724118670) (lf 1035953267681312868) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827939109294114947084) (lf 8412634130898297126964) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315497005) (lf 1022438071625023508) (lf 7315497005) (lf 7315497005))) (node (node (lf 1237015) (lf 100064484048940) (lf 7969714098252183502870) (lf 1237015)) (node (lf 93696104730989123407757334) (lf 1135007169977434140) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5704933443) (lf 8412724203990356328502) (lf 5704933443) (lf 5704933443)) (node (lf 7986667575) (lf 1022420480646676518) (lf 7986667575) (lf 7986667575))) (node (node (lf 85837127663781805736280084) (lf 100064484294710) (lf 8117360113933724549152) (lf 85837127663781805736280084)) (node (lf 68723570745373) (lf 927840484519739436) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332555767885) (lf 1035940071327088716) (lf 53332555767885) (lf 53332555767885)) (node (lf 3490077) (lf 1130522267014070342) (lf 3490077) (lf 3490077)))) (node (node (node (lf 598033) (lf 3473751) (lf 8117459182130410602508) (lf 598033)) (node (lf 12416524455) (lf 8926216276) (lf 12416524455) (lf 12416524455)) (node (lf 118211393151171) (lf 8264979110216524578862) (lf 118211393151171) (lf 118211393151171)) (node (lf 1908841) (lf 1022405085738827788) (lf 1908841) (lf 1908841))) (node (node (lf 2214731789) (lf 3342721) (lf 7969687075554907602964) (lf 2214731789)) (node (lf 3959857203) (lf 1144052852877934716) (lf 3959857203) (lf 3959857203)) (node (lf 8707854109071898132676) (lf 1008905279020679220) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1958095) (lf 1130512368188047382) (lf 1958095) (lf 1958095))) (node (node (lf 5972893717) (lf 138547391594540) (lf 8117423158830949711894) (lf 5972893717)) (node (lf 3825655861) (lf 1008918473160097820) (lf 3825655861) (lf 3825655861)) (node (lf 102762974708232082422267924) (lf 9371864826031473524794) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 114852565098911132447113276) (lf 1022421580829409328) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1288063580436086798) (lf 918836587625283642) (lf 8560145022098342395936) (lf 1288063580436086798)) (node (lf 8523341871) (lf 1135007169977434156) (lf 8523341871) (lf 8523341871)) (node (lf 138553499295948) (lf 8486466157483194499150) (lf 138553499295948) (lf 138553499295948)) (node (lf 3375405) (lf 6493920523659648335884) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1646737) (lf 3375461) (lf 7231799294908138962958) (lf 1646737)) (node (lf 837765199679471754) (lf 117653784674309) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5973352521) (lf 95663552102446) (lf 5973352521) (lf 5973352521)) (node (lf 893027) (lf 1022399588314824718) (lf 893027) (lf 893027))) (node (node (lf 1204243) (lf 100064618266652) (lf 7231916391796985692180) (lf 1204243)) (node (lf 33538930286629) (lf 819750793317302300) (lf 33538930286629) (lf 33538930286629)) (node (lf 14027448519) (lf 8412553067204515938358) (lf 14027448519) (lf 14027448519)) (node (lf 130857723297968) (lf 1130524463084568602) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 3959660571) (lf 1026916381478387758) (lf 8117306067439661121562) (lf 3959660571)) (node (lf 105016045559979) (lf 126450682986524) (lf 105016045559979) (lf 105016045559979)) (node (lf 14430036119) (lf 1035930175722438714) (lf 14430036119) (lf 14430036119)) (node (lf 3195139) (lf 1130517868027969592) (lf 3195139) (lf 3195139))) (node (node (lf 87650737709102135901454371) (lf 1135009369000722437) (lf 8117396144929766834212) (lf 87650737709102135901454371)) (node (lf 105015844192430) (lf 1008919572671741996) (lf 105015844192430) (lf 105015844192430)) (node (lf 6510288977) (lf 125351037190228) (lf 6510288977) (lf 6510288977)) (node (lf 3359031) (lf 7969669056758351577100) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597575) (lf 3195205) (lf 8560009903114404757516) (lf 1597575)) (node (lf 1026919682161262724) (lf 1035940073407561804) (lf 8117540266714912718896) (lf 1026919682161262724)) (node (lf 466993) (lf 1026943867054456876) (lf 466993) (lf 466993)) (node (lf 1892579) (lf 8486529212276024311894) (lf 1892579) (lf 1892579))) (node (node (lf 24740957921293) (lf 3285391) (lf 7305631307199385174030) (lf 24740957921293)) (node (lf 91277957943850287122137102) (lf 139646903238746) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13758980235) (lf 819754093865517108) (lf 13758980235) (lf 13758980235)) (node (lf 1859787) (lf 1022401787740766228) (lf 1859787) (lf 1859787))) (node (node (lf 46732801155093) (lf 126450682527749) (lf 7674539171474529533974) (lf 46732801155093)) (node (lf 846777897163456660) (lf 1026919677798285340) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14027448521) (lf 1144014369366638646) (lf 14027448521) (lf 14027448521)) (node (lf 137454121795762) (lf 1022408385884373028) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 51129237069837) (lf 1135006070465789957) (lf 6789140497428692369440) (lf 51129237069837)) (node (lf 33539064438813) (lf 1144039658134208540) (lf 33539064438813) (lf 33539064438813)) (node (lf 12765696388194831515674) (lf 1026932871938080844) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3178773) (lf 1022435875420307518) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1613957) (lf 3490127) (lf 7674674273965792755724) (lf 1613957)) (node (lf 2751782949) (lf 1008919575289135182) (lf 8117540278809540624454) (lf 2751782949)) (node (lf 55531042086981) (lf 6863008546213539004462) (lf 55531042086981) (lf 55531042086981)) (node (lf 1044961022799544484) (lf 9371981940512506298464) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 113811198713999) (lf 3473789) (lf 8117459183229922230286) (lf 113811198713999)) (node (lf 8781505959783715618958) (lf 1144039658134208517) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121510062301387) (lf 927840485325258804) (lf 121510062301387) (lf 121510062301387)) (node (lf 16980484325) (lf 1130491477466808342) (lf 16980484325) (lf 16980484325))) (node (node (lf 819738705199775878) (lf 112159112134700) (lf 8117315072439892623382) (lf 819738705199775878)) (node (lf 101717107957911) (lf 102260219002908) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430134467) (lf 9298185933928534933558) (lf 14430134467) (lf 14430134467)) (node (lf 1769656) (lf 1022424878693253158) (lf 1769656) (lf 1769656))) (node (node (lf 2214813719) (lf 100064484343862) (lf 7674674284960909033504) (lf 2214813719)) (node (lf 138551150198964) (lf 1035926877187244076) (lf 138551150198964) (lf 138551150198964)) (node (lf 53332555702301) (lf 9371954907919625748556) (lf 53332555702301) (lf 53332555702301)) (node (lf 3440927) (lf 1022438076188426328) (lf 3440927) (lf 3440927)))) (node (node (node (lf 79791760605869320014184452) (lf 3227993) (lf 5534689832924518449166) (lf 79791760605869320014184452)) (node (lf 15637749925) (lf 125351037140997) (lf 15637749925) (lf 15637749925)) (node (lf 8486430125394151096454) (lf 7600977388355065577518) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1621353596925313064) (lf 1022418279878557708) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 5436088337) (lf 126452897726469) (lf 6493974571253223391252) (lf 5436088337)) (node (lf 12282405043) (lf 102258474057756) (lf 12282405043) (lf 12282405043)) (node (lf 8707854107422429315212) (lf 8412724202890844700724) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911023) (lf 1022438071759241238) (lf 16040911023) (lf 16040911023))) (node (node (lf 10268893333) (lf 139647037456428) (lf 6051252716781923729434) (lf 10268893333)) (node (lf 12416639129) (lf 1144026463994478620) (lf 12416639129) (lf 12416639129)) (node (lf 48934106587159) (lf 8486430117691059191866) (lf 48934106587159) (lf 48934106587159)) (node (lf 139104999932092) (lf 1022425978875985968) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 6509830173) (lf 102263641767994) (lf 8117459193125526880288) (lf 6509830173)) (node (lf 69823216705591) (lf 1008908577555300396) (lf 69823216705591) (lf 69823216705591)) (node (lf 17114521807) (lf 1035941170838716494) (lf 17114521807) (lf 17114521807)) (node (lf 3506477) (lf 7231790286609372577804) (lf 3506477) (lf 3506477)))) (node (node (node (lf 7379454317793767374980) (lf 3506533) (lf 5903651735997144842254) (lf 7379454317793767374980)) (node (lf 33538393350157) (lf 1035945571099918422) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027399367) (lf 1144009971320127534) (lf 14027399367) (lf 14027399367)) (node (lf 1007727) (lf 1130491476929937422) (lf 1007727) (lf 1007727))) (node (node (lf 10134659219) (lf 112159246352412) (lf 7231970434992514236436) (lf 10134659219)) (node (lf 93091568025198314593337380) (lf 95663149137948) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 13893198023) (lf 918834385179476022) (lf 13893198023) (lf 13893198023)) (node (lf 129757943038128) (lf 1130500274231050272) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 50031738707987) (lf 1135002772669693998) (lf 8117360110635189665818) (lf 50031738707987)) (node (lf 103916399583387) (lf 1008923970718318620) (lf 103916399583387) (lf 103916399583387)) (node (lf 12691792317210438565960) (lf 8486511182484352008250) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3514795) (lf 1022421581634715708) (lf 3514795) (lf 3514795))) (node (node (lf 11476983971) (lf 1144016568994218042) (lf 7231952430489609371686) (lf 11476983971)) (node (lf 139650796011694) (lf 117653516222508) (lf 139650796011694) (lf 139650796011694)) (node (lf 12986944727638820388896) (lf 1026943867054456916) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3522871) (lf 6789095450437302304780) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 286739) (lf 3440955) (lf 8117261023746805940236) (lf 286739)) (node (lf 55528894275619) (lf 112159246417996) (lf 6936804530807277813808) (lf 55528894275619)) (node (lf 516153) (lf 139646433132588) (lf 516153) (lf 516153)) (node (lf 15101272225) (lf 1144039658134208596) (lf 15101272225) (lf 15101272225))) (node (node (lf 11476770955) (lf 3457383) (lf 7231817309306648477710) (lf 11476770955)) (node (lf 90673421238057828838834188) (lf 123154228576346) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15638012101) (lf 1008901980485795886) (lf 15638012101) (lf 15638012101)) (node (lf 614443) (lf 1022420479036063758) (lf 614443) (lf 614443))) (node (node (lf 12013723795) (lf 8926167068) (lf 8117459186528457113620) (lf 12013723795)) (node (lf 101716973740197) (lf 1035923578652311580) (lf 101716973740197) (lf 101716973740197)) (node (lf 1712209) (lf 9298077847537477845046) (lf 1712209) (lf 1712209)) (node (lf 974899) (lf 1022421579755667488) (lf 974899) (lf 974899))) (node (node (lf 12483518602) (lf 837768495663366196) (lf 7969840201240773361690) (lf 12483518602)) (node (lf 9224227824150619963546) (lf 123151745499164) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12691792317210304249880) (lf 9371972912422530613306) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3227913) (lf 1022431477239513148) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597587) (lf 3227975) (lf 6494001588452941152268) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 1144026463994478597) (lf 8117450199120411656248) (lf 88858040197222780681601030)) (node (lf 13356277955) (lf 1144039658134208556) (lf 13356277955) (lf 13356277955)) (node (lf 59930162274341) (lf 1135030259721961562) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 81000834017446539126980612) (lf 3473779) (lf 8117315068041846112270) (lf 81000834017446539126980612)) (node (lf 105015240155303) (lf 1035951068658057312) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535388921925) (lf 9297996781644673400884) (lf 44535388921925) (lf 44535388921925)) (node (lf 9224444023323630321834) (lf 1022418280415428628) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 83418980840616371656237060) (lf 138546786828295) (lf 6493974572352735019030) (lf 83418980840616371656237060)) (node (lf 65425170178103) (lf 918834384642424860) (lf 65425170178103) (lf 65425170178103)) (node (lf 14027432081) (lf 9298122883533751631926) (lf 14027432081) (lf 14027432081)) (node (lf 7852564533) (lf 1022424878559035428) (lf 7852564533) (lf 7852564533))) (node (node (lf 33537319477261) (lf 1144013269854748679) (lf 6789149504627947126816) (lf 33537319477261)) (node (lf 8389107765) (lf 95663149137964) (lf 8389107765) (lf 8389107765)) (node (lf 53332555816989) (lf 8265105227498765598796) (lf 53332555816989) (lf 53332555816989)) (node (lf 3162391) (lf 1022431477776384068) (lf 3162391) (lf 3162391)))) (node (node (node (lf 581639) (lf 3375445) (lf 7969840193544191967244) (lf 581639)) (node (lf 3825541157) (lf 1135020364855738446) (lf 3825541157) (lf 3825541157)) (node (lf 1026932878649892996) (lf 9297978763947629002798) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 108203214782563847118798918) (lf 9372081023002843512934) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 927837190414786694) (lf 3408255) (lf 8117243013746342936596) (lf 927837190414786694)) (node (lf 3288719377) (lf 1135033558256893959) (lf 3288719377) (lf 3288719377)) (node (lf 121510062301381) (lf 1008905279020630068) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449927759) (lf 846759199962005526) (lf 7449927759) (lf 7449927759))) (node (node (lf 1253401) (lf 8926216236) (lf 7969822184643240591382) (lf 1253401)) (node (lf 105015642841239) (lf 1035930175722176540) (lf 105015642841239) (lf 105015642841239)) (node (lf 46734814781461) (lf 918836584202731578) (lf 46734814781461) (lf 46734814781461)) (node (lf 1040507) (lf 1022435873809694758) (lf 1040507) (lf 1040507))) (node (node (lf 4228128783) (lf 1035927978913873974) (lf 7969840204539308245024) (lf 4228128783)) (node (lf 4228341807) (lf 927841584031383596) (lf 4228341807) (lf 4228341807)) (node (lf 68725718491165) (lf 9372081008709192351820) (lf 68725718491165) (lf 68725718491165)) (node (lf 3424547) (lf 7674485122781442850828) (lf 3424547) (lf 3424547)))) (node (node (node (lf 1646727) (lf 3440987) (lf 8117234003248553295886) (lf 1646727)) (node (lf 3154485291) (lf 138546787287045) (lf 3154485291) (lf 3154485291)) (node (lf 4899528773) (lf 927837186387722286) (lf 4899528773) (lf 4899528773)) (node (lf 1908965) (lf 1022425976460066828) (lf 1908965) (lf 1908965))) (node (node (lf 14026940559) (lf 8925839388) (lf 7674566191972782178324) (lf 14026940559)) (node (lf 12282388643) (lf 6040158236) (lf 12282388643) (lf 12282388643)) (node (lf 43435743043599) (lf 9298194940028278063156) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040927409) (lf 1022418280818081818) (lf 16040927409) (lf 16040927409))) (node (node (lf 12416393365) (lf 927837189676056622) (lf 7010483408616565243930) (lf 12416393365)) (node (lf 32439015923739) (lf 1035941170838618140) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564384979) (lf 1035930175722389562) (lf 14564384979) (lf 14564384979)) (node (lf 140204511707326) (lf 1022420481854636088) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 123156108083344) (lf 1008908580172857402) (lf 6789149506826970382372) (lf 123156108083344)) (node (lf 69823216672815) (lf 112155823800364) (lf 69823216672815) (lf 69823216672815)) (node (lf 139653010866382) (lf 9371972923417646891086) (lf 139653010866382) (lf 139653010866382)) (node (lf 3457327) (lf 5682272791614206427148) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 6789122472035066576908) (lf 1138821)) (node (lf 88253503491431971867082756) (lf 112159112249420) (lf 8560136023695180660784) (lf 88253503491431971867082756)) (node (lf 4094107697) (lf 1135024762163740716) (lf 4094107697) (lf 4094107697)) (node (lf 123709890896033) (lf 1008923970718351446) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 13624270987) (lf 3309929) (lf 6051252710184853962766) (lf 13624270987)) (node (lf 34637904994343) (lf 125353386082394) (lf 34637904994343) (lf 34637904994343)) (node (lf 1663051) (lf 8412724199592309817390) (lf 1663051) (lf 1663051)) (node (lf 2056429) (lf 1022424877082640398) (lf 2056429) (lf 2056429))) (node (node (lf 7748434236364146507923) (lf 6040027141) (lf 6125012669280108625942) (lf 7748434236364146507923)) (node (lf 103916265447573) (lf 837768490630152220) (lf 103916265447573) (lf 103916265447573)) (node (lf 12396644407632502292496) (lf 8412643139197063512118) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 111830139851395718072385586) (lf 1130512368859136032) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 18143888236557) (lf 98964972666932) (lf 8117423161029972967450) (lf 18143888236557)) (node (lf 4094124085) (lf 139646433181724) (lf 4094124085) (lf 4094124085)) (node (lf 15101272265) (lf 927853679062138956) (lf 15101272265) (lf 15101272265)) (node (lf 3195149) (lf 1022438074309378108) (lf 3195149) (lf 3195149)))) (node (node (node (lf 106501) (lf 3440973) (lf 7231916387398939181068) (lf 106501)) (node (lf 127005338427555) (lf 113258623828046) (lf 8117450201319434911804) (lf 127005338427555)) (node (lf 14161600707) (lf 6862999539014284247086) (lf 14161600707) (lf 14161600707)) (node (lf 107598678058756990325784612) (lf 1144039658134208602) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 112159850864772) (lf 3449251) (lf 8117396132835138928654) (lf 112159850864772)) (node (lf 131403519221903) (lf 1144037459715145824) (lf 131403519221903) (lf 131403519221903)) (node (lf 51132727140365) (lf 7896125296833490157620) (lf 51132727140365) (lf 51132727140365)) (node (lf 7315693613) (lf 1130511268542185492) (lf 7315693613) (lf 7315693613))) (node (node (lf 810731505810817156) (lf 139647037456412) (lf 7231844335302459260950) (lf 810731505810817156)) (node (lf 65425170161703) (lf 100061598367772) (lf 65425170161703) (lf 65425170161703)) (node (lf 1728595) (lf 1035927976699183158) (lf 1728595) (lf 1728595)) (node (lf 8523800631) (lf 1044959919126413348) (lf 8523800631) (lf 8523800631))) (node (node (lf 51129237020685) (lf 918834388602028086) (lf 6936768493214165762080) (lf 51129237020685)) (node (lf 33538661785629) (lf 1144009971319816236) (lf 33538661785629) (lf 33538661785629)) (node (lf 68725718605901) (lf 9371909871923351961676) (lf 68725718605901) (lf 68725718605901)) (node (lf 3391773) (lf 1022431477910601798) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1630343) (lf 3490133) (lf 7969876222341210996748) (lf 1630343)) (node (lf 7046897705) (lf 117656670355540) (lf 7046897705) (lf 7046897705)) (node (lf 98530627489893313900199942) (lf 837765193840148526) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1071984270166999238) (lf 1022398488668962828) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 2214731791) (lf 3539327) (lf 6936669407425293664276) (lf 2214731791)) (node (lf 97318457376912) (lf 1144040758250029158) (lf 97318457376912) (lf 97318457376912)) (node (lf 121509793800333) (lf 963869282344288308) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449731119) (lf 1130507970141470742) (lf 7449731119) (lf 7449731119))) (node (node (lf 5972893719) (lf 126450682658821) (lf 7231979443291280621590) (lf 5972893719)) (node (lf 855785096552431766) (lf 112155823800348) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 51132995510293) (lf 8412634134196832010298) (lf 51132995510293) (lf 51132995510293)) (node (lf 2089211) (lf 1130504673351368752) (lf 2089211) (lf 2089211))) (node (node (lf 4228046863) (lf 1144014369836744758) (lf 7674701306558673305632) (lf 4228046863)) (node (lf 516151) (lf 1008906378532012076) (lf 516151) (lf 516151)) (node (lf 16913268957) (lf 1135020364117213262) (lf 16913268957) (lf 16913268957)) (node (lf 3211559) (lf 5682263784414951669772) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1646725) (lf 3318163) (lf 6789077437138304417806) (lf 1646725)) (node (lf 11745452171) (lf 139646903238740) (lf 11745452171) (lf 11745452171)) (node (lf 5436416069) (lf 8412643134799017001006) (lf 5436416069) (lf 5436416069)) (node (lf 1908937) (lf 1022438071088152588) (lf 1908937) (lf 1908937))) (node (node (lf 11879587985) (lf 98964972404764) (lf 6494001592850987663380) (lf 11879587985)) (node (lf 6863008549520194945170) (lf 138546786959388) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12322920480632667160590) (lf 837769591886659638) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 15906513073) (lf 1130507970409906202) (lf 15906513073) (lf 15906513073))) (node (node (lf 14564139161) (lf 95666437832750) (lf 7969714100451206758426) (lf 14564139161)) (node (lf 94905178115550791936065562) (lf 6040485916) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 119311441649815) (lf 9298122885732774887482) (lf 119311441649815) (lf 119311441649815)) (node (lf 1024097) (lf 1022424879901212728) (lf 1024097) (lf 1024097))) (node (node (lf 123156108083344) (lf 1035930177802911802) (lf 8117360116132747804708) (lf 123156108083344)) (node (lf 140200551866551) (lf 1026932871938015276) (lf 140200551866551) (lf 140200551866551)) (node (lf 6510321753) (lf 1135024762163740756) (lf 6510321753) (lf 6510321753)) (node (lf 3424565) (lf 7231799293808627335180) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138823) (lf 3473729) (lf 7674566187574735667212) (lf 1138823)) (node (lf 810740302977712260) (lf 1026932871938015237) (lf 7674728336952530599984) (lf 810740302977712260)) (node (lf 499761) (lf 126450683035692) (lf 499761) (lf 499761)) (node (lf 843875) (lf 1144031961552732246) (lf 843875) (lf 843875))) (node (node (lf 1155085) (lf 3457387) (lf 6936696425724523053070) (lf 1155085)) (node (lf 91276186993368266130636814) (lf 138547391594586) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 6107521035) (lf 9371972905825460846638) (lf 6107521035) (lf 6107521035)) (node (lf 2056431) (lf 1130522263255973902) (lf 2056431) (lf 2056431))) (node (node (lf 46732801122323) (lf 123154362794012) (lf 7010456384819777716246) (lf 46732801122323)) (node (lf 846777897163571348) (lf 963869282075574300) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 123709085573325) (lf 100061598613558) (lf 123709085573325) (lf 123709085573325)) (node (lf 1859795) (lf 1022438072430329888) (lf 1859795) (lf 1859795))) (node (node (lf 33537051025429) (lf 1026919680013271092) (lf 8117504225823265783834) (lf 33537051025429)) (node (lf 33539064504365) (lf 1144037459110920220) (lf 33539064504365) (lf 33539064504365)) (node (lf 12765696388745191374874) (lf 963882476215369804) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3162383) (lf 1022424880303865918) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1155205) (lf 3408207) (lf 8560081960708442816524) (lf 1155205)) (node (lf 8486322021408760414342) (lf 113258623877198) (lf 7969930293024530235454) (lf 8486322021408760414342)) (node (lf 55530505150531) (lf 8264952088618760306734) (lf 55530505150531) (lf 55530505150531)) (node (lf 128108474179749) (lf 9298185957018279116896) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 5301985295) (lf 3391869) (lf 7969849201842958352398) (lf 5301985295)) (node (lf 8781505959783715651750) (lf 1135032458745249797) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344827939107644646129676) (lf 8486421107193269551156) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941733) (lf 1044959918052671508) (lf 1941733) (lf 1941733))) (node (node (lf 5838921751) (lf 102263507337260) (lf 8117288050842128351254) (lf 5838921751)) (node (lf 93696104730988573316399126) (lf 1144014369366392860) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 5704933395) (lf 9298167919530025418806) (lf 5704933395) (lf 5704933395)) (node (lf 15638143161) (lf 1130506871703568422) (lf 15638143161) (lf 15638143161))) (node (node (lf 85837127663781805736280076) (lf 100064618512438) (lf 6936804522011184791584) (lf 85837127663781805736280076)) (node (lf 139100906021045) (lf 963869282075574316) (lf 139100906021045) (lf 139100906021045)) (node (lf 68725987057749) (lf 1135019264605634636) (lf 68725987057749) (lf 68725987057749)) (node (lf 3522845) (lf 1022435876628267088) (lf 3522845) (lf 3522845)))) (node (node (node (lf 335897) (lf 3490135) (lf 7969930265536739541004) (lf 335897)) (node (lf 15637749927) (lf 9060434004) (lf 15637749927) (lf 15637749927)) (node (lf 127007486173379) (lf 8412553062806469427246) (lf 127007486173379) (lf 127007486173379)) (node (lf 57731273498697) (lf 1022407284762116108) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 3288473613) (lf 9059926021) (lf 8117261028144852451348) (lf 3288473613)) (node (lf 3959873587) (lf 95660598984732) (lf 3959873587) (lf 3959873587)) (node (lf 8117504253868195217548) (lf 1035926877187555380) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1958063) (lf 1022431474689376278) (lf 1958063) (lf 1958063))) (node (node (lf 3825475609) (lf 138547525812268) (lf 8117450180428713984022) (lf 3825475609)) (node (lf 11511025036863824265240) (lf 1026932871938015260) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 102762974726246480931749908) (lf 927843783457488954) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139104127525053) (lf 1130507971886301232) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1288063580033433614) (lf 927843786745823290) (lf 7305793446681575456800) (lf 1288063580033433614)) (node (lf 1040447) (lf 1144014369366392876) (lf 1040447) (lf 1040447)) (node (lf 15101255887) (lf 9298122896727891165262) (lf 15101255887) (lf 15101255887)) (node (lf 3391789) (lf 6789068428839538032652) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1384601) (lf 3391845) (lf 7305586271203111387150) (lf 1384601)) (node (lf 26941055131685) (lf 117656670388310) (lf 26941055131685) (lf 26941055131685)) (node (lf 7047094345) (lf 1008901980485746734) (lf 7047094345) (lf 7047094345)) (node (lf 893003) (lf 1130485979371716622) (lf 893003) (lf 893003))) (node (node (lf 1543675923) (lf 102263507337244) (lf 8117360107336654782484) (lf 1543675923)) (node (lf 33538930286613) (lf 837765192095219740) (lf 33538930286613) (lf 33538930286613)) (node (lf 114912858267791) (lf 9297996782744185028662) (lf 114912858267791) (lf 114912858267791)) (node (lf 1071986469257216176) (lf 1022407286104293408) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 6107144219) (lf 1035923580867362862) (lf 6789149501329412243482) (lf 6107144219)) (node (lf 105016045559963) (lf 138546787287068) (lf 105016045559963) (lf 105016045559963)) (node (lf 972895731106496662) (lf 1135009369000984634) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3227907) (lf 1022438074040942648) (lf 3227907) (lf 3227907))) (node (node (lf 11208532131) (lf 1135009369605242938) (lf 8117414159328276348964) (lf 11208532131)) (node (lf 1144019321196298414) (lf 1026933971449659436) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 53332287299617) (lf 126450683035732) (lf 53332287299617) (lf 53332287299617)) (node (lf 3408183) (lf 8117243009348296425484) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204363) (lf 3260741) (lf 6493992581253686394892) (lf 1204363)) (node (lf 1026919682362613892) (lf 1035940073541779532) (lf 8560280138883256778800) (lf 1026919682362613892)) (node (lf 466977) (lf 1135030259721961516) (lf 466977) (lf 466977)) (node (lf 1859779) (lf 9371972927815693402198) (lf 1859779) (lf 1859779))) (node (node (lf 42333143965709) (lf 3482023) (lf 7674566188674247294990) (lf 42333143965709)) (node (lf 91277957943849737030778894) (lf 139647037456474) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 13893198019) (lf 819754094268170292) (lf 13893198019) (lf 13893198019)) (node (lf 1859755) (lf 1022405086275698708) (lf 1859755) (lf 1859755))) (node (node (lf 46732801187861) (lf 126452763508764) (lf 7969687076654419230742) (lf 46732801187861)) (node (lf 1499191) (lf 1035926877187244060) (lf 1499191) (lf 1499191)) (node (lf 15101206735) (lf 963870381855916086) (lf 15101206735) (lf 15101206735)) (node (lf 8389566565) (lf 1022418281489170468) (lf 8389566565) (lf 8389566565))) (node (node (lf 51131384569883) (lf 1135006071070359604) (lf 6936714450018637217824) (lf 51131384569883)) (node (lf 68723570860077) (lf 1135033558256893980) (lf 68723570860077) (lf 68723570860077)) (node (lf 1810525) (lf 1035940071327039564) (lf 1810525) (lf 1810525)) (node (lf 3195157) (lf 1130524465500487742) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1105927) (lf 3211601) (lf 7969822179145682452492) (lf 1105927)) (node (lf 3288670247) (lf 1026933971449659397) (lf 8117540284307098763344) (lf 3288670247)) (node (lf 97926090784102505085681668) (lf 7600878309163263246382) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1062975421309026468) (lf 9372081019704308629600) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 113811198697611) (lf 3506557) (lf 8117540248023215046670) (lf 113811198697611)) (node (lf 8781505959233624260750) (lf 1144039658604183652) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724082829) (lf 9298086853637220974644) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676941) (lf 1022407285433204758) (lf 15906676941) (lf 15906676941))) (node (node (lf 963853893275631750) (lf 5637505029) (lf 8117360108436166410262) (lf 963853893275631750)) (node (lf 105015777091751) (lf 963872580610506780) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430134419) (lf 9371972910223507357750) (lf 14430134419) (lf 14430134419)) (node (lf 15571026104) (lf 1022425978204897318) (lf 15571026104) (lf 15571026104))) (node (node (lf 2214813711) (lf 100064618561590) (lf 7969822190140798730272) (lf 2214813711)) (node (lf 16912982202) (lf 1135006070465789996) (lf 16912982202) (lf 16912982202)) (node (lf 68725987057693) (lf 9298185946023162839116) (lf 68725987057693) (lf 68725987057693)) (node (lf 3473695) (lf 5460875833932270125068) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1106053) (lf 3277145) (lf 5682263785514463297550) (lf 1106053)) (node (lf 12416589993) (lf 125353251864660) (lf 12416589993) (lf 12416589993)) (node (lf 8486466154191170060422) (lf 918829987132964910) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257893) (lf 1022420478901846028) (lf 15638257893) (lf 15638257893))) (node (node (lf 5436219409) (lf 138547525812229) (lf 6789122476433113088020) (lf 5436219409)) (node (lf 12550840499) (lf 112155286667292) (lf 12550840499) (lf 12550840499)) (node (lf 8707854109071898083468) (lf 9298167918430513791028) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718415) (lf 1022405086678351898) (lf 17114718415) (lf 17114718415))) (node (node (lf 10805780631) (lf 810743599364210734) (lf 6125039693076896153626) (lf 10805780631)) (node (lf 12416622761) (lf 113255335444508) (lf 12416622761) (lf 12416622761)) (node (lf 48934106488855) (lf 9298086856935755857978) (lf 48934106488855) (lf 48934106488855)) (node (lf 1139548160517701820) (lf 1022431476434206768) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 270353) (lf 963872583899070522) (lf 7969930276531855818784) (lf 270353)) (node (lf 4228341807) (lf 1026922976333217836) (lf 4228341807) (lf 4228341807)) (node (lf 139653010866382) (lf 1135020364117262414) (lf 139653010866382) (lf 139653010866382)) (node (lf 3522861) (lf 7305577262904345001996) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1006739467) (lf 3539301) (lf 6493947546356924235790) (lf 1006739467)) (node (lf 33538124849165) (lf 1135024762163740677) (lf 33538124849165) (lf 33538124849165)) (node (lf 14564270279) (lf 963865983809404974) (lf 14564270279) (lf 14564270279)) (node (lf 909387) (lf 1130494775464869902) (lf 909387) (lf 909387))) (node (node (lf 10403094675) (lf 113254932381701) (lf 7969840197942238478356) (lf 10403094675)) (node (lf 93091568025198314593337364) (lf 963865983540641820) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 13893197967) (lf 7896125297933001785398) (lf 13893197967) (lf 13893197967)) (node (lf 974965) (lf 1022418281220735008) (lf 974965) (lf 974965))) (node (node (lf 50031738707979) (lf 1144009971790233646) (lf 6936804518712649908250) (lf 50031738707979)) (node (lf 105015911276699) (lf 1026938369496236060) (lf 105015911276699) (lf 105015911276699)) (node (lf 103971162662587912732344344) (lf 9298167921729048674362) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3547567) (lf 1130507972691607612) (lf 3547567) (lf 3547567))) (node (node (lf 12013854883) (lf 927853682350473292) (lf 8560118003799113007142) (lf 12013854883)) (node (lf 1144019321196298414) (lf 6040485932) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 15101305049) (lf 1035951066443415636) (lf 15101305049) (lf 15101305049)) (node (lf 3178809) (lf 6936669403027247153164) (lf 3178809) (lf 3178809)))))) (node (node (node (node (node (lf 548883) (lf 3473723) (lf 6051252709085342334988) (lf 548883)) (node (lf 55528357437477) (lf 963882476215304197) (lf 7010591507102250238000) (lf 55528357437477)) (node (lf 4228259873) (lf 117653784674348) (lf 4228259873) (lf 4228259873)) (node (lf 15101206689) (lf 1135033558256894036) (lf 15101206689) (lf 15101206689))) (node (node (lf 13624254603) (lf 3506535) (lf 7305604285601620901902) (lf 13624254603)) (node (lf 90673421238059478307602444) (lf 123154362794074) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14564335817) (lf 1035923578652672046) (lf 14564335817) (lf 14564335817)) (node (lf 109412288176133264657432618) (lf 1130506870092955662) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14161207443) (lf 9060384796) (lf 8117504222524730900500) (lf 14161207443)) (node (lf 103915996995749) (lf 1135002771930857500) (lf 103915996995749) (lf 103915996995749)) (node (lf 53331750412365) (lf 9371864823832450269238) (lf 53331750412365) (lf 53331750412365)) (node (lf 811091) (lf 1130507970812559392) (lf 811091) (lf 811091))) (node (node (lf 102264984453258) (lf 837768495797583924) (lf 8117414153830718210074) (lf 102264984453258)) (node (lf 9224218816401005428890) (lf 125351037190172) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101272279) (lf 9298194943326812946490) (lf 15101272279) (lf 15101272279)) (node (lf 3260681) (lf 1130517868296405052) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597603) (lf 3293511) (lf 7010510422517748121612) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 1144026464464650316) (lf 8117504242315940200504) (lf 88859811084653856798556166)) (node (lf 13624713411) (lf 1135033558256893996) (lf 13624713411) (lf 13624713411)) (node (lf 64328208785445) (lf 1144037459110920282) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 79174300680324) (lf 3506547) (lf 7010555459613533536270) (lf 79174300680324)) (node (lf 97318524477583) (lf 1135030260326170720) (lf 97318524477583) (lf 97318524477583)) (node (lf 51132458688525) (lf 9371783757939645825076) (lf 51132458688525) (lf 51132458688525)) (node (lf 1941613) (lf 1022420479438716948) (lf 1941613) (lf 1941613))) (node (node (lf 99516071190675) (lf 138547525812252) (lf 6789122477532624715798) (lf 99516071190675)) (node (lf 31339772698647) (lf 927841584031383580) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101206729) (lf 9371909859828724056118) (lf 15101206729) (lf 15101206729)) (node (lf 7852433461) (lf 1130511269615927332) (lf 7852433461) (lf 7852433461))) (node (node (lf 51129505521677) (lf 1144013270459334708) (lf 7010510433512864399392) (lf 51129505521677)) (node (lf 4094009373) (lf 95663551791148) (lf 4094009373) (lf 4094009373)) (node (lf 51133398294605) (lf 8412679180088710447180) (lf 51133398294605) (lf 51133398294605)) (node (lf 3211543) (lf 1022435875822960708) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1171591) (lf 3391829) (lf 8117414146134136815628) (lf 1171591)) (node (lf 7046766629) (lf 1144027563976278094) (lf 7046766629) (lf 7046766629)) (node (lf 1630279) (lf 9371765740242601426990) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798886) (lf 124807858315334) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 927837190347636870) (lf 3441023) (lf 5903651739295679725588) (lf 927837190347636870)) (node (lf 11215841098488869093392) (lf 1135033558995271782) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 130306155323589) (lf 1026919677798547508) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449927727) (lf 1022420479572934678) (lf 7449927727) (lf 7449927727))) (node (node (lf 1677910037) (lf 123154228576300) (lf 8117396137233185439766) (lf 1677910037)) (node (lf 855785096552530086) (lf 1135009369000722460) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 51133264076869) (lf 7896125300132025040954) (lf 51133264076869) (lf 51133264076869)) (node (lf 1007707) (lf 1130524463889874982) (lf 1007707) (lf 1007707))) (node (node (lf 1812127759) (lf 1135007169977434117) (lf 8117414157129253093408) (lf 1812127759)) (node (lf 516155) (lf 100061195714604) (lf 516155) (lf 516155)) (node (lf 139103322218701) (lf 963883575726997582) (lf 139103322218701) (lf 139103322218701)) (node (lf 3178789) (lf 7969633027961332547596) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1187973) (lf 3473755) (lf 5682272792713718054926) (lf 1187973)) (node (lf 3959791659) (lf 138547391594580) (lf 3959791659) (lf 3959791659)) (node (lf 5436416071) (lf 7896134300734210031662) (lf 5436416071) (lf 5436416071)) (node (lf 15638241481) (lf 1130512367516958732) (lf 15638241481) (lf 15638241481))) (node (node (lf 10805715085) (lf 9060057116) (lf 7969714097152671875092) (lf 10805715085)) (node (lf 12282388627) (lf 123151745122332) (lf 12282388627) (lf 12282388627)) (node (lf 61028197523471) (lf 9371981916323250487348) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040730801) (lf 1022420479841370138) (lf 16040730801) (lf 16040730801))) (node (node (lf 14563877013) (lf 95666437783598) (lf 7231844337501482516506) (lf 14563877013)) (node (lf 94905178124558541550665770) (lf 1135020364117164060) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 119311441748119) (lf 1135009369000935482) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523849825) (lf 1130506872911527992) (lf 8523849825) (lf 8523849825))) (node (node (lf 15033704600) (lf 1026922978548154426) (lf 7010510435711887654948) (lf 15033704600)) (node (lf 8523341879) (lf 963882476215304236) (lf 8523341879) (lf 8523341879)) (node (lf 17047404750) (lf 9372081009808703979598) (lf 17047404750) (lf 17047404750)) (node (lf 3522863) (lf 5903633720499123699724) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 6936696424625011425292) (lf 1204357)) (node (lf 88255274414891845003001860) (lf 112159246467148) (lf 7969849220534656024624) (lf 88255274414891845003001860)) (node (lf 4094107681) (lf 1144031961552699436) (lf 4094107681) (lf 4094107681)) (node (lf 123709622460577) (lf 1026938369496268886) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 11476885643) (lf 3342697) (lf 6125039686479826386958) (lf 11476885643)) (node (lf 26941189316623) (lf 126450683035653) (lf 26941189316623) (lf 26941189316623)) (node (lf 5302231115) (lf 9298167915131978907694) (lf 5302231115) (lf 5302231115)) (node (lf 1941707) (lf 1130511268139532302) (lf 1941707) (lf 1941707))) (node (node (lf 1220629) (lf 8926216220) (lf 6493947550754970746902) (lf 1220629)) (node (lf 101716973625493) (lf 918833285130780700) (lf 101716973625493) (lf 101716973625493)) (node (lf 12396644407632502259728) (lf 9298086854736732602422) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056419) (lf 1022431475360464928) (lf 2056419) (lf 2056419))) (node (node (lf 33537319477275) (lf 963869285229969460) (lf 8117450182627737239578) (lf 33537319477275)) (node (lf 4094124077) (lf 1026943867054456860) (lf 4094124077) (lf 4094124077)) (node (lf 15101272217) (lf 7896134317226884448332) (lf 15101272217) (lf 15101272217)) (node (lf 3244301) (lf 1130524465366270012) (lf 3244301) (lf 3244301)))) (node (node (node (lf 172037) (lf 3457357) (lf 7674638245168773726220) (lf 172037)) (node (lf 127005875364007) (lf 113258758045774) (lf 8117459208518689669180) (lf 127005875364007)) (node (lf 14161633475) (lf 7527082325669036064814) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076771388835266596) (lf 1135033558256894042) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1171471) (lf 3187075) (lf 7010609502809062080526) (lf 1171471)) (node (lf 105015105904783) (lf 1035953265466703877) (lf 105015105904783) (lf 105015105904783)) (node (lf 51132458639373) (lf 918833286070501428) (lf 51132458639373) (lf 51132458639373)) (node (lf 8389501005) (lf 1022431474555158548) (lf 8389501005) (lf 8389501005))) (node (node (lf 98966046916740) (lf 95666437472300) (lf 7305631311597431685142) (lf 98966046916740)) (node (lf 93696104730989123407855654) (lf 1008906378532012060) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5839167571) (lf 1135007169977729078) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 1022413883576811558) (lf 7986798679) (lf 7986798679))) (node (node (lf 51131384569877) (lf 927841587722567734) (lf 7010555469509138186272) (lf 51131384569877)) (node (lf 68723570810925) (lf 819754091852234796) (lf 68723570810925) (lf 68723570810925)) (node (lf 51133398229021) (lf 1008918473160212556) (lf 51133398229021) (lf 51133398229021)) (node (lf 3440925) (lf 1130517868967493702) (lf 3440925) (lf 3440925)))) (node (node (node (lf 204817) (lf 3408215) (lf 8117450174931155845132) (lf 204817)) (node (lf 11342766245) (lf 117656804573268) (lf 11342766245) (lf 11342766245)) (node (lf 98531217821732469624815622) (lf 7896044228741662457902) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1071984270166999206) (lf 1022399588180606988) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 3288473615) (lf 3244417) (lf 7010456383720266088468) (lf 3288473615)) (node (lf 1466419) (lf 1144052852273938437) (lf 1466419) (lf 1466419)) (node (lf 130305886822541) (lf 9298122882434240004148) (lf 130305886822541) (lf 130305886822541)) (node (lf 1958119) (lf 1022424877619511318) (lf 1958119) (lf 1958119))) (node (node (lf 2214797333) (lf 126452763508780) (lf 7674701301061115166742) (lf 2214797333)) (node (lf 855784546461073558) (lf 963882476215304220) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 102762974726248130400632900) (lf 8486421110491804434490) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056379) (lf 1022420481317765168) (lf 2056379) (lf 2056379))) (node (node (lf 1288063580436119574) (lf 1144014369970962486) (lf 7969849211738563002400) (lf 1288063580436119574)) (node (lf 8523341879) (lf 1026920777309929516) (lf 8523341879) (lf 8523341879)) (node (lf 138553499295948) (lf 1144027563506171982) (lf 138553499295948) (lf 138553499295948)) (node (lf 3227943) (lf 5903624713299868942348) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1253521) (lf 3375457) (lf 6936651389728249266190) (lf 1253521)) (node (lf 12550758563) (lf 139646433132551) (lf 12550758563) (lf 12550758563)) (node (lf 5973286981) (lf 9371873826633658515502) (lf 5973286981) (lf 5973286981)) (node (lf 1908905) (lf 1130524462145044492) (lf 1908905) (lf 1908905))) (node (node (lf 14027071633) (lf 98965106622492) (lf 7231871355800711905300) (lf 14027071633)) (node (lf 1482805) (lf 139646432804892) (lf 1482805) (lf 1482805)) (node (lf 14027448523) (lf 837769592289312822) (lf 14027448523) (lf 14027448523)) (node (lf 15638077617) (lf 1022424877887946778) (lf 15638077617) (lf 15638077617))) (node (node (lf 7969822190145161576596) (lf 1008901982968873006) (lf 8117288053041151606810) (lf 7969822190145161576596)) (node (lf 94905178124557991190806554) (lf 123151745450012) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14430134471) (lf 1008908577555562554) (lf 14430134471) (lf 14430134471)) (node (lf 211114689265760) (lf 1130512370469748792) (lf 211114689265760) (lf 211114689265760))) (node (node (lf 2617548835) (lf 1035930175722176519) (lf 8560081973902582349860) (lf 2617548835)) (node (lf 140200551866543) (lf 1144026463994478636) (lf 140200551866543) (lf 140200551866543)) (node (lf 6510321745) (lf 1144031961552699476) (lf 6510321745) (lf 6510321745)) (node (lf 3473717) (lf 7305586270103599759372) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1204359) (lf 3522881) (lf 7969714092754625363980) (lf 1204359)) (node (lf 1026913085091496068) (lf 1026932874152804428) (lf 8117450194722365145136) (lf 1026913085091496068)) (node (lf 499745) (lf 138546787336236) (lf 499745) (lf 499745)) (node (lf 811043) (lf 9298167937122211463254) (lf 811043) (lf 811043))) (node (node (lf 24740957888523) (lf 3506539) (lf 7010483402019495477262) (lf 24740957888523)) (node (lf 91277957943850287122169894) (lf 138547525812314) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13893214411) (lf 9372080992216517935150) (lf 13893214411) (lf 13893214411)) (node (lf 1958091) (lf 1130524462279262222) (lf 1958091) (lf 1958091))) (node (node (lf 29139004497941) (lf 125353251864604) (lf 7231817313704694988822) (lf 29139004497941)) (node (lf 828761849185206420) (lf 98962086723612) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14027448525) (lf 1008906378532257846) (lf 14027448525) (lf 14027448525)) (node (lf 1859763) (lf 1130524463487221792) (lf 1859763) (lf 1859763))) (node (node (lf 51129237069845) (lf 1035926877187244037) (lf 8117540254620284813338) (lf 51129237069845)) (node (lf 33539064504349) (lf 1035953265466703900) (lf 33539064504349) (lf 33539064504349)) (node (lf 12765696388745191309338) (lf 112156226519116) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3211535) (lf 1022431477373730878) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1220741) (lf 3440975) (lf 6936804511016068513804) (lf 1220741)) (node (lf 8486322024707362447494) (lf 113258758094926) (lf 8117459212916736180292) (lf 8486322024707362447494)) (node (lf 55531042021443) (lf 9297969756748374245422) (lf 55531042021443) (lf 55531042021443)) (node (lf 1062977070778040516) (lf 9371972933313251541088) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 81605370723237347941498886) (lf 3416479) (lf 8117423154432903200782) (lf 81605370723237347941498886)) (node (lf 8781442908838841073806) (lf 1135032459349426276) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827939109294114897932) (lf 9298077846437966217268) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2072813) (lf 1022401787874983958) (lf 2072813) (lf 2072813))) (node (node (lf 84023517546404981246148614) (lf 102263641554988) (lf 8560009908611962896406) (lf 84023517546404981246148614)) (node (lf 105015777091763) (lf 918836583665713180) (lf 105015777091763) (lf 105015777091763)) (node (lf 6107619411) (lf 9371954895824997842998) (lf 6107619411) (lf 6107619411)) (node (lf 1900760) (lf 1022421580158320678) (lf 1900760) (lf 1900760))) (node (node (lf 85837127663780156267462668) (lf 963870384741597238) (lf 7010591498306157215776) (lf 85837127663780156267462668)) (node (lf 12685099188) (lf 98962086723628) (lf 12685099188) (lf 12685099188)) (node (lf 53332555767837) (lf 1144026463994593356) (lf 53332555767837) (lf 53332555767837)) (node (lf 3359007) (lf 1022438075651555408) (lf 3359007) (lf 3359007)))) (node (node (node (lf 598041) (lf 3178841) (lf 8117504218126684389388) (lf 598041)) (node (lf 11879653541) (lf 123154228576340) (lf 11879653541) (lf 11879653541)) (node (lf 127008023109831) (lf 9297996778346138517550) (lf 127008023109831) (lf 127008023109831)) (node (lf 57731273498665) (lf 1022408384273760268) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 5435957261) (lf 8925839367) (lf 6051252713483388846100) (lf 5435957261)) (node (lf 3691405347) (lf 98959536521244) (lf 3691405347) (lf 3691405347)) (node (lf 8707800064226900869260) (lf 1135006070466101300) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114718439) (lf 1130517865746268182) (lf 17114718439) (lf 17114718439))) (node (node (lf 5972959257) (lf 139646432804869) (lf 8117459187627968741398) (lf 5972959257)) (node (lf 12416639157) (lf 1035940071326973980) (lf 12416639157) (lf 12416639157)) (node (lf 102762974726248130400518164) (lf 927843783860142138) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139105000063196) (lf 1022424879364341808) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 1318945) (lf 927843786880041018) (lf 7969876233336327274528) (lf 1318945)) (node (lf 34638576148527) (lf 102260219002924) (lf 34638576148527) (lf 34638576148527)) (node (lf 17114603735) (lf 1008919572671840334) (lf 17114603735) (lf 17114603735)) (node (lf 3440941) (lf 6936642381429482881036) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1646745) (lf 3424613) (lf 7674521152677973508110) (lf 1646745)) (node (lf 24741897609229) (lf 1008923973201428566) (lf 24741897609229) (lf 24741897609229)) (node (lf 7047159881) (lf 1035923578652622894) (lf 7047159881) (lf 7047159881)) (node (lf 892971) (lf 1022401787338113038) (lf 892971) (lf 892971))) (node (node (lf 1812111379) (lf 102263641554972) (lf 8117396136133673811988) (lf 1812111379)) (node (lf 31339638464533) (lf 918829986595848220) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027448463) (lf 9371783759039157452854) (lf 14027448463) (lf 14027448463)) (node (lf 130857723101360) (lf 1022408385615937568) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 50031738724379) (lf 1135002771930857477) (lf 7010510430214329516058) (lf 50031738724379)) (node (lf 103916399648939) (lf 139646433132572) (lf 103916399648939) (lf 103916399648939)) (node (lf 1777753) (lf 1144016568389943354) (lf 1777753) (lf 1777753)) (node (lf 3416479) (lf 1130524465097834552) (lf 3416479) (lf 3416479))) (node (node (lf 11476967587) (lf 1135009369739460666) (lf 7231916401692590342182) (lf 11476967587)) (node (lf 139650796044470) (lf 1135020364117164076) (lf 139650796044470) (lf 139650796044470)) (node (lf 6510288929) (lf 138546787336276) (lf 6510288929) (lf 6510288929)) (node (lf 3424567) (lf 5903651734897633214476) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335435) (lf 3342661) (lf 6789140486433576091660) (lf 1335435)) (node (lf 1368103) (lf 1135019264605519877) (lf 8117414170323392626744) (lf 1368103)) (node (lf 401441) (lf 1144037459110920236) (lf 401441) (lf 401441)) (node (lf 1859747) (lf 9298194958719975735382) (lf 1859747) (lf 1859747))) (node (node (lf 42334217805837) (lf 3359091) (lf 8117288046444081840142) (lf 42334217805837)) (node (lf 97318524510375) (lf 1026943869269082208) (lf 97318524510375) (lf 97318524510375)) (node (lf 13893197963) (lf 9371765743541136310324) (lf 13893197963) (lf 13893197963)) (node (lf 2056395) (lf 1022407285298987028) (lf 2056395) (lf 2056395))) (node (node (lf 83417800140907063963435012) (lf 126452897726492) (lf 8117261029244364079126) (lf 83417800140907063963435012)) (node (lf 31339772796967) (lf 1135006070465789980) (lf 31339772796967) (lf 31339772796967)) (node (lf 14027448465) (lf 8265105215404137693238) (lf 14027448465) (lf 14027448465)) (node (lf 8389566549) (lf 1022420480512458788) (lf 8389566549) (lf 8389566549))) (node (node (lf 18143888187405) (lf 1135006071204577332) (lf 7010501426313609642016) (lf 18143888187405)) (node (lf 68723570860061) (lf 1144040757645852700) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555817045) (lf 1135019264605585484) (lf 53332555817045) (lf 53332555817045)) (node (lf 3227925) (lf 1044959920871243838) (lf 3227925) (lf 3227925)))) (node (node (node (lf 122887) (lf 3244369) (lf 8117396131735627300876) (lf 122887)) (node (lf 3825541159) (lf 1026933973664432206) (lf 3825541159) (lf 3825541159)) (node (lf 918844288368394372) (lf 819750795330633774) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892455) (lf 9298194966416557129828) (lf 1892455) (lf 1892455))) (node (node (lf 783705509597364358) (lf 3539325) (lf 5682272796012252938260) (lf 783705509597364358)) (node (lf 1450033) (lf 1144039658738401380) (lf 1450033) (lf 1450033)) (node (lf 121509793849541) (lf 9371873829932193398836) (lf 121509793849541) (lf 121509793849541)) (node (lf 16980484301) (lf 1022408384944848918) (lf 16980484301) (lf 16980484301))) (node (node (lf 7896026202252887867526) (lf 8926167084) (lf 6936804516513626652694) (lf 7896026202252887867526)) (node (lf 105015777091735) (lf 102260621656092) (lf 105015777091735) (lf 105015777091735)) (node (lf 117661905731730) (lf 9298194941127789690934) (lf 117661905731730) (lf 117661905731730)) (node (lf 15571026104) (lf 1130512369261789222) (lf 15571026104) (lf 15571026104))) (node (node (lf 4228128795) (lf 1008906381015384118) (lf 8117396142730743578656) (lf 4228128795)) (node (lf 16912982196) (lf 1144013269854748716) (lf 16912982196) (lf 16912982196)) (node (lf 68725718556749) (lf 9371972922318135263308) (lf 68725718556749) (lf 68725718556749)) (node (lf 3490079) (lf 5682236762817187397644) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1187975) (lf 3342681) (lf 5903624714399380570126) (lf 1187975)) (node (lf 15637815465) (lf 126450682986501) (lf 15637815465) (lf 15637815465)) (node (lf 8486466157489772093574) (lf 7896125293534955274286) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15638257893) (lf 1022421578413490188) (lf 15638257893) (lf 15638257893))) (node (node (lf 9731956877) (lf 138547391594503) (lf 6936696429023057936404) (lf 9731956877)) (node (lf 12148170915) (lf 113254932512796) (lf 12148170915) (lf 12148170915)) (node (lf 1695823) (lf 9371954894725486215220) (lf 1695823) (lf 1695823)) (node (lf 17114718383) (lf 1130491477735243802) (lf 17114718383) (lf 17114718383))) (node (node (lf 12416393367) (lf 819750798618968110) (lf 6493974574551758274586) (lf 12416393367)) (node (lf 12416622745) (lf 963883575726948380) (lf 12416622745) (lf 12416622745)) (node (lf 12618104419557713788998) (lf 963872580610719802) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2089087) (lf 1022435874480783408) (lf 2089087) (lf 2089087))) (node (node (lf 794657) (lf 102263507599418) (lf 8117504229121800667168) (lf 794657)) (node (lf 69823216705583) (lf 1035930175722176556) (lf 69823216705583) (lf 69823216705583)) (node (lf 15034138830) (lf 1144027563506221134) (lf 15034138830) (lf 15034138830)) (node (lf 3359023) (lf 7674512144379207122956) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1812045835) (lf 3359079) (lf 6789095451536813932558) (lf 1812045835)) (node (lf 90671650296583557193433100) (lf 1135024762768031830) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15638012103) (lf 8412679163596036030510) (lf 15638012103) (lf 15638012103)) (node (lf 909355) (lf 1022413881966198798) (lf 909355) (lf 909355))) (node (node (lf 12013707411) (lf 113258623778844) (lf 8117414150532183326740) (lf 12013707411)) (node (lf 93091568025196665124454420) (lf 95663551791132) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 13893165199) (lf 918834385582129206) (lf 13893165199) (lf 13893165199)) (node (lf 958547) (lf 1130504672277626912) (lf 958547) (lf 958547))) (node (node (lf 102264984453258) (lf 1144009971319816199) (lf 8117396139432208695322) (lf 102264984453258)) (node (lf 105015911211163) (lf 1035945568885194780) (lf 105015911211163) (lf 105015911211163)) (node (lf 12691792317210438565912) (lf 9371954898024021098554) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3383707) (lf 1022424880169648188) (lf 3383707) (lf 3383707))) (node (node (lf 8338730055520019054755) (lf 927853682484691020) (lf 8117414160427787976742) (lf 8338730055520019054755)) (node (lf 516157) (lf 123151745450028) (lf 516157) (lf 516157)) (node (lf 15101305041) (lf 1135030259721961556) (lf 15101305041) (lf 15101305041)) (node (lf 3277113) (lf 7010456379322219577356) (lf 3277113) (lf 3277113)))))))
set_option maxRecDepth 524288 in
private def p34865 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3bc03d4c939b7a4d4c3a78c9327020ea41c98bdca7031d343a7876926c603b41658f03081649961fc8f7c992736f43a686950e9e390c7158d83156e2ae403d82cb01e2308c64986f1071e1b2c3308e3f0e5249945cc4f4d9b7a4d4c3a687390cde19b47a68f67083610747a893811e053d366de87390cde19b43a68415082e10447a68eff270303b49b18769156e2ae403d4dbda6aa19946de53558e6e05b439c4dbda6a61d343a0874f1b7a4d549c1835f02d205b41ad93810c2216743b48d8519c6309469e839905a61c8413386b107860d9c99d8752a6ff3c1c20b8f7ca6ab1d3472193550e9e360c3a68e4326a60d7c1ad8ce1071a0f241fb8f7c9b7b1d3c9bf8d8327120d7c0b4816d19c21cdc377838d270a36f29c4c74d26fe390c9aac73b0b1e4d529bfc74d0ed24e242c7937ea7131d3c3a687691b0a1cdc39d86ef06be05a46718399270f3d449c2c41f1e054e0e39d858f0e9a4e063b4937f8eda38da9beca8d151601ea9bdca9f154201ea9bbc22326ed4dd63a69374a6ef1d343a783f526ed4de61af83baa6ef08dc79c53758ed24d8c3b685291c6d4dce92a87f4a6e316143c3c05b0f0e21729b7c05b0a224d9e9b38784a6db11cc0ab85f50b0a4dae288936990b64d9e455883ea6cb1a8434a92af00f6011c15e5363957a2afc03d53618e9a1d3c1fb935f86ae0ee29aec0e500f5380e03d852926a936f6715874d1c861dac71a85231b7a17fc7b085a71c054d6e464933d26614d660b6807a90d31d3c0c141858e5614dc2ca886910e22024465836b0cfe1d820c1c18303094d5e28b85dca6ab1dac71a4183803a060a9a9c74f07794d46133839d06d54d3e1b593490b354d361a783470206057c09e42eb85d60ba497753038e9a1b7c981534b8e8e0b540bc925b0b2a4d26405881910d54d1e3a686d70ec90cd63998334a68b22b4428483b90e220ea9a1c16d04ba03c403d527f8e9205dc2d7927ea6832064405533f8ff24cf644e8884a5af1a1c96b8806a5ab1d241ed92d488af115c326533ba4d222ca99cc74907864b5293ec749078e05e499a83690d0a49f299bc74902f2165a99ac3c7248d4b7630a92dca667038c0604335826a0cd2998c44b0c894cbe35b8758a65b06440d190cea657027c21d84b4a653230c4075327a20206848e85325816a07640e853238a2e140a990c48500f51c1e43188930e0d4c7e29b8592a63b1e1c02d531b8a6e15823bfc77f0fa54c6635c86f0a62f1b5437b5315912a1a1a989c6d505694c460ec8135016a074a3bbc77711694c3e13586a4a61b230c430530b80e601dc0f253098206050a983c5790ac14c1612f82cc8c931854324530387de1d92980c3f10ec94bfe12a824f0c714bf630d861f04654bee43088910e0f164c3838686a5f31dfc4488686a5ef1a1c14b8893116e1f8297ac7530d0e22cc4618890a5e7148c250477b8ef621a2978c8b710c54bbe24d84990051499e9338862a5db00940c052eb812210bc0858028a5d34b7c46352e78c3a187c014482f913a20ba972c5310b4e164a971c6190d7618e23f3c6150d0e224c3bb88c50ec11df63be87e6a5971d1496552e18c8e1f8c96fc8ad110549369268686a5bb112c32452db910a227442952cb84ca0f4c160876125960a5a96cc68710ce4b5e44e8894a4cb1d1c13483df02ee49943b052d585aa0d9a969c52f0abd4b4643088c310554b3e29b84930b354b3643088c311651f9644e87e4a5971f9444e88c8a59308c436d82348f0f226c3c352c7867e0d82962c0ed03d94b0e0258251054a08c2960c10101fe1c6a95fc2dd07014af616d8348a577181c37b52b98aca1c6a95bc03702ca01ea954c64b08fe4aa295ac1f5042d10ae026842b092e116291fd1cb08d6474a27dc4fb247e117c22e84f3084a134a91fc47908f6134a27dc4fb247d4ace24b86a4a553012c95452b1867a0a941f952af8096094c03d412981fa04a2956c3f30dbe0fda955c0fd02ca04a2954c235004e1172953c56f0e354a960b481e2a547013423f807aa5431d3c1fb529f8c364a763a6871aa5370c2c1b0529986ea05fa94bc0e703c5029e01a80a6a52b22dc44047c991621f22946c04b25194a461279290a52705a40f55291809607d411a528f854a4a2a946c235002201ea945c04b04a208da410c8af10414a2640188b70f714a1e3a192830b2e0da44308701250b1dfc4598752a5071d0c40088090efe1dec45988690b2a165c37f86750ea54a061ee80b503a149fe1b6927d8e16166293dc20b075a1de293cc74b0d761d6293bc7450e5a0f9c3b05275891201ea939d2730ea622cc3bf8801113e0d9c341870ca4e719cc33b870d06ce49c645188ad100949be07d812ea4db1d141f0925f105b495c3b047798b8210ec391809f0c2618bc43b87790fae20b49298685096949ae0378590a4d3230c40052678eee2312929c6b324a5499692b836aa49f184c39286ad249d498e16e8318908b2184298843b0efe21142a752618c3218da92fc74507c205cc1cd826706d5205e3be8816a4bb120c39b525b82f20dba92cc135039d495e4629255916e200a929c09f050949461698366a49f082c317524d916e224a925c2e305d208d2924c7470a6216a42c952478e8e05e41b5524591862302921c3a72483027c0da41e98b66153a0f3c1e700de07a291fc42b08c1) (ReplayFast.packedGroup 6 0x1da42d48e269ec31db470c87690816105c7138d7f1c76337c69b853105a61cc49394e198ed238022e4cc9310061bbc07785290a4a172470c8f61083e3c5a7bbc46f0b093d1e20b9386984f1e343c143df8e6a0f7c07785290a4a17246134e199c320ff62d183fc87bf1cd437786610cde194c30183de9d2f27043b389ce8fcf3d8474b828f1e8d0f7e35486130fce17241ef807b02d6309e61392cb1c3338647a8cdf10b7e36ba70cc74d0b721d9c6db4c278eda4b2c1fec5ad0b5236621efc74d0e261a8434a874f0092011c025834b056e38641fe8c271ea22ab44f28a5913820f7c13485a90a624d2a7a8c0490e26012c1a5874d0b461d9c7ce8f471eee0c844e74c278e9a3d423f3c74d0e821c4c35086950e9e145c6138049008e012c1a582b70fce3d46543876715391f9e70c8f51155a2a9451d89e507be1b2c394849304d21f9a7a8c5a30ece2b344e789fb14921b1c111873104d2124c32392950e0d38664c0876712e1309e3a6807b0b161772416cde31c32112c71d4803992619843378653126e4dd43a687410e261a8434a88030dee20b439d8c271ea24d4c9bf807b0b1605ac9ab9376a6ff03bc29293778b924b2c9b2d36526ee36e42d38dfea6ef167c2d08d9ea6cb38946da85b31bed4d6e0b0813aa6a7163c945c52900f53d463098049008e012c5698ac7056e0d2c361872912f6272c111928b0c8d309e3a687130e9e0f047a8935300f605841a48c26a6a70f04350869526b520b634a88030dee324c33793750d4220b41e08f5126a60d6c03d935b81ca0ae43a6874f26b6362c1e98c56a6b70f241e28c96a6a71d343a78c27984e362c1e18d409ea30f043a687130e9e01240258ad313ee0d3c1ed89ca9c8b1ca43988d4097ef231c4aac8ad0fed20b664988030cc219bc49b9375105a25541af816906b61d3c3a683b907ee4dfa5dec3a3074e2ef2416c69510061bdc28f80e50a5203bc64987350cc219bc32989370c42184c3a687410e221a843a7882d26a639141ab833d067e087415b8bf70bba3d346c58ce9192e30ac1c682c11ea14a863a692a092ab1cd4309874d0e821c4435086950e9e01ec95192af0092011c54b8ad313ee2b1c2ba82b70d861ca454089550a6e0d5c3b0899f118e0b4c974c7251eab22b4451870c9c8b1d343a783f71059387e455885a999f0fdc15a482d9eaa107c7834803992619843378653126e4dd43778e1f0e763914416806f06be05a40af835b0e9e309c31082cd043a200c5fb4c2787920f3c67a48038e9e0ee49bf82a910052fde3a783b9184e361c5fb8ce49007184c3a087110d3e1a543a78f4d24ca200c6674f4d8e521b0c7a68574a5174ba43b052658e521b0c2818f4d888e1d849748644999f1d3c1dc8d6d199e30345fbc38d1e99200e39486c30ec22324462889d116e221440193311aba2fdc6878267071e4b52416c66f0cc21cec72286ef0ca6184c3a087110d3e1a5441682cb26ca01ec95183c10552012456385750a061b0c394935b150120b633786610e7639143a7882d06ae4a2c4aa92651b0e315c67a83d326ed4996945895500f603b43a6874f07ea0f2478384171ed70ef47be49558e9a1d3c1fa8ac712f6272c1e9895497574cf4403482d8c421d3c1dc821d105a2f84652820b07423c82416c74f07721d041e48f6b184e2eac5de86c30e5209a41c682d3105a0d9a7b5c3c90e9a1d3c1c792649c8b18843a6874f1b164e14615838f1c8a0d5c7b54e458e9a1d3c6c58c97078a391456993771a814e163a68ad30e9e362c31082cb00f630ac1af838f1ed70ee410e8ce91e9b082c7904e1f992619bc70f93750e9a2b4c79c8f4d0e6a3daa9c1c72f0abe4b6c3224f6b8e9a38cc7058e3d0b3e17349654f4da6ea324c337874d1c3e2b4c79c87350dde163c03d8e0b01d217f43a68e330d3e136496585a71b89387e64987350dde19843378653126e184c9ba8f4d0b1e161c70f8f6b0e561d0434f86950e9e011c02689f7158e0f2428186c326b71d849ad8a449ed73ce403d82cb1ed520f641e878d91621e327b5c74d0e9e3dac77f840507f23c1a7b5c74d0e9e107420583f91ed54b2e7bb841d1e2d387e3a687130e9e2a0470f807b0d861ca41658c0d19024b2c111821f1a4a0fe41a34f4d9e9a1dac7124f4d99261cd4330866f0ca624dc30993750e9a1d04389874f0ed635f471c86c30e523d342c581611c2e37fc29b872307921d8446488c7113a22b444288a30c8e1c3410f82d5069634d27a6cd7d15520f2403d82cb191e307439486c30aee4b2c3b0821f0446231c69a88ad06960d1c42881331e9a4c6c70b535580f60b2c1fa4f4d8b1601ec16583f89e7305ac6dec0ed00f5324e9ba874d0d2a1bcc37887370e724d5412e80f1192636f403d8ad30c061dac5544dbd8e6e1d34568876b0c062a9a649c7370e9a324c3b4876d0c062aaa649c0f10e7209749aa807b0e6e1d343b4876d0c062ab24aac2231e7124de9ba870f0d2a4d4c6de8c930cca1bcc37886370e720974078803b00f64abc4aa86950e1e193c026874d0e9e24dc7a68f938ed22b3249bc3a9072624da4aac6950e1e193c026874f158e27dc7a6838f12a93d367c98f350c863e0a649d3750d2a3d34649825d0cde1bca9bac6950cda1bc4701c4870e6d324e6de874d0d2a324c37b93751c862adc55c8e02a703)) (q (ReplayFast.packedGroup 6 0x1b3c32745c980760ffc55b806900ce003c02e806b07be172456886d10e6e1ce437986f10eca180c15f83c1154e07ac0ef883713920d8409d8803026a29fc95c8a9514ce0b74298859f13ea4d2c1338952906f0f041a883ed07e20d5c4fa8979133a1d2413482d3071a10841b38835a4d2203a401c039007644dc896862322411c1e13282968b931c1c52186d30de214742e447418b0e1cda383c76b154e1b243a287410d9e1b5456189790e520f4c3b088c7115a214439b85870e0e200a3a0c76b154e1b2437885050a462884247874109d220dc45688510e6e200e2bb858714fe299c39592d28e83111c39b864d0b0e2b0c383c44b14fd0ffe30c83fe8d2b220c45688368b931dac55343ff8cca18da1efc74f0d2a1a7c35087410e9a24dc64986530cc20f7c01d80350e0e2b4456187290d86200c28286ef07fe145c26d859d0b91200e3a789f5152a00d401d86130e821a7c26b8a210d56124453387230a6210ec2d3862910e6230c4308891113e166434383650e191c1e1ef80350076324c32989370e9a1d0434f874f0e0e135c3b4871d0d52184c54d89f9144e29b42d6839308761d4c74186288e0f24dc1ef8c9307fe148c3b4874d0eda2aaa2e4c613152a2b444fa8ac312a6290c13387290d861ab42498707116e20d444088c509d6191c3b080af0526087c15b897887ff1984309874d0e821d3c40186ab07fe2a5456889f51586254c24882670d861a1c44a889d10ce4b9453343ff8d56194c309874d0e821d3c38e83ff0b9120b644e88789007184c5138a1b13a2288449d8a0d0d86099c354871d073a1d9c508851d13fa172424985a9250a4bea2e4c9d9127e280c5368a6114a60e7413386c3092216b497a43ff8e3a1aa401b8035007200ec30987410e2610ec2df86291cc63ab47938877115a22e43a9838b04fa0be418c893087bf20b49ba8c930cde1a541ef86f7126e200c2e489c50e9a1c4c3a783ff1e0e392c1fb83f90e760b2c152807b02c20d2a1ffc66f138a1d3c20283ff1dfe3c0c7648e7b03963a3a764c74f01c64de403d4ebb8e9a1d3c15483f89d1f060c76f482d992620b420e8e8e9d0f1b0c322482d905a4dd4649866f0d2a0f7c37b893710061724310873b0e9a1d3c3b6841708163a1c165807b06be0ee47258f7c9d0f3a1c745c0e305991e16455878500b53a1e3a6874f1d0e01ec1af835b07ea0eec7be4e878e9a1d3c0378e871d163e647648f869d1700fc037874f1d7607040de8f7d1d9a3bb41dc810306ae04ea743c06f0e9a1d3c7438e8b1d930ee41ab93549d770324037874d0e9e4d541ab833d043a0ee479a8f8b1e4208ec239815700623a56287936700b53a3e3a78735082e0ef47b34e8390ee22b445c4e6782be01ea42dc2a5046520b69ba8c930cde200c1ef86950dee24dc2e4882d09be198422f845b0042009442d874d0e9e15a439d8e4b0e9e105c2058f6a9c970fe41fb82cb1b7b0d6c03d485b89be27143a781892666216a4e2cf39138a1cea42dcedf1cf615cc0e38eba905b20b46de47a5915e1e92416d375192619bc34a83df0dee24dc40185c91cce20b439d89c50e2215642ba815f00f6032407480e310b60f7c9ba8c930cde1a5437b8937100617244e28f11082e102c7c393611f31216e310846709c23a5473d8e4b0be6055c2c1885b115620fc28884a309561114747482d8cc219bc39a8f39105a162c03d80e31d063b24270841d1cf520b679c882d1ee63b2620e8f10905b3ce426f874d09c220b473d80e30bba3a5e2c7807a905b137c3a685f91d2e1da44164e978b1e01ec071841d1d05399e49b8c9310060f7c2e486950dee19bc9ba8e670e6a3ce47b7841d1e1939f699e88669ccf0f7c7d789371926200c2e486950dee19bc31093750e221cec7d985f308e6271478680db02ae36f42ac85750b06057c42d807b115603a441f8e670a2212ac25184451f4536f626f874d0bcd27160b48dbc8fcf1da46d045c98d2a1c7435486610ca6184c3a687410e221a7c0248047009a140c2e4838b0fce1cd42ba8e971f261b144e2844b1f5e3ecc397933110fe230c43988b30c521d4c219859d0952151c2698a049ceb1b14398933111020ca4450c8b711421c324e2c76915051f9e34f80470d2a0134281804b00921d34389873b06961f9c4e28ed71cea3b4c2708e7c938b1a7c0238695009a140c4e28e978e9a39f63b48a48938b271402580471d060c9c7a184e11cf93a0e7b984e11d052716026804b1ede0c9c79f47e78aee273c4de89c513621b0c74b8587137214dc22593828b931a7c0238695009a140c02580490e2617241a587e71f0e3d9c7438f351f063b241938a3389c226c23f3c3930e9a1d3c3f345c98e9a1d3c39a85c907261f9e3b489fa8b931c44024804d0aea1a7c02386950a063e1c7c58e871f063b24270855d14650f7e49b880319264dd42e483df0dde19843378f470e9a1c4435086951df60124023804b009a3e4c15b85750ed23e7454e8a8314e2260428e85a90fce2924306844b1e193bee39d807b06be05a477d874f082a0eec9c34f4787be1cec377871d0cc219bc3108f610a4611147ac807b06be075c3a783bb1e8d4b2e7bb812110b3216494ac8b10f393d663a68769083e28ac538843b1eb13d863a687410e9e3d847cec7690eda2ab27b0c07b06be0d6c7b085f11c32) (q (ReplayFast.packedGroup 6 0x19c03582cd0d52184c01c8f4d075e082c8ce841f23d13d36008800d04e61d0c4ac8935125e253c368839304d20b4c1e286c70d4a0d9c24692d69e8f3c443b48f269e871b4c28e86f69e7f198436786f29e4f019c03582cd05de00e44be8959074a0b0410583bf23d13c461f68890902b00dc01a803910292a9e01b803500722a9c4954f0d8a6e165241cc89d10713bfe1e983c912c129fe007800d031124de47c900f0326458a47cc18b033e3ff2451c74311ea23e41b3890f02f216b49414835806e00d401d90e32026064c8b3479d8a964b2a194c4ef001a004c979412586521a4c38b81250cc22b0c329803b07fe2adc309803700720f7c41a8953126e2724398879d1486267418b873514ce150453f89f48a831c8c35686130e923cd416a8801100a230c4568873114618a438685450a823ac253fc9c90e2a01a4007805d1cc64c0c568892302761d140ec8eb91e9a04d453f4a438416290a49bc9530072324c4ce820b07420efc78f4835824a1984561865300760ffc55b861307be25e449b8835133a254c74cc20b1e19220e30592c4906b25e43638c9313921cc41118647110622b43f18efe90274cfc76643299cc63a6436a83df065220d44e48813006e00d401c89230f3a2056875919f033e408a409c03b07fe2adc09286531d32254c19488351392019c03580690cc201b494686ad0daa184c1ef88150dee22144fa8f351002230c43988130c553ab61de831a902b00ec1ff8ab7024a194c74c8953065220d44e48a43133a1ab43308ac30c260f7c40a8037006a00e416e831906ea248c553c1d9152b401c86b819322b5290e35686130e4a0e8416883530c56230617d887990f222743f7483586523a6436a812500760ffc55b8067001a01741ef88c1057e1bdc521826b07d61a9441a82b89487254c01c89f5071e324c1dc841f233923064a986ad0ca6184c649899d0e4a0e843158877115a1f5c140826304ce27d42a1c2e307d60efc1c043299d32254c36a81250cc22b0c329803b07fe2adc0348067006e00e4035806d07be082c4ce8c9313924a3419486f711820c5c16782dd0e7627d43a48f351002201446188ad10e621bc4518a430416267464989c90e621ab401a803b0a86189c8d882792025150e2bb85050c2618a43868603154e17ec2a18a669487180c75648c192a6082c4ce8c931392194c39a873112a6082c4ce86ad006e22144fa8749071e0b5479a8801100a230c45688731146299c30987230c521c3429685450a821c6c18190fc912b0ef418c488580ce003402e826b056e1a9441ac4f101810ca60928661158600ec1ff8ab71d32254c105899d1926272439886ad0daa184c01b803907be0ca418b82dd0f3a27d43a48f351016206446688150eca3c44568481592a627244fa8f35101620644358807113a225413387490daa0a8435283f7091a1a1c3628a430bb2125c2ed8aa714422a5453f85a1263d0ca6105899d19262724561865306a21cd43ce832910271c8c533479d87820f3c3b28ad086532724105899d0d5a184c01b88c10f3a0ca48e790e10a96299a194c2bf139201a4007805d05421a9409d848d065227d4133838f267220d421043298e6200dc01a803905ba4c0c18c871b15a20e2c29687450d86108440a8813113a22b444288951146191c343870d04ee0ca47f348c18e621ab4309862910e6230c40088c11e6a3c9c4fa4f3584ce0e3c99c4f27a6062b44790c7451e231b0c3b04f0d8e4a184c35682c104ca0e8431582811d7b21dc45687d69d333a647888ebd007200ec7864f1180ce003402e8039017e1e748464f0d8f3a468277fc9530e0f0b043834ecd85a20d4c1974e999d9a3af474c4ec98d321bda75ec97900760ffc55b803514ce10ec5108ebd1d92135a75ec4971d793b361ef8979126e04943308ac30ca600ec1ff8ab70c263b344e488df0582254a76bc7e5100d3b4e84982f720bd3a664bc806b00ba04943308011046600ec009806d1d323b5c72586f71da61b4c1478a4308b6485427092129df749c43864ed780d601740928661002208cc4bc8ac300761bbc769822313923b366498ecd13393b4e8d4841f23ed3b3601d83ff156e082c4a94ec98a2e3af605a8a429d33017401d8067001a1e7405f9098992700dc01c85c985b6172246fc6c70e62088c970829a8f3b0764491479591861f7a2e4c357062d049603480670b921a4c3788737024a195e30781ec824b172439c861b158600ec1ff8ab711be01a401b8035005600e403587951e5a3bd472a8e9f1e4a195c32a80d3029e067c02d878311621e742058ec91e46049409082ef01ea4b1c75e47958b921ce434986f30c362b0c01d83ff156e237c0348067006e00d4035806d1c960a244a9820b040e26741ab928d1d32324c3ca86231ce23c6475a819f12453b262e486930de200ec1ff8ab7087628842918ead83be2a9a3cac61b006e00d4015805d002600ec0368e611e123aac7d58f3b00fa053c32a864300b63e843c0845b115e137c3ca80b69d333ab43118f191d32102c1548f9e9d5b3c24746840b05523e52613cc2700b53a3e15182a9071139ee369851d0de1398e034806703c5392e033806b0599324e01a803b019a032c8098623203524de1e083d315a22246368876490a34d1c2b4833d0e7d20de01c803b23ca47f431191fa9007) (ReplayFast.packedGroup 6 0x34009803900760ef40f1831b06a21fdc4c285d90652128426e859d0ea622cc461880110c23cd492489d8930b00dc01a89e3122605e449b90cc92c300dc01c88b506a23ab244ac037007222523fbca8513be175c16a8f3514ea20143998135115a1fdc19848b5926a251c16a85d712822514399813502f20cc49b98368902326a449989bf04ce175c2ec89b7135e20444dd48518e8600ec1ff89f9157a25644e683930d521c7479a8801118622cc3a9876d0b3a2aac4288a270b7e29b2442c743130a24c44d1839304ce22441e0876d1326175c2ec898f13162644408c49302f214dc9a7454380ba20dc09283df26061da479389a30a8609ac16e8389001e00340c04543912624ac01c82dd006e0c5c1a8803b07fe2af438e86a91926256436a874300d2019c01a806b00da0f047318375154e07643b68aab0a8616743a988b5116e204421082bf04f23cfc37b8e53251a22122a1c03510a2289c2e2809f2031017609282ef106e0f7c2a183b9074a01a4177806b17560d843b6876900760ffc007805d12c204ec7a38f670416270c54f83530bae44fc09a8a789ecf01a4177806b06c2019c01c91f1083a078c8ce4f47801e01a402e813b1266251c1a985d7227e04d44a0496180760ffc4b08abc97571b5401d83ff26023d9c4b0c3a50e421d0c354876913f225644b082d30416099c202840905f60a044b2c7ef0fb322743ec496193f22564169820b04ce0d9c40088c30fa61fac140841b05f5150e2a18837024a00ec1ff93031ece20dc98181250ed201a4177806b06c227344ac8a430ca61ce22a1c83704d60bbc1ef854290a300d401d852309b920de092803b07fe0f7c428883712c2259254ac9551171259630d896507e622443b48baa93071db49bd496599261da47a389a292c3049441b803b07fe0f7c1d2898312e62584354876912fa22441e08f7d0bb2259c4b6896502f2124c2d492869307214441b82ef024a0e941dd869300ce00dc01d806b1efe3a9c7c182cd0de63d3c39a82c11f12152c49f495f8926492241bc8510c36049401d83ff006e00d41ef883712be1da454a88911cc63c9c4c1895d11260dd44748f8b83b23d6674e8e531e93064c76e4f2787160ea444989309307186c4c1805d00d64bf401b8f491e4e2ac41ba82231d423bdc770818b122d3d26007806900ba04ec03592fd0c36019c01b8035005600e401d89831e4e0dd47a48223059a253c48e82c103b23be27a4cea11cae3cec78d8ef71d7e3b843b686230292067c20e80f90f3a3d2479887351e893c9e30d8f331126088c4cc4a959f16075c7ac495f99263c443b489a2906f214409283df1e4e1da403482ef00d60d8439c865300760ffc4af806905de01ac1b0873b00760ffc30d883711223ebc1d28f8306ea017497e8a949f5f01a40338fa38c0a07aa54ac00d00ce017405f803b07fe20dc03482ef00d60d8454a4f83806e00e47538f1f05ee3d92793c12510a20f7c78887691cc629b401b892b03b2047474e4851824a0f7c7938850912700dc01c926290a31da4449805d00d6004442882311ec200ec1ff8f8317553e1e3b68912975701740358011046200e401d89cd12fa2af456583f513f20f2c30986c70e62088c90091e7072609a431193391756191a449c05d00d6004442882311ec201a4033889303ae3e1c7acc037007227344be89a315960f2c16e86c704460c6418b838b06a2256413282c1052e1f7e21093290fbd224e02e806b002221441188f611f1622443688067006e00e4035889312ba0b7418c8373059a1a9437b83291ef9224e007806900ba04ec368806b002208c47b0803b07fe019c01b803913063e8c16e831906e60b3435286f30dee123432983291f5e224c7ac4faf8eda2a8a449c6a90c261d0c36387310446191c44088b711261a1c3b68265128d3e8e4cc82231f46448c3b681351326175c4c74fa383b223b24c1c067006e00d401c806b13060b7418c8375059a24cc47882c11f3307647c9d15f21b6064c8054f8b80ba01ac008823100ce00dc01a89cd12fa2b2c11182cd12b224ac160902521da067c8d148519926268c7888f470da20174009806d0cc2193c32686f110a213cc22c4f47801a019c02e80bf12ba3d1c3b689929e8f26644c2800f001a0174009806d0bae17644c8818908ba263c4c58179016a112c8434f27824a1da402e806b00223d1c1188f6100760ffc03480671e4e20dc7c3c6d103d60b3495d483780d20bbc035836100ba004411889cd12fa2af456583cb05a20d4c30986c70e62088c41b832f0ca61fec323881911113e0e1f988909efb1db44b74f7384d24ce27b7c26924a13dae8ae900903264362793c05d00d600447a382311ec201a41778361024a00ec1ff8067001e00341668f270da21bcc32980bf03022a544afc97312be290c4974f279e4e2af254ac00f00d2017409d8a9506a63dac48e81d91da7449c84981c722c12a5601b8035007223c40ec876d1da62a527b5c353044646948ba81bd21413b4e01b89bf11e217640ec89af016a3b4a7b0c66110053d1e731812500760ffc1ef8f4712e63d847b3c76915793d861d2874311223c441e089e704d20b4c1b3880b103221ac7a68f598eda2a7a7a6c06900ce01ac03685d70bb24df453c8a3f02f24b3a7a3c12505de019c03583df059a3cfc7a383b90ed2)))) (q (q (ReplayFast.packedGroup 6 0x49963548752a4b709a41b7525181c60312925c26510ed484e212845ca27f1dc43ba487f892221fa2a1c7250a8539d630a8e74a26f1d149325099808a44fa7b7c3cd26213d9e3a4934e9e231d0c9394f0d808e44da756c49124fd3a3e1ec934a9d0f260c9a641858e92061231bc6190c6d237e30a88de91f3036c9b648d38e5e4cc227dc04d09f51de63598778919b1d2492d44ef897613ba461c615213122de3a28f6691631d3478848af8e9a4c02456c1a31d5922ae3a78e8e9153068447c48a78e923dba452c6151d0d216e025885a913f1d14786489d8e924d4244dc747263d22660af92c690ff1d1c972487584b24a6a1b5c74906d518a63098628823f00bc08f46458c2a1912107c031041d0836018820c887b00cc21e40a5805a0292050c02d0141028e01680a2826f010409b4123805e048a05bc03f016d089e02182268453010c114422580860892115c043045504860178120889f0114227444d808a1132228c04508a1191e30a86468fab22dc3ea47ad916e1eb2423c8b7108d21c645b88748f87230c3e1478991861e22420c8c310fd1fce46187f28f6f230c3db481d913620723c8c89b0f21209644d8840801722ac00547cf91561f3a3cfc8ab0f3d206645588248ff720643fd47f190321fc23eec8190fb91f0640c87c08f6b20643da485590e22152426c871109920c643888308f7f21c43df47b390e21eca43bc89d262907ce45681f28fdb22b43f64849915a212240fc8ad10ed2036406881e911f2034447485f901a217a421c80d1085223640688d290532034414486d90da22323f4c86d0fd11f4643687d08ee722c43b9481b9162206a3b8c8af0ee11f2e45787ca8e1b22a43864897914e1c323e2c8a50e191f0e44f870c8d0f2264343478b912e1a1a0f9c7c503e51e263e181f280b71e2c02d47838f12016a3c0c78300b51dd63c0805a80171dd400547738ee6002a405c80b103223343b0486387c205e41b4870b0e8a0dac34287050cfe1d8446288b710c6166a1b3c74906cd0dbe3a4836e86d31d241b4436d8e920db23a9c7430ea51d863a287608b2f1d1c2cb459b8e8e166a2c9c7470b2516563a385948b331d1c2cc462b8c2618aa316c6130c5918be309862ea40b1acc93d5025808e4092900c04926b522463a688909007186c40148518d7221421efc74b07bd47f63a5932ea3f7012c96451f781d2029a8f8c61925fd47a60249308a3cf1d3c95f51e5849e4ad28d8c037255546b612a92a8825300dc09451a98106029a118c04b046108ce0258232846b012c11a4239809608e222ec04d08b91186026846088b7013422d4459809a116222fc04d08bd1d963a68764846f012c11b42178072085a8d2c04b24950e263a783888eb71d2c3ad40ab806a02aa0ffc61f03fd10c630e8430825f00dc097412b806e04aa061c0470185031e02380c68ca3186c32851a3806e49ba09ec049027904fe024813e828701240a1414180920502062c047018902fe02380be8183011c06040a9806a02a2056c035015904b601b812c8277012409d4131806e04c231cc6190c7118ee30c863a8c9f186c327464d8c36193210ac0390429087601c821c843300e410c421b8072086a220c03b088110fe01d843e888700ec2214445807611121c0c74f07010e0e3a78382870b1d3c1c243878e9e0e1a31ec6190c791d763a5875c8eb31d2c3ac47578e961d5a846c04721193df63a18f7c87ff1ad41ff51a180964bf28cec1792506491a3b8c771001544fe06e913ea2eb18142c8513f88ce3a5289bc0bf01160234352512d88ba1874216871aa2433f9c86081932215438e38d810d21c543b634e827104de1c6c875c53b0a7a00a2871c69d21c51e760a980330f39438e34d809325cd436e86d91b5083646b286dc41d083e4812217c42f0942428600e853e89df13bc2ff852aa1331b0c323508d81ca13c4812c08d0181408e13583eb0571406e023804b056d3ece30c86390e7209645534faf8cca1cda7c1c6ad04160a027bec7470e8a38ca22bc6d30c36198422b4f678d8e1ca43b04f61883a46ca4d7c35b135d18de92e86369e9b3a5c3084f47a09644040cf91d09e4f05ac0f64e978b1a3a5a2e0c5c116b2367c2d58db49d5b062c0cf90049cc705840af873a9757162c2ba4aa78e6e1ce40b68360935f0d6403d49a98cde0d6439c4985a02243840d691d093070124025834e92c341ec7e0819320bd24de84c912d038e459a45ad16f226a071c84f48a3802a005c0c045c1914617042d78df691472dd42d38b8a912b440c8c78193209d22160ec81df1725214636985170ded20de369851f0ded2046369866d0a361bc2400d24510e51fde30a86c70e62088c323477f8efe20022a1c61310e61fac31582fb0ca60ca61a88738824b186c7b0405d824a1da4092854300ba1d0c01d83ff00d2019c035806d07be221464988510652279c4e1894b1e6a202c40c886b1e9a260a194c1250a861fdc3b683288fef0ea41c989348653049441b854307be01744428c9310a222441e086d50e862044194826305421bdc3a1806900ce00dc01a800f001a00e40c483bd03c60c6c18c8351059e22d43fb89850a46228c430c93703b2437a194c125106e150c1ef805d110a324c428889107821b5444a87170d4a1d0c64988110e3a258453f848d0d5201a40338037006a) (ReplayFast.packedGroup 6 0x472423a91d308ce472c21284c701d213642b4842a898f18c422140598f8e46bc1a680f1239a119c8e5820f239e016423184538ad216421a6c7c7235e0d348e4847108da474c37791cc869b1f1c8d7805900760d348e6846708ea472c8e9825f25450d3601d87c7235e01642318453247e097c03d804b234e118c10791cf0036012489591d1087e131c30187570e6a0d348db8327136a012c0248351064e0d344e085b5139548fe10791cf00b2118c91f842528fa118ca3d4453841e473c02c84630c12131422285910a561994229547fa67a1f123ccc79f0f311f1e10791cf00b2118c3e391d3247e11d423891cd2392109421f947d8ad2164428a84588213042438d547981ea0482a3ac0fd02550cee19d871a8f8f083ca3c91ce8c6b18d4221405980b2473c107c46f239211a48e5842508e6473423b91d308c6083c2214455810602a2107c4f30cba116a02cc05908c605840b68167225646dc870858b28fa51d48e6846708da11d48e591c923a6484c22a864b0c7e469c19384430c4218d48cf82f703de083c11487cb0f8d51d6a3e816d236e51d4279923ea8fb162c231947d239211c423291d32396198422f547d8b1651f48e6816d236e118c9bf9475247d51f6231846708da472c9bf91c8a8f7109421f445388c6474c91f847108a610fc8e454758dde51d205bc07d016d51e639a841b236d51de8db9475883646baa39c717069551c612b8218a8df096410b546d85a20d4c17d546b81da4a4a990c03b264151a623985f501b63a52a33cbdb075235f2286c23d0455142628480530a1951962a481209d77038c1548ebb1e19518e19f81408cb71e0c436865aa70f1c849c3546184d20a62909c4792425517e1c683a107462b6a745c2a91d1551761d48393074a2ec2a2dc03b006a135aa2cc33d054a4ecaa05c74f2815515e0b38130a8ab4b0409754538e660f3409a81d309c2158aa28c09f037150ce1719432a89f039c056544d82ba0502a25c0e1018951260418180a88f1fcc3f5544581120602a21c3e90d961d82a20c1c7212d50fe1da82dd0eb21a441c342fd8e4e0d4c168811d05f9509e1e69426a87b1b24a1dc72b0ec14f5e38f93d6a8730ecc984c71f2611503617183ed281a503a9f9c6ab27e51e463c887a0a86f0b4c1c68368a86b0e44431543387d650c61358388a85f124425a5425a63a5092a16d30d0f5550ae96385caa853042c29f80210301509e09a87332831509642e8580a84743b41c05421881e0cc2a0fc175277707649dd541182f25042a0ec0d70a2220f4052541b820604f2a0cc35305a20cc2a0bc3d104ca4f22a00c3572801505609a8330a82709a499a541187260f1c9de540f87da1d92a06c69907114eee1e893baa8170b8c38d54098be612c29c4c5772711501e10587250c555016342836ea8070e64453540185b60c52457c6df115d4ffe1ee826911994ff61ab873aa7f719dc3a953f984160bea9fbc17527eb14c42ca53f3887618ba9f8c2dd21da479a9f7c4930d9a13b298dc1350e66073c2fb931aa7db0d4439d53eb86f21c6a9f4c491266d4f9e3fd870ca7cb02d4247829d27c71df434353e1816a13b29efd0ed070d4f7629881350e6615e498d884f25e222849edc6810b250ebe39086b1075d4f66040802891bf02d446f418582ee06129b9c72126e54f5e3578752a7ab1abc96653d3826a112c2b153d182b604ea9e7c2dd070d4f361118296875f0ebc3a953cb8c2a1cc47aa524b8d9a492a9e4c0b50d9a0a629e3c1bb037e454219ac2d506694d6e9ad929aa60f04d4399852f260d4f169a48596a78704d4399857926354f0609a8733263513ae24980b50d9a13aa9dfc2d506d14ef69418368a777124c05a859703a24ee63e0886aa76f039c26b53b5892e177a9d9c253046d4ec6038807503c94ebe36f8764a75b1ddc3dc53ab8d0a166a9d4c17306d14e9e16e8314a74b0dd40c153a382ba04ea9d0c6bd08854e7e1c7939d84ce0daa9cdc2dd0e354e661c3826b07f54e5e04580c6a72b0214053539382d201ea9c8c8bd271f1ecc0da538d885210fa9c5c7271ea9206640c883ea483076492053898ca61cda0fcc1f904294e1e08e83b10aaa1d4c9c2c84d11794e0e07282b8a6ff109422c537d837615829bdc5c725fd4de613680b905714dde30d85692572193432881fd26eb0954118537387621d4a9b6c6bb0ead4d9e23e847f0e6d4d8641d88d28cd73c3428146378cd618da9adc77b112d4d5e21d931ea6ab022405f53538e72122c39d5351876a0fca9a7c10302be04ea443c25d06c120ee24985371102221c978883b10aa166c27681c70ac54d363c187d104494d2e2af934510c94cfe0b2812ca66709ac1c05331a59a165a405c3e11016218a997c20b0a854ca604480c6a4e31aac938531f8b4e4a1443f5315918a4bc443f53118b1e1cea966d2cd0ea54c26358875283d310ec2bc852f0e4607a23b9c7730f2d4c0609b87a50ee94bfe35f8756a5fb022406052fb8ca615dc39f52f58b42124444d52f38b424ad2972c6290a9e4b86426887aa5af1aec967c5cb0ead4b2e07280c4a557124c9559248a59320e443352c78d7e1d6295fc5370b5a4ad62488592a557219c41c84eaa553095c10e529b8a624a362498592a50b153c93fc84910c949ee2488596a4e7194c3145271887618a2937c5870e75)) (q (ReplayFast.packedGroup 6 0x16e69b28f510b6a16e46cb45c187fa4d92156c5c1055a55742e185bf16a155761568b6d0b8a365a156c5b10b5216b45a642a385460ab4352428781ee0bdc08f40a584f2029213fc27f0cee0a1aaadc60103c955660b0856b02791f463e88228820f15c4083813caaaf040c900555582ce04aaaa9c4ff08b149ae039926aaaa3007c05f554f89fe4bf2aa6c52b0d72136a93ac0f124e922a64548fcd031e3f5aa9ed53d034a063c728440f881e3d3c20c8f64881f103c2098f4aaa970224973554986ae5392aa3c049009651ca752cd37078635fa179c2f31e3a3d9417c8ea49f7354b47d5846d1f7155160ab814f1d61550e98e87a10241550606f953f810202faa9ecee7031a3972a9dc0d32a7301fc05054718c32187ca38553782b603ec095553582c607b2a99c32719350bcea998ea705e63a7aa99c2f505ee3c7aa98c4c9015154be01980311e4954b623a84711f4954aea9581a1031e3a6aa95cea703163b9aa94c02f00663aaaa92d5251cba067c753552583425492a93c01500be02a2187c30f29c9030e04080c2aa4b069472654f588fa53d2a91cf0903163bbaa90c18b2a3f03dc3ce4ed98292053c76c91a31d6154763068756aa3705740f155199d52152c7ca551786d206cc3d98808aa2b03f4097551381964c72a88c85f0b09543e2fe873aaa1b119c3c054e58c32187ca72550ba4d21faaa84c6231e11541e02280411da1541638a861b0c3a15d4a78c4f308b521b6a78886caa070db43428598aa0317e47b852e58d5610ec97254f9a9f23c22a7fcf090a963c4aa7ece9d0bee3ac2a7dc5370b2953e62fc8fa4a9ef186430e844290db3c3c2f98f128f0721b43c154f58c3618742b4845ca9e703ac37b54f18bee17e47da48138e620f2c3fb8223102523b647688ef00f523a647488eb00f5536e01b94daa9df059409854eda9da39b40cf8eb2a9db068c0d38e4c9ec73de420c8f62a9d7088c79b54e99e4e1ceaa73c66d0de1539612c8218a9c73bf477a82f71d395386a708efd08363be2a70c41d083e3d2aa6fc1751add42662709098a9bb09841b054db81fa020c97354d990d64d041b454d78926165a3c3c7870af9206640c850aa9ab1a2434882b8a9a71094221481d903a2172a68c2530469533e0fa8214a99b0ba41378380a6eb19449ba864ca99703a407884d6a76f03bc9db54c98d72149407384d8a98f03849aa54c18dda1b9c35254b781da3c9a9bbc5370b351b0636086fb8df62c229adc1251e7e2bc412894b695e31b3c33086f08d831b0457e8aff0e8e175c58085db15f21b44a4f874f281e2bcc3b68b070d6e4ddc3ab8759160a16741da86150e622bc41688afb0a624d6aa50c6b727bb0ed43ac46fba6c21bea9ead2bf0b5a4f529b0cb030ed22c1a37dc76b16011b069ee8b03160e528437d86c126c24f7457f85370cfa2c0c58385d9281e2be457986c5026a2c14330864d088e158c42792f124922bea9b0c72b0e662c24a078af28df71bec57f93dd16062c1c3b48b090da21764a078af915e61ccc09a9361088e112ca605361892614dc2b18853109e20e497884e9257e141498c8af68df72bfc9ee8b03160e194c3b48b090da2503c3308af3160a1ccc9b046f98df61a2437c54c58d72148c37848d38c2a234a9eec55916022bfc2ef85e10dba1d1ca4f940f15e61db458386b70eae1d642ce83b515e20b449ee8afaa987073484a53618c2a176457c844b26c153063268b04a97f057c0a054bd908222ca9bbc6d70cc24ddc39b54bb96062c1aa5cd30d10fd52de07882cca96b0b8c1c054b389621414378531f8cba1b3c37844a7894e0a0a939c5d716111f1643b87c496074dec57b8afb24e610cc21d83ff160549ce9bd8af715fe2bec298949f24e61aac581931f0aee3eba939d4a715fe167457d937b15ee1244298949f0b264c7c4338577105a49caa58c3cf0ec149cea4f8faf0e6e49cc58154af905a219aa56c629096252ae418887aa9531114242925ca94f1adc3ab421d84b60872a51c4850889527ea4f8b030e462beaa4fd49f1602528c58386bb24f21d5c57d872715e2199431c830b0bfa1cfaa52c65f0e79528e38f8afaa9431da4584549fa93e1db4583549f8d6e1d641c587570b3a1dac58487010dfe527c57883b515ea2b54133889107820d9c404877b15fe05e42ca549f8e4e2bea37ec7010dfa1bfc4aa934506621584a4ec3510aee1ceaa4dc74d29330b6c38d549784ce0d9aa4ac1f50461524e16e926306260594095549182d6523e07781eaa57b0d5c95e548d82ce16429f8c74f27e10d16a428161027a48042b383450e35522e337805d00f55226960947aa90f0a4c1125485820e041438d54838102037c05346db8db60ad2a40c0e103c5048e07a812289bb1a2434b84d689ab137434784d489a3134426186a4a8fb0ba41378386a8f7058c09553218c86089a959c443087e1af4959523f851202fa8e9c6910d461362701c16901c24c82414c6e90dc61a923f4c0f7031604823d4c8290f510b1e3c187e9058d20361e983c5079633da3c9c43d101a1e4a43ac4891c051f1e23f845e89971a2434b84d8898f05a443a44bd85b60d1a1a6c4bd09961a92107c15301ea157409b405988c61f1c8d7834d01e24734233846d23964724212843f041e473c02c85fd08c6083c8e787c7235e0d3407891cd08da) (q (ReplayFast.packedGroup 6 0x52acb22564787220f141349502912f153c4268896aa0705dca81934906d559162d3942e85cf0b9c01447db813e1f6ab21d2f124aa1664b20c68506d558fe0418186ac7b110c26a550382ee584a81dd30d24d2540a81cd03b095240e2b1dd613285a06da3edd20b2c16411a141c283036a1ecc3ed56398a6205dcb1a9612ac6f1cbc7aa56358e9221944358f5526821a0c1b75633890610fab09c5a72c2520ee225883b11a558c60b981791715574629881790b4e1244ae89246ac5f0e441c78aecac5b10a4242843ea44f125c26c480382120622116c22d100540fe91384ab207d58362d3960cac57027c3598282ac5301d403782ccac4f03a40545625a1fe411c0cf91c6ac474bc43f056218d6621dab0fc25d05995876081959aac3706ac0d691c6ac330594a3a56178a62124c2cd561584d60e12267d0f522f6064c81944c18982133c352543187de50c2b06c72308765834b09c5312c2312442cc560faaba02a2b06d4af0c5d582e07480acac131a2434b84d2ac0f120c2215605874e0e8c5df5603a162471c0e0914aab530facad452ed80424bb2213c427087d4e669cc8382ac0316ac0ba916e88f306ec8d944258c7218ec23c84250d7a10fa7a3c07300ee078a4c2cf47130a068c0d38fd8a1ef43dc8bf8193207d57fe0b3812cabfb094c11955fb81d646a2335c6990d3a1a8c33546db81da078a117c22f0db557e62988598abef008406042e985d257641c451f1a3e208ca324c6c5089620ec32455f5a67a1922af9d21b21ea152c90b4ead89221a1c43b934110ce3ab2af8d5d92bd957be04180aaabdb0b74af680fd24c651bc18a55ed85ba524c10b807504b204ac18a47f9865e0a5c3f287f8abd703ec09e55e98d9a0b0413293e2abcf0b540bc85371df64efaaf2c2bf0df1578e354871d0c554f8e24993e327915786aec947cabbf0e8416082651f0557761d183a115c1494e3558613041609941d692f90fa6494aad2c6cb016a56943b055db85c60e1aaecc01f00460602998c4910b5a4cc2810c09f075a4082945c5272515575e16983972751525e1698395292d4f9636693e4a91719b4a4553df8e9e4f7aa11c74f284510f6237843c8b03054c2c0546982ae51a2876c74f21d944b6026912caacf1d3cab355878482561a9abc72326ad0f6e16a83daa7031b5c9ba532180924e02143c151050d029606a80a49db3055c76c4e0384c2380a30bc241264107ce30b81f28f13185c3c452cb89ee4b2aa9dc18d2a7512f61ab84bc91a71b14469531f8d6a4c7a05bc0cb016d50e62e19438abab095c10b546382be518a461c7291185229639488a490b7094442d4af58d822bd2a4ac24f2929534e0b1947481bf11e4a6940c381be030aae9c48329ed4dfe23c937e87bf1a341ef51e5807247921edc26707b60d9aae8c8090ef6166289bd5790c9919a65ff86ad1bf61ac46ff86b31b324db433484c507fd19a65ff86ad1bf61a9c3348e010da222de33286f08cd31a9c5ff86b31b321ab46fd86b11bfe4db489b8dfd16de37c493c838b0b3a18643a595d11ac619a46e588b718ea1b5413586a5097e0ffa89bc65d263e131493048b787a60b0433b88b711921f949e4466997fe1acc6cc86ad1bf61ac46ff936d0b3a49e41c58df116de57446b186190e9619cc35386d310a2145c24b95b50de24c7c13586530cd237f463a82cd07a6038c89b55d18cea19dc1e48177278a0daa9acd2670ec1207626486f68bd709749ac457f82ca0c122bdc5eb1039015e2bd80570afd573e07580acab9b11ec279845eab9701040a68784ab93039427b92fcab8f1b84281546581ee054c0cb9464ab8b03a48d455c381c64d52ae0c0eb09921152adfc60f292156f600d8442ab770abc35255b9ab3a2e145b685b5171556de3ac85d2a4eb097c93a408f8122023c35255b58da6125cad9c6b90d494e060ae9380903b11b42a384a9087b207421e539b8e9e4e6aad8c2a301c63c32ad7c48f096156b623d845a8577058c0f142b385761a6415955ab9a1e176469a53a1a7421362ad4c2e326655696ad281d0ab4f01dc22155a58f7e232aaced59d0b3e16942d18b74ab472e146f885c31c4956862e285c31b31567e367864cab3b56745c985a916dd56762d885ab1bfd51e60a39478ab37057c19f813aab3303040a085d503d5565e03e9596ab0f0a4cac355978196028aacac07500e2078aac9c4712639564623e807aab1f181c0f2558da63a21742c145818b020482ac5c60103cd54c60759530ab1313dc07280c0ab0f190c11555858c0a079a8bac47d02d615a48ba55838916560a084c10b02111ea609b87a9089d560e0b584f88b031e8c42f8580ab030074053481d903a15f2abfc485088555f623f845caaf7039c0535579884a11e421f557780fe028aabac26100f555ce2ef85e10dba1d92ab8c6650d6a1bcaab7d485027955b623e8458aad7020406f80a8866f0cdc38d556981fa5552ab3c2dd25715596007801700f51e4e006801500f50c16960812a800f0c1438d4003800e000c25787930145558ea429558aac34b0409647e9829e1fa2aafc30d2361557604280870d494d962b593648c6b121431a54cf849e533aaa1c02f2a854d960b0941a89f300d4073807a89e313c427c86a490371194211844d087a206c41148a7871a0f1445345b98b8216e27a8c6b51cf5) (ReplayFast.packedGroup 6 0x9de9ac889e840f0f449924097812e361c4f689f10ed23624b9b8d81012e361c3b68d7b0ed236242ec8d5b1ae635944af877b117a16a438f86a90ea60eac5a242038cca1be208cc20b2e69025e04b94a6822709dc25a409793da27c46a78d7b012e5ce46c04097ae761afc3ac8d650e46353c6bd859d2e762d146b993f7261a21bc43587b510ca2124433882d0a6205d40ed81830d7e27bc4f5838b036606d4089811903ce2f7c3b586ad012e026c6c486d12e7a14142f986f10a9e194c23684370c56080c103913eae7b16742fd916b0a9613148b3573b9a9e172ab9cc76b1b125cde3689342a81321fc433882f092210ec355940926ad353e2ce8d6513de27ac2e38b451a9e35cc298887f10ce2194416882f10925cdc6c0872308761aac9ab973524e259142aa824708ee027408c87838f061962b9bcd6510fe21ac3da817524f20e2c0ec81b5013e2f7ab9ac87f295e4fcab99c47d08b94d0e35a86652ae23ebc31b86f126861ce2b98c3bb230d55d62449574a97352e4415572f8ca6501a14fc6b70d7235420fdc25103f60a7c118572d907213b2b95c3d516915ca6a42813aae4f49c421d9648ae4b125c28b84d2ae4714dc946572182ee5c7e2d294d6a85f16bca17527b8b5e49eab8ec391071e2bbab8ac6b92e295c6e2488876a5c74b8ca67864ea61f1d3c987568b874e5a2ab0dc19f2c350ba613782e8ac5f0e4cb1756b58d6a5ad29f9c72327e55ab635c96aca4e31c8c93854078d5a501a701c0471c052306356940704162302b8cc6b90de54f6e35595ae865f0b541978f72a49314c42d493db0ea619cc33a8f5510ca4922b8bc52309b2135426584992afe5312b8ac5230ded1096a4a8424ae2714c42978e14ae231aec31e55af8876141cad7570f85aa0f649d450b5a39e070485a436784d20d9ab86c39107262e829dfc391277d5c2e1c8838d163d501692a92f128095c2636a86f2ae0f1b4c28156b58d9e5ad2a02d4050b355bf6b7e8804a62b4c543b05267a4ce5b8a9dfc177277d5bce35b8f42ac2316bcb0851b58da65bca8bec0dd0f0140de81b91b5031a45f2b82c68f0d2e1bca9c7d38f10115c0e29186f8a8ff1854a3f87f6912f184c21d8896a1f343840d490f8ae0302d49f755e5892e5792b7fc26926750dbe16a836ea6770d9c99d8752adfb1fb417d56fb8c2a1b1c96c56f985ba0c6407e949292e3088c4b856f782ee1652b7ac39b07b50cbe111880512aa0cba011c02302fd44de35b9136a7b722e44598f55261a4f6ab79c51726315bc6a428142abeb57d442954bda97a1fdab70c2692dc15bbe3a482672c43123cb1048cd84aa08da340c3d905aa1d2429881792dde166c34286811df62332b77c3d905aa05e4b1a56ed8d5a1e2ab46d1e5069521e6105940710f20bfaaf2c6d30a2e5a3406f84d2aa170b4c133820b06da542c17f44b7813e10ec356882d105e1f6493884b72c56194c28295e4add747c41a556e9811e05fab73cf5510ca164a93fd27f0b255b969348872adc71b243b056e18d9a123c97c56dd82f216a4923880926821dec45f96dcaccf124cb3356df8eca1b742ef56dd8ea619d4afc56db82f24a0ca0956d98c7a01ea173c0e101810b9617282e69d4b0f2475256d782e65942b6ad5cf2c161bdab69cb5308762e3ab68c1d922dd227699d889cad9f0c1c38d53cd84ca0b049e656cd8fca597aaf5d2450fa5505e01c80370631056e0ad95ea983b30741d483a717254bde1609416a26f1b3c89b52618c2a1b1c11192f6983b30741d58ae699b710ec66d51378cba44dc93054b38d5610ec24886d10d6e21fc433882d105e52cc93856cba946111424086f0a967194ca5956c1a6921652a33d6c128cd5b2697893daad1b145cb469226ad8f0b8c1f5930f13064b9ab62c3ab1681499e933928ca61f1b5498756c384a20b32b60c393071e3072b5fc74d0dbe4c3ab5cc38d2d715af63bd93f4ad7701bc09856b987222c62b5bc37b0d495ad632e86f4ad670f1c1b552278d72145c91356b1a6924fd2b11d62327915abe85b915303824742b56c517092e135ab55c49302f20f1c7b356a989021112b53c43b2c895a960bc9612ad4705cc8b156a183b2458a401c08f10055a7e0d58ff6ac030764b00569d830645ba999c3ef26655a6e2cf929aad331b5c326569789061112ae8c267071e0f1cae8463d807600e431e53578a624d5ab4ac4ab208d5a4e30a86c5092621dab48c6d507f55a3e38887152b695a36a418502ad170994160962aad13557405556878b7e16a46db568582e65a0e0ec81b49e230b5438f8f10ad0311dcac646838d061c241b34f118a5e3c42b3fc17902e62e32b3ec3570e7959ee1c4838505ba0efab3cc403241159de2d493f4abf316a4afc567583b22bbab39c1d924b159beb3791d0ace3064c80c566f86ea471ab36c43b2b5d59ae08e89a2a82b1ccca0a5669aa323e6ab33c6cd10ed3c463998f10accb49a498683930b5249f2b31c04b009a1942b30c1712865597e1e893c88807100c9084299837a164c3428298907b20f4285565d83b205d40d941f583ea08cab2dc033005a12da200c40108324742b2cc02f00661552b0bc1792c2d58de30a9636acaf4d24a1b5655a5c218bab29c74905aa3cd43998efa8807100c8d95651878a09a41b5564f8a964782b26c6ad0c51592e1e193beac93))))) (q (q (q (ReplayFast.packedGroup 6 0x9e477a427ba54a394c780827b1df15e2e577978b075630aabc5d77d2f165e3cbc8c1690db55e3e349868b2f1b4aec0f3578b9e025e26bbe978386ae0efabbed7832efa5382bc3cee31dca106476e4eb799d22c842d88cd89cef3adc73b81c11db95dfe12a8232aefb5e0cbbe94732f0e1c5c18991a305e62c8467483ab2efe3c027a4cf491d395e1ea39977d0e2e5de41df576f8c3230ac6748d8b071e5dbc78f5783af0651ccbc2c15d0db55e0eaa3978302d61ceabc1c6930d161bdc37980ef29153d2e7a58f1d04f2396abc0c6930d161bdabbfc41d1ec95df639c86190c3e096abb9c6532ee61ce2bbdce3b03c22e7a2b6c61b0c3a15b422e4f1b9e36188c79d5779aa6e0c5abbbc6930d161bcabb9c6530d261a2c37997730ca61a2cbbc805d2eed5de6349868b1f3a1bc43018736aeef194cbbac6930d161bc443a80f1135d5dce3298dbd8d261a2c5698ad10de21bcc4d4873910ea03c46de54738e2e186c30f834910b651caa84d5091de95dc6577820b17355dbe721820b18555db67d68fa109563992bb5d37b180a10ec5f7576985a60e6417d57679d46152c7ab57478c361874ba3576583be38da7b1cf631e31103e0f08ef4868f1c5c15482a7068d10362078f011dfa103477c574b8c32187caea57458c16079aba1c2d30e4a099c1058f8312ca0beab9fc4df0189552e081954aacd73da47a984191e0947d630d861d09be02d422584611d210bd617a82f723e956e630c861d1e321cd4abf94fea47b59ac49551dfa3be17e42fb923ca3bf47842f991dea82f1a4434c86f2a7e3505c9f850238daa408aad2c0ed2c3d4d76243935ca7ff4ffcace95b90b6e37da9bec7690ed637fa991c7d50fc1483e394926687070efc1c149478ed6251a54fcabd0ed62a7a4f4c40b241d275e38f8d4e93a70c341b042e585ca1c6a326c66d0cde01ea0c4c64d13d206244eb913f13a615dc4ed935713c144fe369804d008e125c991464d8312275c00d80650cca0ffc8da843e831344fc4fb84df00ca017c32681890a561ae428289e50aee276c3ab859d13c223dcb4d930d10de5d0a0c4c18913ee44fe32689dd8eda27920c4c9dd13f615dc32689e500c2013400b8015008e1adc36886f7258a47dc4ed89e103125a6c0ef930d11ee5554437974502ea2584270916893bb19343b589e48db31b5cb31464d8c9a17f44f089db0b52169c4fb92ff13a5193630285fd0aee44fc4eb85d513ba278429b864d012e1b64b31513f8c0617f489f8605009a005c00a80470aee4df4b9f81bb0312422a9bec1c123b613848ef513f809a011c024915722b2138483c464d8e5e005c00a8047009217640c489e113f622d4361864d0ec209dc463934526f919360e181bf223d155e330864c8a6b05b42c84533823a5d2c45e87b3036e026404e81b31172212445d882d0e3e1abc21d8d4f27e64e1c2ab824708ee0814299853502ae44fa212c65f084956461f495a4a7a303ec9e853db809a56429c7c39b013e4e3c9ce45b38b664f6a9cec39b2739226e249889b1cfa4b72b66c15f2835229e91690ff0a9648ca3bfc8a70efe577ab20d641250d0cce2d583a3023a597214dc3330832074a14ac29b0cfe0a52209c3c724b6124c13481792d56166c20996cd10cd0a5e3638296866b0f6419a52c989265c8c96484ec865f1b1c134832eaec719fc3b0465d8cba18e2bb0d5f511915d7e23d845c865f0a5c20d832eaebb0b4c390933aa5bb1cbc96e575b8e620cba9c5c53127153c863948f20aeb309a49e48ed7248d5d5e45d882d280d5bf69a38232abaf0f1caeb56ed8d561c742d687529ee7184c3a482672dd90f5e0779292852f0f5c7b982231dae0a5aa01c2d328060e6439096fc84b7096c10b5755aaba47daba9c09f1fed50b6248942ca7234e441d75751a15e47040e09148a4c309941609260ae9f4c3492285970b2a19f43818760a85b16bc2cb942d24854b7636292dcae9b14b42cd574b8b8a1abc9b9570d810600a2b4cd70d16920eac6c55503807200dc18b464f862615fc18c44258dae5a64212864ea457099ca8150fda1fa153491557498b6e4fda940c749250157a61e895e8a6331b4498c53ff8b7a56e296ad7490b354a060bc849325aa201c43393ff0e16166a92dc17909264a043dc92f124aa166c385925aae9321ac3e081d4acdf59bc8b749f1816a27c494d574788fe116a925c61324955d162db974383b617ea992c6ab24e216cc99256e18e925b8240ec6990d7202148fb881cae831dc404e8774ae7f427c30290bcae7b038c15396c2ae77027cb93573983b2490ab24c28501aa0a02162c2c52639588e2d985b716b157d64169270a4971ab492555af8d921b2c62554ab87362f4a9acc6d52e294c96a5595aea41706cc2a585faa3ff482c858828f23fd044e3428112a5ab09a4b334efbac5205026c4c95f0b524b326c3c5b1073e4a1a6c0d3492c2d1a06399868090ef14c421d85a70aa911d624885a70a621aac21d87450c265cd443f935710ce2194416882f10ee212493884b509621b0c2aa824708ea035c0a987829af710ecb2493f29ae757d42b14d658e8a0b5477d92d49ab71cbc41d49eb93d621fa6a7c5bf24e23a0c3a9489da87205cc44e4bdf8dd61a925a2d62312bd27c6433883927dd27be35c930e93db1ae45f649eba59213aa44fd6292589) (ReplayFast.packedGroup 6 0x4a2c1b0948b26c62734565895914da5284398854113f10f5e086869304c21a2c37b85290d3a186c09c861f046a0ad415b8f4306be0f5c1fb869d0e2e4bf41c343d78d160efc2ff8756821b186c09c861f04c208d4329861907ae04345558aad1c6e34dc607864d06be337c5218c1e981f1a4c34e868b05963bd415b410d87ae1cd430d81390c3e098411a86930d3a043415a82bd01c64a4c377886c821b19b439a8c0f04c21a74349861b0272187c11a83d70dde0adc07285e52a0a572408645e582be5594acd410d8cda098434e869307ae303c377901b0c3604e430f8235056e039495b8735252653f420786530e2a1c5ca31810d0bca02f49738039006a107c7a44c0f8e6a21b4a35978093d30f34623440f9df217dc7af43d787ae04e41fd43d78c3604e430f8261046a0f5c71d8c911a6e0f2ca7543d7881e0d7c39a813904c2194c30c868b13d20f5c43684890dde303c69e89cf139a346c03d88370a4a34449928d06981f0f2c7a9841f1e090f5e349868b2b4a0f5c37b49e9881e0d7c39a897d18f626044f4886d0cda2fe613089c52f0127a64c0897d0c32325413086530d1649d4244807b106e1494637932518c5103e39a861b0272187c13082350ca60d8403b8e6302d20594207886d29fa1bbca8289fb181e2fe463d89e91905303e39a94fd0ca604e468d8d2713d356e42bc841f13d12fe630d82231c1238841e585791f3527ee7a285f71ded103e66f8e3b1922204c69b427ba80e5b94a4b41398c3e18644d482170d161a4c34d87171f2209ecaa3947326a61ce439d81610ada53dc377840f0c9a2714a6580e901c60b2c281977926a653dc39d856d02c2187c30c89a9042e186c4fd8e4119c637946df976d089638742c38139025a5d94a7149fb8e72194c39d86190c362fe44fd8ce7197232fcbb6844b19a2161c665932523e92fe639c86530e762fbc5fc8c0f0b0e30149928c1e93f73a641058dbd18c5103e34d87170c321a2c01a9503157a25644d1945b041636f4513427b9f22187c30c827b1352085c34587570d261a6c387835706b646c476c86f10e6e21d4078860926c61e4cab282cd258a4d7c4fd96c7134624ac105840e93f70d6c13d868b0d261bc443a8619135203c49b191b106ae0d4415f8759071627ecbba89f92e86268a4fdc9a72e8627ea9afc27b0d161a4c37887570e6e18245558aad2ee93b667c8835729de19b4a7b86ef13520d6c99f87350ca65e4476c533f81d24a8e3c980a69db31a6c34584d704f621b41ab861f0c3226a410b87510ede233c4688e1f104a4a8c76c95b91e1e394cbcb8f08a54739347588eab1d5e035c25584730a213b6676c861925464cfc0cf8e6b0a963dda99fcb9b16ee10ec5ad52a38c323984792819f2ee22c828d8c35b06ae09ec4d4861912b2256c61297750dde19b439a9023138a53dc43680e9183e5dac0988aef1cc23aac0cf8f089f2309ec34586930dee1d5c2ff8f90a04725644ad864c9f2309ec34586930de6194c37b86190eb246c407580ef01ca53841ab83b7204647d4a778f90a3eb307c71b8cdf1d3232428d8c68b0d261bcc33689a903ce53841ab835b0f265594053933f1f222aac556864c9f231a2c34986f329c21cd4329861f0c3226a410b94fd03be3d26adc978f18093a6e7a4819f031a3a6a607c61b18522fbc6078bf908965db26decf2b1caa12ac792427b9f222b4c13d977d0d261a2c6de979501d253ca6decdbd1f235df47c8835729dd3e468d88f9104f65df4bbb80e92b8a587ca1983bc9f235dcc34987170c321a2c30f8f91074a0eac59083192baa1bca8d8c27b006a5df4349869d0e2e1a2c13091b1280656a4a5a8387067e0d5c33691f50dee03ac9af89af074a269a8fac7350cda0d6c13080350d261a6c38a861b01d21bbcae189af2546140c56689810aea29248fa8a82a80746c4bbe826104f61a4c345838b0cda4d7c37b80e92b8a50ccb0f535faefa0d6c1ab827b006a5dcc30c80eb135e4d8c4d38a710e4a1aa46a78f9d0a4628aa8d8d1b126be5df28d8d77d04c209ec01a83510c320d5c1ad866d28060afc07489af26c6269c4ad89fb23625d0aa01d77d04f600d4349869d0d161bdc8d880eb1e9e26bca0182c120362602a34ce5d1efe12ac7c251b187260ea45f143598d52353a13dc27b2efa5dcc30c868b2a920d641ab835b236251a41dc976f07523e4478f866d2f2a4d8c10589a6a8d35dccbbe827b2a920d641ab91b128075df41ab97730d16256c1dc8c2b2f2a51747c851b186a21a4c34591b128060ee4615945d1e9e1bdc20f80ef1e01500e30c80ed05960ee45d68c2518562efc5f183c504d21aa4a2e975d2806397478081a72ee146c606480730e2e1c3c30d83b92ede0ea47c88f1f1cba1cd401882791f123d3c3b680ed01c603c41658f011d0a3e148d08157007e11cc799823b2b1a51a42ac84e1225a3e0213dd77d2ee609ecbc48357236259d24ebc6ad13ad46c634e87170c320efc1c391b12a4a2e6c3608e99164159d6b3a827aaf135e24ad4427baefa1c5c13d83eb13065e2c952977d2ee61a2cbca8f18af2f12ac6d0579586b6522abc5c6930d160b2c8118ef581ca1bda13dd77d0c32187cbc5827b00e2085c1ab83bf2f2a394c780827d1de95e56349868b2b4a5e4e07786f684f7587c13d83bf06164a94bc7ce531df2)) (q (ReplayFast.packedGroup 6 0x1864086861f0436349c78e831f1c0638247b483811c823884bbb4e418c32187c10d810d02721a4c34e8cd11c82391e7a59483056d390630c810d0c3e086c78e8e21855238847404e3b8bf23bf2710c10d027218641fb83752ee23b940ec81c71dfa5e147614e1d821a1ce2704cc9504162eb2701cd27063e30e44d189a7021a04e49a987390e7633443378c0f1d2e01ec66f816b29c23bf437795009bcb1a2c3ab873b083610747a98f0502d6220a693c68b0eae0c7c1a9810d0272269c61c89a316421ce439d8cd103b25d14688c73b29c23bdc165864d064e058475c4ce7833e3952668c61b0c3e30a612a823487031a2c1c08759021a3d941a98139021a30a45908eb703b23e3478081e7199f182c39d4c298e2e3d9430d8313062a4a446144cbf82720fda1c0c3812c0a2c841d08aee99073a5c39d4381821a1c5c18986190c3e0e04031821687031c5c34e831f07020e1c09c861b021a0c4c94886932e3a3164ba58cce87035c7438b81390d3a320c1c08c589907043438b9503062a03f497380890272186c18992910d261a74ba582b698534f4465f431f8272186c30f8289047233441fa8f370446320c18f8f7b071e30a218fc61b0c3e04e4144823919a20fd479b8223021a3da41a98ce7190609a430c8e41064e3b2c18f871707160d9c40387d918520b04356828104025de2671c35304163c72668c61b0c3e04e4144823919a20fec79b4cd199a20a2408681390c36088c1fd8b9f1ed207641938f052f0a3b2a668c289021a04e46688ce307f659ac7a994c7051e3a22671c13905121a7438b83fb0711334630d861f02720a2411c8f2f0c36187c09c82890472043420d8f30997f3b1c1938f329907025c1118c58959717dc7d3462780ee01e41b0410d8c4e53dc313810d24b92a0e7858ef70c863c62524c47108ee3e9a470c61b0c3e5342313c627021a04e434986190d16186c30f86f10de621d412e80f12e9608d4565875711c229240b6860926c63c6ca84977b0c862a0c9ed8aab03c224aa637c55d2b192b2e0868acb0e6d2b3622d8fa09597186c09c861f021a1a2c34986f304ba08d4ba586f101e221d4313861902da55943c9936300ba4b9c78d93db159a190c541cfa10c463ca24e9ce611cd6152c7264627821a04e4349868b0de21bcc078887504ba2a9c3138759061a238475a8f190e6e0974086816d267e39c40cf892d125617aa313c10d0d161a4c379825d0de221d40788fab0c32187c10b8f2d149205b44e9936315a6256c31386251f3a0ea4a628a2b1a9e29c2524c10d0e6d274e086868b0d261bcc378887501e201742f548e1a526183c39b480da9fe3a722adc30d29dd1506a848f1887030fec1c043598e460d621ebd37b01590b0ebb38f5e8443135c2e8410d821a17a439a861b0272187c13082350ca60b0c37783d702721a4c34d87150c32186c0248047009a23844e78abf159a140c2ba8a491506112c7238fad1e7a3a447d88ed108e60884068855b2b9639d4467871d0edd0f5e16186ef0cda043439a861b0272187c130823507ae3d147a08541138a3bdc406816513a6105c799480d8bd2186430e8ea12afe3cec2a5952111f23b8425595c51cad15067a0869b0d1600ec01a945b144e3cec220c4ab1cad0f5e161866d0c3604e430f8261046a1a4c34e86190d16203463783d7181e096c2a082bd159611040b489c506c2522c4e694a1078627e2220c80d18de186430f83d704b6150430d813904c208d4349869d057a2b2c60786531906102c2204c838ca629b46028e051a361934521835f19952b2e02182c30dde04342f487350c3218747548f231f363e5c0178153047611cc5658f0501b655fc02d95192a212b2e39a8f9b058619b41308e03138a5464536454187ae04e42a0861b0c3e098411a8c0f25491506637873504c2194c09c86190d16186c6418069139a2af4565895900ba29b41b087310a824f744fc4c838c3a18640868c6f0e6a0b0c37786112afe0f5c154861f0c3604e41308235181e19341af8e6307ee1a6c38a87170e1e1a2c64184d721c60dd43ac85d099071a7438b95c5070e0efc9bd960a87af31bc161866d0e6a098432981390c3218744be89c52afe0f5c63d4c6f858619b413081390d3a1c5c3458165256e274c165875907f6311c5d68c9707020ea462c83c31ef52036161826102721a7438b8289190601bc0768c6f13a60fec1c0880d1e0a105c7bd4c6f85861cd464180ed0c3604e414486530c321874abf8c6f07af0f5c2204c8385120b0c13082cc98df38241118d1a888356e474e43d788160f5c1fd8f9a87af0feca8c42c38cda04342f487350c3604e430f8261046a1a4c30c868b0c3a1bdcb8a8f430a521104ba383d718de4adc1618cbf19a2088c69e89cd1a36320c6834cd18c321874336810d0d265c5422082610d161bdc294861b0272187c11a87351e865d1c1eb8c6f1c822b2c7048c831b8532fe30c861d0cda043434997150882098434586f70a52186c09c861f046a1cd47a1974707ae31bc64a897d18c631ec641c64d087605a47ab82c5883e3c22161d5291e8a3cbc79d8f3d1d4211bc02281530a9631ec2c282c3058a2172637c1390c3601244e78acd130254141118a831e8a3afc2ae8f3c87af1864336810d0d26098434586f70a521a7480d92b70e6a194c09c861b07ae) (q (ReplayFast.packedGroup 6 0x4fe0af825d0dde21d407887372aca15ac09f450d81b6035c7848449a52e398202acf3b00aa1122114c0d70f01015619f8f95063a1f341148055029e054c7848fa722ea55647d0801d0a1a32fe39a8faa8a1b561c3218e8d0456038491f4229867e3e5418e87cd005e186430f850d1ce632fc7d5822903de39d6a378f248453521c11482251d1a190c14480c509fe3e8265fc50d067e3e540af831d00861f3413095491e4a07bca4382251d1a0a2414680bf1eae003404087931cc2118c65f87808a1b1434739c23b047a311e792974b1ead1436064833f1f2a0c7402187cd0f022b2c7d595490e6a3c947d381ef08e6521c7d280e51d19112618e8f3b00861f343d3802f0e2e1c3c30d8ecf069e051c07a81370ab239c47ab823d1cea303c03980c9188e44b43c08e8d1f420a3c224850c981f303c7398e819d1a07047844e75828e03d409b85590e2e1c3c30d807702da44b47d3820f1f41311e38b870f0c3601cc06480e5225a311c3c04c0f9ce63c2406c81bb0f023bbcae48fa52a9e303a739c1eb0c0a181c7d38fa508e645f2738ce1d1d1a038c15493551dde06ec723d2a51e1138760e08d4faf223c22693c25d0c36187c11a945923420d041538f951d9e07347464d1b8086010479d83411d9d344630f861928dd275e524952d08d603c49ed8fa08ffb3aac18e8bad1e761c5c30d83510ffa5d2c1118f25062e0bdc58e488381da220c19389d6910703b444181e306a228ce0b5873c9107097c441807700d201844e2488386a21a4c34d88830dde011c02695471f4a3a342818a331f41333ea9f8e8c910703b4345873b2916220c3ab4cbf81ae032c7d28e8d008e49d23fec7fd083a3c2464fc1630db5320e0218f252a5e07bc9a64c479f4a303e2338fa08ffb1ff420e8f089597118c524846b0adb15b47d047fdae961ff419397851d9d1ff67558151047e3c940f782f7044a1f2c3fe835493af546c76749cf810247da4c0ceef2ad22b2a20cd12d1f410e0620c8f08863f3a040dd81bd1ce50ad6023804b0579043608683cd063d04e639c873b02ce1932086c2b502720e0462382c9027226046a082b5063e0f04349869d175a0e0462382bd01c627344e7810d0eda320c69b4981863e0f04349869d02720ad45d68381188e0af430c8d3d021a1c5c5ea974b13ae3c74105840b193e3bf418b8b352906058c4c08e5a93af101418f4981813e4b149bd8d06856b0c7c1e0810d02721a4c34e8381188e349c15a438187a20c7e08686930d160e044c094e1063e275c39d97931e4d0c7e09c831f1a8204e418f810d07022604a7086930d161db469b8ccf0ded0e0609c831f0d160e2c3ac83811a81260618f81391302350409c831f13ae34dc70e86ef04be27344e786191a7a043439d866d2ba63ce4a7c8c0f1a0e10ec68d4c0f821a1cec09c831f139a387412f89cf0cda3ce4ae989d71a6e1bbcba587171c422cd40b381e1062e538c64f49d79c3a194c09c8619063e34f45ea86ad26f634c46838d1b2e762cd24c0c10d0e7204e430c831f1a7a1c7435489cd139e043434d868b0c3a194c12f876d1a6e1cec74b8d1b2afe532c6a78d0687030eac59a431f93020e0465f831f13ae303c64b876d1921303e08687390cda097c345805d02722eb46078ad31c7a27140ef8d111df9303e7ce868b02722eb4607810d0e721cecba587172916059c18b83be93af32fc4c08139175a0e041c5831f021a186430e87390e761bbc12f866d0b1e55fc71089d7192a303c9b14e218d361a2ca6584d70f2647da4ebc10d0e72194c4eb8c9718c60d6463d49d7821a1cec2c7873904be194c345805d02722eb46078e9720462b4c53889d714552eb630d861f04a208d24c0c13913023a4471083f7070204e44c08e911c420dd47388e75175a3a82667c60f0e752eb60868bad164233640ba8ee508363b8a5d6c69d0d26043409c86190c3e333c5d68f7919a2096c7234bad821a04e438b86190c3e3ad47b18cd104b63a2418b93d117593ad608681391c3a1cec6688e8902d6161c0a08bac999f04345778c190b6205d47788ccf2f0d3a2620c8139021a1c5c30c861f04b63a2418b4bad975a3cba750c10d03ce5382748c6531c3939d665f8e7119d21a7434989810702043409c861b0c3e39d47488375056a0ae4b35823501c201d40f14e9198562e8408681390d261a7438b86190c36187c0ec8e89062e4a4410b82b700e201d4a4181e31eb13a2618893d11d12520cbc782bb81c20aea744c6930d3a186c30f82b7046a01c403a81e32f0e3a0675c81c71cf139d665f83bd070139c61c08cbf05de0efa720c58f0e7938ee01b861f0c3a022407e80289c431a4c34e82b519a23e7a704c1790b464ef2701c26726753796934854299c7161c0a049818c321a4c345861f1302096c3794981863e338c09c810d0e2e0c5c4c0841b07f63d4a5d6c3271d8126065d6897d130204347a594e102c6039c326977699c72eb430c8c95021a187c10d8ce31871349e6688738997f32fc1c08d27076a043409c87170c32187c39c93530e7619bc12d8cd1062e059caaa9565181e0fd46f24cbf8702349c0868f69076a32fa693c31f021a186430f821b1a4e3c747018e091c4238ec349868b29c21bdca8e81e69c770b241658e1d021a1bbc7b8895912b61934336873b0b1e271471d8c1e9c43) (ReplayFast.packedGroup 6 0x12416282f90ffe1e8404080011d1a00fc3c087c908a23c9417b8287023e3bbc0798005041a11fc73082791eae1ff41aa447f8c3e187401a970c88a307bc1a3c6930c321a2c30f974b04b61bd2000c2f90f4201240048f6d02a2186430f80011e4a00e4aa58eef01ee047c177821a80030be43d083471eae07bc7d28081058a01240048f6d02a200bc17b8287023e3bbc00080052a961e0401a87c91cc209e41064347809200247b681512e963c9417b8287023e3bbc079954b00d2570c1a3813a810300247b680c901ba034406b80db1eae3a347308f091106020479d82a7017d0be60f780b105f111267468f3b0833094415391a085f307bc7d282c500123db40a8802f263a01147d082f908fa11fc39e42f9805e07bc7d282c500123db40a8931d007e3a340228fa10c36187427f845a858b118c23984670ada3e9a107d74b08363d5a0f7c20f03de3c22107c0091eda03bc10788831e762eb4a39815d2b1d083e7ab800908363db2050c07f01aa02820f7c009027f10747b64055844623aa004c0091eae015416240bb8d5652b202ac05501de181c94940098012353c0f78055033e068c73095c11f5100260f780092b8a3982004c05501e2391c0048e8d00aa03c412e82cd0d261a74693813f0579002617c820f00aa1bbc7d581ef00124a5402380bb01123c9412397911e12053c08f80f301ea4b9c76780691c962b2c09d973d05120c746418f3a85f301540f780cb05f1083e02a80f1041e034c723420f80aa07bc004878d041e028403e82f9ab923a32107c2ef29ca3c9402a86ef1f56091c228802f0416083c0a2816d1492196a107c2ef29ca3c9402a80f104ba1bbc1058fab048e114401786190e6e195c784814f0cb6245c4eb41ef80aa00243c68eef083239840c9820f1eae1bbc7d580090f1a3bbc20c8e610326083c0f78f56841f0354107953883df07bc784865300aa05a439b860f258907be77784191cc2064c07b805500124a543c6814f2a760be408f820f1efe0bbc7ab825d01e207ba20cceef08921062228c0431a36238479d444980aa03ac00492952526183c3068fa728ca3ea217cc0f700124a540ca811f05de0be4a728f24883301540758eef01ee002494a8f092a46053c08f82ef29ca3c9417c8f7f058a3d5c12e81ef8dde0b345539433076d015602a8f5703de0b1215cc197035a3bbc22a8e60844b562c7d441ef844a4a940738e6103ce06b40f7422582d201547ab800901621e341128448844f039c9524225841e028403e8e8d01c24a92107c6190c3e09e473a405580aa353a0f7c6011f51015602a8e8d038a3e5409fce71037a3b3cb0e8eee80ab015479d80b1017604fcbc88f09029e3c9411d80e304ba0b3474582891f2a320c44883cf021902ee12e86190c3e085a02ac8e1067a3e54693888a801300bc349869d0f4e0024470825306820cf4693831d1a36468476781ef1f2a3d5c15c8147038607247848eef01c25724aa78fa51f42037410787811f4e092c65f4009805e3cec02180551d9e051c73981ef0f020024058cfa501ae089c730400980123cec02a8ecf028e39cc017804303de1e04064822505120324411848708f612247d38fa11f56157432180b108a25cfc74640099e76015476781471ce600bc02181ef0f02032405d8e61044e00247d2422781ba03447ab89cf1d19002602a81ef1d9e3cec3e68823044a121c23d84891f4e3e847d5855d0c2e190c004844e844b3cec02a8ecf028e39cc01780430f4e07bc3c087170e1e186c1128fa72a0a44b47d0820f06563e547388f5701b2391a112cf3b00aa3b3c0a38e73005e010c3d381ef0f0205b411285590c061642112c16d01ea051c09b832b1f2a39c47ab80d90cae3c220f7c61b0c3a118c09f81ef0e6a3eac23594f11f4107be23187170e1e186c1128fa681773cec02a8ecf028e39cc021802f0e2e1c3c30d81ef017601dc0b681691f4e3c240698781027e08962349505083107be0648781027e03940778e80827f3a847d240bb9e76015476781471ce6010c01780bb181e3d5a05dc0551d9e02ec70e8e8c817704fc05d8f94827f3cec02a8ecf1ce61f34195822503de344479240bb84ba3a2a02ac7971d123e5409f80551eae1794231806d0176057c0248f3b00861f3401786190c3e575479281ef0476089c3268fab0c863e8423e847b1f4e3e940a9850d0f01179605d825d0bc902ee30d861d00e6038c07880e91d1a3e9473080b709be1384566405582be015479d8043005e1a4c34e861b0c3a0afc11e8ccf056e04ec00e8ce31d6a01cc05d80e101ca116c7848fa51f42053ca864eb580aa057c7448f950d3a1a4c15f8ccf056e04ec00e8ce31e7608f4021802f1d6a3c240a78eb70f013ad60af80550d3a1a4c15f8ccf056e04ec00e959899c7032406e80c109ee3e92667cce3019203540678ccf1cc1338e79d823d1d123e540af8055008600bc75a8eb70f02053c0a98f091f4e338c0f54eb788c62b2c7d582610bc93ad6033807100e60afcbc09321058904fe0af80551e76010c0178289027e3d5c11e828f1d1a04ec00e80bf019203840728f091f4a053c3c08ea188e63ee439a8fa69d231a4c3b24e89827e222e2048f56827f057c02a8f3b0086222c017813f1f4a14347448fa702a611cc73987809d1353d439a8fa11f563ee432182410cb1)))) (q (q (ReplayFast.packedGroup 6 0xc7c76e404f806a187c30e811e800b10f406a846109ea07ac23d8081000a3d6c76080d51ebe15740ee8ef9019254d406a80cb1cfe032400084331d460b0c5b58193013a3b8c40d84df25f900160f584f508f60204230843d0196077406480010866186430d86ef0a82001418e8bad25263ae473c8f131e323bdc5418f0b065615747828e1b055254249aa830f1d362dfa002c54108c210f406581dd0192001420c92931cf100162a081eb0dde13d423d808108c20774027805300a20324000857b25263c4c77b8a831e16108c2ae844f0f52209c00287d08af7150423081dd01924a4c75c454183d61bbc27a873c88f71c5423d857483d713d4230843d01aa032c06b81dd0192000438b8f0f1daa3a4c7ae8fb508323d049498f7128e60c9c0f581631d5e5d2c18b854b1e560bdc64d44f589ea10f406b81dd1e1e11842a044f58192118479384f48a8305ac3cd44f5890e10f406a80cb03ba032400084330c32186c73c8ef9008e13d4377841915061ce42f580390a822ac2230c43d08c2180c06b81dd0c0a3c3a230c7150c36187423085750baa4d9c22d4461887a0774230857b0f4a1e9c2be86071d711e9e3038f128f4b0004219869b0d1617fc26d457d8bd2035406581dd009e014c00086190c36181c73c8ef91e161bbc20c84230aba2a0c2278da91c36208421d88570af915ee230843d01ae077400084330d361a2c26b8f0f1daa3eb47da855d0c023ed40008fb7095e151c6ca4461887a032c06b861b0c3a020423084ff1d2510f6727843d1cca1e940ee8e530192181c73480d11c92553c2bd8e5088f711eca8247a5887a399430d861d0f4e02043d284608f4f10f473294f503ba394c30d861d2616116ca8287a589fe39a40688e488af703240e481c71cbe392427a84ff1cd2031406e82a91cb110f62bd80010846393c0ee8e53009e10cc3d28e490f4e39a406e8e590832395c3f487cd0bd218043028e6d13a639ac254855d08791fa67268e4f000210cc38b816902d65d2c72d947313a6395418b82f72a651f360ee879b1ca51e9e0ee8e530c0e079a3d2c1dd1ca6032406880cf1cd2396430381ed0dde05a4519457b9c9e0774729857b0aba39ac30281dd1ca6058c3cdc0c903d515ee00084230f3639a40ee8e5302c6013c06480010f4a39b42bd8fa31cd51e960b1955a8f37077472981630192563a27ac4f50f23186c30e95ac889b108c226460f81a61fa43c8860e8f2f3ac40cf8e6a8caf39a40cf8eae8c2f5d2c6738e9e8c1f0634abb447f88fe0d04a8345e581ee550a129c6930d3a186c30f8253046608d4957833d01e24e0a2decb6b16e6112c5ae456d9de2062c759450d8a1a06440c78f8c81f7012407d450d9de206a477344c988e6142c9b4857c88ff01140218f3c88c72d3c6d585b11b45117613092b688a30bcc47744498ed22e021a0c34111c10ff61ce8752870314bc2aa42c58ed23772143c06103c90946303948e81e73a7478a81ad1ca502c603086da80030004ae9800129ee121439b400180023aaca9b8ecf04a203cc05886071e110946128868b0d36134c7d487570559094607982510c023c22128c0f30bfa4fb47b680011d56105c2ad8f7e841f1c54024804d0ae9047e02393d88163000475581bb03823bbc0588e8c81e703cc0008eab0d160b14784811f041e1d6208fc5cd023e56747d440f380023aac349868b01e63e9c0b38287294e1bc437b848b04be38842e540f39f4a11cc2bb82510ebe047c0008eab0d261a2c30d861f0eca1bdc2f980f310b63cec39d830f28d63c94a978f090476055c06d805b10862234288876f09461d441fe85cf1f510a1e08f869b0d1617347d484d30b8103ee07d92e684a3094414385ca858b058ca4742878bc60004755869b0d1621448da913f04be532c01b868b10224adc09c4251823e1a2c7d487572b3904fe28b85e2826f1a2c2ad8758823f047c7d485cd0d1609441438f090eb204dc0008eab061a04fa143c25115ca00047558163057239840f686190c3e01c407682171eae09e47924251823e3ea412882871e12172c00082c51d550a1e0eb82871cc253e417cc4c92b9d0a1e0008eab031a2602128c0011d5630441438e61013e36bc1628f09034a0942162c69b0d16058c9db81ec850f000475582871e120ae607380a7003a51ea143ca8700023aaca6d8eef031e09467bf80011d56083e2ad813e823f047c10795a2844b16ec2de8db4841f047c9ff41ef8d161d5a09bcae50c322e1c30f8b170436082c792411f8d1616743ab40b1808e38ea040c61b0c3a5d7a004c16301ce07b2000c0091eda02047ab838103ce047c73080e70162000434d868b0c02181c7d484d30571047e058811f0001020605880010102398408fc19f035a0894784408180123db430d861f01d204dc4418f3b04a208d408f947301020574ac78fa4826f02c400095c52a45047e07980091eda5d2c79282f701620544017861b0c3e012c1288235063a51cc08f931d0ffe0d5208fc0e9006a118c731807a81e7010c01f8448816300247b68249048a311a000c1ef00123db40a880011d9e03d409b811f016203ca09bc0091eda0bdc1078f2481e703d40208fa500123db40a8802f0c3618743cd87a10f4a4c742318fb908ce3e8422e8559026e0c741938cd11e7500060f78fa500123db40a8810f005e) (ReplayFast.packedGroup 6 0x1e5435b86ad0c2604f4725874b0e8a00d4006801100765a2c04f87d3205a40ac72c92f9094a188c246902f206a1b8c352837304e51e563b4813d006a00e44bc86cb07a6017447586b91442254c72582c112465a2c04f87d3203a1e5410588150e0d224e2e38a0c9063124404f86b304ca184c929878b131a20c4b534883806e00d44ca891714ba285c08e809f1fa5216e21d809f1209215e2569214902b087c4ce812519262b0c11189c88aaf1b3c2ab47a58d7224ea35ec5a90e3e1abc966887e887b10ec2df843c8ce31ae402e463d8a62499a230c6b70cc21e9439c422f84d60fac117443d875e3a0c927413d827a1da421e88eb00ba1ae42308a210876254c03380350076248c90283a7013e267482083bd05ba540c95281d9202510f609e876b08c21d7c0348067006e00d401c803b2e2210f49bd86bf150a2a7c3ab87590a625ab4391859d0716251c51c81ed12261b24249928d10ca1dec3f68f7313c64f744c9820b023a435c20e8300887b5c4409e876b08c21adc3ab87590b3a0e2c31e8a17142224ec3098723141a14c421e89ab0e5a0f3c93389fd1cf6194c5218989294220544e8443d801e003421e463d8d6e1d64007800d0c7a10f6649843d076d18f635b8757027a1dac3b4863d0ce21af42e5481584ce359235ec6b70eb20e2cb888461027a01a42c387410e76194ca6e94a10d7a23944708945126624d4391872d079e0b54b1c46bd88c204f435e89bb1516243c4ef92712dca5bd235ec461027a205435e891713ce0f3c91548158d6649c4b938873013e49a44788f3511e919c635b87570b3a5c44230813d136e29e44a08a7714ea1cb41e786ab0a62499c4848a31013e39ec32997268c7b1adcb8884610a5e18f44dd89451516184c391890f2ca648144ef93dd132118f609e872b0d6e1d5c2ce971108c2124443f8867105e18f4478893313861acc995463d88c221fc435934110ca1fb4433882f09221adc3ac838b027a00ac1e793150cfe19c499c863d11c2235c23ac72308e918f635b875907161d5c2ce971108c218f49ee8815132a0bf448b481588c204f43a287232656216a31ec8f52656279a230c13d08c218f452e893f0d5a184c40a89b3027a1d1435b87570eb20e2c3b58a5726f6224c501890514a6027c4c08857110526060348035007201ac177820b06a60d8480f4815827a20543b58a56902b18f452e8c93131a24fc105898114ce1adc3ac8757006a00e49bd8a03120a027c3009007076e102c1f5881493031da409e48eb80760ffc55b48e180760ffc4a54893827a1b0c53085fd111b198439b488b824a253a441c98d13b2224c4c683b513b1216e034806700d601b448b890f11da184c21d853110fe169cb9a886510923d54178c2f10aa9215e1338eac907b010498048358c264ba2413c20b2041208e0348067007601ac03696ed07fe4d8a410d0e7202e064c8b6481b8d5e4cc23fec32722b91f361c9970a8c4b4594a20912a827b04f425b44e5a9b2165209ec4e5027a295c0348067120a07640f186df006a003c006803b14a606042d287fd0b9622bc9818765136627641e093bf10125ab43bd9721145904f6034806709ca24140ec81e30dbe00dc01a800f001a1d942eb83f10302293409e89b3026a4482272c6df00d2019c007800d09ca18940f687cd0b560604b0085cb0b9a1afc3ac88af26061d941c5817507824fd4435930d0f6a1f049a0886f103626fc9df89e290371d34034803700da076c41a8edd03a21e6c90585910bb615a495c9169059e13841b489d48ffb00dc01a84e68f9b139431289130b3e14c4457930311e223d4747826711c9189636f806900ce003c00687650bae17641e083ef07e206040f18625121223fc47a88f12c2e1a0409a86878dfa2192312c5ab02ea076401b883522de17f43cd44e58dbe01a4033800f001a243c27287650bae0fbc1f8813d14ea06040f189df137604d40ec817322151396487806900ce00dc54281ed03c213949818a7f0f9a277a272c90f150a07842db806900ce07b401b8035001e00340368591030213942e684e7a1d259c48b744e5906a1b7c0338037006a003401c9711115e4c0c3b285db151626ec4ef85690782030451a861305aa1d241c8817312c20da48ad9169128a4d0431284e509ce099c34347e9a3b2593c87447d18a96405a3e6c1730f3620d23d2c3030eb112de3d284b712b229b491e892b2e222af44d1806900ce00dc01c820b240a289c9bd8aab03da078486b47a9875a05dca8547a594da12dc4ac8c93139a528435b89f90eae16743d28a9a896f29b4568871f0c7a2af44ac805d0d520ea435c8a270b7e10ec3a988bb105a20bc9f98113096e24aa3d3c3b511251e962988f3510121dec2ca817712551e6e8b6854b218d1af64e197111391199e3588e028c7b00ec1ff457d8c264be43e98f828af71c8c97245418d7a18f227ac43b249d11863b48a66889f5994b6e88b327f510f60c094328847012c02386a30d2e0af2195c6b50cce5b620f5d59709c220f20eec02d007e544a08fc3d5078e3162028c73128fd013e3b48b48800b013c002860700a102769ff959d2b4500160278005013a0004219869b0d16134ca27409d809e1804028c1e7009f001406491a9000a077404e804f00a1027600280c92b01020639a94e080a732bc2d48caa80a3)) (q (ReplayFast.packedGroup 6 0x4f41d7859d0ca60e54133820b0fde20b43ec924f05020a1421982bf012a12bc6d080bd0df22144b8185210d2e1494aa640f78d5a382c537813d075e0e5413382d304161c94535976905fe09340a880f7032e04843d0826d100e20b43ec924f2c92564a136c405292d04f61ca826705a6082c39286ad117622e4459882d0fb21fb4934924f05025924142976905fe0db42388249032605442f240bd872a099c10586ad0fde1fb441687d91172493c1408285075e0afc25797191b4101b606780d51f9101ae0af972880d30cfcb94406784da02f4049405da61a49a493e403b801a01ec2f5825f0e7100e600680f124ea17ac39c4037a376424c27091b8806b1ad4332863880574efc9a49610802700340248e6680231c7c2d492cd2bf1003e35c86cf0a42198c378400d84fa324c09e800d07e6224401584b6801b004c3a1827d005604f40348067006e00d401c803b00d601b4931838b001a25f44ac892b0d62099454d85b1001e289c2a093630c261c743a988bb2cce1e52007c27d006e00e4931802b001a24ac0098a9b12b204f44be838b2d161f6445d8822801b09f46498671027a01a4033806b00da003447482c111c9003613e80370072498c034800f0276019c0f1800d027a02fc01a81d9002224bc448805d06ea1ae4890896112c6071cba940118ce209f401b803924c60764033806903c601ac09e8011046200d4160888b1266088c448900921b20dd40c9915c8ce31e942ec806700d2078c09e8e4b001e00343388069001e04ec13e8067006e00e493181e3001a04f405f8e4b00d601b447488f111fe0f2c05a90a7212241ac1ba81bb20f91e960098f8700ce01a40f1813d1c96003c006867183b206044184013802619c451089531246027c09e897905821e940348067006a078c0ec900a90b73fdc41dcfe503823efa3d2c13d1c9519c635c805d8026017231dc72107325bfa1a1c6a309ad09f6009802b027a19c44d1899d12ba18ec13e876d1326175c330898f132217644cc872f0686262a13ec0130ce218ec09e895d1c9624c416083bf04f918ee01586711346004c4ce86530c76265438e805d0d72262449883a90eda264c2eb898f27aa264231dc039007618ea338c013005604f401d83ff0ce22b444bc8ab711221c944a9877f2bbe082c1d089f50fae0fb43f6946d139119c6009802b0f4a29b4338802b00d601a4033806d00760ffc9b1843d12b11e9601d83ff0f4a20ec52e83a50d7a2a2a41dc7a5027a20ec4b3843d125d20ee44883a5107624fc35e894490770e94390877f2bbe082c21e89d90fae0fb43f6946d13651e96009805d0d722244390803b07fe04f43d28963142e0e943bf95df041627443eb83ed0fda51b441d46718ce2289a41dc0130ce226aa40ad49704163792252c1250cc2224419e87388007000caa14013802647f213ec035007247bc81a827d2419004e2528c9300251296009813d076a16cc252429787865d6a0f6c269052d004e1db801300d2019c0f6813d094a392c3a5806b00da20541b983ed06c21b44a7086b70eae1bdc27786a4906300dc01a8f92902b224425247a78e4a4fe22d9c3f3112112960158a6d00562a6c01580350076129451385b30f2b5ab452345b38e8e00ac0098aab2e222af409e897d2d36124c433924b12b11296298802b00262aacb888abd25e610ec298859f0e46219c432882d109249c49c4854e88b316cc968969a802700ac9bd84a50d6e1d5c0098459144e1b2c54d478b84464b72365c5fd10fe1cdc43386532be9116635b8757027a1b442ff8e4b0ded004e35b8757005604f44b38a6d14a61b442eb85d9002617fc3788a4d145a2984329872f06871b3441d40138bb204f40078011002601b436b93470bae14fc22c929f26ea0d0c3284623866e1c6c2bec303154d1296b88802b00d601a4033806d26c6176451f8a5d26f6285c54585a7027a25cc35b85d7294e17fc53c8af113e2112c558428b8e460a2a197c6b70da21bca145c5a7296500ae3ca876b027a00ac145896f26f6258a145c02b07a60cba015c79500565c4409e806900ce01ac036828b12e623a44b39205125d0a2e3ca802b2e220a2c4878a8b14a648144a2428b8d961e5401582ef2e221d141458a5d120a20c449f428b89221b2c3ca86b723fa0e2c251802b0e8a04f401b8011007601ac3938e4b26b608cc252811d0c4610ec2be90ef051643ca311c13d1c9600ac17787952e22252c16088828afb124430986ab10ee21343c544a58d9600ac3ca97110e8a239448b8265058209d6356857c805709d4197802b04ea1e5409e86b7125e4d6c365894f127e25141fac729262900ae13a87952e221d7c09e80351c960cbc0158973122e265416083f4865f04f472587950ed600d401d86b70eae4d6c2ce832f14222a8cb56872914ae2a1431e8a38865f16743ca937b11265bcc5018a1b0a62483c4fe402b8f2a04f4034806700d601b48fe838b00560cbc16088e90ef2259a197c13d1c9600d401c803b23d6216c80e402b84ea00ac19742758f2a04f41e98eff0f4e2572015c13d00560b0413a88d912ce11d44b6432f827a392c3ca875f00d2019c01a806b00da0cbc474895d07eb027ca508c9307ea40aa197c79523fa0e2c09e86b726b601a4033806b00da1294476891d2942324c39488f5065e23c2252c2650d96) (q (ReplayFast.packedGroup 6 0x10ac1d5885488571bfc41585230cca4c64419842b0ed2255a42ac8d513562152415ca01085624e237fc9c50dfe0ea449e46ff8d5e253441788bb10564c3424885ad0ea61bfc2c9438184fe0e041d5890c870309fc1c0890d0b8629421c0c381121921563b48928870309fc1c08a5090671da45354381805a00bc1c081d903710e0638f8033005e1ebc42483810ed229cc2eb8a988c5b1aa44dd82548aa7194c482442b8e3e16a44e49385261109fe215827f0aa64dec01680310c5a1aec49c894911fe250a316d37b005a00bc3ac838b1272238c4a181751125154e49e827f8aa64deca5391fd0b3a0e2c13f94a70b3a4dec01880330c5a282c2988faf142a1c8c356862f25c259623bcc3cf24cd18b68fe838b006218b448687791f5e2a22316c6b3005a00cca5c964484ff00b40188033005e28044818a510d6650bc41987b50fba06e420f827e8aa717f4a53442b836e237421585770b0e299453e872f12a2180c2a98ab5139e1ad44d58a41159e112c96988551196199437894430daa25da2a9ca65006200cc39186ad0c5e4b842a9442b836e274c532842b0baa29f2215c42b119220b40188033139e1b4c55a872327e618b450f8653298910ae29785d9159e1ca43a28615006200cc01789d5138e273c9fe8ab513361c8c4eb86530c5a21cc43d87c3109a0b4c1c089f30b3a10ac5499735143d275e4e791b5156a287c4a89205124127562ec8acf0d861ca4a5849d38e6e06dc52086530cca2ad44e986c5006600c42eb8acf0e520f543b088c9105a18b43918a6493a729f44828a9293a34b04aff49cf8cca3d424cbc3510e7d25360168033092216b425a4553806600bc2bb85870aa614bc53e491b8b5227220dbca8f036e297c2d5891a836f246c0db83a71299236e3d688c4836f236c56089cf14be1c8c55786bb036e025c39393dd132d06de38086ff005a00bc0bb81b720761eaa4e7c02d005e05d40db87af1092297c4e4c5312cb1270e17f8965050926ee74189be91b7270c46d89bb13912736a73825f12e5236e46d86a9139927264e788bb105a26fc55788db1391273e46d8255139b2abc4e4c9ab0ed22b224e2c71f0b5214c4b2c884b105e00b401986af2c89270e1d5891a937f00c4019871d0c5d26ee54785b1123501a60af80688143035411e8c27014117062e082251c49094e0a681532189003600682528273003409c40fb801a03ea4dbc00d26b926ce0068bf88c9b003432649af801a4f6a172c00d05c926ae0069736934700349a1499d801a4a2a4ccc00d264117ae00685ea932b003493a4993801a4f7a4c8c00d2845263e00690ea931b0034876498b801a438a4c4c00d25d526060068f4c92fb00344d74979801a3a5a4b9c00d138925be0068f3885d70034175496d801a4bba014c00d005101ee006807a92a7534c4a9485792da215c90c84ab242d215e257885692db40cc81784a92059259e2558ff492c72b7c575890515c9257662f82c117cd254e9d2895301da03bc0709401128e25741fd83f706fe498c15b91e52d6a4a424aec00d12a603b4077805f2e6e1be40c195d904b6498a4acc6b5042d254e95281e72622078a4a7c06103c5252e54b8a81148a241456349478da25a424a2c0910941095638e9264846f08dc9d982550e7d2506309872505a22282388c7150e225bc249fc8af2df913260a6855d09c2132249dc3b1272124d60bb8d8692671d0c92449318e8e4e2a19dc33b29291ea639287a88c770b4c31d492f85ba4fc2495c3dd2eb1248e1ee925a923b1aacb3641138cee044a13bc72b04ed245e2cf940892271c7c6c4466b8d4219aa487c71102a10ff635883fc844b169411249098b6a588a43bc72310ed24163628d5a91ff1aac6bd48f587225b5a429c39510a5127e355960c889b11942264067893e019a478c6b513d923ae0b281670e7d0a660df829891d31d24af348e58e8e4f8a44bc723112d2386047818091b31ae4b8b48d78d725792460c71f2db919ae348866a912716bcb1d488b8e8e57a2441d4f7256521e639288c090a71c94a8548318e8e599a201c3912d09081e0ba82068803100420148238b864e1a3d2c3c3277d1e86006848b04be3ce23cac311299d09f61d5827c8d2b0e7cb8746718a6e158c9f786639072214a31cc3b52b5117960de90788a8315042d1859f14d1150652a85b5152d14ae36985e28a030134023804920d2138489744e990fe52bc93844b7a36a145c24b86d30c3a186c000957d0866140ca4196ac885746d4428825f0a2e1ae424b922709a603a42198001261e0b3219dc00d0daa4d0c8f243298a0213f4352410782be041c19d972883f7000472f84ab1f2d003e35c8557024a186c1ef8f3f15e2003c0fd842b2981022e84680c5018214ac04586d52b650a46006957484fb0e941d48ad684db191434a84e8849b003439b873b04c24e4a0a8c167060904f61ab82e323ca0c5a090c291051e480a07bd0a9214a0a3485b40039c0a082c39286ad05a6099c1ca8003280e21e4439887d24d21f741b6828503262dda001c39504ce381410586ad0ca6000c3bf8c7b01ee1fbc3ec8281057e1adcb8440f785a6381439280bd86520bea001c39504ce0b4c702820b0e4a1ab45378e0b027a0ebc05e976905fe03dc126815106da201c41687d9249e59241428471035a000a05ec6ad14de) (ReplayFast.packedGroup 6 0x4c343e0886f039e04cc2e58a2711ba1cdc3798739090e14942f54a278b3a19b451385050bf615dc23d84bb0a4a1cec352897d06e60fca513c66f0cda1bdc4b9925122d641ec50bc4e1142d28860ba8afa942f45ac8b485f30ad245b250ac6b70ed631ec368884d142a319450b8a1f8a2e46d442883812609285635b876b18f61b444268c7718e21cbca53859d0d8a112c50f8737142a194c282826d092631ca50fcc7108961cbc2bb8c730a6e4d2cb914a15a94e167450f8a1511024bc4b918c72943f23743b58c7a943705e498692692756491a50bd4a70bb2172a50ac6530cc2234c63b4a1182d203bc14849b7808e26da10ac1f70429283634d86930a05282e00e80be94070384aa984ff2bed16062ae80f50b0128060b5859093fb0f1c99b81792cad21ee21d824e8d1322bc8fe838b15c22f1c1e181d902e65c3c404877b0f7e1a245ff81cf026a2fec2ed8bf12e3e2ff2344c5d726f62ff45f2868910f5255e5888b6515f22c9c393895692c7258c57149f9a0fa457c0e0910e93eb082c7c18ebd27e527ce395926c93db14bc39993d293cf2e449bd8b5693c7433c8b2819f1ffd277e8e89101031646320fec1fd0469276609988b50376070484543dba4ae0f6a4ebd1930bf245b24eac193031a43824e9c4730b092726071807a938f271ca6f8b40938f05cc0bc8b84938b27147ef80db1f9d271606b80d321c926fe2dd817303b64e3a4ddc7291015266e36b865e92ef124c96c495785a201424a8cd5f0bb63552422c723108a584a4a6c2d3102b0e5440a4949a8561d6a1b7c26706dd1a2629b853117f5096e16f825b0e71000e6658c05000635a215ac6910d120ad2118d5510461250e29b84e4927b1ab4997465f8cbe4b8a49cc653132d09ce36995b52eaa5ab4abf8021004e09ca494c9290bee17e491a4929a39e17cc8e641878f2655940c348f18da21bda03cc07900ea164244dc6c90ec250f4790872d1a451ea62c984910b2a05d459b4651855e42343524649823a1ea225ec4bd23ca1722271c2df042d0a6e4988864849f093c612876909c6308a14ac1e722c9093e14d8ba9052a175c1278c1a852b302c14a8c12849f4c0c1278bdc852b0a6c5d4829518361764478429585362ea414a8bcf079a077c49e817926062f7214dcc130c923084144875f0536306c3b68c230d6e4d6a324c295179e1cc41118651181619245fa85d91826306c14a889b179d19263248c128ca3176c2eb8bf5183624e460946458a6e104a127c76d049e308a14ac8b117ba093c611876d183617642eb8c0b052a304a2cdc3570e710a6e61285d9268e2fd42eb83c10926302c29b829b179e04d42cd8ba9016a4b540ba8ae88537175c60585370bb22fd49a388af07da2ea42098bdc852b2fd44788ba9016a1b3429b84930c8a219c432886b0fca20e44aa87c109da111c2258c210dae194410f8929179e0f8c09a873305360a52494c6d70826503c5ee46458c8a2fd2478c59b17e91916b91864515d1166e36f853709261d9498188af07822f745e7817905aa04d4399859b0d0e58d2271d1fd049e2f7457483b51772304c48d8c00849f0f1c1b194a70b3a47f41c5874b1826060c0bc8ae903b2093c9bd8c1b03ce300476e853112525d242728c2510d60b3c27193410e362fd492382632d1d093e6098ae902f20f1c6008bed182614c41279647005630945d488af179d226e18e828918161db461194a70d6e47f4448859d26b63084111889b17ea0fcc478842b17d923c63b5876d184a308c36886b7294e21346108c130b3a23c42ed8bf51273138c57448f187a20a242f48c0b127223c497a872f17ba5034432943f179e25545dc8135283124f609a81cf0f764d149e18c009273302c6098537175205e42ca886b268223d457448f182e22ea460d8c0b1826177c29b86dd0b2a219443593450f82060ca078bcf07c64c6a322c5ab1801138e0ba81db2e3e219c4358839267a1f049a084e309d62ea498188af17ba1e945e744e38a0a141c5f6889111e24c641e08af10ca6074461080b509c613845d48645115e1cc45e7464f8c9e01d412c8305062924a63b58c1b049e4dec5f6424f8b5605dc1c883c92c261dec127491b8b560f5419981752e9e1eaa486c06f06c122861e682d10e8e14dc09a88a10fea5062481ce2711ff1db4719483585a620d247ec4470aad238e1858214890b1214214844291bb1adc36886f08a230534234855d0b05037606e85108cf319f433c96e691ab186438d489389d24e249ab487b892216bc2c9487184ae0c4a42ac65f0e7121363308f3f15e2598c39c8737090e05b401c4833abc2085a415c1772739093e465880906d21c2c12746ff8e160da22afc5570cc2111c39b85770abd10ae3a786d3092e145c8da885104be0b3403980e329960e0428194f72b6a0ddc953424f89ca0dac382976283eb093c0fa4381892e532c07192130a0509fe3a3971a806309fc0188380836f161c7d74031836e10ac419882b0ca61bfca6286d1006120ce41980318ed200c4019892915760eac2d886a90e3a18bc7418254906700c4019802f0bb223f451e83ab0b621aa438e862f2cba1ecc43d482b8ed2124c415883314d6175c52548338e3e16a4298927f139120ae01888d311024bc4438895f2bc6296a37fc6ff142a1aa438e89bf10f6213448d8a008857)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8d445782328c47188c39c4acf835e2aac0cb9162959b0074aac4acbac5e2b6c1d48b4695931734b0449338e3e24ca4c5c7170e2a262a561c31f1ced22b645682930322069c7e64ac1835a06bc7fe47cd8f9a28c6a2f83a71761139e2738ac1037a28c2560d089037641da55ec417082246aa55dd0a9227a071c8bd4a9f8552494253fca8114fe471a4fcc0e9007527669a98590926f0c3439c4625926e18940de81bb20e522d62a684a916991f1602387c48afb1c6c2be873890c327e443081bd037641aa430d091038e44923e2c0e3007511e689e847922f517961da8461153d139e898909d038e45aa149c7c509cd048643089d90bca22d207bc12101ee0a4c9084ab7acf60ef255ac40b083a481a558d10720ae064c8ca4aaf838607148374aab834606a40c890cc860f0c1c0fc45c1825a558400e80a70b8127469cd89d08c97192c1a54aa7a26a073484f4aa3a39a44c40e4916a86871a441a14a9f87e6172416d968c89ab574c547449b89aa008424d93a09507126c0494a8195022a0c823818d230d06c60ce81b11fed2a060c781a915012a6e1d583a717c12a6602091569527062c0cf900094cb29948324a8f8d161a6c26945c18d161a6c26d431b86360c52271c27d15da0e8458f431b89c60c6a149c29323f1089611295a10b812a2e0ca916e951301940308590944f0104513486193b2447a203c40724411f1645690d5031a3f8a338c7c510c219c4b4f90c6950b3fec0cf90ca9507069c0c88ffc950306948024a7fa03206648b74a7daa7a29e678a8f01033a3b72090c12101ed29dea7a8a0c94eb04241ba96e894e729dc5398a751f9e06c48744a7794ee06940d081a91fc529deb1281a3034e3f5a53ac1af2c364062539d00f2c36437a536c47d08bd299e0c9901494cb067c0d18fc894c302340634a5f8dbe0ada52ec17910350ce60228043007e428a0fec33903f9289e0228a2694b70df438d4a57892e140a2afd0c121c2073482f45458abe1512529c1c922c5189684281c1222d1516312854520f607348854a4d80822932528d0ab038641b2527c03f20f1291e3d1885f13a528ce5238a32949b00fc83445eba23a070c8c540b78bd602da4e4c0471391292e06480db008e01ea524c6df1005291e52381bd0376416a523d0c1038e417a2afc5450abe07140e1906694831d942f04a3fa55a56ec1f940db81b628fc06b80d11f8128fe80a80cb2139036e06980db019a3f1251ec217062d23a639988e88ff71fec4354a398d1a1a7c26c4a35882a436a510c14f144128ce82e90c7038242fa518c1c1223528b60fe92910631289e01f90749443054c0a39132942b05240ab90c292db1ae4b9249698d161a6c26b4951a02e06648b648a99152482412191f29153091412491ec80d34a84034481d8ae21c423e2c861034a22a2389d09522c6071c8944689a8be2c341c78ad68ce306540cc8fce8abf44548b281c1210515162a281cb037e072483445458c4a06f40dd907088c30d5c9a843e3a52653a21b4c0e706574a9439d416f82de079a12dd62d0e3505be30094a680a3014435b87570eb20c0ca87405182de01443a482db04b62cbc5738461006a3cd45c88b8f100a2dbc1678723279614c45c2429596ca1fdc57c425b83ce096a139c5a127d1096e23082db05be47f418187391852194c170873b2402529c2ce8309071605bc01a81df00a20a54167825b02f209cc404836884e71dec9fa876b04e62dda12dc749165a2db45728b8717123cd43918807100a4f2c416964d0a8a4364860832721b905be38987170e32001c183927904b5014616e8b3f05b60b7459183e3168e05bc5a08461012e1cc456d86b70eb20c1c01a8b430d5a184c3b58b4906061ce432986d111221d5c2ce88f705be0b8438b82cf0e261d1c1458b3712da1a9459d82630a621c8c33c80510f8a2bd424982a110a22ce2145c6b709464b3a0b7c2dd0abe2d2416e83e3168e2cfc9bd8b3711ee0b8416d88910da2175c35b94a70bfa18042ff814307e61d6459d86f10dee0b24165830906060a2c0b7832b1685157e16e83e3168e4dec59b82db16460b3c3a2872d0d6e1d643ab8b3b06060c1c2ce873b006a2cfc2bb8b430a62225a1f1c2dd009e0b741f1876d16810f8e16e83e30bb22ce21f1c2db05ba2c8c1f18af50dbe175c59e8b3f0e6614dc09a86890ce2157c04b4689909e4bc44af8b3a8ce314dc22589050ac6194c42794c525e24afc59b43e385be0b6c16e83e28bd70a241f943e385122c8c2eb8b3f167a02d439981350ce2111c2259381012d0a5616d829507c60f841ec8b3487c70b6c14a83e307824eba1f1c3dd07b22bca14ac3c105b60b7459183e307ce2bd49d78b4884e7165ca6b94fb091a12442ca852d0ebe0a549bd896903be079c35f8757258e1d2c44886d1274a3b7494e86a506e220744a882731fee17ac34482a1076e457cb678303083609e48cd42959b2a176c6c6427391220f043af8289052a09cc9bd8d8c852b529c2ce94fb29ae0a544b4cdeb1c02176c6e54295a94e16740c1828903be1654296896907f20a524b4d1fd03060a2444883f303ce3b74a4d83b684e71adc3a585db149e36544d58851096e09cc8da495192a235a22f5d4a70b3a47f435b874b12d217a43b58c7b11221b441e08a150bb6319463981df09264e94510859710d6) (ReplayFast.packedGroup 6 0x642bb82df179e15dc00c82df0ed200a400c80670aee0b7c3a783d50bc61b4c22b8e390e521b0c98a8db90d72145c24b856905c356c428142df8716389c71e85fb183e14c42d4871f1bc64c2445c88490a9e10cc1ff8e37087636ec2e6896c827f228c2a24067803200a41c585650ad60ef43a594a70e3616740c182cf00ce22441e082df031204fc54342df912200a42c585890e9605444d5803b05960b82033c5650e360b3c2b4856b0bc6019c5568189150e0f2409fcae914b1019e2c585890f8a52dc4fc869f00ce151200cc13f0032529c3a780378b9600dc95c837104af22442f1413f8032559c1df40378e9e56d489f837713190066014858b027e4b1416f874d25720b3ca53859d0da21adc40181510bb6224454f856b0ad215941e0858b0b120e2c12b82c9059622bc15282a12aca188c03d879309de1cd400c818923ee0bb40288a67065e28bc4da81db02e614043fe8036865f299c0ed8ae902e6258450b8a3684af095c01a874d02a22244170c5e5076d0b7e09f88910052162c2b283c10e9a16241c583b929364ae41f982cf05920b2c03d81890a820b7c5348e0914a90b7e574876d152d04fe1de94a70052162c2c487c50b9604fc2b485e30da6295a109c2c9059601ea014c2130e9a02e4109858b112215942b580290d6e2b4436886b70dee0cbc33789b70e6a05bc16f4029842615ac2b288910da2162c01486f30dee1cd4337949115a226dc16fc8610836107c76940b991220dc495c40298ad2155c2b286d12ae222443a6858b0d1e1a4435c9697077210c4a4d92b907e60c0c17082df20361ce461480290c9a02e415b45b585a62ba21fac3d113d108be34786970ded084e2c585b504264df4a5385cb10a208bc3b58df0845f1adc79f876b14b22dbc6fe8dcb108a05d40ec87290daa564463a4213984216d4109876b179d084e2da876b07aa084c3b48de108ae214471c8db90d860fd2109c2130b6a1dac04e83d50ed214c43bc92671a6a1ca471c822f0aae323c22389f08b6b31c41c58c210b6a240a437c76d1c4d16d62bb85310b6a38f438f85a90bf6378c4288c268bf716a438f8531251a244c43286a9109238dc2a7843307fd16d62bb81df0b6a1db460745b58b6a5a6c986876d10de17ec28285070406371461186b908662b2437b42138716225c109937d0d6e3cfc3b58d631be226ec6fe47058ed237da109c8970b160e2c10986b7294e16746238705150e23fc60d8dd68e0b3cfc29883d50e0a499c63b81792d82218a63bc18918363562382c7050e522ba404b49bb8d8626ea623c76b112d084e3b58bcf0e8a162c2c4838b0aee31dc62385b9042531de3b48d7d1b02218a44bc89718e338043b68c211c15225e44b8c21a94e172c42885e291ff137c2f148978716225c47f8e3d1afe389c227c71f0b520f1c22748ff91fe1db42bb8c0f9bce1b4c4288dc526ae55c472148978716225c71e8d7f1c4e244c1e386771181225e61088ff0a621db4b55826718551de63968778909719947d948458d6e303a25dc4bb0ded0d963b48dfe84271da46dc8d7d1552378436984571c721854361872906ca38d401a86b50cca084c37a851f00f50d96298872308761aac42288970a9e0d9413f884a988f21443b48de0979f1da471245b58b6a2f3a1b3c3c506cd308e7198e430e46308a613cdbb0d5e1d4c45c88490a9e10cc21d83ff1c6d30961ae807a984714c4942969a98431db46c54c1b8da620dc32686f298271aa44894c0fae321bdc292864c8b87170ca1c8255049d10f65778b2116b610f45cd494d8d52093a011c01f00451366356894c860f1994ade864c84af095c1834499a04a0a8a155c4d9093258f2150c2a105561a9234fc58b00711a36346869f09ad2ad620f8ab49817302c84d912f038e45a2605cc0b210e070488c4c0b837a06ec83a483b831620ea574c17915d12856081944883d7119c0f54239a76608e2471c7472d2501a619f8068908b169c422484d8d6e213219dc04b06750bf61d182fc8247051c091414f829e285232ec6b70cb918b612c88e28a6718b42994039890e00e2472c6cd11c909b6362826c83d7035c0f5449d87964982172cbed030506460c8818d1cd9019e50683f907ee019cae3849d05c9047e1e8811e980355740534bfb878e5caa5fcd2ff0b4e2d4a567cacf18ea31e42d18c729533011454c4bf5a20a2fd48c8421384260ee25fac19320a515062a08a59155216a454345b78b4a16ec2db8d9697db1d3c9f54bdd9fce06b48604bcf8b3e38ca5e3cfc1035a417a567cacf0b3e16d46444acf990a16a464740cd819a036485444ada07212b425792229557576c1fd4a8b978e2a2c55590e9031e4352555caab033a431a545cbc7159e06845454bc7978e437c55590fe978f2b3c8e3818b230d2ee65dc818f03523bca5dccf8f03223ba211cd49504720b7c1894bb19f1a063c77848adab8a29ca149c293115a2ec47fb81ad218d2ec60cd81971f9d2eb68328fc90326422a560c19715812ea60b981751ae92d5e07e944895e7478c20f921c952735741c68cbc946b28d454946518ca23c32574c53109c90a5614a8b269077067c41d4abd89220042549cabd21b52a16542818d03163f52533ca6721a22a4c8b54a6794ce2a4c0c68fde94cf299c8724adb9dae5182568c74d0ec61c6c1be8802846b)) (q (ReplayFast.packedGroup 6 0x331e0b48c718d261a2c36d86f69863005c030812a977303a464980ac833b2ee478b8edf033a3c0a0c8c1911de2069c72847998f32048a194c6d10d7213f49cb832897bf08bcb8344fd89fa1b4c27b95b10ded15c62b8939a8dcb1b945ef44bb8e9a1b4425d40c5818a151225dc6b909761a9226ec6990d421a4426e4beda0b231c48cb4bc7800210ccaf795fb151d298635c86d32eaa2142190ca6106460c847f4910d031a448a530cbc7064e409c8d3818d22ed0ca6352832914c12f765f69036978f44ac7f5818d22290cbe1978bc72126071c8934bc7837a06ec836434faa4a394c78081ab1d390d261a78348812302440c040f3a9da03ca529c6e50dd623824ebc431130a07140e68bdd05d910c62188c31178d06fe66381bf14a644a2240c48113ad355600e812e9937326c84a41c3a226070484041bf838606fc8894cc7a38245240dd918088cb11942378fb0958342bc8a481c7230123fe5608fd7033643320acd23108e648ca0aac15902aa23fc8de4951998e25440d2818f2005353eb56849724260b82295c6d10a55349e04e856c9a473a4494e42af855e0ca268dc573141a041a2c1c47326d6160a257c755095e172a410c75900321cea0cfc19f104134463488ec899ef17dca12846908de4752673d32724513396098812f190701bcac04c31834e068c7de4bed98622fb48064c31831e06947fd4bed83324582510c74f2d6d12be4b48bed095d053e0a78a208e7b33947b5464b8c961cf217ad0ff243e0bd46184a81a08e320c8c34a7fa1ee29fc0cd81971fa929fe7fd81ad219526de0008eb31e2a3bc4a908fba836329fc54081b1136d28be8b2819721c128865108a2f029a43020cfc19f1fc20634869419f833e062c8014ce599ca3f440c690c899cb067c0c58ff899c711cc23691d682b3055c0ac4cc7a38a331c8c2458b88e6142c9b485828b13162c2c4807a99a3010401f906e977b09f45de4ccfaa7a3c02663c18d208932fe8219183031a470a3c3c4730f0d326e830818b2101160e239858294630e445184c31914e47fc6184c9381d24e542684c83832643fa486c0711219130e36886b90e9a2a2c33884c3099a5574a9893190dee19bca6582cc98f327542048f9898ef099460dc73118350a1e02f828698e3064c8844c1b8d8e306a623cc07013e368a2ddc5bb0b4a368a426c6cf10990a6e14d929a98772bc467248b78d6a22da610cc21183130a60c59064984f212443b4c258a3a1adc36996f3260a1bc2611c29306ea2612610c09f1b6d09fe30a86c704fd306e11183cb05a20d4c3fc4c0f875609525e7c3cb0d8e4f32568c72b262900ae0bb83c300552b2e2fd873a950f4ff40a894008d0749a41e286832dc12a161e58a8488571adc8fe935b085524c646388c52d9224c21a7d5fd069d2a16b45932327991d6e1db875a89a72a1454344c1815a029c1a684d109821ae404384d2959309ac1664aa78ef622f412a49d18e9e27422b6c56d1e292a8ea958f009543510caf5968a93c717ec1df49d593c62754808818b1fb12a6e35483c50c752a1e86e900d03264582532c41b1ec115f62cd873906ba15f234bd1fb26f11a3e34786970de1295ea6a931694771adc75d4a2f829e28848734969800210cc4b449e987a20f1c1e68c3a937726ec55143e587ca42dc8a981c723190f961f2908b039241e22f5c5eb22da473c0e49132890317dc4f441f783ee5752213c481084d1b9e84686ed0dce56c250bc1c5039645ba509c6612efd27a62f9916a937726ec0df81bb229d26ee8c481c3223525360de81bb20dd17ae9e385ea914f253445342ed85da2a9cb5749b7a01e066c8b149b59d4a35fc1f38cf092db01d4a0d494da1fa151c2a490fa88d711dc235923a82b305340ac434d81d60d34ae7415982b2449a0aac1550292451221ec43d17410d369ca834c920713dc27742118c660844b75445581d6115247fc14b2265239638f871d0e42331a21ec43d16ed225e358894c906b17dc7dd4803abba2c4a3fed13523b615748f047938e9220d234fc3c719ed1a369fe83f689df13bc8ef463d8ed22e52311c3932d8917ee1af8c248bf32b2cb178a9a8bcb0d7c1ae85008acb193439b45418cde0d7439f45018a4a148403d44ef8bde17c42f691dc89bb03f4b7443078cda0c1a170c6d30a2e0b8442844af8d1a137440144579e2e0634737443194ca427a200d101231a064c82543b988020ee48df4407800212bc2548e688117039404543e58396073488f43b98802101cb3c437788d611c491b432fa22241fc0e0916085db0bb40e181c1216d0bb68a981c520f100a601491b301aa4062014c0d901a640ca00cc0190052017c79380b9802e0054023804903022b0a01dc3e50e5218f2014c029003207bc0148589003253dc349869b0d16162c2e5803b108900a600c80010c320e2c01480b91552296455086a90876284c89f8a3b12262a1a05cc09d017200640f38f15110a1da40868891274a15ac16fcef103763b6a05cc5d300321624a7b858b0d361a2c05c803ba99600ea05cc6930d161bcc37b85252915019e3e289b70ded00de7db85f91e2900a600c85cd013a079c0ef8f148033019c3a78019006e529a00cc067003200a415f80b91be229643348bff06ca380444889ab2606176c1e08dfb18ea372c309826511c902e6033874f0172) (q (ReplayFast.packedGroup 6 0x1a2c30f87370dde083c3ac862d044108d604180b9000a1a2c1078759046a03ce0798b6e841f02e42e64055841e0154136c26d1e2617b478a426d8be220d202ac20f0d1601543ac823581060be4002861f0c5a1cdc377840f083e088618f978f15c1015605c85d30946020c17c869d0e2e01541c385f900023c047c48ea71dce39742a5860e80ab02e42e98083041e0014349869d0c36187c39b86ef2f060efca6885e513f6247c80d805511e5083e05c800516de0c7c04180f3800210cc39b86ef01e5020e436808283df0004219869b0d16172c4b494cb2351020e04180b9000a00042198b6f02be0c7c4b495c501e7107c161408390da1cdcbc080b9000a020c0248e6301e6057e00086192da62dba079c00108661a6c34594cb0c99020ebc0825d017200145b7831f0816020c7458ac281731cec0798221017103ce05c8001086617fc07980050d361a2c39b820f1aca1d5c377815f06be136c1df8f430f2206440f78f811f123a9c76388a70b0103ce39d80b901e608860b2820f8a0a0014345861b0e6e194c37782611e86148c4ce891f041e242c48088fb0e5e112c247826c81d71cdc075816518620a420fdc919120e10ec47d40f3817217a434585230bfe1d5c07941ef88ca000205cc0b90e7507ae000843328d23e1472e8e8503d63e0205cc0b90c2104a634e8717025207ec09bc3870bf102e634580b90eb204dc0f741fb800210cc34d868b09ae1864a348f1f16aa2c3c1058adc83df0004219869b0d1608820abcf0102ae3e2209bc13702ca065434580b90eb21cdc3458c3129150656349868b01d21bda0c8c0010c3209f44018b9908762d6209bc1370d1602e43ac8611000210cc34d8220826f15b42f480b9026e1c5c30c861f2f02575418c869d070e0014344413780023c047c48ea72a423b9a086c5471eed03ce15689b681731cec05c8137046902e639d810d06be5e042f486930d1603cc1da80b90306539c10984610eca047c041410d8e6e1cecbc0826101e64decb0583b70172065408685d911224c0c9288190832b5e04079937b2c1602e400287370e7609840f7835b2c5207ec0ca82a908160c7e000843310190aa61e78b2883f70aa40c841efaf0203cc9bd960b01721a4c34580050e6e1ceca7382611392084c0c88b0307a6065600084331f3659a47cb81fb11f23c120c8c70f274a22644c540f38d161cecbc080010866184434d858b0441020e00280011f363aa4a8f8eea800b020c00281e68107020c079819506820654079819101060be4ab4850d14f106560418005003203cc04181670322121c18f40f3832203cc1a78005032a5704345875d013a3e3478a81a11d65066e377873881e7066c0f780050322066c07980eb2352349a0cdc3d71f16020c00280190d26066a1ebc2f903210d06ab48cce8323064411dc6930d161bc20c8c19101061cd4002800108661a6c345823b09ae0d0441080190ba6356c53e4341810606440b3848b063f00142c8423b8106059c24586930d1630c44f14191810600143498191069e3e2c00c819ba74a29020c8c08329ea1cd400287150d1606442b588211756066c2e684d48337020c24586930d162a8a0c8c0050d261a2c37b960b096e177a041c73b03361cec0c896190e760644041855b199d08d618683be8107064400282350106156c04e8bb114f1020e0c88083046b1a2c672830d0eb1064639d81910337066c039805f01de26cc39b419b800a4a4a0c8c19101e62f1c00294a71a4d0646002869303220be41a78f8b274a172c39b873b10ea1d94377852504c2004c428847b0bb90646002800108661a4c38a868b032217343ac83d7095d064639b873b04c2020c0c88f8b2906065400287150d3a1c5c30d861f03365d1c2f185751a4608d4acd8899003a11848fb8a5e83371cdc39d81911f16520c3878d1b158506467c59483000a186c30e957d141a177a041c5cd000b31c404180050bfa357c0c84005800a356c39d8d7b000b1cdc041819b18e217a4349868b0c3618741a780f31f160dd42ff87652f02539c00297470baa55f2002cf8b0e761cdc130800108fe001473196cd0682292c2ac823b1ca63c3c74e8f130956054c2c1423b8cae551430b8797000211b4019958d0b0608ec220400580021c54002814f0aea179c26f8a0d0832143c7298f0f1e163c4c75c84ab063d143e00280010066195c30b846d0a1e3a5441f823b1c3e3d1475f85111e7935ee0cd869d0e2e156c1c34083800210cc349868b010617f42c7858d0c062a3c551d52713c727e437b40838d261a2c041937b2da9020e63880831af617fc34e819b0e2e0e1c39d86930d161bdc2c5c6930d1647dc074801529ce278a041cc711aca020ca98856d8d261a2c1ebd5c50ded0c7e2ae858a83370c7c2fe873b0bfe066c1eb8c3102ca5e04074856487af060c0cd8c71032a15b407483d7077915b618f85ff2f010656551952b1dba065474e431f8306066c638800108661a2c3ab8d7b0c062a3cab582ad0ada3bc4a9b831e9af71a2c3ab86930e6e184439d848904c21bbc07597152a4e0ab495b856c9acb1a4c39b86110dde5c5422a419b98e2060c0c885fd0335333ea9e8ccf1ca6066476e419b9f161cec345855b0eb217e466741918322394c78a819b1db9357e0798d5baad2586439d4c718c0a1cec0b4860718e1) (ReplayFast.packedGroup 6 0x112c4f840c585d6119406880c51aea0f241c88ba903b2060c8b191650d1a0eea062c0010ba2119417580d1088217546ee814d11961efc46287ad03b20f543a78df70ab2128c2f4859d036e055c0628cd7074604740dc81b3012a05c4a198c89016a074c099873b0afe299c23d819e829b0f54790847f1c5d03461758465088217442ce84af0ab2128c2f481750baa060c11a886b0f820f540ba81d9039e07448b6916b029a03442c144af8b3a1744175817508ca11042ea82350ef6232c0ab84af07aa3c8448d847f1c0d12be1ea8f210d7230ea24cd77f0e7d08d6a6b93f51b99055e00081b70d724ff416e939b0e6e1cec4c6853d090a11b4336835f08a2055c11a82132e290bae3b48464818b00043a78499018a27bc1df82eb2731126635c8af125da1cec313844308b6114429e8103820615d2245c1750b2911b616e95f12731119623285d11c1638cc220859d0baa379c94d886b0f6a1f0440b8333040e33a464b93fd0e7635041a883cd08da076421083a7185511fe35c8af088df01746b444658ba211042ce8465075607642ea8ddf1bf2156425185e90d7206dc5788e2d1c62095445d88b9116622f445f933d0fda49a43db87b3102e11bc66c95d7023a0bf46bb81b3037234c40b8809505c650cc1c18c8b078202d40e981330e7653bc87290e708f727140a7858288df4ff439b873b1a62194c1a883cd0fee1084645846d857e4d62232c4410baa16740ba81b708ca4fd43bd88bd0756170a232c1751b9e38141d58aa729ad1146048944909ad110600085d10bce1ae41ef88510da62bc46498d4e88670eecb50440f82ea103a213c1d9083353ec9dc8164881f59dca7d8dee881b24c493b40118d0a0042203c4730b0a2164a3c438180021b4c34886a307010f5e4aa9426870313f4281434f8e6604d42b1844b111a2e720e2c1c522810d1e000874d14b50d06338956b19350c7e44d8f2116c90c5e35a86f4861f1e6c8b342f3ae5a22ea16fc2db06950b0e0ec942c85670f5479042a987f2047c2a2815b13a9041e21d844b23a9031600083fb0e76041c48680c48523076413ec175285909b60ec9164847728cc2a58624846b1a644a3967a844305d4a7d94d70b2e12446c985d51b59083e8b3916b09563fda0fdd6f70f5107be09a910a83d732741118cd483374c0c3604195a4a2064600080e3093105961e69258803f02b4b058071003d057e000857e803f55ac05580ad0566007c34b415787f62ada09cca35026f00040834129a4de208207dca310d1103ce25c842681d71ab440a40b98b8a14ca050c7331141020e28c838080cf19ec33c40558e5e35ca021c0d1099100e61ec88e8806f22b4545400d88d21602002c39d0ccd000601b800d000a000421980390c02181c54780ea807300dc143800c806f00dc00681e70c0a003201bc737001a00dc508873a806f1cec663800d808600e438b8037062a30c40064037801a018400b812d014251c401c800d00860014228400d814200e439c86ef001a122c021868b0eb2001402a80b928e2019c01b816713f204a201bc00108662a3c1798083006e17c474e88b51e1d02e638b974b0625019e02a80a10072010c3458005000210cc34d947100ce532c09c82f30d161d64040cb1f0eda2c62033c08100ab028401c873904be1bbc006848b00861a2c3ac8005000210cc349869b0e2e186c30e85e90b0e163c4bc973300ce5d2c4fc94cb062606440f540398142010c00680050d1605b43ac8055007202e4006860300a902e648a876d124d0286021840d01420032041c0010c32331466d8cb081031a2cadb8043801a0004219869b0e1e1a2c021808101e6059c0418a8f29961bbc49b85c08107020c021868b0eae03cc07d8739126e557c2dc91a3017103ee006808300861a2c3ab87350b7204dc78a408381e60034ab48167010216343e2869d01061a6c04980fb158503ce0408043001a006407984d50dde1ce424385230a6903ce0218081001a0064002868b0eae03cc544815f0e7205b401c815682bf010c079868b0eae020400286ef02af057cb0580371212101c5a640f3808600340798080826f10747ba40f38b1e1a2c3ab974b000a1a4c38b80eb00720efc3788735062d03ae000861903f5020e2c6858f13f20054b134081801a03ac24380830032020429a873881d71a2c34986f5010302040064083801a180cbc04043801a006404181670ab6010c4ec40198b0e0062041c08301e6066c07540f381061ce41a380f301d6010c0f740f3801a010c00c80eb04be020c38b831701e60edc981926b059903ce0068043003203ac0418717062e0edc12f869d0e2e0e247458a770bcd03ae04194e081431cd4bbb4083801a01543048019090e14d202ac00d0e6a08ea021c5fd001b1cec02a816528ea01540b2808310ea003418787370dde0014075855b00861a2c3ac869d0e2e04da021c00100663e2477381571cba3c7c7a78f3308de09e402180a081070154b0c808281730b7c78a4083800a02e4041886d01e61a7438b83870d161d6400084330d361a2c26b8b5328ce51a2079c86d000210cc34d868b0106135c02a830f0172001430c830d16322d4c5c78dbd04162b9a041c055017221b40ca8165000a24542b2405580aa020c05c800504da03cc18f8b6e81e700140794055846a015404195c1000a)))) (q (q (ReplayFast.packedGroup 6 0x16f4a8a8fce85230a443498cb906661eac98682208d2705d40ec961310d61ed4921869285230a446d0469b83b20e44b51402b8b3a07640158d772cfe0f1c9c78c188d2f0b4c08e9516805716740ba81d90d2e14c4b09886b0f6a490c3498be327fa00ac5ea469783b235a46028695878e4e3a1d1c3a3074e2eda349c333177d0b0e43f886b0f6a0ccc0ba82c3177d0a461488c0482af055c6c6468b87263c42344d2ed128919ee2ff80ae8cf32b24261466796be2d745938f11167110ce5c18b77166a2da42198b9e855f05e4943400180020aba2b8c0010ae1195e0008a528ca30004414464f80022ee2316c0010dc912ee00084ba8c3f00046a7461d80022982194c0010651137600084dc8c370004510461980022742260c001098115f6000857c8c2f0004543460f800228ea2f8c0010dcd0b8600082e0869b00041a645dd80025262150c0010541174e0008c0085cb000417245c5800255ba2e1c0012c1d170600086508b7b0004b44458b800229d22c0c0011491096e000825a8aff000451f4069800201a22b6c0010c9d01ae000806a8a6b00044f7408b8002022a299c00125391466000890e82a300040a8450f80025d52286c0012e51140e000945489fb0004987408f8002023a278c0012d7d136e00095b489af00049cd44d5800213c2151c00105451346000956089930004ab1410980020422003c001000d0cde0008336860b000418244c38002530225cc001290912de0009488895f0004a4d434580020d1224cc00109a111ee000940a884f000475d434f80024a9a1a3c00125710a6600088e0852b0004352420780021c6a0abc17529ad053635886af17dd02be2ce85d1015e05345c58b6d0e3e055c2ec85d716c22de41038b3f07260f1c7888b2d115e2bfc36680b50da25c5415f94610fc21ddc1fe8ae4840f175c5bc85d916c208d459686b926322bc432984331711055e3b48b8c829b02bc2ce814d02ae2dd42ec8b672536219443593452682081c5a38179078e4e7c57642078bae2e042ec8b6716ea14c411a834f1665055e0a680af0ba216742ec85d702ae081c14a895f0ef622f42988299115e11fc98c8653068e241459e841315f90d1e04b841316090a6600793190ca617e49848962852b1c7c59c847b072605e445792832ca22be2103cb5d16d62cec1e384930a6e0e4c0bc96ab0cee4a1a0abc5d7040e16742ec85d70336055c14a895f13e2219c3f2933d001e0a645958b7f084e1fda14cc44b25ee2baa14ac0010b3a17642eb819b02ae14c4981874716be2c9c09a86b90da2224498c8af12e2a194c4668b65057e255c14a86c704464e6c4408889068e2074978877d22460a648864157801e055a23dcb3916be1a04593415796ba2dcc3628b5d16d616f405a92c8829b02bc2e88157174211ec5a383c916ea14c42ce86b907be2bc4062814d173911ee3a78b750a622e842ce86b915e203145ce8b670e5211961ea926682af1da40ab40c58baa03120abc0af0b3a055c5a4941105a60b5459093fd1669055e2e880af16ee167423285d516d2257c3bd88bd02ae06dc5908b9b074a0952232c74f01890536394926716cd031600086b90bce031424b95b50da62144170931f1926037c1a140c580021ae42f38d4f0da6324c42840af88ca02bc0c180c51aea2ea40ec839108f5031600080c50ba211940c1874d093222bc9fe83bb0299126606280af08ca060c24c85d70e9a12bc36f8765078212dc677889d179512de00080c50ba21d3405784650bae060c1d584af0dbe1d942ec8499094617a44d593192e2a19bc33685c317723a2c10983bd117222cc06d81450ce2254465f934524d21edc2bf85830d2a2f742978d57083a514a257c3f313d21ceca5f815f0a8a520c4ea4499875635840ec817308f70ef48b14465815e031423285d90bae37747098207260634bc6448f6f0f7a1f9497b8c1688cb031411a85d1018a02bc00085d70bb21d342ce930308f6119468e8c4103b202d435c931915e20ca43e38d2d0896426a232c59d0bb24c0c23d85d708ca1ae4368889113564c6457897150782194c15f849918fa237c70844998e3e10cc7148c870d520eac7b793ad0ea511ee6348d0b07561ae44d5931915e237643298ddb297a0952232cde91b923454220930318e511067b787bd0fca4bdc5fe443393da4b6c46944278ca64c620a6c4c30afe1cea057c0c5029a02ba11ac3ed05d20b8c1f685d7115e50349a38e87069225b411940af8b3a05d42eb80af27fa081c0c18432840f22bca07940d07da0b8c36b95d91d0e57f424c40af800217640ba823510d61f043da85d70e9a17a410393030dbe060c3b283c103b2109c220916b22da07440e784e1015e04cc8b4937f0c4a08ec2a5857f2cba1044197420782ea076422082071902059462244419baa0594ad544279bda059468c4347a8520d1a0a6c0c50ba2053421344338f9a10ca213c175030617e41de96a0829b175c981814d281e0fb4a0682e30dae0ba4743834912da24fa0a6c5d70bb20534213859d283d109e2ce817529ae1dec45e886b0f824c0c44889ab07820eac0ec8255039e31fc09a8c4285d70eac489414da60605d42ce814d0d7226ac98c8af10ca60bac6e98d091b8e1fdc73e93f485d70f440ba94fb10d61dec3e088bd2ce6303c686414d82ea319c2138c3c81a3) (ReplayFast.packedGroup 6 0xf3c1e98c3e84b71abc3548db084031da46fc41b98d7a0ea4449824e82af4c344af96651a85041e09b873a8167263c26b408d811a0a5200fc67b0166041c5b6801f02ae175c5bc852f0b8e2d4435b86d103061d2c2ce889113561cdc39d815f0bfe2e1cb65865328c61bdc2bd84270475041e059867b02ae060c2e3874b0b3a041c6a48d9702e60f1c0ec83910d361a5c65781b90e76057c18741078cf6171c00f81570d6e0a440c182010cf6007c0ab81830b8e1adc14880b304b607642eb8d6b0d6e1b4442685d913561cdc04b87c71aae35c4b65810684b73584100c17303b20bf2059c1570cf6007c2e3859d01660a0433d801f02ae02cc2e3859d07360804298825a873702cc00f8157167626ac3658b42816719ec2e3801f02ae1adc148818307361adc36885c70b3a05d40ec916d1fee02cc1d1839100ba1eacb2e854b22ce26acb6543a38bae351c42685d90e6e025c2a98d42816707640ba85d70b8e1d2c2f4859d1a8a36541c883c70a6e53ecb2184e510d61ee416785ff0bb24d040e8820711ba45ac6c6939f016658b4671941c873719ec2e3801f02ae1adc148818307350bf635b86d10b8e0bf21cdc6b70da2171c0ba81d905fb17fc4d596cb041d0a4636896d485032cdc5a68531050217644578b4b08262c0a140cb37078e05e42eb8b25169e04d4340868729f5096eb5295d110ca21ac4aa87c12682096c2ec88af1606104c56f425b8bae0f1c0bc8ad915c60b54b2581350e6650840b2420196760f1c0bc839a83731cdc39d830304b5055e33d801f0b8e528411a93030bae055c0dc8b0316a22db45728b17165a099416083a113ea306c5c39137171106e635b86d12daa52842ce8201037232bc67f82911b4506e6a50820103b20a040dc8bcb180e0a4617e9447284d0a060ec8bb7193a30cc66682c1013e04d47f38efb201508065fe8d97198634546398de92d16509c3f987d282af19ec00f81570bae08d42e394a10b3a0a442988201161e2c945a78727284e0284b6487f48403167433d85c7003e528411a85d702ae4c0c58182910a620e8c1ed826505820e844fa820113562cc2100c6b30582099460d92b50742219c43287d912aa0a04a13820116fa19745bf43db95b22b8ca1387fb10fd0e8e56b887f10ce17643f292f716210a465a68b1316522dac29b94270ff64ad20abc67b003e171c11a859d0bae52840ba81d902ae0a44a1683a306661ebc3d587ed261a0bf4a7d8cfc8747326420c8cac852305d4148886b2c2653ec5f3429183b205d43da87c106662ebc0b28bb482af07640ba8157285a32ac6ca8cfb29f61feca1341b9823a52841d194510f621ebc3ec87ed2d160bf49818c4082af05d42ec930317e24eec5d2401f8cf6171c0ab801f03722e3459f83e10d6e2b9425a848d109a4ff45c48b2d07b63c820dcc67b02ae007c2e3859d0d6e12d40dc81790522218c1f088092d7a0e6a25ac38b0eb10e6e5a68ae109224f149cf429196b62ddcae88aee83732d2459b8b3b17f621fc3bd88cb052100ae1db91fc803f171c01581b9003e0f840b981830736122e1db869a873707643469164803f0f540ec91fd076e35245ec809f109a4ff404b83f719de1b0c8088a85003e31420dcc59d1aee59fc6db8c1903b21a52015c59d005606e40ba93f510d64d04a1a817527ea1dec46583d505233c8411041b98b8e16740dc4221909a025a0dcc175037235145f2925f073620243bd848b0b2e1c0c33e880a837305d4248859710d61ed49a094352e722f5a015c1750b8e16740158d5317de0e6c13396b310121dec11041578cf6171c2ce94a10372055c148848d95ca2c5c5b68b51109a3ebc5c48b8707aa13d44008f2085230a4429894a1091a2b7458786b70bd221347d789e716aa0f543948f2124ce23245a5882d2e5e39ea246d4a110fe219c3bd882d119621347d7848d096a13d41598b96896b0acc575448d85662c72148cb4d09222b84a508b1323fa21341c58faf16e62dc41ea872504163c8446488c7118a1f643f692f12bbe51b42cb8b032cc22ca20abc67b0372171ca5081570d1e1234657811d0e4e32bc5f483ad109a0a446d98db107aa3c8410588c9118e20b43f6940712720c02246c59d0b8e06e48fe838b109a123408e84b5240a0a4471483d503b23c8446d9450896b2134393811d182a0f5479088c710921fb417e8bcb08f614b47d7887b0aa91236a5086b70e9647f4426838b19aa0f540ec8729176e1acc04f8f21154223244628c33105e1eb427e86d528a212342de87d109691a3e33d81b902ae171c2ce868f0a625284245877b1196213448d82b319691a3e0dc859d0a6252840ba848b10d61ed4347809f23fa0e2cb41468f8a62122c3bd88cb109a246c1598bba82af19ec2e3859d0d1e365c1ea8175109a36743618f2104ee23146ca92f10baa055a347c67b294216743498cc317fa0f540ec86b7109a37d439483ad0d66027c7908aa111922314639882f0f5a13f436a9243091a05c425994330a0a345434788b705a20d4c32988791be51a4e33d859d092205d42cb877b119621ac3da91fd109a0e2c92082b3180506e62e3859d03722d6c5c68b771f5e224c5cd41b9a9421adc3a581b88523273c0db85e6837307641488db71bf2336460c8c21074604740dc87b10f5e1f643f6968b05fa322c69886d52866)) (q (ReplayFast.packedGroup 6 0x2c630083e900c202c4b8a80e70a460c1cb0440b187d219b433780b112e510361f1892687d31d048da85232632179a1f1c76912590f761ee83e301da5e4a1eed2bb0c0e273437843c59cc617121c7c4670956206422643678c0217f433d43658972050a091c3c515b60d9a01cc0391ac609d48fe8123076a3312091c3650246345a1b2c1cf1c0200e44588d6282470bbc0e78e0104ea048c63a8bff05820994168835318360d946fe899b1bf50d961d095df12ca1e9a13ac27517fd0a5e084829884eb2dbc52c81cf1c0226ac6fd8dff075209d445d809d04a909d601c8d63039e380444888b11a2e0f040918c75058209943ec87e52c564f245e78d991b9637f428b847e839f2dbc0e794a706c9073e2e585cd0b3a37c40ba81230072358c0e788c525e2535c2158dca839f048c63a83e91e4221346fe41238246073c01c8d6304d61d3ca5381f58b96136c2f141cf80724c0c6b141239bfe00e46b1876926063802082c20709265d3201cc123039e380433483c70072176c6e58df1092624d45b7403983ea0e3c66280391a2e166ca0093fd0cda523201ccdeb02460e4c0fa81cf1c0210341c78cc5063a04d40828ec5007237c20fac297024607d43308dfd039e38043368d1705aa10343a6838f198a1d2413a83dd0606081c2968bff2796201479a43dd9b9637f439d8019099229b46f58a01026a112c897841d228507d614b81cf1c020e3c66283dd03e9103652c871d135637ea0fac2db0e9a29649fe89a90cc219b41ab8019099249ac03d834b02cf059c0fa85c887bb073c4578e00852f073c700874d02460e3c6628a591356166c39b8dfb1a2e0064309871d1bd615f4296965317fd073e3b48123871e331452c8dff0d6e21343ac8dfd07162ffc09186c3039e0064094873727fa0d441af835d259e345c14b85010c9a31d41659316839f2dbc4f98dea82470e3c6628dff0d6e2dbca53859d0eb20e2c426874b1c0222441e081231a2e0b6c1ab812926a64b3c2ef912d092e0b82091c38f17fe099c16a933910121efc0ec81732a2e073c3b781230f3e233a1c7c2ef06c600ac1c682d30cd229646ff87691c0226ac6fd8613071e22bc63a827506ce09a46e58807106237c21c7cdff0ed2380452c89ab1bf60e341698d1706a60e3c40287ed0f4e2ffa1c7cdff0ed2380444883c1286e05e46f842759c320f1c1c98a591356176c6fd8deb1be21c7434688b304e90aa69348179078e1bfc50d42758ea219a404e875280cf019c20641fb8a5a081a071caab0709036606c80c70bcd03660a48dab018e0364071827503f632b213ac63927ba0ed435d846c83f72d3c0638dad1b2a246c6d140e39a8e031c6d681491b562d3c5f3925f10121deca53859d1b464fdc6ca40d998be031c0a48dab03661adcb7986d301b230945a796d501da038c0c182a881b32f9c0a48dab294232b40d986b71cf6194c0d98e99139e369a063c1b3018e03642ec8d8e818f031c0fd40d9829236ac6d18493018e351c5f380d919fa1d1c62f895d0d9a0994a508cad18360e8413a8da90cbe369a06cc0c71162351a063c1b31b46281c1c7831d115e176462f8d8f018e03621c7c1b31b4633f45a787a510121dec2ec8d8f2c2e36520a4c7691b5a0a746a38751029222bc67e8da305aa118ca08429d8ed236b40d98a090bb24c0c4d58d8f18be368c6d386130d52222c5f341d5803e18420e8c3ff11aa3ebc2149632820b050c0828426836736945a781d51b5a06cc62f81e703a24c0c6a382918306122a0fdd3031a8d07465a786df05de1d941f783f11a8e0e4467e970f10121efc3d9877b02e60f040f08da30b765c84ba4965d0806073c0e88799016d07563b58da4836707540d98daa83ab1db46d241b3851221344488da9036633f41f994a1195a2f9c4ae8c76836722c46a383630292317c3a58a0923fa213435b94a7071636a42ce86c703aa36b40b78891274a19746d281df141226ac6d3889106c62d3c14888f502e62024934877b0f66368c2cb81fb036619d4296870b021e177419b84d3195a0bdc2a141d58e52202c6d141499a8e36ac0a48da718be1aa430987690eda36b46d285d91b1e4a046d141499b5628243b489ab1b59031e1c78be6811b4e5c04680c681b3124c36680b5282609a41ee81791256248c40388091ece03643f288390f7e14e414e970109d6075411e8467029220f213dcb3b04f62dc232fc6cf0cbd09ee589827b15c11a4e37d868b8d162c0457a8aff11220f040bc876d160e529c2ce8afb15ea4fd44359341273e2b52347c6c10b651a3629b8a1a8d174d845848af529760e4c3458afd293e1b4457f93d515ee148ca6286530bb22be423f890516091a2e9b092728d0f2ad43438405081246aa343cab528ed1a063b48c568cfb59fc5a481751aed16f668882b684231d3c1ab82e30b3616f42e485c510aa08421e1c3c30d1519762fe801e8b7b0b8c1ab813d0b8a0d2a2aac76916410b96a1482e482af1af40ab86770d5246746a64553a8ba225c0ab448d85421bda0abc71f0d7a1d4c0ab88b2884f4f44a5f831488330e9464c43db874a0f34a13868b0fea35243bb93d681a30f6c1f08ca9195a30bc0688cb487c30b441d2893287b71ccc3988da8879f2a5476643a392821fd21cdc6130e4a0282187d3150cfe1b0c71f8ac508e90bf69f394268503) (q (ReplayFast.packedGroup 6 0x20b442480bb1c6258dc16781d11c5a10ec17893f2817736dc3578a9d19b21b3c4d18e2d0876208c5c6406d80da1d02058c7691b3d024e1fd8947056d01b6036803b0bae024c6db80bb0ed236d2049c0b10b0e024c081806d0cc200ec15685d502b237046cf8d910e5214c423241598ed2040e01d85d700da06dc6df80bb1b8a1aa46d08b5b0baa0bac6c940bb8162161c049406d8162161c0368093a94e180400f406d817602c433080310cda06dc2eb85870076174403680930c2205641c582ad0ba219b422286610ca60cac0738857030e1dec45e88cb077e4ff420481d5020609543b48e0483ab13a435e8e431c7e39141874191a7fa251a0c3c49110fe165c0ba8b770ed22dd209cc6af11ca1d4a081ce0b1e42381a049c587016219b42948acb077d01b601d85d10b0e175415681b70cda11140588661006215642f48103012604e430882e700da0566076824c80db01b407385f9245a5a54918406d8cda19bc03d8acb254a02a40a2815d10ae01b410e85f91152334491981592b1904e60818093030600ec2e885d5055a0f7c29486ef0c0e030409c8120812700740c1803b0ba206dc33684450162194c2eb858707be024c29486e90dc6181c56585c3036204bc5fd827b0bf2229a049c5870162184404981690e75024e336866f0c9a13e436d80e1045e344404941038076174415681b70cda1114058866f0b0e0f7caf081870c22040c00e81d528f604dc0ae93a30ae2193427c86db2b52086407088571426105417a41038162161caf085d50cda19844c7810303210756058803b0ba2161c0c3861103ae175415680bb036e19b4222866f0cc2175c010845b0aea1cec2968719049a25cc95a899113260384435877b0782254c0b887b511962434ad4833d03aa2ef40da922d095648c20eac43d0d263c848ff8b1d07422baa0c3d5e10b0e1754336866107be1ba4371818700420074138808f08b60e1c1c287190e76566c2ba41878b0e00ec2e885d5016219b4330898f02060644377803b055a17440c341918b0e1754058866d0cde19842eb861105ce25cc0c84103a5da060422d8102832334441c38385234a0b8c1fd89470b79061e058898f0b0e1754336866107be14a430380c1027215d422d92ed024102ee01d81b70cda111433086530bae0f7c06285d5030e1804a538f7d017638cc7168b8d1bf20eac1ac40bb8e0a064405d82c483231da471740bb81761da471540bb8d561ca430a86c9091e194c3919271087621cc05d924510824be479088a50c8e098c1e084e1043e42e4a2593130dd606420c3c0b10b0e075406280b10cda06dc2eb8587007614a437785ff294e1cec222845d030e08046fb41878fd2036e20f95f2818b1674a53803b055902c6336866f0cc2194c0db85d700760f7c02480470036005402f80610baa128406280b10c0e17fc32894a704c6036c18381870b5a16fc52a418782420bb41bf8186860f1d1450289ff143a286450785a925361b2430a86a912ed02c601d81b70ca6161c2eb80c5009201342ba87190a5a175433080b10c22167418389ff143a283c394926707820f9c4c189ac860f161c05886110b3a00ec2eb81b70ca60314024804d0aea14b4330830707820ce495a88670ef620b44658f2114c649c45594339951a2a4452a97611e410c1e0588049008e04fa058c58701621cea06dcab914d22a5c2748a22818b28ac5388a9d09d22afa058c05f254900ee01d80b10a464dec06280af002a017c05340c581620da401d40b180760fa4336858f0b0e023405889f910a2179a058c08d0b0e44fc2f3408d8a460fa4337803b0da25c54074808d060e018433692a2811b1b44b8a803b0d720f74074894e807702c41f486650a4611fc9bd88d90b3a10a4062808d0c02148c057913f1862036c48388f3123e2444480892d00761a4a06dc523008e036c024814f227e128c2f485e711461564213408d8162148c23f83e9018a2334214866511b219b432980310d724dec25183df0bd21b4444885d70bb20234300845f01b60ce405783f30092006c00b80611862228c0a7853f09ae5374206819f14ce1cf42698473047e4dba206c68f11e6247c40988ee818b10a41f4866511b2167405886530a4611fc9bd80c51122175c98185d9078218040c185f9077a02bc618894b0ce2225c333890712262442062c6d52e2a10a41f4866511b2148c9bd84a307be17a40628601015e012402380171862053c06d8657081a067c53385830ab2179a214c3e90cca1142058c42901620fa4332852326f6119c22880ae88cf180405883e90cda199429186b9055510a6214846380c2017c0f1442981620fa433284290e7611462fe88d88853011c058852301b644fc00b801b00920fa433286b926f6128c1ef85e90e6a0d5c281957f08a2053c23185590bae1034213c19f0b06299a058c427227e018400b801501624dec1ef842927fa1cec18284630bae06042068467133e29a454b891b15a5119e233876914e1119e0238049146604743b489a688c7005c00d853f066e113644885e68853109c00d83e90cca0f7cb0385fd0a461ae4b04850f2e29109e1f4937b0a4602c43378307015e03a4b8a866507be1cd42139609090a177423d83b71469109e058865c815f02bc3084307a6f626044bc80ae81630fa4336866f01ce02c44bc897d0e75) (ReplayFast.packedGroup 6 0x108c15a84f0857b26e44b5822314f509ce02f8063159209cc16642af8b5a0aba148c04b00920a42154c8c904ff099413f42a19f3a1dac569429d8daa16f213dc2e3130509ce02580470daa0af209fc463027e09cc8fe8926827f04fc00b8015253209ec15083b7027e0fac14e42a180be0194030806311da011c02488f306c20d4c197429d91ce017c023804900c61a4c16682c110c10a461ab82de84f709cc49383b511ee239c133838b027e0f043a58051294e081c2ce852d122205e4b609246827f011c0248463027d09ce13983e284f301340238049181509ce030805f009a005c00a804700921b6448f82730bae242c0f185d9120206042258c0a84e71db448a4271a5ea1d1c24882652df5098e1c983ab1645096e4cf8393130d093635a884a843b14c420940df81be0e020fdc6010cb907e60bc827326920dba0f5c187076d07460ef81d903d505361b1818303f2079c03381730e96076434d9165029a006439d916d27fa0c0c186846100d6081c863910b007215bc2a4879b22d245bc8b384690a221d542e584bf099a131442e84a30afe0a84273882501ba3e620a6c067029a05cc6048e0d273a20243bd81fb25fe074401c41fb9c1a49ec0d941f986c6019c0f38290829b05340fc80670ab20d8c0b9874b078a05bc0c181fb27fa08741a8817303b20e4434d815905520c2c5e687ab101e456c21082791a2e16ac201421d82b234a20a6c1f900ce15641b181730bc21d2c1e2816f2dbe177c0c1816d03f60d5c1f982190d7e4bfc9da80010b22053428995c68433172ca5341fb8e9603ec1db850322264b1c8b181c1068107e62ac836300ce178439d85df09be5b7c3b1816f0ebe060c3a8874b03f2128c35f92c7027205442e9876f11a22094284851714cd07e6033873b0e9605bc0c189490b9604e40a880ad052505661c881d902e65c3c944816480cf05645a081eb16320b4cb5c8067078e2dec3ad859d16822e144e3894283d7019c3a581eb06ae0b6c9fe859b078a05441a585c90cca47920f5c15915ce019c5a083c716f62cbc09a82d50e663cd44028955268a0cc41a8874b0e7615dc2b0805103f5056603381eb172a056459781f916a62b9c3598b85092207ac5ca8747033612744268b9083f307ac5ca806716f61afc9ee894916325b7c981838b03360fb4573826505822cbc60d942705a22e443f9893d084a2e3a0f5c0670ebe1782033c039170a07e403389c72d6207aa033c219172a00e45c281f912920ed458c8067165e2b9c00c87370ca6178c10e8b011d3206e45c7421d84322e5401c8b8503f225241da8b1900ce2cbc23d853d15ce006439d87370ca6079c48a874b0dc204dc10e82e928662624a22861b0eaa0bb2033c7270a621cb41688066843b09ac3708b1906e20fac1038b2f0c4e14ec521888307fe2e3a10cc5db16c600e45c28531092607e42c9886710d61f949a081eb03364bdc57341eb938e2d041e381ea83f316745fc41eba73e2b9a0eacdaf013e30420e8c59d27e906e68fe86b70cca3ebc31b873900320d6c2c841b7a94e172c0c3c5e3092e14d421541678e9a22441f9835705b6166c9fe866d068a0d1c1a581670b2105661f696de82af1abc55e414d88fa17f4229414996a205e459b4139803249aa081c3470bbd022e27b808a81a313cc9bf40bb8d6e13f2029c223058209943fc40058076001402980bb00aa03440dc8cb881a3015401d85d91162052205dc053000a01b401d81031122176405d80d10d7a32a46098cb281a316a40a483ef027232a4617841913e223f406841498b52154a09cc5310b524ad443587c110ca4d14433882f0752105c5da824f175e2ecca29891c820732e435e83a9177d015635a803500760f7c42581d1135207e2029c00500aa014c05d8891078217642d4871f00da00ec0a483a502ae22c4081891319f21ccc1f041038ce61aa40508d02818f04841ba960281771b447d78603116d0156002806d007601541d280bb139e364c0a6891281770e942d48dbf04aa22cc986840f16b501560028053874a1af2002c71f00da00ec05d88910bb20f0402a8053018e33346b582d3000a301a063c0c7194232ec657839307861abc9eb8c9d116622bc3418c32818f0f041d280c702060f0c4de89ab02b204e467f4159916649a4a4b8bca82070f6c67740c7915e031c9eb88bb116620e4934810313c2355c62889ab091e1b3405a8d7109da0d64223844b0ca6567c04b41038d5e18eca4b8ba6818f283c6a48c611356096c31d40538e3e1d0c2df80530292283c6a4852f13560b4c6d88613018e33fc4578c610efe2fa2063c73305f901563a1806d007622c402a85bf00a60a745078cff0a5e26ac3999427074636c202ac8b111220fbc1e085d90e3e01b401d80550aae109422380c70a5e040c6198cbb193a32bc24786cd016a1ccc09a84ed0cc6158a081c25b074a1d4c45d88b910722554a138cff1882509c685848f0d9a4f82063c0c7199a374463e8e0f074a123c36680b505e6095202ac71f00aa031c7088ccd18fa347435783a50e62088c1e7875280ab14bc0818c3303d632ec66a8c9d0d9a112c09a805482070e9408183d711724f5c12a8a0f135636c2081ccff1a1634b462093d7091e112c36280b505e502ee38f874300da00ec1ef8e152d0e5c4c6db8cd90d5e0e943a988bb1172))))) (q (q (q (ReplayFast.packedGroup 6 0x37e20f0cbfd0092097c6fb41238e0a01260248d61024637e40f0884d00da37d45b68de90d8627cc5fe41e1850e048e3a581e1009235840b78123115e345414886bf26f6160401c8b6d02e605646f480190252120411d83b68523048c4578d150092358414885d71bd205645b6429182de01246b0803903be2db40c185cb02e616dc8b7412398e6048c0f08049076e08064268166824707841c580491ac24dec2ec8d971b922ff424780b50d9a09a43a482c10d664bdc09187e10e1249320f0c29103c22ff4100825f84be345435880491ac2099c1c98749115e17646398dc905821b3405a92f702461f8401d87010e121ddc3ea924d1b2e129c1fe425f8092358413387491e6a201c402895500da00ec6f48d97054237cc30987691bf217646e483352c42087c362825e8543067c100425f824a37d20f0c76d0071029e688825f282d01265b6804929420a82024c0a718e62ff41608df707560a840f087690eda37e401c8049002a365c15687da85430a846fb81e123f90a861508df9055622c468a42ab854237e4661876d007217642eb8dc9055637a210dc21b104d0a8615081e196da07846fc80a718e61da46fb884d17fa37d43b58729007200ec5508d9683c30b1415a80390716029c63980190e76176c5b68bfd06a237240f082c104ca597c1e887de858b0ad401c874f11220dcc2ef84db0b96529c15ec76d1bed0ad65b682b50bae37a215ac8b11a2a17646e480a7088231ca155c0a718e63dbca1389550f75029e05393031bf1029e1558d15286657643b48df70176029c23d42ab87ce1cb41558cc30ed237dc3b58039109a01b46fa8de90d86509c5fb876085570a841da870485431da4148d1fd1bed0a1e01c876b1bf107ee172943281bf136c28b861d01be0d0a0f2d1fd0d6e0d7c967846103de079200ac01503f509ee00a836681670054059401f802a007a13cc0150cb909ce00a8aca84bf0054508425b802a162211dc0150bc908e600a8564842700542fd420f802a14020f7c0150425079600a884483b700544d141b3802a1e820cfc0151355062600a899c82ff0054ac1413f802a2652096c015125d04ae00a8992815f00544c740a9802a2632053c015131101ee00a897c80cb00544b74063802a01ea030d39523a5013600a874d009a148429285170a460b742ef83471595017e3b68b80809b1b4435c86f70de2097c02680ed26060b32026c2dd0e9a017c1a38049011a013202fc015294202bc02f404d809a224202fc0150d721b4437b86f104be1d3428794a111220fbc166807313561734155404d8e9a0dcc26d85de8093005416e86b90da21d340248533132614f414c404985ba4ccc368940f0d7200ec00793b504720122025c61d0c3d01263a681250bbe204489682e0808f17a4a7d8597092206ca021c5150bcd00f61498a7306ea275a00ac05f129e005200dd0d5038e431200bc151062900564518017027e017c00a8047009200f400d80a91456256c04f8a9d02ea216a00dc017007a006c01d8aac803717a400b8f9d003500f63b4801a802f006c3a8813f00c2017c00b81e5114600f413d8291009a27741dd825b2d4500f600b804d00c2017c0f286d90036010c01e804a809b076409f4043802e018409f805f03ca006c3a8889107de010c4ee403d8eda2a944b889c0802f00f400a813f002e060400d875100c2017c0f180a7077a04ac338403d8bb2175c36c827b056a017c09f806103c6005400b8181009209e40ec804b057a0b3c01e817503de26c201ec015027e005c0c08279008e0b3c225817512ea02d483d401b9146018c01e804d0aae006c554806511620a82032c047027e00f400d8aa903c20124143804b0a8a0b141f782a08097012c023804905bd018e01e813f00360a1c00b801513ee05fc021c3bd0d35006e030805f03c6228c09f806100be018c032801b18624a8c149401b8092011c2ff85fd09ce00f409f81d904f2017c00a801b008e01240328c3114d2029c4b0819f09c208ec522913f087d00f609f806100be005c00a801b008e0124032812d03c605fca53803d0b8e30c4054843f008606244ed823b033d010e00d8065087e005402f80a9186201840f185e9027e011c0248279146618940b985ff0bfa20ec533820f22da1e6c83d8043221500f600b812d002a05fc02f806103c6011c0248545078200f40a689e4807b04fc0ed805f00c2078c0238017025a00540bf80490036019401e818913c23ebc0ba844322da30c411d89da807b04fc0ed805f00c2078c00b812d002a05fc13c804d0aae47f4a53804b003601940b9915d007a2a4432191710cca110c8b38c310b9609cc52a403d827e005c096801502fe076c024805f00c2078c0b9910b00964574023907b0a8a0f048fe838b294e167435b804d007a01743d5880f2cba06d4017810f028e025406585cb227e177c2ac8019025215d40cf8faf0e6e0d44242823b19ee08f42104273a27e1e6c00c85de836f1b4414a412da942228c0db8061002e04fc096805f03c60054053827318f106de03086b700c647f41b881b706c204a43a58017003614fc10341b7802e006c23d81b700da14fa0dbc8b1036d073e3b581ce85bf448c84781c722b90ad61f782b484b7096c16f838d13ed0b7e1d2825a859f2a442258a36858b25ec5638223139509ee1f6827a856b) (ReplayFast.packedGroup 6 0x3014024809f1c1605d40ec893a82231c946d08bef0a6216ac08e83ad04160ccc3d788490fda15441808577132d0266089872503f6009c35580991c1616b41d2875311664c340f08b76813307ec013811300922ddc6b4839702ee16bc16986ab14d629bc392846f03b20f1c43987ab2a2e18a431581b5022e044421c8435040a082404c974083f7044c2748b5b06661ec4416940717dd07c6bab83ae822732e40fd85e90d56332c2d3843b092226844d2887f09d24d5cb9a886710ca091c23b882f109212c4b22887701ae054c3c0805b0f92223c0898e9511c61962089c1f1022608320fdccdf1996245c65c41cf8a62099c169885306da201c404882d0ef6493c2a6859880935284a53859d23fa0e2c42681ff00921d2c0e7803b00da009c0fd822103c221ac3bd87b5119608b479083c105020ba417183c5069108865708b7304421a4c35982a883f70e2c0fd823916262dac1108b2907ae231a11cc02703c221ac3bd87b511960acc116cc03013e07640ba81b484430acc5b941cf839e07fe0f6804916ee07640ba8c05285a368401d818683db02dc057c94926061d2c45886d1109a529c0cf88910b964e941b9837100a610ac25d84991506081c2ef928f255207fc05741e9ac521b6a06fc0df0bc507860ba927a83a7125c35c829483a3074c2ec81d083a7074c02281e083a7074c0f0cd51007607466be81d11ae9074e0418d5d033e360c30986ab1aea222c5f041d18e8e067c6c181d11aba124c0e980831ace5a6c433924b17c1074e0e88d5d0bd2177c0cf8d830c2622443688045115e354414f8cf503a6025c39881e12e321bdc336866f0a4a096c1398ca505a2359c2cf829a83c333d416482cb17c2096c39b86530cda290c1398ca483a71984116812525863cfa0e8c5db03a235440f691b483a3176c6b6819f1b064bd4432884903d2359a072c665062d01160cf8045002a039445780450dbe181439b873b02d2537413086070e9a02dc446866d03de08e407083bd0b7a057c51640e5808a03942c686030b1e07bc37c8735146a011405b83bc81cb128c45780450bae02dc3a683650c221cdc39d865303a21cdc2448183055a0edc13980e5024107460af818315162cfc59d84e9168502de0b78279294d011625180451ade00e405b8d7d25ae097a05bcd6f0c461af2022c0450516067c05b85db0eda088205bc76d1ad901160cf80451af222bc6788d6f0736328c05b8d7d0e3a5b149ea40b79ade2f6c5a089c703a250b2022c8af04ee137c0f08ced115e1b7c0f08765050e01143b680491ae901163558613026a1ccc1e08747092214dc97a85a110ce2194435882f268a1bf47aa87c12782158c16c82d70be617dc022965b096612c40e9843500fa1dcc05b42879ae2077c97a886b0f822d0c0ba816483c315e40f09307109e4bc4423887f03d235c213bc5590bbd097e6bc8893007108ee1398077047108866ae8d751afa360c22c8d6680a71adc30780530ded07866778ced26ae33ca041c08318b2047c11095af04760784626937b1892020c62c806d189e2b44628423b81061a0462c4221810608ec627811f18a21784626808318b21da462b937b18922b4436182208477020c62c85d503c31dac629408383c2312c2ed808283db198436e874d0d72125c17088510c3e193c27d4083833e31540f08c4b18a217646298c4f0dba31342bc935718921ae428b8851236a11fc041930483c331440f08c53033e023462a8c49112631320f0cc51189a5a6c43587b50bd2137c448819f18aa116462486b90bbe078479f8557024a19842b492b10e7d07866268c510bd2059c61683330d1505664ef932d145d03ae084963e81631c8cb2a854e814317842f185732e0d014e07285c0804f02c402980a118ba0f440138cab11623514169819f1b3603ac5f2402780a602c40ac80a1004e22c40b34053804e367467d8731014231741e5815900721b1c0f08d450eda367c35b93dd19560b441a9805317c9078605080b106c616ca0acc0b1014231740ac8d450bae36542ec8d8d0c8a048a0acc0b10bae36540138d9d0142317436388b119f6088c1e58be50e0e1f8c96f878b0bb23632058cda101621d2c0508c5d1b42009c6ce86c723fa0e2c0ac8cab076a35145f281e1058207b467d93fd02a20fe425e415982b208ec06c415987a650ec46487d90fca2f9497b95df0ed636346cd89cf007102860138d9d04be36540508d9f024605646d086c3169a0f540ba8277030b1674a53415982b232ac448819f26060f046cd8d4509b22f92050c1591956061467d872104be36540138d9d0c2a02820c2c8af0fcd05660ac8185260636820c2c159294202c20acc12304be36546a281591b421da41e48d9f23fa529c5a6838b0b3a06120acc25f1b2a22bc5a6815919f5097e03680390432097a11dc06d039d02860508122804f198442681250aae367cabc83ff1b36184c38e823b1b422244143806d0bb2048c6ca8d8d09260a44655859b111a180cab686f9004e4b0a148c89107820a446a288b1014233ea148c17905a60e64a6c937680f3155c330888d0e7215a403c926b06be26ba143c039109a097e3b68d9e8477213405841e1816221346ce83c90476231492a81e084771ca43b596e30072273c6c641e1969a0f24091882b17c9048e091803900920af2091c1e10246)) (q (ReplayFast.packedGroup 6 0x3840348401254a29fcaca8e8b00b501a6149806902d2101453f4069a9020a4a02dc41b099d00fe04a810f00b62eb4065803e80b7043c04a81930526038418e959503c64a940ae8a7f223e0c9c191917908020ac4118403f821e025414980dd007e18145f6403f821e02540c9831d01ba17a45d6807d007e0a4c06b810500d2447c3038ab101aa016c2674069821e025414995951e8e054c0c9802f02ba01a409d89990db629fc0128ab1099e0924b4080a30f0e46643c6854b112a10fc31a84a3014a45ca082c3cd080103760f3829281af156418e8135289a447a06ac10f012a2eb401f80d70526064c01780ed0db64a940f3814502ba05ac53f85e9223e0f945f6847301ba563409a80d481bb08fc8bc82a52d85035601f802f03ba4dc43ff811d06a9016e04a810f03262eb409983e508e6035c02d917901aa037419e841b14fd03760c9805b22f2025408782bf052606ac54081e70bd2035c28280f5028e00bc06186f9213220f45fa85592359035604a810f03260a4c0d58a8103ce17a40a3802f00820c7409a958d01870a4c124824314fe131c8b9405b812a043c0658293028e106c53f828f047a00bc02081e7254a17a4077860515622fb4239805b058e210c04f80dc817b135406140b18daa0a8c37940a382a600bc23982288137181c0454099a1f2068c0d791c0811b0914082919e8013079c0044067828e00bc020846918dd0026004826d00910026024800903ce27549e880a3037e02c4033855b236d019e03381e7009200244ea93d10a8a02c480880d500b2028c0df80bd005a44ac020809902e60d440a5809b233e09143c2883f0d0e15142f889bb011a494426f84ff0cd6142c1c4809f17b5023645582a70119035606a80d7235e17c48e6409ba256052c808802d0a8a01244ea831128ae17ac082810701361e541908bcc820f0164020958d0ab21574098812f239601dc0129552820b08fc3ca91a6817b01244ea80670612140a058c1bb031a3faa051c199031e404204cc1e7009200244ea806700de0c12046c32119e100260f394830012151404681411906050a004d3d100121512033c74f00cd023604681e70a8a15ac04c8f07020d02660248099031606f4831409983ce15142b58eed020d023602983d507a20f1c1e68c911afe50cc69b4067938e3bb2029c0670bb6014c04e81e705121d3402485cd011a05d46eb80b503b2427caa0832903aa4062046c0530b9a027404c81e711220f04024808d03b20eacb37408d80a6023204cc5cd0306271c02481e72da1014e44883c10da2019c144874d009205bc8fe86b700a64e94094813708c2057c01c80af146604740a68ca2811b389403380490bb602749dd8de080cf079c02481d9011a019c3a8809d0b9a4c0c4e3969c811b019c02485db190a31ac0ba85b129ae1dec45e80490756067c12a8c8c80cf019c64791fd0d6e224409483c108c20534057808280cf1b7c0339303275e01fe4a480190e6e1cec4a4866d03ca0eda033c0491c4a05d40f3889107de0fc40c18d7d1a6a1a6c3d283bb003220243bd874d0bb61cec6f0830302090126024807f168101260338c1d15ce2e1402483c704ce230413a407f80fe1a4c981808c80ff023404c8b4107a201243a180671162067c5978b8f00fe184c354871d014601345a98ae7183a09949f28b630bb62e149ea8b7a81472e1404c8b4111622cbc58c819f171e01241d286a900ce0e6c5bd85db16c6244c13a4099809218f41b1828900ce22440cf83f3171e026458c877f15cd02663a682db27fa0d5c1de8016811b2e543b4804880ff087c11181251721017e5cd935716ed017600f86108093019c5c940039736000c5c64047808e2e0402e8b83167a0e4c0248b7b033e02345be8b7901b21c7452e404980be011e59e805d170602dc5bd874d0d6e2134a5391fd0b3a0e2c03f869304d201245af8b79266a05e4404877b0096011a03fd4a70b3a01745c191fd0e9a2cf44578b2b15c60edc1338051040e14b47478b7880bb11243b580b716f5012635b8ae3096a0b044958b788017183400f40038c42002c024805d000616ac0ba8183007601fc3a580de80ff5a642e6973080bb000c005803b172a167c0248b4916420e3402e88b3005609545d0405d80922d24590838d0006002c01d8b950b3e0172024c00b0076002c31080490b9a235c2f14049830e002a001c6210006332c00580491c162ddc60286a90b624dcc0ba81f11166194c98694d7236a373a005c09902261c9431086130e8e04440018531022e28a45128bef1aa61ab410582d3072a099c32480b1017a3e0cb2482850496045403f80a302361e3c17f88530f9e1fbc3f5817b105a49a43e1862f292e10dc0058789065a0a340da40bd872a0b4c10586530e4a1f5c3f680bc822b1924133839505a6082c35685310e4a1e143ba878f0f96046408a8177050a1f5c3e9881f0fda1e4c93482fb06da525c0be83250efe06d431781f3086e1dc20dac641045505de324807f01450466133839505a6082c356872510a6270c0be80a2816314c423b84710caa02c46e185a9109a371203fc39500fe12540e741178c420444001811302320444310800305862bba088c1130e4a04445bb8b5b15de082c27a849f10fa05c43ee87f10742577ca3686c128662cd2088c0990ca6044c08885af0586) (q (ReplayFast.packedGroup 6 0x14ac2ab9291056e0fec2ed8737128a194203dc74f060901de09f873680c7062403b80630a36177a03bc51f0bbd01c616e874f090e037418a831902da096403181890a3e040a034c25d10e1019e35a86d50cca03c4ab881190de100be0b4802e80af1d3442680ae801b004c39f400182d601dc03481c7000200347e3807120a9003603b958b00d2071c000816300ce01ec7e28fdf032e51942a485ed0f46003442f905100ae1564501407b80e23ef42a486070bda00e2038c60709ee022c3a685e280cf3f24737809b20ad00060b581690e7e141403481c72b16000403d80b100ce01dc24d84cb23a628e40b180711f7902c603b849b0996474c51c816b00e23f1a03dc0770936132c8e98a391f9201c60e982e680cf01a40a285ef0a92065c203400180d203e40e3958b02e205740b1816b00de01dc03380011fc5019e03481c9038e05ac03380bd1f8d019e033806902ba058c01385490a8e3f6cabc962d1fba15745d580d880cf05c4ac58069038e01ec07c815d02c605ac037807700e2000682c806702363f2473785f30f3a00048274071ab1601ec0b58145095201c405840bda09205ac0b4903d00ea3a2c20d9030816317bc82694650a92291a038c07700e101ee0b180771fc612a47ed8071888a4db406a4001888a10fc3188021017e00041734069ab1605740b1816b028a3f2c7f98ff528ca15243d1885f0bda04342c289d300ae3fb42348ff10ab203447f7406782e2019c0e380fe80cf3fd40cb8fca808300bc019c1e70063181439d402f8db6078c07781e700261cd437c40298e9a06da00fc73b0027004c06283df00da007c28e85d9254a01cc03880ed01c21be45ef86612afa005409b912d085a4bb40fe829d07ca0cdc1fd401f802a004c0b48133018a0f7c01d806d0bd2007c038852901da039c07086f9026e1984018802903fa081ca14802f067a0f92017c21f0df219843e38653294e53749488237145a295c1de83c107de00bc219831f11924cf44618769173900be55884cf17da03fc5fa82532132090c06181c7227100a607682030df252a433087c701c2039c1ef829d005e00a402080330899010655880ff17ea22542708c6518b610ec6364029826e038407380ed019203dc01984cf005201a48bc402f826e038407680c90d2603dc017803392a650a419b890c805f2aec014913b214a071c8bc4029847a0a3c85e90bb20ca019c83c401fa54a004e1ef805d00521ba4371829700ba14a4014803b015a149c00f81330cca5aa433780130cc2147403687c7294e084c0628293077e138c87f9233229648bc453800c805300a412e802f00ba14a401d83df0a3a060c3448678805f01742948527003e00a412e8013005e0314090402f80ba1bb428e83df032900a602e85290a4e01ec00f813300da00ccae494bf018a0094a0b9705005e01741ef803b0bd2053c02080cd23c246cc8f19135049603d43ce91d90222051c35a8029016202f2066c0c5083e11e2020d0e9083e43d2019c13300ba14a4293807b003e00bc0668040805f031401d802f006600c488195790aad033602e85290a4e01ec03694be8083007c0628af3003e0314020824b048e09048f6833b23f10106062801f0082053c02e803b00da17a406780cd028e036cae6863f0f0611dc23892388083010452740db803e03340a785e915320ddc0a580db26e1052e20f921a828f55e40888a990c4211ac32d40cf829e478452691b3213e11dc067958d26e21ff4abc87e882670f7c0af411ba096072480241198a4e1bbc72081ee81e703cc2a3811881e7453485981c1239103c601a825907fe0f7cab888b701e2149c07984c30426085208cd0b522a102ee7e18feb0382404202fcb8d00be2d6a057c04b0bbd02060058b0d015e2c841e48769028e2c7a005c00b01762c7c9bd80808177002c0578b2100760462005c00b162a01b4040400b962e14dc2ac800b02361a4c58880af164204cc58f80bb294e10bc2ce877908f62c2a08dc0af1642046c0578b2107a6051e0578b2100162c443648b170ed601249bd806d161e2c4c5688b14801702040a3800b162e1b4c0998b1f0d6e171c3788b13161e194c27489cf1635051e09994a7163d04ee3b58048826702bc2aa404b8d72012a057c0af1622176404040af962602bc58f84df02661d7c00285de815f1adc05780150ead04ce2eb808082631db40244081815e020208ed1fd294e07ac2e540af809202bc3b58b20815f47f405783b682371da458f41198ece012208bd1cf225615748e54115959a1842089c15127f900264da80088223528cb5486f8820f4ff40a884bc81831abc24882ae814b0294060410587b207e204cc09919cd04066118a7281ff00945d640dd8a32186206bc0150b99002e304800a81ab128c15640b9876202e2069c31b0cca1ce2060cb2316660e7456c40a5814a0e7ca5540a597820ecc67a40a3a72a130203ec8ff1501016e0129187039642c2012d48300b60aec03e805b03620094186917f083a45ba012c05b1aaa016c097807d00b63bcc012810101fe028c8c784d111aa569a051c07d2b1246548b780a3232e17d402d900501a654dc88f80a52d760302052c4df09fe46442ae838e8147515c02d407d80b601f40d8855b0e7601f422b815100b5025600c873a80fb0aec02d4069a052064c878405b8526) (ReplayFast.packedGroup 6 0x19e06b85d70eda352a000cb8d0002019a03ac06d00ea0172052c025034a0a4a000c0011831019e078886f03b209e401d80c518424064af794832b9e02ac08a8120800303c443781d701e20ea4036803b018a36dca278c21024602949849047117622f40b987d90f665a2ca2892431916043c0b8800100ce50cc07f86db04a20444a2681c722b2259c8aa40cd90ae106c06641a5aa6e04820d1c3f70a6a0fea001c00309c5068600181d08333000c5de419780062b3a0cac0031525064e0018ab68323000c2fc418f800616e20c6c0030449062e0018382813b000c04e4189800658c20c3c0032b550616001959c82fb000c442417b800624820bbc0031c6905ce00183bc82df000c69f416b800634ba0b4c0031a49059e0018c8882cb000c61b4161800632f20a9c0031c49053e0018b8a829b000c576414b80062cca0a4c0031701051e0018b46828b000c5ba413f80062d9a099c00316b104b600189248257000c2e64129800634d2093c00319b904760018ba08237000c62241198006343a086c0031a8104260018d7c8207000c70b41018006378207cc003191d03de0018c9681eb000c6c540f1800638ca077c003077d03b60018cd681d7000c68240db800632da06bc0031aa103560018c16818f000c60640c3800638aa060c00319c102f60018b98816f000c68c40b180063322054c0031b99029600185d0812f000c2e7409580060eea042ca8b01d629ca041c00301ad008ea6680228103344404291f680ff031c176404ba13e01fc0c1804b05da031c0d081a520ca2d5c7e4404baa6e012a03fd09f0242422ca9b8c2880e70094090406b878204040849448809728542184045809601140628bcc8097000c0258bd50ed22f4a025cad90006012c5d18bcb02ea01145e685d904f6175c5e280a9179202d4366908b25925764223844b27022f42025d303000602945e08045179a2f4c01d8bcb178603b4060404580061db45e9402b8d721b4c50f4009867e01aa001c02b23fa0ed405b8003112202c403f4003805602dc2f1804500de01cc00191fd076a060c05b81e70d6e1d2c36988370a3e07bc28788b707f2047c08389d5001205444944045909a47f4a5386b7016e1d2c07788110426025402585ca805702dc8fe83b703da047200cc8af01a9000e05b804900321dac04186bf27ba020401580028033020c05b86bf0eb20124022874b076e011c00c812927fa01ac04b8183016e079c06d8256812f02dc03f83f6810702dc10c4057a5ea219c359809704fe020a028d4a523e101162ac8045078202dcab94045808a224407a404581e201145c687630e961adc8fe858b016e012402880f7167d011606180f501f202dc2ac80bd02f2011402b8148817b03e405b83f3017a47f207cc17101ef50fc0f640c3830a14dc2ca886b268203dc0618aef273e2d22061c5370b2a21ac3e080b7009202bc0b28051016e01240618b2281ef03d435b93dd03d903d605b85590bc103c605b813a8007000c05b81b9049903be05b85e281db0f1c4f483cd008a33aa070c3cd07aa1a7a06fc1610b89036e2f585450be613dc4dd40d5894a059a015c2ef00560bbc0f6408f811e449c84981cd236d03461d383a10101033e36a848c819b12b481f92248193194c2fe800c806700bc01940af83b2077c02440518bd2077c1b183c70e96529c057805107f21b540ed80df0b9501461b183c703be02bc2f4805102f2030c03fd4a700fe172a061d4a723fa1adc2f481e7030626a42e58057003204a4240835b041d01468fe83630bd2014405ec3b7016322bc100405186c60f1c0ef80af0bd20fdc0cf805101620b545e589bf19fe01fe03f805681630d8c1e381df015e0fdc8fe838b033e529c02881730b3a17a49d488090f661efc201807f00ae02c40b28bcb137e33fa03fd2ad00fd02c602b8c4680a30d8c8fe83b7109a1d243a58b2d17122e1c572805105aa3cd430a8731040e4d04296870d0e46048a057c5e903ce060c8b288910ed619f2054d3290049026e16a83cd0a6e05e4a0287b902c9020e0228082811f29440e081c480f705d42d8916e80d3159c2ee4063811e34f40318b3100f601a4690408f966201ec69085d700d1022e045876d1a65022e03d806d1a4101ee0458d3b0eda01ea045c07b0d6e17a42ac92cf0ed6015c69e407b9a6601ec05b8d3a80f7018c69e803b1122176468183c11a1a34ac95f88670fca01c4679930318864bdc127407187260302034cd3300d21dac69e40698bb63434695849302ea16942cb941f10d6310c9a093af26060f04679882b049d018e03680c5007634846818d2b0a6e4ad43bd88cb0ed234ec42682b31a71005e03180691a220b741c380170e9e0424038401780c601a468891e70322018c16e86f90e9e1cd400b406980d20b74031874f00f60e1c34c88b703ee057c189407b9ab601a603d86d105ba01a403188b710660c6203dc2dd0632018c03d808b070d01ee16e831900c601ec8f3808b8d3222dc0fb407b80f64ff41fd82cb047501ee03d82dd0e9e0d1a03dc2dd0e9e01dea14820680eb178428e85e680e35be416e874f030257842b68959011d018e031835f274e049c16e831300ea1d3c47586e90dc6199410b829928f9018e038854100e20b743a7820f0312018c054812b025a081c29d807700f60c64a00834f2b92)))) (q (q (ReplayFast.packedGroup 6 0x5dcb6d8e22801f137c448800f0bb6011400f8169030e03ac0b5801325ea04940158867054a1f6408d968b0295007e0cf80630bb6003c2ec801e8027176c007889109be05a40c380eb02d605bc009805701ae0fbc08d402b8cc2155c27986f8803f002c38e876d1a02347c9ea8d28801f176c2ec800f00a600aa009c04b002617642ed889106c60fcc029804b003e067c031817911220f0438e8071103601942d18d0080e30d8c131404b8bb2176c448836307e6014c06c807102d2040c08280c6803f0d8c44883f302f217642ed84df0782004c0c3805301d64bd44359341273e0112009c53702f222441e082d5280a1fd44279415293a4f02002c74d000a08d400a801300fe007c113804a80ff00143a68235002a12dc009404b806a060c0b9819100f9007e04a82db02e60c52009c095006a4ff40a88173010900162eb874d018a005400f8005030600d41b28072800b4c0c00a803b0bb203142eb88910e9a004c04f800509ae005c39c842f06e618b45324013818a004c39a946302da180c37c8a9f110e012c03f409fa37e03048569329013e45fc0dd9146818306f40e0917f23d2451a05dd46b014d02363b680b680b301b4a26402d8a8a275caaf808f02aa0bb405d80c1005a069c279937f212e016452691cf011a03cc06593708183023c0aa8a2705da02ec01689d7034e023484b8059239e045c065958c817f5d4405acaaf016902560c18094817306a40d7855e816b530c8944095812a020c01980fb006a06c454591a3290601ea058c15d008102be11794c8804f178c03685e6800b175c3af803b033e02bc058800511ca009c00593d519820d4c68940b1815e17a40cf80c500760d440588353016e061c03180eb25365cd443282f7184d02c606080db01624d5c97d84e8815f1d7c091800501da0d4c0b540ab87da0b8c0c5409f8282050c0378a0a811700240774071878e01c201fc1ad007d01a60058194800706640014065a5060dac33b964080b7002c2274007800e0f5444883c707a20f3402d86d500d203d4032810c80d322441e8805b0daa0f341e3876d1afe34dc032d5a9015e03ba02dcc910eda03da003c4090816001a011d2bd27fa01a41e2400787a20f541e3889100da031401d805b02e2022c0038023023e03dc349897f18c632540328c39017231ea011c3df2bde041c07795a9004600d40558be3194e086c6c2408b879a0f541fa8b35021a341c36a86af0002027c92182830f621ed4342882f117e12cc12a8505116e022a02dc3d51122016c07083f52c2a09ac0c9405b80da224402d811f05c601940c5405b800e22441e383d507a20f3405a83df018a50cc0b98001020e00d46538d8503e2032402d40b581ea03dca19810c815f1d3c0ed810681371dac09440538a2e014a03dc713129a070a010c10902a6087407c400180421da40008aee804301ec04d876d00230084005803917b6067c1e381791182225c008409b8042002c3b68039033e225c98186bd12262fac5f986b90bb64d6c015407b800222441e08021001600d4570819b0bb22b7c05a89130d9a4aac33b86a70a0a2d1415f88f08003002c0ec80010042026c057801f112209e42d8807b274a471a057c5b103b2002c0f3812b238e47449d2807a813700041e0889080031da43b6800b183e0004602817502ae00ec5f7406782e6135c07740538e9a224435c93b5019d011e3b68052804300843b68c10803322c400c40218042011c25793fd0b36067c062803b0a5a15dc329824f17d215ec09140218042011e3af876d182200140914021808a1d34005876d1822224403680c5180e0d9400a8135229600ec5f480c515ca4e94023807280170e9401083ab0016012e1c5801680430eac01a40098256079c00482dd0e9e012c010834700ce240c2f14067a8624b2c27740218e9e17842ef943109ee081c2778139017e0084850404b83ce027409582dd0e9e04842b881370bc250c41b285c507da58a41dc4009813a04ac3a78049004a01cc0d2804b142e0564004857101be1cea032c2dd0e9e4ff42cd835701ba037c332813d0695017e0f380af238d00d602f80350261017e01a804f032205cc0f3817d030606248b14035803e00d2023c04700ab004c39a835d0b1a56fc03286f8808f001c01d94a90e761ce430595bf0cde05fc0d980cc806b001c01d80c5009e00d42ec851d00ba15dc2fe819102e6060c8c3805f0ed2062201ac00700da011c01d80c5009e00d45aa813316961aa438e83930ea622cc986972316a100d6003806d008e03140278035027e02f430980550d26019c08e8891115e0f040a7814b0a6e05e416a809b082e1392033c6c9079250f446496ef02990156322814e806b1da4033800701e22e6a003c03b07be0ffc01a86651f5e120c39c8055271a001a078c0670ed2013c1c9806d008e1c749ea8b8c80cf013c1c9827900da03141ef889103060f140908a9f08f2107c0b991c6809f051c0788049009e043c13c8115008e04445a4874d1122031401d819f167e060c1e2812100ce2d0c54f871d08f210549ea411581e201b402441118ed2051a087c0f10092007e302801e809f03c402481470bb2013a078c76d028d035e35982708157019c6a9876901ad019e03380d901ae067c6a6871d0d521db46a585d9018a350c6a497230ef622f43a983ab166d) (ReplayFast.packedGroup 5 0x8c00981e7013a04ac039402381fa21a40c195d92b5204bc0af95ed292659f41a5863300a1004e01a8869002603bc00fd3a50045004e01a95d9002656540c182e32b52561401780b1069608cc32585568027005401a80130112520c0c0810b01fa019c5394013803e00d4434806d285217740338003002602fa00fc035003e4d9402e403580da005401a86070c0601049fe943301de000c9658039151501060b9819103622a2ca41803982b601ea01ac035002a01b402e858f007202540b9819d0c2d00e63a79433060a2a2c10880ee806b005430293fd01de0254020800305c601bc0b1807d070e0184056402d804a0f92015c0c500e50086095819c801f02d405c82ec8017002c007811d029e008403680c502921cac29b802b24ce00b409f89cf017900b6005814f004200ec099800f023a031403681490a6e4ad43bd88cb0e5605ec09687610cfe11d40a2402b8016003c1ea811c8043002c015800f801e03bc005814d01a2053c002812b030a017a007c0050256002c01080350292013426b818f02fa079c007831d026a1c4489a4021801600842ed813e8043002c0a7800502560124016804f009a05f40f38133031e051400783cd0a0e47444f58020805b0d8c01a402b82760472005c769001604c2010c3ef0d25002e005800500762d6c5c686bd16ed007e3018607000a01d2006c60310d2181c00f802101fa02440158651001900ae1bf84dc803f181c00a802b003e181cae4802b2a6e02fcb0c8411011d00ae03695c90c06181c00a85e9005654dcaaf808f2bf61014016402b912201b4015804308a900ae1c58607002a001c4c24021a74a005400fca7300761152009c06d10d250a4103837d0305004600a95690c2100060088001001e004c01d8769166a341c0ec827d1a61006601280a5200a3f24a2681c71fe9004e008800f0eda1da469b4011801e043404d814b03b201140b58175285a00ec075400f801e001444880110026006409481a102d604641f7811b016e167ca0f814a8033003c00285df000a011a009c00f000a177c0238011001e0464009816b092605e40028129033e018c03c808d02de167c9fa86c50ef63dcc022401386c60252008c00f000a22441e0819f003222bc458801f0022004c08080210071004e0ef802b0026014c034804a80a7077c249892313fa0592025c0a90b6a0582015c16701da030c3bf80d48027065c2cf89230151004600580050eda00e4009805b032e334c711877f0021007e0cf80050342002c3b68d791ade00e46098d58801f003c45885d900320252009c013003e0b4c5748c851536054a00fcc35024e5b6c6694013991a)) (q (ReplayFast.packedGroup 4 0x660118013003203fc01f801a803b001c01393cf0046007433881e70322009200ec0070056513c35c957b010e00a4009801d2746520c01393cf0322068c0708ac08057008c54582790255009e04a8007070a009c01580231516004c13c874f128e126404b402b8e9e004c07389470145009e01186710006079c012c01500f9001e01186a10d32009c00380250ce1001e34c86a1004a009c011838b02e60dcc00389d4804f008c0168027005605cc34c826f04d60b749d8889f2ae2029c51e402d8d321a4404a826b03d25e32015c02701764ec4069402780aa00c2012c34d0101008e04180250572008a012c013004a4f44015402580264f4401340238046489c00993d1004a009c0b18c9f2a6a523c0574027813a01ca012c005004d008e011818d0046004c9e881e700e5008e00993d1018a01cc64f802180da00140098073005a009430386f91a22009c5ef91ad0125007e00f808314e60274a418a152c05007e0958a8a8027008400f9401012a22c4011801303ce020c53980372bde57ec013852b01ca235a011c01f0042500404a95a90006004c0f38671151602ac07182f929061a8c050807a803f004c0b9874f01de007c0044021804203bc0b9874f0225008600981e7004605444348020804700bca9b8022805f0b8c16d80948047) (q (ReplayFast.packedGroup 3 0x5c1ba88908007001c000800d06ea005ca8a8001001a0dd400b800300020dd4004801e801b020c0068001002600440079557269e1cea007c0ef14e60264a41800e80230034a8a8000801b0034000801706f6002400088690bc61784aec84db0ae202cc0c6808905d90036000801706f621a40fa8009802a0004004800d002100260008013000e00ec03691e9001257bc01e4009800201b43a7948314e60de403b40078306000600e80ef02e6002400380230026031403680150526016400c8000800f00740038013003605cc0c9874f128e028c03780e90a1a009406282790041009600e808b02e5006ea27803b03cd) (ReplayFast.packedGroup 1 0x1600cc0048003000a04ac0009515000e1d3c0358890801300cc00180070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34865 : (runProg 6 (evenMask 217) (s34865,get4 s34865 0) p34865).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3903 := (m.poolC true [21] [1, 2] 1 0 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5927 := (m.poolC false [34] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6004 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  intro h15 h32 h64 h78 h79 h86 h96 h106 h109 h111 h120 h122 h123 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s34865 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3589,Z6773,(R u1 Z9 1)⟩,⟨Z864,(R Z4473 u106 106),Z7597,Z864⟩,⟨(R u32 Z1611 32),(R (R Z5151 u86 86) u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u111 Z2484 111),(R Z5773 u106 106),(R u111 Z2484 111),(R u111 Z2484 111)⟩⟩,⟨⟨(R u65 Z202 65),Z3786,Z6922,(R u65 Z202 65)⟩,⟨Z1098,Z4616,Z1098,Z1098⟩,⟨(R u68 Z1857 68),Z5283,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2731 53),Z6058,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4008 u78 78),Z7141,(R u65 Z422 65)⟩,⟨Z1314,(R Z4777 u78 78),Z1314,Z1314⟩,⟨(R u111 Z2023 111),Z5447,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u57 Z2918 57),Z6310,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z4252,Z7353,(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1495,(R Z4874 u78 78),Z1495,Z1495⟩,⟨(R Z2266 u60 60),Z5572,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3351,Z6542,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3642,Z6796,(R u65 Z30 65)⟩,⟨Z926,Z4506,Z7701,Z926⟩,⟨(R u32 Z1627 32),(R Z5178 u86 86),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2560,Z5810,Z2560,Z2560⟩⟩,⟨⟨Z249,Z3835,Z6960,Z249⟩,⟨Z1157,Z4652,Z1157,Z1157⟩,⟨(R Z1919 u109 109),(R Z5332 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2750 117),Z6118,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z462,(R Z4041 u78 78),Z7188,Z462⟩,⟨Z1346,(R Z4798 u78 78),Z1346,Z1346⟩,⟨(R u120 Z2068 120),Z5475,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z2953 57),Z6364,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z664,Z4309,Z7403,Z664⟩,⟨(R u32 Z1511 32),(R Z4903 u78 78),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2350,(R Z5671 u106 106),Z2350,Z2350⟩,⟨Z3417,Z6602,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3692,Z6840,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z980 4),Z4545,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1761,(R Z5214 u109 109),Z1761,Z1761⟩,⟨Z2622,Z5856,Z2622,Z2622⟩⟩,⟨⟨(R Z329 u79 79),Z3880,Z7038,(R Z329 u79 79)⟩,⟨(R u32 Z1184 32),Z4701,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1957,(R Z5373 u106 106),Z1957,Z1957⟩,⟨Z2806,Z6186,Z2806,Z2806⟩⟩,⟨⟨(R Z544 u79 79),(R Z4154 u86 86),Z7239,(R Z544 u79 79)⟩,⟨Z1375,(R Z4819 u78 78),Z1375,Z1375⟩,⟨Z2138,Z5508,Z2138,Z2138⟩,⟨Z3105,Z6426,Z3105,Z3105⟩⟩,⟨⟨(R u15 Z710 15),Z4344,Z7444,(R u15 Z710 15)⟩,⟨Z1553,(R Z5088 u86 86),Z1553,Z1553⟩,⟨Z2366,Z5700,Z2366,Z2366⟩,⟨Z3467,Z6716,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3733,Z6891,(R u68 Z161 68)⟩,⟨(R u68 Z1016 68),(R Z4570 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1817,(R Z5250 u109 109),Z1817,Z1817⟩,⟨(R u124 (R u120 Z2697 120) 124),Z5998,(R u124 (R u120 Z2697 120) 124),(R u124 (R u120 Z2697 120) 124)⟩⟩,⟨⟨(R u68 Z365 68),Z3970,Z7073,(R u68 Z365 68)⟩,⟨(R u121 Z1271 121),(R (R (R Z4758 u78 78) u86 86) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1984,Z5406,Z1984,Z1984⟩,⟨(R u117 Z2848 117),Z6242,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z581 68),Z4198,Z7296,(R u68 Z581 68)⟩,⟨(R Z1441 u96 96),(R (R Z4851 u78 78) u109 109),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R Z2212 u47 47),(R (R Z5543 u106 106) u109 109),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z3237 u47 47),Z6480,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u32 Z774 32),(R Z4392 u109 109),Z7479,(R u32 Z774 32)⟩,⟨(R u15 Z1569 15),(R Z5113 u86 86),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u111 (R (R Z2450 u79 79) u109 109) 111),Z5736,(R u111 (R (R Z2450 u79 79) u109 109) 111),(R u111 (R (R Z2450 u79 79) u109 109) 111)⟩,⟨Z3538,Z6743,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3595,Z6780,(R u1 Z17 1)⟩,⟨Z879,Z4480,Z7639,Z879⟩,⟨(R u64 (R u32 Z1615 32) 64),(R Z5158 u86 86),(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨Z2491,(R Z5782 u106 106),Z2491,Z2491⟩⟩,⟨⟨(R u65 Z212 65),Z3792,Z6926,(R u65 Z212 65)⟩,⟨Z1129,(R Z4625 u109 109),Z1129,Z1129⟩,⟨(R u68 Z1863 68),(R Z5290 u109 109),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2737 117),Z6066,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4014 u78 78),Z7163,(R u65 Z430 65)⟩,⟨Z1320,(R Z4783 u78 78),Z1320,Z1320⟩,⟨(R Z2051 u56 56),Z5455,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u57 Z2927 57),Z6318,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z4266,Z7364,(R (R Z651 u79 79) u109 109)⟩,⟨Z1499,(R (R Z4878 u78 78) u109 109),Z1499,Z1499⟩,⟨(R u124 Z2276 124),Z5580,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3357,Z6550,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3651,Z6814,(R u65 Z34 65)⟩,⟨Z941,Z4511,Z7737,Z941⟩,⟨(R u65 Z1694 65),(R Z5186 u86 86),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2581,(R Z5823 u109 109),Z2581,Z2581⟩⟩,⟨⟨(R Z277 u86 86),Z3841,Z6978,(R Z277 u86 86)⟩,⟨Z1163,Z4668,Z1163,Z1163⟩,⟨Z1935,Z5352,Z1935,Z1935⟩,⟨(R u53 Z2758 53),Z6134,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4045 u78 78),Z7192,(R Z487 u78 78)⟩,⟨Z1355,(R (R Z4803 u78 78) u106 106),Z1355,Z1355⟩,⟨(R u120 Z2076 120),(R Z5481 u109 109),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 Z3010 57),Z6374,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z668,Z4314,Z7415,Z668⟩,⟨(R u32 Z1515 32),(R Z5067 u86 86),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2354,Z5675,Z2354,Z2354⟩,⟨Z3430,Z6614,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3710,Z6851,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z987 4),Z4552,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1773,Z5223,Z1773,Z1773⟩,⟨Z2639,Z5954,Z2639,Z2639⟩⟩,⟨⟨Z334,Z3884,Z7055,Z334⟩,⟨(R u120 Z1215 120),Z4705,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z1965,(R Z5380 u106 106),Z1965,Z1965⟩,⟨(R u53 Z2820 53),Z6196,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4165 u86 86),Z7248,(R u4 Z551 4)⟩,⟨(R Z1390 u123 123),(R Z4825 u78 78),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2149,(R Z5524 u109 109),Z2149,Z2149⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6442,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 Z717 15),Z4362,Z7453,(R u15 Z717 15)⟩,⟨(R u32 Z1557 32),(R Z5093 u86 86),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R Z2395 u106 106) u109 109),(R (R Z5709 u106 106) u109 109),(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨Z3489,Z6727,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3739,Z6902,(R u68 Z165 68)⟩,⟨(R u53 Z1038 53),(R Z4584 u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1827 4),(R Z5260 u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u120 Z2705 120),Z6006,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u68 Z372 68),(R Z3982 u78 78),Z7078,(R u68 Z372 68)⟩,⟨(R u121 Z1279 121),(R (R Z4762 u78 78) u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z1998 u47 47),Z5417,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u120 Z2897 120),Z6256,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4216 u106 106),Z7300,(R u68 Z589 68)⟩,⟨Z1470,(R Z4858 u78 78),Z1470,Z1470⟩,⟨(R u111 Z2220 111),(R Z5550 u106 106),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u64 (R u32 Z3268 32) 64),Z6498,(R u64 (R u32 Z3268 32) 64),(R u64 (R u32 Z3268 32) 64)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),Z4400,Z7502,(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R u15 Z1573 15),(R (R Z5130 u86 86) u109 109),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2454,(R (R Z5753 u106 106) u109 109),Z2454,Z2454⟩,⟨Z3550,Z6751,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3615,Z6784,(R u65 Z22 65)⟩,⟨Z899,Z4486,Z7656,Z899⟩,⟨(R u64 (R u32 Z1619 32) 64),(R (R Z5165 u86 86) u109 109),(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨(R Z2506 u128 128),(R Z5791 u109 109),(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u65 Z219 65),Z3801,Z6934,(R u65 Z219 65)⟩,⟨Z1137,(R Z4632 u109 109),Z1137,Z1137⟩,⟨(R u53 Z1879 53),Z5297,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2741 117),Z6074,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z446,(R (R Z4020 u78 78) u109 109),Z7177,Z446⟩,⟨Z1331,(R Z4788 u78 78),Z1331,Z1331⟩,⟨(R Z2056 u56 56),Z5463,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z2940 121),Z6328,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z656,(R Z4282 u109 109),Z7379,Z656⟩,⟨(R u32 Z1503 32),(R Z4884 u78 78),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R Z2290 u106 106),Z5661,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3376,Z6562,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3677,Z6824,(R u4 (R u1 Z38 1) 4)⟩,⟨Z964,Z4518,Z7755,Z964⟩,⟨Z1706,(R Z5198 u106 106),Z1706,Z1706⟩,⟨Z2598,(R Z5831 u109 109),Z2598,Z2598⟩⟩,⟨⟨(R u15 Z289 15),Z3868,Z6997,(R u15 Z289 15)⟩,⟨Z1172,Z4674,Z1172,Z1172⟩,⟨Z1945,Z5356,Z1945,Z1945⟩,⟨(R u53 Z2762 53),Z6150,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4126 u86 86),Z7196,(R (R Z492 u78 78) u106 106)⟩,⟨Z1364,(R Z4807 u78 78),Z1364,Z1364⟩,⟨(R u57 Z2089 57),(R Z5487 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3014 57),Z6406,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z672,Z4328,Z7426,Z672⟩,⟨Z1519,(R Z5074 u86 86),Z1519,Z1519⟩,⟨Z2358,(R Z5681 u109 109),Z2358,Z2358⟩,⟨Z3455,Z6634,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3719,Z6863,(R u4 Z153 4)⟩,⟨(R u68 Z1002 68),(R (R Z4557 u106 106) u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1790,(R Z5227 u109 109),Z1790,Z1790⟩,⟨(R Z2665 u123 123),Z5966,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u4 Z341 4),Z3890,Z7062,(R u4 Z341 4)⟩,⟨(R u57 Z1239 57),Z4730,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1970,Z5389,Z1970,Z1970⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6206,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4181 u86 86),Z7260,(R u4 Z560 4)⟩,⟨Z1394,(R (R Z4841 u78 78) u109 109),Z1394,Z1394⟩,⟨Z2159,Z5530,Z2159,Z2159⟩,⟨Z3158,Z6456,Z3158,Z3158⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),Z4374,Z7457,(R (R u15 Z729 15) u47 47)⟩,⟨(R u32 (R u15 Z1561 15) 32),(R Z5097 u86 86),(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),(R Z5717 u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨Z3505,Z6735,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3763,Z6908,(R u68 Z169 68)⟩,⟨(R u117 Z1069 117),(R Z4588 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1834 4),(R Z5268 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2721 53),Z6022,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z3990 u78 78),Z7103,(R u68 Z379 68)⟩,⟨Z1296,(R Z4768 u78 78),Z1296,Z1296⟩,⟨Z2007,Z5424,Z2007,Z2007⟩,⟨(R (R u120 Z2906 120) u128 128),Z6278,(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨Z599,Z4228,Z7305,Z599⟩,⟨Z1474,(R (R Z4862 u78 78) u106 106),Z1474,Z1474⟩,⟨(R u111 Z2228 111),(R Z5560 u109 109),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3317,Z6510,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z817 1),Z4404,Z7512,(R u1 Z817 1)⟩,⟨Z1597,(R (R Z5138 u86 86) u106 106),Z1597,Z1597⟩,⟨(R u64 Z2470 64),(R (R Z5761 u106 106) u109 109),(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3570,Z6758,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3620,Z6789,(R u65 Z26 65)⟩,⟨Z914,Z4492,Z7674,Z914⟩,⟨(R u32 Z1623 32),(R (R Z5171 u86 86) u109 109),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5801,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z237,Z3809,Z6938,Z237⟩,⟨Z1153,(R Z4645 u109 109),Z1153,Z1153⟩,⟨(R u117 Z1903 117),Z5315,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2745 117),Z6094,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z453,(R Z4028 u78 78),Z7181,Z453⟩,⟨(R Z1339 u122 122),(R Z4792 u78 78),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2060,(R Z5471 u106 106),Z2060,Z2060⟩,⟨(R u121 Z2944 121),Z6342,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z660,Z4294,Z7393,Z660⟩,⟨Z1507,(R Z4892 u78 78),Z1507,Z1507⟩,⟨Z2320,(R Z5665 u106 106),Z2320,Z2320⟩,⟨Z3385,Z6580,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3684,Z6831,(R u68 (R u65 Z64 65) 68)⟩,⟨Z969,Z4526,Z7808,Z969⟩,⟨Z1724,Z5207,Z1724,Z1724⟩,⟨(R Z2608 u122 122),Z5845,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨Z310,Z3876,Z7012,Z310⟩,⟨Z1179,Z4688,Z1179,Z1179⟩,⟨Z1951,Z5362,Z1951,Z1951⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6174,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z535,(R Z4141 u86 86),Z7211,Z535⟩,⟨Z1369,(R Z4815 u78 78),Z1369,Z1369⟩,⟨(R u57 Z2102 57),Z5494,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),Z6416,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨Z678,Z4336,Z7437,Z678⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5082 u86 86),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2362,Z5691,Z2362,Z2362⟩,⟨Z3462,Z6666,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3726,Z6874,(R u4 Z157 4)⟩,⟨(R u68 Z1010 68),(R Z4564 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1813,Z5234,Z1813,Z1813⟩,⟨(R (R Z2691 u56 56) u60 60),Z5982,(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩⟩,⟨⟨(R u4 Z351 4),Z3907,Z7069,(R u4 Z351 4)⟩,⟨(R u57 Z1251 57),(R (R Z4753 u78 78) u86 86),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z1974,(R Z5396 u109 109),Z1974,Z1974⟩,⟨(R u117 Z2844 117),Z6214,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4186 u86 86),Z7279,(R u4 Z566 4)⟩,⟨(R u124 Z1429 124),(R Z4847 u78 78),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2189,Z5535,Z2189,Z2189⟩,⟨(R (R Z3206 u122 122) u128 128),Z6464,(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z4382 u106 106),Z7464,(R u32 (R u15 Z761 15) 32)⟩,⟨(R u15 Z1565 15),(R (R Z5107 u86 86) u109 109),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u111 Z2435 111),(R Z5726 u109 109),(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3531,Z6739,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3780,Z6913,(R u68 Z173 68)⟩,⟨Z1088,Z4598,Z1088,Z1088⟩,⟨(R u68 Z1848 68),(R Z5275 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2726 53),Z6042,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4002 u78 78),Z7128,(R u1 Z398 1)⟩,⟨Z1305,(R Z4773 u78 78),Z1305,Z1305⟩,⟨Z2013,Z5443,Z2013,Z2013⟩,⟨(R (R u120 Z2910 120) u128 128),Z6302,(R (R u120 Z2910 120) u128 128),(R (R u120 Z2910 120) u128 128)⟩⟩,⟨⟨(R u15 Z615 15),Z4246,Z7328,(R u15 Z615 15)⟩,⟨Z1479,(R (R Z4868 u78 78) u109 109),Z1479,Z1479⟩,⟨Z2243,Z5566,Z2243,Z2243⟩,⟨Z3333,Z6526,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z845 65),Z4418,Z7574,(R u65 Z845 65)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5147 u86 86),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u64 Z2474 64),(R (R Z5767 u106 106) u109 109),(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3577,Z6766,Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3591,Z6774,(R u1 Z12 1)⟩,⟨Z871,(R Z4474 u106 106),Z7601,Z871⟩,⟨(R u32 Z1612 32),(R (R Z5152 u86 86) u106 106),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u111 Z2485 111),(R Z5777 u106 106),(R u111 Z2485 111),(R u111 Z2485 111)⟩⟩,⟨⟨(R u65 Z206 65),Z3787,Z6923,(R u65 Z206 65)⟩,⟨Z1100,Z4620,Z1100,Z1100⟩,⟨(R u68 Z1859 68),Z5284,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2732 53),Z6060,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4009 u78 78) u106 106),Z7148,(R u65 Z424 65)⟩,⟨Z1315,(R Z4778 u78 78),Z1315,Z1315⟩,⟨Z2026,Z5448,Z2026,Z2026⟩,⟨(R u57 Z2921 57),Z6312,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),Z4254,Z7356,(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1496,(R Z4875 u78 78),Z1496,Z1496⟩,⟨(R Z2267 u60 60),Z5575,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3352,Z6544,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3644,Z6797,(R u65 Z31 65)⟩,⟨Z935,Z4508,Z7706,Z935⟩,⟨(R u1 Z1663 1),(R Z5181 u86 86),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,(R Z5817 u109 109),Z2576,Z2576⟩⟩,⟨⟨Z250,Z3837,Z6964,Z250⟩,⟨Z1158,Z4654,Z1158,Z1158⟩,⟨Z1924,Z5333,Z1924,Z1924⟩,⟨(R u117 Z2751 117),Z6122,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z464,(R Z4042 u78 78),Z7189,Z464⟩,⟨Z1347,(R Z4799 u78 78),Z1347,Z1347⟩,⟨(R u120 Z2070 120),Z5476,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u57 Z2954 57),Z6366,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z665,Z4310,Z7411,Z665⟩,⟨(R u32 Z1512 32),(R Z5058 u86 86),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2351,(R Z5672 u109 109),Z2351,Z2351⟩,⟨Z3420,Z6604,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3696,Z6842,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z982 4),Z4546,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1762 u106 106),Z5216,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2623,Z5862,Z2623,Z2623⟩⟩,⟨⟨Z330,Z3881,Z7048,Z330⟩,⟨(R u32 Z1187 32),Z4702,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z1959,(R (R Z5374 u106 106) u109 109),Z1959,Z1959⟩,⟨(R u53 Z2817 53),Z6190,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4157 u86 86) u109 109),Z7241,(R Z545 u79 79)⟩,⟨Z1378,(R Z4820 u78 78),Z1378,Z1378⟩,⟨Z2141,Z5521,Z2141,Z2141⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6428,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 Z711 15),Z4346,Z7447,(R u15 Z711 15)⟩,⟨(R u32 Z1554 32),(R Z5090 u86 86),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2367,Z5701,Z2367,Z2367⟩,⟨Z3477,Z6722,Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3735,Z6892,(R u68 Z162 68)⟩,⟨Z1023,(R Z4572 u106 106),Z1023,Z1023⟩,⟨Z1818,Z5257,Z1818,Z1818⟩,⟨(R u120 Z2698 120),Z6000,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z3977 u78 78) u86 86),Z7074,(R u68 Z366 68)⟩,⟨(R u121 Z1274 121),(R (R Z4759 u78 78) u86 86),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1987,Z5407,Z1987,Z1987⟩,⟨(R u120 Z2891 120),Z6246,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u68 Z583 68),Z4206,Z7297,(R u68 Z583 68)⟩,⟨Z1447,(R Z4852 u78 78),Z1447,Z1447⟩,⟨(R Z2215 u47 47),(R Z5544 u106 106),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u111 Z3257 111),Z6486,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z4394,Z7484,(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u15 Z1570 15),(R Z5114 u86 86),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u111 (R (R Z2451 u79 79) u109 109) 111),Z5737,(R u111 (R (R Z2451 u79 79) u109 109) 111),(R u111 (R (R Z2451 u79 79) u109 109) 111)⟩,⟨Z3539,Z6744,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3596,Z6781,(R u1 Z18 1)⟩,⟨Z882,(R Z4481 u109 109),Z7648,Z882⟩,⟨(R u64 (R u32 Z1616 32) 64),(R Z5159 u86 86),(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨Z2493,(R Z5788 u106 106),Z2493,Z2493⟩⟩,⟨⟨(R u65 Z213 65),Z3794,Z6928,(R u65 Z213 65)⟩,⟨Z1130,(R Z4626 u109 109),Z1130,Z1130⟩,⟨(R u68 Z1864 68),(R Z5291 u109 109),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2738 117),Z6068,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4016 u78 78),Z7173,(R u65 Z431 65)⟩,⟨Z1325,(R Z4784 u78 78),Z1325,Z1325⟩,⟨Z2052,(R Z5456 u109 109),Z2052,Z2052⟩,⟨(R u57 Z2928 57),Z6322,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z653,Z4270,Z7365,Z653⟩,⟨Z1500,(R (R Z4881 u78 78) u109 109),Z1500,Z1500⟩,⟨(R u124 Z2278 124),Z5586,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3359,Z6552,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z35,Z3671,Z6820,Z35⟩,⟨Z942,Z4512,Z7743,Z942⟩,⟨(R u65 Z1698 65),(R Z5192 u86 86),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2582,(R Z5826 u109 109),Z2582,Z2582⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z3854,Z6983,(R (R Z279 u78 78) u86 86)⟩,⟨Z1164,Z4670,Z1164,Z1164⟩,⟨Z1937,(R Z5353 u106 106),Z1937,Z1937⟩,⟨(R u53 Z2759 53),Z6138,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4046 u78 78),Z7193,(R (R Z488 u78 78) u106 106)⟩,⟨Z1358,(R Z4804 u78 78),Z1358,Z1358⟩,⟨Z2078,(R Z5482 u109 109),Z2078,Z2078⟩,⟨(R u57 Z3011 57),Z6378,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z669,Z4322,Z7423,Z669⟩,⟨(R u32 Z1516 32),(R Z5071 u86 86),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2355,Z5678,Z2355,Z2355⟩,⟨Z3451,Z6622,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3712,Z6852,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z989 4),(R Z4553 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1782,Z5224,Z1782,Z1782⟩,⟨Z2649,Z5956,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z335 4),Z3885,Z7057,(R u4 Z335 4)⟩,⟨(R u120 Z1218 120),Z4706,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z1966,(R Z5381 u106 106),Z1966,Z1966⟩,⟨(R u53 Z2821 53),Z6198,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4166 u86 86),Z7253,(R u4 Z554 4)⟩,⟨(R Z1391 u123 123),(R Z4838 u78 78),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2151,Z5525,Z2151,Z2151⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6450,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u15 Z719 15),Z4364,Z7454,(R u15 Z719 15)⟩,⟨(R u32 Z1558 32),(R (R Z5094 u86 86) u109 109),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R Z5710 u106 106),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨Z3498,Z6731,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3741,Z6905,(R u68 Z166 68)⟩,⟨(R u117 Z1064 117),(R Z4585 u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1828 4),Z5261,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u124 Z2706 124),Z6010,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u68 Z373 68),(R Z3984 u78 78),Z7086,(R u68 Z373 68)⟩,⟨(R u121 Z1280 121),(R (R Z4763 u78 78) u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2001 u47 47),Z5419,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u120 Z2898 120),Z6258,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u68 Z590 68),Z4220,Z7301,(R u68 Z590 68)⟩,⟨Z1471,(R (R Z4859 u78 78) u106 106),Z1471,Z1471⟩,⟨(R u111 Z2222 111),(R Z5551 u109 109),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u64 (R u32 Z3274 32) 64),Z6500,(R u64 (R u32 Z3274 32) 64),(R u64 (R u32 Z3274 32) 64)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4401,Z7504,(R (R Z809 u79 79) u96 96)⟩,⟨Z1590,(R Z5131 u86 86),Z1590,Z1590⟩,⟨Z2465,(R Z5754 u106 106),Z2465,Z2465⟩,⟨Z3563,Z6755,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3616,Z6785,(R u65 Z23 65)⟩,⟨Z905,Z4488,Z7660,Z905⟩,⟨(R u32 Z1620 32),(R (R Z5166 u86 86) u109 109),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5794 u109 109),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z225,Z3803,Z6935,Z225⟩,⟨Z1146,(R Z4641 u109 109),Z1146,Z1146⟩,⟨(R u53 Z1885 53),Z5301,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2742 117),Z6078,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z447,(R Z4022 u78 78),Z7178,Z447⟩,⟨(R Z1336 u122 122),(R (R Z4789 u78 78) u106 106),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2057,(R Z5464 u106 106),Z2057,Z2057⟩,⟨(R u121 Z2941 121),Z6330,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z657,Z4286,Z7383,Z657⟩,⟨(R u32 Z1504 32),(R Z4887 u78 78),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2316 u47 47),Z5662,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3380,Z6564,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3679,Z6825,(R u4 (R u1 Z39 1) 4)⟩,⟨Z966,Z4520,Z7759,Z966⟩,⟨Z1712,(R Z5200 u109 109),Z1712,Z1712⟩,⟨Z2599,(R Z5837 u109 109),Z2599,Z2599⟩⟩,⟨⟨(R u15 Z296 15),Z3873,Z7001,(R u15 Z296 15)⟩,⟨Z1176,Z4676,Z1176,Z1176⟩,⟨Z1948,Z5357,Z1948,Z1948⟩,⟨(R u53 Z2763 53),Z6154,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z493,(R Z4130 u86 86),Z7197,Z493⟩,⟨Z1366,(R Z4811 u78 78),Z1366,Z1366⟩,⟨(R u57 Z2091 57),Z5488,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3015 57),Z6410,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z675,(R Z4330 u106 106),Z7430,Z675⟩,⟨Z1520,(R Z5077 u86 86),Z1520,Z1520⟩,⟨Z2359,(R Z5682 u109 109),Z2359,Z2359⟩,⟨Z3456,Z6636,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3721,Z6865,(R u4 Z154 4)⟩,⟨(R u68 Z1004 68),(R (R Z4558 u106 106) u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1802,Z5228,Z1802,Z1802⟩,⟨Z2666,Z5970,Z2666,Z2666⟩⟩,⟨⟨(R u4 Z345 4),Z3892,Z7063,(R u4 Z345 4)⟩,⟨(R u57 Z1242 57),Z4732,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1971,(R Z5390 u109 109),Z1971,Z1971⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6208,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4182 u86 86),Z7261,(R u4 Z561 4)⟩,⟨(R u32 Z1395 32),(R Z4842 u78 78),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2160,Z5531,Z2160,Z2160⟩,⟨Z3183,Z6458,Z3183,Z3183⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),Z4376,Z7459,(R (R u15 Z730 15) u47 47)⟩,⟨(R u32 Z1562 32),(R Z5100 u86 86),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R (R Z2400 u78 78) u106 106),Z5720,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3527,Z6736,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3775,Z6909,(R u68 Z170 68)⟩,⟨(R Z1070 u86 86),(R Z4589 u109 109),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u4 Z1836 4),(R (R Z5269 u106 106) u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2722 53),Z6034,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z387,(R Z3992 u78 78),Z7110,Z387⟩,⟨Z1299,(R Z4769 u78 78),Z1299,Z1299⟩,⟨(R u111 Z2008 111),Z5425,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R (R u120 Z2907 120) u128 128),Z6280,(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨(R u15 Z602 15),Z4230,Z7316,(R u15 Z602 15)⟩,⟨Z1475,(R (R Z4863 u78 78) u106 106),Z1475,Z1475⟩,⟨(R u111 Z2233 111),(R Z5561 u109 109),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3319,Z6512,Z3319,Z3319⟩⟩,⟨⟨Z833,Z4413,Z7518,Z833⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z5141 u86 86),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u64 Z2471 64),(R (R Z5762 u106 106) u109 109),(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3572,Z6759,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3633,Z6791,(R u65 Z27 65)⟩,⟨(R Z915 u86 86),Z4494,Z7678,(R Z915 u86 86)⟩,⟨(R u64 (R u32 Z1624 32) 64),(R Z5172 u86 86),(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5802,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z242,Z3823,Z6939,Z242⟩,⟨Z1154,(R Z4646 u109 109),Z1154,Z1154⟩,⟨(R u117 Z1907 117),(R Z5317 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2747 117),Z6106,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z456,(R Z4029 u78 78),Z7182,Z456⟩,⟨(R Z1340 u122 122),(R Z4793 u78 78),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u120 Z2062 120),(R Z5472 u106 106),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z6350,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨Z661,Z4305,Z7400,Z661⟩,⟨Z1508,(R Z4893 u78 78),Z1508,Z1508⟩,⟨(R Z2321 u47 47),(R Z5666 u106 106),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3412,Z6582,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3686,Z6833,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z973 4),Z4528,Z7823,(R u4 Z973 4)⟩,⟨Z1729,Z5208,Z1729,Z1729⟩,⟨(R Z2610 u122 122),Z5846,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨Z317,Z3877,Z7018,Z317⟩,⟨Z1180,Z4689,Z1180,Z1180⟩,⟨Z1952,(R Z5365 u109 109),Z1952,Z1952⟩,⟨(R u117 Z2784 117),Z6176,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4142 u86 86),Z7223,(R Z540 u79 79)⟩,⟨Z1370,(R (R Z4816 u78 78) u106 106),Z1370,Z1370⟩,⟨(R u121 Z2123 121),Z5497,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),Z6418,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4338 u109 109),Z7438,(R u15 Z706 15)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5083 u86 86),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2363,Z5692,Z2363,Z2363⟩,⟨Z3463,Z6674,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3727,Z6884,(R u4 Z158 4)⟩,⟨(R u68 Z1012 68),(R Z4565 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1814,Z5247,Z1814,Z1814⟩,⟨(R (R Z2692 u56 56) u60 60),Z5986,(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩⟩,⟨⟨(R u4 Z352 4),Z3954,Z7070,(R u4 Z352 4)⟩,⟨(R u121 Z1265 121),(R (R Z4754 u78 78) u86 86),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1975,Z5397,Z1975,Z1975⟩,⟨(R u117 Z2845 117),Z6218,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4188 u86 86),Z7293,(R u68 Z574 68)⟩,⟨(R u124 Z1430 124),(R Z4848 u78 78),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2193,Z5537,Z2193,Z2193⟩,⟨(R (R Z3207 u122 122) u128 128),Z6466,(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4384 u106 106),Z7470,(R u15 Z762 15)⟩,⟨Z1566,(R Z5108 u86 86),Z1566,Z1566⟩,⟨(R u111 Z2444 111),(R Z5727 u109 109),(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3533,Z6740,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3782,Z6917,(R u68 Z174 68)⟩,⟨Z1090,Z4604,Z1090,Z1090⟩,⟨(R u68 Z1851 68),(R Z5276 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2727 53),Z6044,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4004 u78 78),Z7129,(R u65 Z415 65)⟩,⟨Z1310,(R (R Z4774 u78 78) u106 106),Z1310,Z1310⟩,⟨(R u111 Z2014 111),(R Z5444 u106 106),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R (R u120 Z2911 120) u128 128),Z6304,(R (R u120 Z2911 120) u128 128),(R (R u120 Z2911 120) u128 128)⟩⟩,⟨⟨Z618,Z4248,Z7339,Z618⟩,⟨Z1481,(R Z4869 u78 78),Z1481,Z1481⟩,⟨(R Z2263 u60 60),Z5567,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3337,Z6534,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z849 65),Z4420,Z7580,(R u65 Z849 65)⟩,⟨(R (R Z1604 u79 79) u96 96),(R (R Z5148 u86 86) u106 106),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R Z2476 u47 47),(R Z5768 u106 106),(R Z2476 u47 47),(R Z2476 u47 47)⟩,⟨Z3579,Z6768,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3593,Z6775,(R u1 Z15 1)⟩,⟨Z873,(R Z4476 u106 106),Z7633,Z873⟩,⟨(R u64 (R u32 Z1613 32) 64),(R (R Z5156 u86 86) u106 106),(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨(R u111 Z2487 111),(R Z5778 u106 106),(R u111 Z2487 111),(R u111 Z2487 111)⟩⟩,⟨⟨(R u65 Z207 65),Z3789,Z6924,(R u65 Z207 65)⟩,⟨Z1101,(R Z4622 u109 109),Z1101,Z1101⟩,⟨(R u68 Z1860 68),(R Z5285 u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2735 53),Z6062,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4010 u78 78) u106 106),Z7154,(R u65 Z427 65)⟩,⟨Z1316,(R Z4779 u78 78),Z1316,Z1316⟩,⟨Z2030,Z5452,Z2030,Z2030⟩,⟨(R u57 Z2922 57),Z6314,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z4258,Z7357,(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1497,(R (R Z4876 u78 78) u109 109),Z1497,Z1497⟩,⟨(R Z2268 u60 60),Z5576,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3353,Z6546,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3645,Z6806,(R u65 Z32 65)⟩,⟨Z938,Z4509,Z7708,Z938⟩,⟨(R u65 Z1689 65),(R Z5182 u86 86),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2579,(R Z5821 u109 109),Z2579,Z2579⟩⟩,⟨⟨Z251,Z3839,Z6967,Z251⟩,⟨Z1160,Z4656,Z1160,Z1160⟩,⟨Z1925,Z5338,Z1925,Z1925⟩,⟨(R u117 Z2752 117),Z6126,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z466,(R Z4043 u78 78),Z7190,Z466⟩,⟨Z1348,(R Z4801 u78 78),Z1348,Z1348⟩,⟨(R u120 Z2072 120),Z5479,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z2955 57),Z6370,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z666,Z4311,Z7412,Z666⟩,⟨(R u32 Z1513 32),(R (R Z5063 u86 86) u106 106),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2352,Z5673,Z2352,Z2352⟩,⟨Z3422,Z6606,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3707,Z6843,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z984 4),Z4548,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1764 u106 106),Z5220,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2634,Z5868,Z2634,Z2634⟩⟩,⟨⟨(R Z332 u79 79),Z3882,Z7049,(R Z332 u79 79)⟩,⟨(R u32 Z1190 32),Z4703,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z1961,(R Z5375 u106 106),Z1961,Z1961⟩,⟨(R u53 Z2818 53),Z6193,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z546,(R (R Z4158 u86 86) u109 109),Z7243,Z546⟩,⟨Z1379,(R Z4821 u78 78),Z1379,Z1379⟩,⟨Z2145,(R Z5522 u106 106),Z2145,Z2145⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6430,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u15 Z713 15),Z4352,Z7448,(R u15 Z713 15)⟩,⟨(R u32 Z1555 32),(R Z5091 u86 86),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2368,Z5707,Z2368,Z2368⟩,⟨Z3481,Z6725,Z3481,Z3481⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3737,Z6897,(R u68 Z163 68)⟩,⟨(R u53 Z1027 53),(R Z4581 u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1822 4),(R Z5258 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u124 (R u120 Z2703 120) 124),Z6002,(R u124 (R u120 Z2703 120) 124),(R u124 (R u120 Z2703 120) 124)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z3978 u78 78) u86 86),Z7076,(R u68 Z367 68)⟩,⟨(R u121 Z1276 121),(R (R (R Z4760 u78 78) u86 86) u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1990,Z5410,Z1990,Z1990⟩,⟨(R u120 Z2892 120),Z6250,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u68 Z586 68),Z4210,Z7298,(R u68 Z586 68)⟩,⟨Z1464,(R Z4854 u78 78),Z1464,Z1464⟩,⟨(R u111 Z2216 111),(R Z5546 u106 106),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R (R Z3259 u123 123) u128 128),Z6494,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4396,Z7490,(R (R Z806 u78 78) u79 79)⟩,⟨Z1571,(R (R Z5128 u86 86) u106 106),Z1571,Z1571⟩,⟨(R u111 (R Z2452 u79 79) 111),Z5742,(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,⟨Z3540,Z6748,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,Z6782,(R u65 Z20 65)⟩,⟨Z885,(R Z4482 u109 109),Z7650,Z885⟩,⟨(R u32 Z1617 32),(R Z5163 u86 86),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2495,(R Z5789 u109 109),Z2495,Z2495⟩⟩,⟨⟨(R u65 Z214 65),Z3799,Z6932,(R u65 Z214 65)⟩,⟨Z1134,(R Z4628 u109 109),Z1134,Z1134⟩,⟨Z1871,Z5292,Z1871,Z1871⟩,⟨(R u117 Z2739 117),Z6070,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z436,(R (R Z4017 u78 78) u109 109),Z7175,Z436⟩,⟨Z1326,(R Z4785 u78 78),Z1326,Z1326⟩,⟨(R Z2054 u56 56),Z5458,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z2929 57),Z6324,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z654,(R Z4274 u106 106),Z7366,Z654⟩,⟨(R u32 Z1501 32),(R (R Z4882 u78 78) u109 109),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u124 Z2285 124),(R Z5653 u106 106),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3373,Z6554,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3674,Z6821,(R u4 (R u1 Z36 1) 4)⟩,⟨Z956,(R Z4514 u106 106),Z7744,Z956⟩,⟨(R u65 Z1700 65),Z5194,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2584,(R Z5827 u109 109),Z2584,Z2584⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z3861,Z6988,(R (R Z280 u78 78) u86 86)⟩,⟨Z1165,Z4672,Z1165,Z1165⟩,⟨Z1939,Z5354,Z1939,Z1939⟩,⟨(R u53 Z2760 53),Z6140,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4048 u78 78),Z7194,(R Z490 u106 106)⟩,⟨Z1359,(R (R Z4805 u78 78) u109 109),Z1359,Z1359⟩,⟨Z2083,(R Z5483 u109 109),Z2083,Z2083⟩,⟨(R u57 Z3012 57),Z6394,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z670,Z4324,Z7424,Z670⟩,⟨Z1517,(R Z5072 u86 86),Z1517,Z1517⟩,⟨Z2356,Z5679,Z2356,Z2356⟩,⟨Z3452,Z6630,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3713,Z6858,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z990 4),(R Z4554 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1787,(R Z5225 u106 106),Z1787,Z1787⟩,⟨(R Z2660 u123 123),Z5958,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u4 Z339 4),Z3886,Z7058,(R u4 Z339 4)⟩,⟨(R (R Z1229 u86 86) u96 96),Z4708,(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z1968,(R Z5382 u109 109),Z1968,Z1968⟩,⟨(R u53 Z2822 53),Z6200,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4169 u86 86),Z7257,(R u4 Z555 4)⟩,⟨(R Z1392 u123 123),(R (R Z4839 u78 78) u106 106),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2154,Z5526,Z2154,Z2154⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6452,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u15 Z722 15),Z4366,Z7455,(R u15 Z722 15)⟩,⟨(R u32 (R u15 Z1559 15) 32),(R Z5095 u86 86),(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),(R Z5715 u106 106),(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨Z3500,Z6732,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3756,Z6906,(R u68 Z167 68)⟩,⟨(R u117 Z1065 117),(R Z4586 u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1831 4),Z5262,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u124 (R u120 Z2709 120) 124),Z6014,(R u124 (R u120 Z2709 120) 124),(R u124 (R u120 Z2709 120) 124)⟩⟩,⟨⟨(R u68 Z377 68),(R Z3986 u78 78),Z7095,(R u68 Z377 68)⟩,⟨Z1282,(R (R Z4766 u78 78) u86 86),Z1282,Z1282⟩,⟨(R Z2003 u47 47),(R Z5421 u106 106),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u120 Z2901 120),Z6260,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4222 u109 109),Z7302,(R u68 Z592 68)⟩,⟨Z1472,(R (R (R Z4860 u78 78) u106 106) u109 109),Z1472,Z1472⟩,⟨Z2224,Z5557,Z2224,Z2224⟩,⟨(R u64 (R u32 Z3280 32) 64),Z6502,(R u64 (R u32 Z3280 32) 64),(R u64 (R u32 Z3280 32) 64)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4402,Z7508,(R (R Z810 u78 78) u96 96)⟩,⟨Z1592,(R Z5132 u86 86),Z1592,Z1592⟩,⟨(R u64 Z2466 64),(R Z5759 u106 106),(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3566,Z6756,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3617,Z6787,(R u65 Z24 65)⟩,⟨(R Z911 u86 86),Z4489,Z7661,(R Z911 u86 86)⟩,⟨(R u64 (R u32 Z1621 32) 64),(R (R Z5167 u86 86) u109 109),(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5795 u109 109),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z228,Z3806,Z6936,Z228⟩,⟨Z1150,(R Z4642 u109 109),Z1150,Z1150⟩,⟨(R u53 Z1891 53),Z5302,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2743 117),Z6084,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z450,(R Z4024 u78 78),Z7179,Z450⟩,⟨(R Z1337 u122 122),(R Z4790 u78 78),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2058,(R (R Z5465 u106 106) u109 109),Z2058,Z2058⟩,⟨(R u121 Z2942 121),Z6334,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z658,Z4290,Z7384,Z658⟩,⟨Z1505,(R Z4888 u78 78),Z1505,Z1505⟩,⟨(R Z2318 u47 47),(R Z5663 u106 106),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3382,Z6570,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3682,Z6827,(R u68 (R u65 Z62 65) 68)⟩,⟨Z967,(R Z4522 u109 109),Z7782,Z967⟩,⟨Z1718,Z5201,Z1718,Z1718⟩,⟨Z2602,Z5841,Z2602,Z2602⟩⟩,⟨⟨(R u15 Z301 15),Z3874,Z7004,(R u15 Z301 15)⟩,⟨Z1177,Z4685,Z1177,Z1177⟩,⟨Z1949,Z5358,Z1949,Z1949⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6162,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4134 u86 86),Z7198,(R u15 Z512 15)⟩,⟨Z1367,(R Z4812 u78 78),Z1367,Z1367⟩,⟨(R u57 Z2093 57),Z5492,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u124 Z3098 124),Z6412,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z676,(R Z4332 u106 106),Z7434,Z676⟩,⟨Z1533,(R Z5079 u86 86),Z1533,Z1533⟩,⟨Z2360,(R Z5685 u109 109),Z2360,Z2360⟩,⟨Z3458,Z6654,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3722,Z6869,(R u4 Z155 4)⟩,⟨(R u68 Z1006 68),(R (R Z4560 u106 106) u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1803,Z5229,Z1803,Z1803⟩,⟨Z2669,Z5974,Z2669,Z2669⟩⟩,⟨⟨(R u4 Z346 4),(R Z3894 u78 78),Z7064,(R u4 Z346 4)⟩,⟨(R u57 Z1248 57),(R (R Z4751 u78 78) u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1972,(R Z5392 u109 109),Z1972,Z1972⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6210,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4184 u86 86),Z7268,(R u4 Z563 4)⟩,⟨(R Z1418 u60 60),(R Z4843 u78 78),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2161,(R Z5532 u106 106),Z2161,Z2161⟩,⟨Z3204,Z6460,Z3204,Z3204⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),Z4378,Z7461,(R (R u15 Z731 15) u47 47)⟩,⟨(R u32 (R u15 Z1563 15) 32),(R Z5101 u86 86),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R u111 Z2432 111),Z5723,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3528,Z6737,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3776,Z6910,(R u68 Z171 68)⟩,⟨Z1077,(R Z4590 u109 109),Z1077,Z1077⟩,⟨(R u4 Z1837 4),(R Z5270 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2724 53),Z6036,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z3994 u78 78),Z7114,(R u1 Z389 1)⟩,⟨Z1300,(R Z4770 u78 78),Z1300,Z1300⟩,⟨Z2010,Z5429,Z2010,Z2010⟩,⟨(R u120 Z2908 120),Z6294,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u15 Z603 15),Z4236,Z7321,(R u15 Z603 15)⟩,⟨Z1476,(R (R Z4866 u78 78) u106 106),Z1476,Z1476⟩,⟨(R Z2239 u123 123),(R Z5564 u109 109),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3321,Z6518,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z840 65),Z4414,Z7527,(R u65 Z840 65)⟩,⟨(R Z1601 u96 96),(R Z5142 u86 86),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2472,(R (R Z5763 u106 106) u109 109),Z2472,Z2472⟩,⟨Z3574,Z6760,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3637,Z6794,(R u65 Z28 65)⟩,⟨(R Z916 u86 86),Z4496,Z7683,(R Z916 u86 86)⟩,⟨(R u64 (R u32 Z1625 32) 64),(R Z5176 u86 86),(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5806,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z243,Z3830,Z6940,Z243⟩,⟨Z1155,(R Z4648 u109 109),Z1155,Z1155⟩,⟨(R u117 Z1909 117),(R Z5319 u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2748 117),Z6110,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z459,(R Z4030 u78 78),Z7183,Z459⟩,⟨Z1341,(R Z4794 u78 78),Z1341,Z1341⟩,⟨(R u120 Z2064 120),(R Z5473 u109 109),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z2951 57),Z6358,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z662,Z4306,Z7401,Z662⟩,⟨Z1509,(R Z4896 u78 78),Z1509,Z1509⟩,⟨Z2348,(R Z5667 u106 106),Z2348,Z2348⟩,⟨Z3413,Z6588,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z88,Z3690,Z6834,Z88⟩,⟨(R u4 Z976 4),Z4529,Z7833,(R u4 Z976 4)⟩,⟨Z1734,Z5211,Z1734,Z1734⟩,⟨(R Z2611 u122 122),Z5852,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z323,Z3878,Z7027,Z323⟩,⟨Z1181,Z4690,Z1181,Z1181⟩,⟨Z1954,Z5371,Z1954,Z1954⟩,⟨(R u117 Z2785 117),Z6178,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4149 u86 86) u106 106),Z7234,(R Z541 u79 79)⟩,⟨Z1372,(R Z4817 u78 78),Z1372,Z1372⟩,⟨(R u121 Z2125 121),Z5498,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u124 (R (R Z3102 u122 122) u123 123) 124),Z6422,(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4340 u109 109),Z7439,(R u15 Z707 15)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),(R Z5086 u86 86),(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨Z2364,Z5696,Z2364,Z2364⟩,⟨Z3464,Z6713,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3729,Z6885,(R u68 Z159 68)⟩,⟨(R u68 Z1013 68),(R Z4566 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1815,(R Z5248 u106 106),Z1815,Z1815⟩,⟨(R u120 Z2693 120),Z5990,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u4 Z353 4),Z3966,Z7071,(R u4 Z353 4)⟩,⟨(R u121 Z1268 121),(R (R Z4756 u78 78) u86 86),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1976,Z5401,Z1976,Z1976⟩,⟨(R u117 Z2846 117),Z6234,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z577 68),Z4190,Z7294,(R u68 Z577 68)⟩,⟨(R u124 Z1435 124),(R (R Z4849 u78 78) u106 106),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2198,Z5540,Z2198,Z2198⟩,⟨(R Z3208 u128 128),Z6470,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4388,Z7474,(R u32 (R u15 Z766 15) 32)⟩,⟨(R u15 Z1567 15),(R Z5109 u86 86),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u111 (R Z2448 u109 109) 111),(R Z5730 u109 109),(R u111 (R Z2448 u109 109) 111),(R u111 (R Z2448 u109 109) 111)⟩,⟨Z3534,Z6741,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3783,Z6920,(R u1 Z176 1)⟩,⟨Z1093,Z4613,Z1093,Z1093⟩,⟨(R u68 Z1853 68),(R Z5277 u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2728 53),Z6052,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4005 u78 78),Z7132,(R u65 Z418 65)⟩,⟨Z1311,(R Z4775 u78 78),Z1311,Z1311⟩,⟨(R u111 Z2018 111),Z5445,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u57 Z2914 57),Z6306,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z619,Z4250,Z7343,Z619⟩,⟨Z1485,(R Z4870 u78 78),Z1485,Z1485⟩,⟨Z2264,Z5570,Z2264,Z2264⟩,⟨Z3339,Z6536,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z851 65),Z4470,Z7586,(R u65 Z851 65)⟩,⟨(R Z1605 u79 79),(R (R (R Z5149 u86 86) u106 106) u109 109),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R u111 Z2481 111),(R Z5769 u106 106),(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3581,Z6769,Z3581,Z3581⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3594,Z6779,(R u1 Z16 1)⟩,⟨Z877,Z4477,Z7634,Z877⟩,⟨(R u32 Z1614 32),(R (R Z5157 u86 86) u109 109),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u111 Z2489 111),(R Z5781 u106 106),(R u111 Z2489 111),(R u111 Z2489 111)⟩⟩,⟨⟨(R u65 Z208 65),Z3791,Z6925,(R u65 Z208 65)⟩,⟨Z1102,(R Z4624 u109 109),Z1102,Z1102⟩,⟨(R u68 Z1862 68),(R Z5287 u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2736 53),Z6064,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4012 u78 78) u106 106),Z7159,(R u65 Z428 65)⟩,⟨Z1319,(R Z4782 u78 78),Z1319,Z1319⟩,⟨Z2032,Z5453,Z2032,Z2032⟩,⟨(R u57 Z2926 57),Z6316,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4260,Z7358,(R (R Z650 u78 78) u109 109)⟩,⟨Z1498,(R (R Z4877 u78 78) u109 109),Z1498,Z1498⟩,⟨(R u124 Z2274 124),Z5579,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3355,Z6548,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3649,Z6809,(R u65 Z33 65)⟩,⟨Z940,Z4510,Z7719,Z940⟩,⟨(R u65 Z1692 65),(R Z5185 u86 86),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2580,(R Z5822 u109 109),Z2580,Z2580⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3840,Z6973,(R (R Z275 u78 78) u86 86)⟩,⟨Z1161,Z4666,Z1161,Z1161⟩,⟨Z1933,Z5339,Z1933,Z1933⟩,⟨Z2753,Z6130,Z2753,Z2753⟩⟩,⟨⟨Z469,(R Z4044 u78 78),Z7191,Z469⟩,⟨Z1349,(R Z4802 u78 78),Z1349,Z1349⟩,⟨(R u120 Z2073 120),Z5480,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u57 Z2956 57),Z6372,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z667,Z4312,Z7414,Z667⟩,⟨(R u32 Z1514 32),(R (R Z5065 u86 86) u109 109),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2353,Z5674,Z2353,Z2353⟩,⟨Z3424,Z6610,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3708,Z6844,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z986 4),Z4550,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1765,Z5221,Z1765,Z1765⟩,⟨Z2635,Z5927,Z2635,Z2635⟩⟩,⟨⟨(R Z333 u79 79),Z3883,Z7053,(R Z333 u79 79)⟩,⟨(R Z1205 u56 56),Z4704,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z1962,(R Z5376 u106 106),Z1962,Z1962⟩,⟨(R u53 Z2819 53),Z6194,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4162 u86 86),Z7244,(R u4 Z548 4)⟩,⟨(R Z1389 u123 123),(R Z4824 u78 78),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2147,Z5523,Z2147,Z2147⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6436,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u15 Z716 15),Z4361,Z7449,(R u15 Z716 15)⟩,⟨(R u32 (R u15 Z1556 15) 32),(R (R Z5092 u86 86) u106 106),(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨Z2388,(R Z5708 u106 106),Z2388,Z2388⟩,⟨Z3488,Z6726,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3738,Z6901,(R u68 Z164 68)⟩,⟨(R u53 Z1032 53),(R Z4582 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1825 4),Z5259,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u120 Z2704 120),Z6004,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z3980 u78 78) u86 86),Z7077,(R u68 Z371 68)⟩,⟨(R u121 Z1277 121),(R (R Z4761 u78 78) u86 86),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1996,Z5411,Z1996,Z1996⟩,⟨(R u120 Z2895 120),Z6254,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4214 u106 106),Z7299,(R u68 Z587 68)⟩,⟨Z1469,(R Z4857 u78 78),Z1469,Z1469⟩,⟨Z2219,(R Z5549 u106 106),Z2219,Z2219⟩,⟨(R u64 Z3267 64),Z6496,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),Z4398,Z7492,(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R u15 Z1572 15),(R Z5129 u86 86),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u111 (R (R Z2453 u79 79) u109 109) 111),Z5752,(R u111 (R (R Z2453 u79 79) u109 109) 111),(R u111 (R (R Z2453 u79 79) u109 109) 111)⟩,⟨Z3543,Z6749,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,Z6783,(R u65 Z21 65)⟩,⟨Z888,(R Z4484 u109 109),Z7655,Z888⟩,⟨(R u32 Z1618 32),(R Z5164 u86 86),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2498,(R Z5790 u109 109),Z2498,Z2498⟩⟩,⟨⟨(R u65 Z218 65),Z3800,Z6933,(R u65 Z218 65)⟩,⟨Z1135,(R Z4629 u109 109),Z1135,Z1135⟩,⟨(R u53 Z1874 53),Z5296,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2740 117),Z6072,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z440,(R (R Z4018 u78 78) u109 109),Z7176,Z440⟩,⟨Z1328,(R Z4787 u78 78),Z1328,Z1328⟩,⟨(R Z2055 u56 56),Z5462,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2939 121),Z6326,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z655,Z4278,Z7373,Z655⟩,⟨(R u32 Z1502 32),(R Z4883 u78 78),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u124 Z2287 124),Z5654,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3375,Z6556,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3675,Z6823,(R u4 (R u1 Z37 1) 4)⟩,⟨Z961,(R Z4516 u106 106),Z7750,Z961⟩,⟨(R u65 Z1703 65),Z5196,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2585,(R Z5830 u109 109),Z2585,Z2585⟩⟩,⟨⟨Z281,Z3866,Z6992,Z281⟩,⟨Z1169,Z4673,Z1169,Z1169⟩,⟨Z1942,(R Z5355 u109 109),Z1942,Z1942⟩,⟨(R u53 Z2761 53),Z6146,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4122 u86 86),Z7195,(R (R Z491 u78 78) u106 106)⟩,⟨Z1363,(R Z4806 u78 78),Z1363,Z1363⟩,⟨(R u57 Z2086 57),(R Z5486 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3013 57),Z6402,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z671,Z4326,Z7425,Z671⟩,⟨Z1518,(R Z5073 u86 86),Z1518,Z1518⟩,⟨Z2357,(R Z5680 u109 109),Z2357,Z2357⟩,⟨Z3454,Z6632,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3718,Z6859,(R u4 Z152 4)⟩,⟨(R u68 Z999 68),(R Z4556 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1789,Z5226,Z1789,Z1789⟩,⟨(R Z2661 u123 123),Z5962,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u4 Z340 4),Z3889,Z7059,(R u4 Z340 4)⟩,⟨Z1235,Z4729,Z1235,Z1235⟩,⟨Z1969,Z5388,Z1969,Z1969⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6202,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4170 u86 86),Z7259,(R u4 Z557 4)⟩,⟨(R Z1393 u123 123),(R Z4840 u78 78),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2157,Z5527,Z2157,Z2157⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6454,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),Z4368,Z7456,(R (R u15 Z728 15) u47 47)⟩,⟨(R u32 Z1560 32),(R Z5096 u86 86),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R (R Z2398 u78 78) u109 109),(R Z5716 u106 106),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3501,Z6733,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3758,Z6907,(R u68 Z168 68)⟩,⟨(R u117 Z1067 117),(R Z4587 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1833 4),Z5267,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u124 (R u120 Z2710 120) 124),Z6016,(R u124 (R u120 Z2710 120) 124),(R u124 (R u120 Z2710 120) 124)⟩⟩,⟨⟨(R u68 Z378 68),(R Z3988 u78 78),Z7099,(R u68 Z378 68)⟩,⟨Z1288,(R (R Z4767 u78 78) u86 86),Z1288,Z1288⟩,⟨(R u111 Z2005 111),(R Z5423 u109 109),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u120 Z2904 120),Z6262,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z595,Z4226,Z7303,Z595⟩,⟨Z1473,(R (R Z4861 u78 78) u106 106),Z1473,Z1473⟩,⟨(R u111 Z2226 111),(R Z5559 u109 109),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u64 (R (R Z3285 u56 56) u60 60) 64),Z6508,(R u64 (R (R Z3285 u56 56) u60 60) 64),(R u64 (R (R Z3285 u56 56) u60 60) 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4403,Z7510,(R u1 Z814 1)⟩,⟨Z1594,(R Z5137 u86 86),Z1594,Z1594⟩,⟨(R u64 Z2468 64),(R Z5760 u106 106),(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3568,Z6757,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3619,Z6788,(R u65 Z25 65)⟩,⟨(R Z913 u86 86),Z4490,Z7663,(R Z913 u86 86)⟩,⟨(R u64 (R u32 Z1622 32) 64),(R (R Z5170 u86 86) u109 109),(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5800,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z236,Z3808,Z6937,Z236⟩,⟨Z1151,(R Z4644 u109 109),Z1151,Z1151⟩,⟨(R u117 Z1900 117),Z5312,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2744 117),Z6088,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z452,(R Z4026 u78 78),Z7180,Z452⟩,⟨(R Z1338 u122 122),(R (R Z4791 u78 78) u109 109),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u120 Z2059 120),(R Z5466 u106 106),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2943 121),Z6336,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z659,Z4293,Z7388,Z659⟩,⟨Z1506,(R Z4889 u78 78),Z1506,Z1506⟩,⟨(R Z2319 u47 47),(R (R Z5664 u106 106) u109 109),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3384,Z6578,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3683,Z6829,(R u68 (R u65 Z63 65) 68)⟩,⟨Z968,(R Z4524 u109 109),Z7799,Z968⟩,⟨Z1720,Z5206,Z1720,Z1720⟩,⟨(R Z2607 u122 122),Z5842,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨Z304,Z3875,Z7005,Z304⟩,⟨Z1178,Z4686,Z1178,Z1178⟩,⟨Z1950,Z5361,Z1950,Z1950⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6170,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z517,(R Z4136 u86 86),Z7200,Z517⟩,⟨Z1368,(R Z4814 u78 78),Z1368,Z1368⟩,⟨(R u57 Z2095 57),Z5493,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),Z6414,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨Z677,Z4334,Z7435,Z677⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R Z5080 u86 86) u109 109),(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨Z2361,(R Z5686 u109 109),Z2361,Z2361⟩,⟨Z3460,Z6658,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3725,Z6870,(R u4 Z156 4)⟩,⟨(R u68 Z1008 68),(R Z4562 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1808,Z5233,Z1808,Z1808⟩,⟨Z2670,Z5978,Z2670,Z2670⟩⟩,⟨⟨(R u4 Z347 4),(R Z3903 u86 86),Z7068,(R u4 Z347 4)⟩,⟨(R u57 Z1250 57),(R (R Z4752 u78 78) u86 86),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z1973,(R Z5395 u109 109),Z1973,Z1973⟩,⟨(R u117 Z2843 117),Z6212,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4185 u86 86),Z7274,(R u4 Z564 4)⟩,⟨(R u124 Z1424 124),(R Z4844 u78 78),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2162,(R Z5534 u109 109),Z2162,Z2162⟩,⟨(R (R Z3205 u122 122) u128 128),Z6462,(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨Z758,Z4380,Z7463,Z758⟩,⟨Z1564,(R (R Z5105 u86 86) u106 106),Z1564,Z1564⟩,⟨(R u111 Z2433 111),(R Z5725 u109 109),(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3530,Z6738,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3778,Z6911,(R u68 Z172 68)⟩,⟨Z1082,Z4594,Z1082,Z1082⟩,⟨(R u4 Z1838 4),(R Z5272 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2725 53),Z6038,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z3996 u78 78),Z7124,(R u1 Z392 1)⟩,⟨Z1302,(R Z4772 u78 78),Z1302,Z1302⟩,⟨(R u111 Z2012 111),Z5430,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R (R u120 Z2909 120) u128 128),Z6298,(R (R u120 Z2909 120) u128 128),(R (R u120 Z2909 120) u128 128)⟩⟩,⟨⟨Z609,Z4245,Z7323,Z609⟩,⟨Z1478,(R (R Z4867 u78 78) u106 106),Z1478,Z1478⟩,⟨Z2242,(R Z5565 u109 109),Z2242,Z2242⟩,⟨Z3331,Z6520,Z3331,Z3331⟩⟩,⟨⟨(R u65 Z843 65),Z4416,Z7570,(R u65 Z843 65)⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z5146 u86 86),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u64 Z2473 64),(R (R Z5766 u106 106) u109 109),(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3575,Z6764,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3641,Z6795,(R u65 Z29 65)⟩,⟨Z917,Z4505,Z7693,Z917⟩,⟨(R u64 (R u32 Z1626 32) 64),(R Z5177 u86 86),(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5809,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z248,Z3833,Z6942,Z248⟩,⟨Z1156,Z4650,Z1156,Z1156⟩,⟨(R u117 Z1913 117),Z5326,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2749 117),Z6114,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z461,(R Z4032 u78 78),Z7184,Z461⟩,⟨Z1343,(R Z4797 u78 78),Z1343,Z1343⟩,⟨(R u120 Z2066 120),Z5474,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u57 Z2952 57),Z6362,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z663,Z4308,Z7402,Z663⟩,⟨Z1510,(R Z4897 u78 78),Z1510,Z1510⟩,⟨Z2349,(R Z5670 u106 106),Z2349,Z2349⟩,⟨Z3415,Z6594,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3691,Z6835,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z978 4),Z4530,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1760 u106 106),(R Z5212 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2613,Z5855,Z2613,Z2613⟩⟩,⟨⟨(R Z328 u79 79),Z3879,Z7037,(R Z328 u79 79)⟩,⟨Z1182,Z4692,Z1182,Z1182⟩,⟨Z1955,Z5372,Z1955,Z1955⟩,⟨(R u117 Z2787 117),Z6182,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z543,(R (R Z4150 u86 86) u106 106),Z7238,Z543⟩,⟨Z1373,(R (R Z4818 u78 78) u109 109),Z1373,Z1373⟩,⟨(R (R Z2131 u106 106) u109 109),Z5501,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R (R u124 (R Z3103 u123 123) 124) u128 128),Z6424,(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u15 Z708 15),Z4342,Z7440,(R u15 Z708 15)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),(R Z5087 u86 86),(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨Z2365,Z5697,Z2365,Z2365⟩,⟨Z3465,Z6715,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3732,Z6886,(R u68 Z160 68)⟩,⟨(R u68 Z1015 68),(R Z4569 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1816,Z5249,Z1816,Z1816⟩,⟨(R u124 Z2694 124),Z5994,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u68 Z361 68),Z3967,Z7072,(R u68 Z361 68)⟩,⟨(R u121 Z1270 121),(R (R Z4757 u78 78) u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1977,Z5402,Z1977,Z1977⟩,⟨(R u117 Z2847 117),Z6236,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z580 68),Z4194,Z7295,(R u68 Z580 68)⟩,⟨(R u124 Z1436 124),(R Z4850 u78 78),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R Z2210 u47 47),(R Z5542 u106 106),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3211,Z6474,Z3211,Z3211⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z4390 u109 109),Z7475,(R u32 (R u15 Z768 15) 32)⟩,⟨Z1568,(R Z5110 u86 86),Z1568,Z1568⟩,⟨(R u111 (R (R Z2449 u79 79) u109 109) 111),(R Z5731 u109 109),(R u111 (R (R Z2449 u79 79) u109 109) 111),(R u111 (R (R Z2449 u79 79) u109 109) 111)⟩,⟨Z3536,Z6742,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3784,Z6921,(R u1 Z180 1)⟩,⟨Z1097,Z4614,Z1097,Z1097⟩,⟨(R u68 Z1854 68),Z5279,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2729 53),Z6054,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4006 u78 78),Z7133,(R u65 Z421 65)⟩,⟨Z1313,(R (R Z4776 u78 78) u109 109),Z1313,Z1313⟩,⟨(R u111 Z2021 111),(R Z5446 u109 109),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u57 Z2917 57),Z6308,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4251,Z7349,(R (R Z646 u78 78) u79 79)⟩,⟨Z1487,(R Z4871 u78 78),Z1487,Z1487⟩,⟨(R Z2265 u60 60),Z5571,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3341,Z6538,Z3341,Z3341⟩⟩,⟨⟨Z859,Z4472,Z7593,Z859⟩,⟨(R u64 (R u32 Z1610 32) 64),(R (R Z5150 u86 86) u106 106),(R u64 (R u32 Z1610 32) 64),(R u64 (R u32 Z1610 32) 64)⟩,⟨(R u111 Z2482 111),(R Z5772 u106 106),(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3585,Z6770,Z3585,Z3585⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34865 ok34865)

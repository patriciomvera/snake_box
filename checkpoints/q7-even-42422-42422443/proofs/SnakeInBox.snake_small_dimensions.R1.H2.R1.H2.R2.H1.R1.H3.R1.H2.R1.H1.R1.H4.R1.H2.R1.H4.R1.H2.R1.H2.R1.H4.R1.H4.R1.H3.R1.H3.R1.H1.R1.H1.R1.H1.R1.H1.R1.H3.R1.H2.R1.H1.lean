import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s19864 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 138553901154406) (lf 155659) (lf 155659)) (node (lf 8707709976289488486564) (lf 107762206408726) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 6241853509) (lf 16980549813)) (node (node (lf 5436088337) (lf 138552290541646) (lf 5436088337) (lf 5436088337)) (node (lf 103916265447573) (lf 103365904662576) (lf 103916265447573) (lf 103916265447573)) (lf 53332690001951) (lf 17114710206)) (node (node (lf 1270031589404983306) (lf 6493929530858903093260) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 8523341871) (lf 120960775323736) (lf 8523341871) (lf 8523341871)) (lf 66527500754985) (lf 3457357)) (node (node (lf 125906229502117) (lf 6936768483318561112078) (lf 125906229502117) (lf 125906229502117)) (lf 1663051) (lf 7584211023) (lf 3506557))) (node (node (node (lf 1188989886728962064) (lf 139648580960286) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 97318524477583) (lf 12616957978) (lf 97318524477583) (lf 97318524477583)) (lf 103367511432038939215151174) (lf 17114783975)) (node (node (lf 3422724115) (lf 139653278580836) (lf 3422724115) (lf 3422724115)) (node (lf 11437512784544570687526) (lf 972878680890736696) (lf 11437512784544570687526) (lf 11437512784544570687526)) (lf 53332689952801) (lf 3260685)) (node (node (lf 34636696870927) (lf 792710506539778060) (lf 34636696870927) (lf 34636696870927)) (lf 14161584323) (lf 136904835899593) (lf 3178841)) (node (node (lf 2751782949) (lf 108861181181966) (lf 2751782949) (lf 2751782949)) (lf 12249124504285399777292) (lf 17114718383) (lf 136350046027806))) (node (node (node (lf 13624270987) (lf 138550008840236) (lf 13624270987) (lf 13624270987)) (node (lf 97318524526737) (lf 855771896439357472) (lf 97318524526737) (lf 97318524526737)) (lf 8120901719) (lf 1121531563521933528)) (node (node (lf 10256777031044749778962) (lf 9371981935014948159574) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 1116994424494424216) (lf 12617236540) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 827491) (lf 3244315)) (node (node (lf 1297054836638023696) (lf 107761535320076) (lf 1297054836638023696) (lf 1297054836638023696)) (lf 12027736550504451858498) (lf 811051) (lf 3408231)) (node (node (lf 12416589993) (lf 107762072190996) (lf 12416589993) (lf 12416589993)) (lf 1071971074416656526) (lf 1085498367650955440) (lf 139650057355316))) (node (node (node (lf 113811198697611) (lf 131953475846196) (lf 113811198697611) (lf 113811198697611)) (node (lf 12148170915) (lf 6789194543922755797030) (lf 12148170915) (lf 12148170915)) (lf 9150593986187843141784) (lf 139104127525053)) (node (node (lf 5972893717) (lf 13959454800) (lf 5972893717) (lf 5972893717)) (node (lf 103916399665325) (lf 120959433146436) (lf 103916399665325) (lf 103916399665325)) (lf 57731273252903) (lf 3424567)) (node (node (lf 11476983971) (lf 5903633721598635327502) (lf 11476983971) (lf 11476983971)) (lf 5973286981) (lf 925805) (lf 3424627)) (node (node (lf 12550758539) (lf 90170020102166) (lf 12550758539) (lf 12550758539)) (lf 1008921229322158224) (lf 1728691) (lf 123159127523406)))) (node (node (node (node (lf 548899) (lf 138555109113976) (lf 548899) (lf 548899)) (node (lf 8707709976289488437388) (lf 972859989193064470) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 6241689621) (lf 8121147495)) (node (node (lf 11879456911) (lf 136353804124246) (lf 11879456911) (lf 11879456911)) (node (lf 103915996881045) (lf 108863462883376) (lf 103915996881045) (lf 103915996881045)) (lf 69825364418639) (lf 3416479)) (node (node (lf 18144022454295) (lf 82472767504396) (lf 18144022454295) (lf 18144022454295)) (node (lf 140200551866543) (lf 15570108510) (lf 140200551866543) (lf 140200551866543)) (lf 66527500738601) (lf 3457359)) (node (node (lf 1026919682631073957) (lf 6936804512115580141582) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 13893197963) (lf 7449927727) (lf 3441023))) (node (node (node (lf 1384601) (lf 9298086841542593069086) (lf 1384601) (lf 1384601)) (node (lf 105015105872015) (lf 12751192090) (lf 105015105872015) (lf 105015105872015)) (lf 119311441748167) (lf 2039929)) (node (node (lf 12013707411) (lf 139654083887216) (lf 12013707411) (lf 12013707411)) (node (lf 8120639541) (lf 127555697705016) (lf 8120639541) (lf 8120639541)) (lf 53332287299617) (lf 3260687)) (node (node (lf 52228882882575) (lf 7969822179145682452492) (lf 52228882882575) (lf 52228882882575)) (lf 598085) (lf 9150666052579048063176) (lf 3342687)) (node (node (lf 3825541157) (lf 9530228750) (lf 3825541157) (lf 3825541157)) (lf 52232238784527) (lf 13577312605488510992464) (lf 102266124582956))) (node (node (node (lf 9664831626) (lf 117659421818926) (lf 9664831626) (lf 9664831626)) (node (lf 132503030833321) (lf 114359947362336) (lf 132503030833321) (lf 132503030833321)) (lf 103972048137830297584074776) (lf 1121531562716496056)) (node (node (lf 86871620378770) (lf 10738229280) (lf 86871620378770) (lf 86871620378770)) (node (lf 105016045559987) (lf 936853182406590526) (lf 105016045559987) (lf 105016045559987)) (lf 1859779) (lf 3244321)) (node (node (lf 123705863954577) (lf 936825694615896076) (lf 123705863954577) (lf 123705863954577)) (lf 127008023109831) (lf 1941707) (lf 3228009)) (node (node (lf 3959791659) (lf 114359142055956) (lf 3959791659) (lf 3959791659)) (lf 6510223439) (lf 811059) (lf 136351925076026))) (node (node (node (lf 927837190414786698) (lf 117660227125306) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 837768498751226002) (lf 96768163708966) (lf 837768498751226002) (lf 837768498751226002)) (lf 1802442) (lf 139104060407996)) (node (node (lf 10268893333) (lf 15235481688) (lf 10268893333) (lf 10268893333)) (node (lf 103916332548268) (lf 8560226107782356140102) (lf 103916332548268) (lf 103916332548268)) (lf 131407277777063) (lf 3359035)) (node (node (lf 1351717) (lf 82472901722126) (lf 1351717) (lf 1351717)) (lf 7047159881) (lf 1024109) (lf 3252619)) (node (node (lf 26941055082509) (lf 7674638250666331865110) (lf 26941055082509) (lf 26941055082509)) (lf 1080987069898621072) (lf 8121131109) (lf 139651802185806)))) (node (node (node (node (lf 1597579) (lf 102265185058846) (lf 1597579) (lf 1597579)) (node (lf 26941189316623) (lf 127553416003606) (lf 26941189316623) (lf 26941189316623)) (lf 1761367) (lf 8523800663)) (node (node (lf 14026940557) (lf 131956428636256) (lf 14026940557) (lf 14026940557)) (node (lf 9002839869819446395028) (lf 120958090969136) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 12913153249393488019486) (lf 3178761)) (node (node (lf 34636831121431) (lf 87970325725196) (lf 34636831121431) (lf 34636831121431)) (lf 139650796044462) (lf 136905372803303) (lf 3342673)) (node (node (lf 127005338443943) (lf 855762000834707470) (lf 127005338443943) (lf 127005338443943)) (lf 6241787973) (lf 16175194343) (lf 95668115193886))) (node (node (node (lf 1138699) (lf 9298239963929923944478) (lf 1138699) (lf 1138699)) (node (lf 8781505959783715651726) (lf 15570108442) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 135804250415255) (lf 13872496543863466033208)) (node (node (lf 1220629) (lf 8412724217184495861838) (lf 1220629) (lf 1220629)) (node (lf 11511308765289616048152) (lf 107764756545596) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 123709890896033) (lf 3277077)) (node (node (lf 105014166282391) (lf 7231970430594467725324) (lf 105014166282391) (lf 105014166282391)) (lf 13423386818) (lf 9150666052579047833768) (lf 3490145)) (node (node (lf 7046897705) (lf 6493974571253223391252) (lf 7046897705) (lf 7046897705)) (lf 100949364644899552838074382) (lf 132507191877809) (lf 117659421818926))) (node (node (node (lf 43433863667727) (lf 139649654702126) (lf 43433863667727) (lf 43433863667727)) (node (lf 1080961229026328720) (lf 10738188320) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 136903762043081) (lf 1007675)) (node (node (lf 117658348609682) (lf 11812167728) (lf 117658348609682) (lf 117658348609682)) (node (lf 104466222637226) (lf 12751454270) (lf 104466222637226) (lf 104466222637226)) (lf 107598678076773038304280644) (lf 3326247)) (node (node (lf 123156108132496) (lf 8560262104693537964044) (lf 123156108132496) (lf 123156108132496)) (lf 1035945575865450695) (lf 1958059) (lf 3285391)) (node (node (lf 11745468587) (lf 127553281785876) (lf 11745468587) (lf 11745468587)) (lf 7584096337) (lf 2007267) (lf 1835104))) (node (node (node (lf 1140973581) (lf 138550948364346) (lf 1140973581) (lf 1140973581)) (node (lf 31339638464533) (lf 104464745218086) (lf 31339638464533) (lf 31339638464533)) (lf 794717) (lf 14093884496544902529086)) (node (node (lf 10805780629) (lf 5903597691702104670220) (lf 10805780629) (lf 10805780629)) (node (lf 1564735) (lf 13288325190) (lf 1564735) (lf 1564735)) (lf 9076870068535266394278) (lf 3522875)) (node (node (lf 10773348927599102173218) (lf 7674566188674247294990) (lf 10773348927599102173218) (lf 10773348927599102173218)) (lf 15638012103) (lf 16980517101) (lf 3449251)) (node (node (lf 97318390292621) (lf 101165136543766) (lf 97318390292621) (lf 97318390292621)) (lf 679955) (lf 1024117) (lf 136353804124246)))) (node (node (node (node (lf 106663500726410) (lf 123155906297886) (lf 106663500726410) (lf 106663500726410)) (node (lf 91277957943849737030778894) (lf 10737680410) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 48934106488855) (lf 974935)) (node (node (lf 7674638256168252850316) (lf 126459138850916) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4228325415) (lf 8560136028093227171896) (lf 4228325415) (lf 4228325415)) (lf 53332690051153) (lf 3326217)) (node (node (lf 52231030448159) (lf 91268860657676) (lf 52231030448159) (lf 52231030448159)) (lf 1597507) (lf 136904835915945) (lf 3490133)) (node (node (lf 126455112851618) (lf 882783598598979598) (lf 126455112851618) (lf 126455112851618)) (lf 6241689613) (lf 17114718439) (lf 117658348077086))) (node (node (node (lf 9597722763) (lf 113261241024556) (lf 9597722763) (lf 9597722763)) (node (lf 62125695688749) (lf 101165807632416) (lf 62125695688749) (lf 62125695688749)) (lf 1108004270018969750) (lf 136905641238745)) (node (node (lf 12080816274) (lf 9298239990318203011150) (lf 12080816274) (lf 12080816274)) (node (lf 136351858458792) (lf 114361826410556) (lf 136351858458792) (lf 136351858458792)) (lf 123709823844512) (lf 3277079)) (node (node (lf 104464343359638) (lf 103363488743436) (lf 104464343359638) (lf 104464343359638)) (lf 1630279) (lf 892971) (lf 3424613)) (node (node (lf 15637749927) (lf 96766955749396) (lf 15637749927) (lf 15637749927)) (lf 131405666967695) (lf 1085498367919587536) (lf 102266661453876))) (node (node (node (lf 96216999387275) (lf 113261777895476) (lf 96216999387275) (lf 96216999387275)) (node (lf 434227) (lf 103365099356196) (lf 434227) (lf 434227)) (lf 1117015867454570696) (lf 14020088513050675216444)) (node (node (lf 3825410071) (lf 12617277500) (lf 3825410071) (lf 3825410071)) (node (lf 33539064504365) (lf 108864805060676) (lf 33539064504365) (lf 33539064504365)) (lf 9003074085041039229092) (lf 3244337)) (node (node (lf 2617548835) (lf 127552744914956) (lf 2617548835) (lf 2617548835)) (lf 5436416071) (lf 1071986468854513834) (lf 3457393)) (node (node (lf 11745452195) (lf 7010483406417541988374) (lf 11745452195) (lf 11745452195)) (lf 132505178595473) (lf 2023635) (lf 2031736))) (node (node (node (lf 2214731789) (lf 123159127523406) (lf 2214731789) (lf 2214731789)) (node (lf 101716973740197) (lf 114360350015526) (lf 101716973740197) (lf 101716973740197)) (lf 16980386013) (lf 140204310388927)) (node (node (lf 14563942553) (lf 7674512144379207122956) (lf 14563942553) (lf 14563942553)) (node (lf 34638576082975) (lf 118761215164496) (lf 34638576082975) (lf 34638576082975)) (lf 62129454243941) (lf 3227975)) (node (node (lf 125906229436579) (lf 6936714440123032567822) (lf 125906229436579) (lf 125906229436579)) (lf 14564335817) (lf 16980484269) (lf 3391869)) (node (node (lf 130304812916909) (lf 846759199626461206) (lf 130304812916909) (lf 130304812916909)) (lf 1728707) (lf 16980582645) (lf 126459138850916))))) (node (node (node (node (node (lf 286731) (lf 139653412798566) (lf 286731) (lf 286731)) (node (lf 8707655931444491223180) (lf 891795195900248086) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 6241853461) (lf 16443547829)) (node (node (lf 5436219409) (lf 139651802185806) (lf 5436219409) (lf 5436219409)) (node (lf 101716973625493) (lf 104465416306736) (lf 101716973625493) (lf 101716973625493)) (lf 69825498701903) (lf 140204243271870)) (node (node (lf 1270046982769172498) (lf 7674521151578461880332) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 8523341855) (lf 14496284760) (lf 8523341855) (lf 8523341855)) (lf 66528037642341) (lf 3490125)) (node (node (lf 810742502202319010) (lf 7674638246268285353998) (lf 810742502202319010) (lf 810742502202319010)) (lf 647243) (lf 7584210991) (lf 3359103))) (node (node (node (lf 1253521) (lf 8486430102297896402974) (lf 1253521) (lf 1253521)) (node (lf 131403519221927) (lf 882809985133166618) (lf 131403519221927) (lf 131403519221927)) (lf 103367511432038939215151126) (lf 17114783959)) (node (node (lf 5570207763) (lf 138553901154406) (lf 5570207763) (lf 5570207763)) (node (lf 11437512784544167936022) (lf 118759604551736) (lf 11437512784544167936022) (lf 11437512784544167936022)) (lf 53332555800657) (lf 3162383)) (node (node (lf 52228882915343) (lf 96766418878476) (lf 52228882915343) (lf 52228882915343)) (lf 14161600707) (lf 136904835899561) (lf 3227993)) (node (node (lf 3288670247) (lf 114358739402766) (lf 3288670247) (lf 3288670247)) (lf 1695823) (lf 16040714415) (lf 138549069316126))) (node (node (node (lf 909820592747806859) (lf 139649520484396) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 132503030849709) (lf 104464342564896) (lf 132503030849709) (lf 132503030849709)) (lf 66526963769431) (lf 1121531563521933496)) (node (node (lf 87421443301523) (lf 9372081014206750490710) (lf 87421443301523) (lf 87421443301523)) (node (lf 1531963) (lf 127555966140476) (lf 1531963) (lf 1531963)) (lf 843875) (lf 3277083)) (node (node (lf 10625756950164884619280) (lf 7969885229540465754124) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 12027736550504854519879) (lf 614443) (lf 3424615)) (node (node (lf 15637815465) (lf 891794096388620308) (lf 15637815465) (lf 15637815465)) (lf 1071971074416623758) (lf 1085497268139327664) (lf 1523770))) (node (node (node (lf 113811198828687) (lf 138550545711156) (lf 113811198828687) (lf 113811198828687)) (node (lf 12148170899) (lf 6936768496512700645414) (lf 12148170899) (lf 12148170899)) (lf 1117015867454455960) (lf 139104597410012)) (node (node (lf 3825475609) (lf 15235416144) (lf 3825475609) (lf 3825475609)) (node (lf 139100906021045) (lf 13154107460) (lf 139100906021045) (lf 139100906021045)) (lf 108203214782563847118798918) (lf 3473719)) (node (node (lf 12013854883) (lf 6936651389728249266190) (lf 12013854883) (lf 12013854883)) (lf 7047028805) (lf 8389501029) (lf 3473779)) (node (node (lf 1417261) (lf 91269531746326) (lf 1417261) (lf 1417261)) (lf 1080978823360086160) (lf 1108019663920054450) (lf 125358150811726)))) (node (node (node (node (lf 1161964990027153418) (lf 139654620758136) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 1433647) (lf 118757322850326) (lf 1433647) (lf 1433647)) (lf 12544308438262711205956) (lf 8121147479)) (node (node (lf 14026940559) (lf 138552827412566) (lf 14026940559) (lf 14026940559)) (node (lf 6936804533563976614036) (lf 936845485825196080) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 52232641437727) (lf 3514795)) (node (node (lf 18144022454287) (lf 855760899175301132) (lf 18144022454287) (lf 18144022454287)) (lf 140200551866527) (lf 66528037642281) (lf 3490127)) (node (node (lf 1368103) (lf 101164599672846) (lf 1368103) (lf 1368103)) (lf 1663171) (lf 8523735119) (lf 3473791))) (node (node (node (lf 1646745) (lf 9371873817837565493278) (lf 1646745) (lf 1646745)) (node (lf 7010555477762724118670) (lf 13959299098) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 119311441748119) (lf 66527500640313)) (node (node (lf 14161191059) (lf 139654889193596) (lf 14161191059) (lf 14161191059)) (node (lf 8120639529) (lf 7231979464182001549372) (lf 8120639529) (lf 8120639529)) (lf 12986944728738600517712) (lf 3326223)) (node (node (lf 52231030431767) (lf 828739303558807564) (lf 52231030431767) (lf 52231030431767)) (lf 6778593349) (lf 9150666052579048063144) (lf 3375457)) (node (node (lf 7046766629) (lf 127552879132686) (lf 7046766629) (lf 7046766629)) (lf 52232104501263) (lf 13577312605488510992432) (lf 1409068))) (node (node (node (lf 11543879818) (lf 123156980039726) (lf 11543879818) (lf 11543879818)) (node (lf 132503030833297) (lf 972865486751203360) (lf 132503030833297) (lf 132503030833297)) (lf 123709622509769) (lf 1121530463204868280)) (node (node (lf 963857191877664914) (lf 15235055652) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 105015911276715) (lf 114361960628286) (lf 105015911276715) (lf 105015911276715)) (lf 1859747) (lf 3277089)) (node (node (lf 88521290481808) (lf 114358605185036) (lf 88521290481808) (lf 88521290481808)) (lf 963883583378350274) (lf 1941675) (lf 3391851)) (node (node (lf 3959808043) (lf 118757188632596) (lf 3959808043) (lf 3959808043)) (lf 7583965263) (lf 679987) (lf 139650460008506))) (node (node (node (lf 927837191354318991) (lf 126456320278586) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1482805) (lf 8560118003799113007142) (lf 1482805) (lf 1482805)) (lf 14765670602) (lf 1139544861982818492)) (node (node (lf 10805780631) (lf 14764761180) (lf 10805780631) (lf 10805780631)) (node (lf 138551150198964) (lf 114362497499206) (lf 138551150198964) (lf 138551150198964)) (lf 128108608413863) (lf 3391803)) (node (node (lf 55528894341157) (lf 720654007852548110) (lf 55528894341157) (lf 55528894341157)) (lf 13490512069) (lf 8389500973) (lf 3375481)) (node (node (lf 33538393350157) (lf 96767089967126) (lf 33538393350157) (lf 33538393350157)) (lf 1728595) (lf 991349) (lf 125358687682646)))) (node (node (node (node (lf 1335443) (lf 7600896314765679738910) (lf 1335443) (lf 1335443)) (node (lf 34637904994319) (lf 792721498568917018) (lf 34637904994319) (lf 34637904994319)) (lf 48934106587207) (lf 1040503)) (node (node (lf 11879587985) (lf 136354475212896) (lf 11879587985) (lf 11879587985)) (node (lf 9002857884217955877012) (lf 11811930160) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 105785658228184424395685918) (lf 3211529)) (node (node (lf 52229017165847) (lf 90169349013516) (lf 52229017165847) (lf 52229017165847)) (lf 139650796044446) (lf 132506789404873) (lf 3375445)) (node (node (lf 127005338427555) (lf 104463134605326) (lf 127005338427555) (lf 127005338427555)) (lf 5436383245) (lf 17114734831) (lf 102265185058846))) (node (node (node (lf 1006739467) (lf 9372026940224896368670) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959783715618958) (lf 91270202834976) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1108004270019068102) (lf 136905775456473)) (node (node (lf 1243022086067363858) (lf 9371972923417646891086) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 136901614280873) (lf 7969885255928744820796) (lf 136901614280873) (lf 136901614280873)) (lf 123709622460577) (lf 3162391)) (node (node (lf 105014166282383) (lf 7674692288364302270476) (lf 105014166282383) (lf 105014166282383)) (lf 125357748953282) (lf 9150666052578913616040) (lf 3514795)) (node (node (lf 11342766245) (lf 87970862596116) (lf 11342766245) (lf 11342766245)) (lf 114912858300559) (lf 132507057856721) (lf 126455514972206))) (node (node (node (lf 9961448981879765196810) (lf 9298086850338686091310) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 1080961229026295952) (lf 127554087092256) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 136903762043033) (lf 2072701)) (node (node (lf 1253401) (lf 972878681226281016) (lf 1253401) (lf 1253401)) (node (lf 103366643826858) (lf 7674737355146901635140) (lf 103366643826858) (lf 103366643826858)) (lf 107598678076771388835266596) (lf 3457327)) (node (node (lf 1008894837821472912) (lf 118756651761676) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 1035945575865442498) (lf 1859787) (lf 3375473)) (node (node (lf 11611234467) (lf 720658405899059222) (lf 11611234467) (lf 11611234467)) (lf 101553901350691461298454544) (lf 2007251) (lf 1867876))) (node (node (node (lf 2214731791) (lf 139650460008506) (lf 2214731791) (lf 2214731791)) (node (lf 93091568025198314593337380) (lf 891803991993270310) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 8389402717) (lf 14093884496544902398014)) (node (node (lf 12416393365) (lf 6493893502061884063756) (lf 12416393365) (lf 12416393365)) (node (lf 4228341807) (lf 127556637229126) (lf 4228341807) (lf 4228341807)) (lf 8781695141208057757862) (lf 3350935)) (node (node (lf 10773348927599370608674) (lf 7969714093854136991758) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 14027399365) (lf 16175177901) (lf 3187075)) (node (node (lf 103915728511141) (lf 7305757412386998288406) (lf 103915728511141) (lf 103915728511141)) (lf 1761491) (lf 8389566517) (lf 138552827412566)))) (node (node (node (node (lf 204817) (lf 126454441230366) (lf 204817) (lf 204817)) (node (lf 97318524510375) (lf 11140382746) (lf 97318524510375) (lf 97318524510375)) (lf 52232641470487) (lf 17114800375)) (node (node (lf 1204243) (lf 131956697071716) (lf 1204243) (lf 1204243)) (node (lf 4228325399) (lf 103366441533496) (lf 4228325399) (lf 4228325399)) (lf 53332690051105) (lf 3178765)) (node (node (lf 17044242358287) (lf 7231916387398939181068) (lf 17044242358287) (lf 17044242358287)) (lf 4765294659) (lf 136905372803301) (lf 3408215)) (node (node (lf 126455515512999) (lf 107761669537806) (lf 126455515512999) (lf 126455515512999)) (lf 12249124504285802479684) (lf 16040911055) (lf 125354929586206))) (node (node (node (lf 11476770955) (lf 117659287601196) (lf 11476770955) (lf 11476770955)) (node (lf 11215841098488869093392) (lf 103364830920736) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1108003719927611542) (lf 136905641238713)) (node (node (lf 12080840853) (lf 9372081009808703979598) (lf 12080840853) (lf 12080840853)) (node (lf 136351858458776) (lf 972880879913992252) (lf 136351858458776) (lf 136351858458776)) (lf 123709823778976) (lf 3326231)) (node (node (lf 104464343359630) (lf 7969849200743446724620) (lf 104464343359630) (lf 104464343359630)) (lf 56630687948871) (lf 909411) (lf 3457381)) (node (node (lf 11879653541) (lf 101165002326036) (lf 11879653541) (lf 11879653541)) (lf 113813078204559) (lf 1085498367919587504) (lf 1474612))) (node (node (node (lf 96217938927759) (lf 123157382692916) (lf 96217938927759) (lf 96217938927759)) (node (lf 3959857203) (lf 108862657576996) (lf 3959857203) (lf 3959857203)) (lf 1008925627905540248) (lf 114852565098911132447113276)) (node (node (lf 5972893719) (lf 12617474108) (lf 5972893719) (lf 5972893719)) (node (lf 68723570860085) (lf 936856480941473860) (lf 68723570860085) (lf 68723570860085)) (lf 9003056068993060733092) (lf 3260721)) (node (node (lf 11208532131) (lf 6936642382528994508814) (lf 11208532131) (lf 11208532131)) (lf 5973286983) (lf 1941613) (lf 3482023)) (node (node (lf 12550791339) (lf 7969714098252183502870) (lf 12550791339) (lf 12550791339)) (lf 132506252353737) (lf 2023603) (lf 2064508))) (node (node (node (lf 3288473613) (lf 126457662455886) (lf 3288473613) (lf 3288473613)) (node (lf 101716973740181) (lf 7674674293757002055728) (lf 101716973740181) (lf 101716973740181)) (lf 16913268957) (lf 17114775790)) (node (node (lf 14564139161) (lf 7969660049559096819724) (lf 14564139161) (lf 14564139161)) (node (lf 69823216705583) (lf 120960238452816) (lf 69823216705583) (lf 69823216705583)) (lf 66527500755045) (lf 3260743)) (node (node (lf 99517413531813) (lf 6936723447322287325198) (lf 99517413531813) (lf 99517413531813)) (lf 15638077641) (lf 1957999) (lf 3416479)) (node (node (lf 130304007577741) (lf 103364159832086) (lf 130304007577741) (lf 130304007577741)) (lf 1728659) (lf 16712114405) (lf 138553766936676))))) (node (node (node (node (node (lf 548875) (lf 138554572243056) (lf 548875) (lf 548875)) (node (lf 8707709976289488486540) (lf 936831192174034966) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 5973254165) (lf 1135043461982748852)) (node (node (lf 9731956877) (lf 123159664394326) (lf 9731956877) (lf 9731956877)) (node (lf 134702591025317) (lf 107763951239216) (lf 134702591025317) (lf 134702591025317)) (lf 53332689936415) (lf 3162371)) (node (node (lf 1270046982769172490) (lf 7969669056758351577100) (lf 1270046982769172490) (lf 1270046982769172490)) (node (lf 69823216607263) (lf 127557845188696) (lf 69823216607263) (lf 69823216607263)) (lf 62129454227497) (lf 3408207)) (node (node (lf 1026915284316102818) (lf 792711606051405838) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 13893198019) (lf 8523735143) (lf 3383707))) (node (node (node (lf 1384593) (lf 8855364983772758523934) (lf 1384593) (lf 1384593)) (node (lf 105015240155279) (lf 936853181466918938) (lf 105015240155279) (lf 105015240155279)) (lf 103367511405016791359471638) (lf 16577781975)) (node (node (lf 1812127763) (lf 136355548954736) (lf 1812127763) (lf 1812127763)) (node (lf 1515577) (lf 120958627840056) (lf 1515577) (lf 1515577)) (lf 53332555800609) (lf 3211535)) (node (node (lf 52231030431771) (lf 7231952416195958210572) (lf 52231030431771) (lf 52231030431771)) (lf 14161633475) (lf 136905372803273) (lf 3277145)) (node (node (lf 3825541159) (lf 972855591146553358) (lf 3825541159) (lf 3825541159)) (lf 52232238784583) (lf 1974385) (lf 139648580960286))) (node (node (node (lf 1155085) (lf 102266258800686) (lf 1155085) (lf 1155085)) (node (lf 132503030849705) (lf 107762877497376) (lf 132503030849705) (lf 132503030849705)) (lf 8120967257) (lf 1121531563521802424)) (node (node (lf 118208171548823) (lf 9298194966416557129828) (lf 118208171548823) (lf 118208171548823)) (node (lf 34638710399019) (lf 891817186132803646) (lf 34638710399019) (lf 34638710399019)) (lf 1876195) (lf 3178785)) (node (node (lf 1297089471455625232) (lf 108861046964236) (lf 1297089471455625232) (lf 1297089471455625232)) (lf 127007486189767) (lf 109412288176133264657432618) (lf 3457383)) (node (node (lf 15637881001) (lf 108861583835156) (lf 15637881001) (lf 15637881001)) (lf 1071970524325265550) (lf 974947) (lf 113262180548666))) (node (node (node (lf 783713206245908618) (lf 139650057355316) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12550824099) (lf 7674638259462424887334) (lf 12550824099) (lf 12550824099)) (lf 14765670602) (lf 139104597409980)) (node (node (lf 5972959257) (lf 13959651408) (lf 5972959257) (lf 5972959257)) (node (lf 139100906021037) (lf 127556503011396) (lf 139100906021037) (lf 139100906021037)) (lf 108203214782563847118798886) (lf 3522871)) (node (node (lf 12013887651) (lf 7969669057857863204878) (lf 12013887651) (lf 12013887651)) (lf 5973352521) (lf 893029) (lf 3506547)) (node (node (lf 26941055131661) (lf 6789194535126662774806) (lf 26941055131661) (lf 26941055131661)) (lf 1080987069898670224) (lf 2007157) (lf 126457662455886)))) (node (node (node (node (lf 1204363) (lf 94568603549726) (lf 1204363) (lf 1204363)) (node (lf 26941189349391) (lf 120956346138646) (lf 26941189349391) (lf 26941189349391)) (lf 12544308438262711205908) (lf 991351)) (node (node (lf 10805715085) (lf 139652339056726) (lf 10805715085) (lf 10805715085)) (node (lf 9002857885867424759972) (lf 114361021104176) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 69825364418591) (lf 3547567)) (node (node (lf 52229017165851) (lf 6493974566855176880140) (lf 52229017165851) (lf 52229017165851)) (lf 140200551768223) (lf 108807751488355205353373736) (lf 3244369)) (node (node (lf 6912598055) (lf 846754801579950094) (lf 6912598055) (lf 6912598055)) (lf 1663115) (lf 8523735087) (lf 3506559))) (node (node (node (lf 1646761) (lf 9298122870339612098590) (lf 1646761) (lf 1646761)) (node (lf 8781505959783715651750) (lf 14764703770) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 135804250415303) (lf 13872496543863466164312)) (node (node (lf 12013723795) (lf 8486466157483194499150) (lf 12013723795) (lf 12013723795)) (node (lf 8120639513) (lf 7674701321951836094524) (lf 8120639513) (lf 8120639513)) (lf 123709890961617) (lf 3195157)) (node (node (lf 52231030431759) (lf 101164465455116) (lf 52231030431759) (lf 52231030431759)) (lf 6778593349) (lf 8855486620552901755048) (lf 3408225)) (node (node (lf 3825606697) (lf 6789077440436839301140) (lf 3825606697) (lf 3825606697)) (lf 100949364644900102929465414) (lf 13577312605488510795824) (lf 1425454))) (node (node (node (lf 11543904397) (lf 131953073193006) (lf 11543904397) (lf 11543904397)) (node (lf 797232803100295312) (lf 118757993938976) (lf 797232803100295312) (lf 797232803100295312)) (lf 136904298930391) (lf 1024123)) (node (node (lf 117657945956498) (lf 11811971120) (lf 117657945956498) (lf 117657945956498)) (node (lf 855787295844221098) (lf 972881979425620030) (lf 855787295844221098) (lf 855787295844221098)) (lf 1876069) (lf 3195173)) (node (node (lf 1008894837821472912) (lf 8117540246923703418892) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 1035941177416278210) (lf 1958115) (lf 3457387)) (node (node (lf 3959775267) (lf 120956211920916) (lf 3959775267) (lf 3959775267)) (lf 62128917192783) (lf 111830139851395718072385586) (lf 1687630))) (node (node (node (lf 927837191354310794) (lf 131953878499386) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 31339638579221) (lf 101166210285606) (lf 31339638579221) (lf 31339638579221)) (lf 1720522) (lf 2089087)) (node (node (lf 12416393367) (lf 1859678) (lf 12416393367) (lf 12416393367)) (node (lf 138551150198956) (lf 972886377472131142) (lf 138551150198956) (lf 138551150198956)) (lf 135805189808295) (lf 3440955)) (node (node (lf 10773132750418941878306) (lf 9529671694) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 14027399367) (lf 892973) (lf 3408249)) (node (node (lf 97318390292645) (lf 7674674279463350894614) (lf 97318390292645) (lf 97318390292645)) (lf 712787) (lf 8121131061) (lf 126458199326806)))) (node (node (node (node (lf 1597587) (lf 113260301500446) (lf 1597587) (lf 1597587)) (node (lf 34637770711055) (lf 855771894291628058) (lf 34637770711055) (lf 34637770711055)) (lf 52232775721031) (lf 7986798679)) (node (node (lf 14027071633) (lf 138553498501216) (lf 14027071633) (lf 14027071633)) (node (lf 9002857885867424645268) (lf 127555160834096) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1843297) (lf 3227913)) (node (node (lf 34636831121423) (lf 7969741114352389636108) (lf 34636831121423) (lf 34636831121423)) (lf 1144019321196232862) (lf 132506789404841) (lf 3424597)) (node (node (lf 95668787273890) (lf 7305793436785970806798) (lf 95668787273890) (lf 95668787273890)) (lf 6241787917) (lf 16175194319) (lf 1294366))) (node (node (node (lf 1812045835) (lf 9372080983420424912926) (lf 1812045835) (lf 1812045835)) (node (lf 8781505959233624260750) (lf 7674638256163890004000) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 972895731106496662) (lf 136905775456441)) (node (node (lf 10201768082) (lf 9298194954321929224270) (lf 10201768082) (lf 10201768082)) (node (lf 136901614280857) (lf 891816086621175868) (lf 136901614280857) (lf 136901614280857)) (lf 123709823844560) (lf 3211543)) (node (node (lf 105014031999119) (lf 7969840193544191967244) (lf 105014031999119) (lf 105014031999119)) (lf 15302435010) (lf 909421) (lf 3375461)) (node (node (lf 11879653543) (lf 91269397528596) (lf 11879653543) (lf 11879653543)) (lf 131405666967751) (lf 132507057660081) (lf 131953073193006))) (node (node (node (lf 9961593097067841052682) (lf 9371981913024715604014) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 1080961228892078224) (lf 96768029491236) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 136904298930377) (lf 14020088513050675347548)) (node (node (lf 1677910037) (lf 972878682836893752) (lf 1677910037) (lf 1677910037)) (node (lf 104466155454634) (lf 891820484667686980) (lf 104466155454634) (lf 104466155454634)) (lf 128108474179749) (lf 3522863)) (node (node (lf 123156108083344) (lf 120955675049996) (lf 123156108083344) (lf 123156108083344)) (lf 1646665) (lf 1859755) (lf 3408241)) (node (node (lf 12550774955) (lf 855766396733440022) (lf 12550774955) (lf 12550774955)) (lf 123709085573321) (lf 2007219) (lf 1884262))) (node (node (node (lf 3288473615) (lf 9372026955618059157562) (lf 3288473615) (lf 3288473615)) (node (lf 93091568025198314593337364) (lf 108862791794726) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 8389402717) (lf 14093884496544365527102)) (node (node (lf 14563877013) (lf 639588119208902668) (lf 14563877013) (lf 14563877013)) (node (lf 4228341791) (lf 8117540284307098763344) (lf 4228341791) (lf 4228341791)) (lf 9076870067985174806694) (lf 3547567)) (node (node (lf 10773348927599370633253) (lf 720654012013346830) (lf 10773348927599370633253) (lf 10773348927599370633253)) (lf 14564270277) (lf 16980484325) (lf 3219847)) (node (node (lf 130304007577765) (lf 7674692293861860409366) (lf 130304007577765) (lf 130304007577765)) (lf 14430134467) (lf 958565) (lf 139652339056726)))) (node (node (node (node (lf 335889) (lf 131951999451166) (lf 335889) (lf 335889)) (node (lf 97318524510351) (lf 11811553306) (lf 97318524510351) (lf 97318524510351)) (lf 52232641372183) (lf 16712130791)) (node (node (lf 1543675923) (lf 136354743648356) (lf 1543675923) (lf 1543675923)) (node (lf 3825524759) (lf 108863999754296) (lf 3825524759) (lf 3825524759)) (lf 53332690018385) (lf 3195149)) (node (node (lf 34636696870935) (lf 7674638245168773726220) (lf 34636696870935) (lf 34636696870935)) (lf 13356277955) (lf 132506789388489) (lf 3424599)) (node (node (lf 126455515504802) (lf 7674737325460087685134) (lf 126455515504802) (lf 126455515504802)) (lf 12249124497688330010636) (lf 16040911023) (lf 126454441230366))) (node (node (node (lf 13624254603) (lf 123156845821996) (lf 13624254603) (lf 13624254603)) (node (lf 11216124826914660876304) (lf 7674701306558673305632) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 1777753) (lf 136905641107641)) (node (node (lf 1237015) (lf 9371972927815693402198) (lf 1237015) (lf 1237015)) (node (lf 1116994424494424216) (lf 118759872987196) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 123709555343520) (lf 3162395)) (node (node (lf 855771900802154638) (lf 855760901323079692) (lf 855771900802154638) (lf 855771900802154638)) (lf 12027664488512367419458) (lf 909387) (lf 3506533)) (node (node (lf 12416524453) (lf 7010609506107596963860) (lf 12416524453) (lf 12416524453)) (lf 1071971074416656582) (lf 8892402629997261095088) (lf 125356405981236))) (node (node (node (lf 113810124972175) (lf 125356405981236) (lf 113810124972175) (lf 113810124972175)) (node (lf 483379) (lf 114360215797796) (lf 483379) (lf 483379)) (lf 1117015867454570648) (lf 14020088509751603462204)) (node (node (lf 2214797333) (lf 15235317828) (lf 2214797333) (lf 2214797333)) (node (lf 68723570860077) (lf 8560226106682844512324) (lf 68723570860077) (lf 68723570860077)) (lf 9003074083391570215076) (lf 3375413)) (node (node (lf 11476967587) (lf 666610816484802574) (lf 11476967587) (lf 11476967587)) (lf 7047028807) (lf 7584194661) (lf 3359091)) (node (node (lf 11745452171) (lf 720658410059857942) (lf 11745452171) (lf 11745452171)) (lf 132506252353681) (lf 1859795) (lf 2080894))) (node (node (node (lf 5435957261) (lf 131955220676686) (lf 5435957261) (lf 5435957261)) (node (lf 103915996995749) (lf 8560118009296671146032) (lf 103915996995749) (lf 103915996995749)) (lf 53332690001999) (lf 140204243271870)) (node (node (lf 7969822190145161576596) (lf 666609716973174796) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 69823216705567) (lf 13959413840) (lf 69823216705567) (lf 69823216705567)) (lf 66528037642343) (lf 3342663)) (node (node (lf 125905692598437) (lf 747675609777618958) (lf 125905692598437) (lf 125905692598437)) (lf 15638143177) (lf 7584211047) (lf 3441021)) (node (node (lf 103915460010125) (lf 855766398881218582) (lf 103915460010125) (lf 103915460010125)) (lf 5973368901) (lf 16712114357) (lf 139653278580836))))) (node (node (node (node (node (lf 286739) (lf 139654083887216) (lf 286739) (lf 286739)) (node (lf 8707709974640019669132) (lf 114359276273686) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 7852466197) (lf 8523817079)) (node (node (lf 10805715087) (lf 131955757547606) (lf 10805715087) (lf 10805715087)) (node (lf 134702591025301) (lf 891809489551409200) (lf 134702591025301) (lf 134702591025301)) (lf 69825498701855) (lf 3195139)) (node (node (lf 1302559) (lf 675616916227932172) (lf 1302559) (lf 1302559)) (node (lf 105015911243935) (lf 14764720220) (lf 105015911243935) (lf 105015911243935)) (lf 66527500738633) (lf 3440975)) (node (node (lf 1026919682362613922) (lf 96766553096206) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 1695947) (lf 7449927759) (lf 3408255))) (node (node (node (lf 1646737) (lf 9150512888952648220702) (lf 1646737) (lf 1646737)) (node (lf 131403519221903) (lf 104459913379866) (lf 131403519221903) (lf 131403519221903)) (lf 103367511432038389123694614) (lf 1144050661371723990)) (node (node (lf 10134659219) (lf 138554572243056) (lf 10134659219) (lf 10134659219)) (node (lf 3825639465) (lf 12348801080) (lf 3825639465) (lf 3825639465)) (lf 53332555735073) (lf 3244303)) (node (node (lf 34636696838159) (lf 7674674273965792755724) (lf 34636696838159) (lf 34636696838159)) (lf 1613893) (lf 136905372803241) (lf 3277151)) (node (node (lf 7046766631) (lf 118756785979406) (lf 7046766631) (lf 7046766631)) (lf 44535523106831) (lf 62129454063665) (lf 98967589650476))) (node (node (node (lf 1206988890464952330) (lf 113261375242286) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 132503030849681) (lf 108862389141536) (lf 132503030849681) (lf 132503030849681)) (lf 8120901657) (lf 9187586568371679461560)) (node (node (lf 118208171532435) (lf 9372081023002843512934) (lf 118208171532435) (lf 118208171532435)) (node (lf 94905178124558541550665770) (lf 7969930293024530235454) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1892579) (lf 3211553)) (node (node (lf 123705863954585) (lf 7969930265536739541004) (lf 123705863954585) (lf 123705863954585)) (lf 118211393151171) (lf 1958125) (lf 3539303)) (node (node (lf 3154485291) (lf 936830092662407188) (lf 3154485291) (lf 3154485291)) (lf 1712209) (lf 974899) (lf 131953878499386))) (node (node (node (lf 927828394321764490) (lf 113262180548666) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12550824083) (lf 8560081975002093977638) (lf 12550824083) (lf 12550824083)) (lf 1802450) (lf 139104597278908)) (node (node (lf 5973155865) (lf 14496325720) (lf 5973155865) (lf 5973155865)) (node (lf 139100905971885) (lf 936857580453101638) (lf 139100905971885) (lf 139100905971885)) (lf 108203214782563297027211302) (lf 3227961)) (node (node (lf 8338730055520019054755) (lf 675618015739559950) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 7047094345) (lf 7315693613) (lf 3539315)) (node (node (lf 24741897609229) (lf 7231916392896497319958) (lf 24741897609229) (lf 24741897609229)) (lf 8855446076609906933904) (lf 8389599349) (lf 136353267253326)))) (node (node (node (node (lf 1335435) (lf 95668115193886) (lf 1335435) (lf 1335435)) (node (lf 34637904994343) (lf 10067099670) (lf 34637904994343) (lf 34637904994343)) (lf 12544308438262711091220) (lf 8523800679)) (node (node (lf 11879456909) (lf 126458870415456) (lf 11879456909) (lf 11879456909)) (node (lf 9002857885867424759956) (lf 118759067680816) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 69825364353055) (lf 3383707)) (node (node (lf 18144022421519) (lf 7674566187574735667212) (lf 18144022421519) (lf 18144022421519)) (lf 105015844126878) (lf 136904835916005) (lf 3260753)) (node (node (lf 10847144907794660253730) (lf 103363622961166) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 5436432397) (lf 7449731119) (lf 3539327))) (node (node (node (lf 109962438312080) (lf 9371972897029367824414) (lf 109962438312080) (lf 109962438312080)) (node (lf 8781442908838841073806) (lf 770074) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 119311441649815) (lf 13872496543863466164280)) (node (node (lf 14161207443) (lf 9298122896727891165262) (lf 14161207443) (lf 14161207443)) (node (lf 66524279119913) (lf 104466221613116) (lf 66524279119913) (lf 66524279119913)) (lf 123709890961569) (lf 3227925)) (node (node (lf 88521357582479) (lf 7010609501709550452748) (lf 88521357582479) (lf 88521357582479)) (lf 827461) (lf 9150634525732254580904) (lf 3473761)) (node (node (lf 7046832169) (lf 82473304375316) (lf 7046832169) (lf 7046832169)) (lf 100949364644900102929465358) (lf 132507192074449) (lf 113261375242286))) (node (node (node (lf 1171471) (lf 138550143057966) (lf 1171471) (lf 1171471)) (node (lf 1080961229026328744) (lf 120957017227296) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 123709622509721) (lf 1040507)) (node (node (lf 117658348617879) (lf 15235153968) (lf 117658348617879) (lf 117658348617879)) (node (lf 104466222637234) (lf 118760007204926) (lf 104466222637234) (lf 104466222637234)) (lf 57731139018789) (lf 3260709)) (node (node (lf 123156108132504) (lf 972854491634925580) (lf 123156108132504) (lf 123156108132504)) (lf 1035945575462789314) (lf 1958091) (lf 3506539)) (node (node (lf 3959775243) (lf 9932881940) (lf 3959775243) (lf 3959775243)) (lf 7583965257) (lf 2023669) (lf 1753174))) (node (node (node (lf 1187857) (lf 136351925076026) (lf 1187857) (lf 1187857)) (node (lf 33538930286613) (lf 103365233573926) (lf 33538930286613) (lf 33538930286613)) (lf 1810525) (lf 14093884496544902529118)) (node (node (lf 14563877015) (lf 15571116136) (lf 14563877015) (lf 14563877015)) (node (lf 138551150149804) (lf 118760544075846) (lf 138551150149804) (lf 138551150149804)) (lf 9076870068535266394310) (lf 3473723)) (node (node (lf 10773348923201055662114) (lf 6493974567954688507918) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 14564270279) (lf 16175177957) (lf 3424633)) (node (node (lf 103915728511147) (lf 8560117995003019984918) (lf 103915728511147) (lf 103915728511147)) (lf 680003) (lf 8389566565) (lf 131955757547606)))) (node (node (node (node (lf 1597603) (lf 117658348077086) (lf 1597603) (lf 1597603)) (node (lf 91277957943850287122169894) (lf 87967238717466) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 52232775720983) (lf 974951)) (node (node (lf 14027202705) (lf 139653010145376) (lf 14027202705) (lf 14027202705)) (node (lf 3825623079) (lf 7010609525898806263864) (lf 3825623079) (lf 3825623079)) (lf 53332690051161) (lf 3260681)) (node (node (lf 52229017165839) (lf 747674510265991180) (lf 52229017165839) (lf 52229017165839)) (lf 139650795946142) (lf 136904835915977) (lf 3473749)) (node (node (lf 1035923583082487970) (lf 7674728318260832927758) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 7315529741) (lf 16175194287) (lf 113260301500446))) (node (node (node (lf 1812062219) (lf 102266124582956) (lf 1812062219) (lf 1812062219)) (node (lf 1450033) (lf 96767761055776) (lf 1450033) (lf 1450033)) (lf 1108004270019068054) (lf 136905775325369)) (node (node (lf 98966248267922) (lf 9371981930616901648462) (lf 98966248267922) (lf 98966248267922)) (node (lf 101716906541208) (lf 108864268189756) (lf 101716906541208) (lf 101716906541208)) (lf 1013430876934635680) (lf 3227927)) (node (node (lf 87971601760398) (lf 846753702068322316) (lf 87971601760398) (lf 87971601760398)) (lf 15302459589) (lf 893027) (lf 3391845)) (node (node (lf 12416524455) (lf 6789194534027151147028) (lf 12416524455) (lf 12416524455)) (lf 114912858267791) (lf 132506789224625) (lf 138550143057966))) (node (node (node (lf 9961593105863934074890) (lf 102266661453876) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 1466419) (lf 7010609514903689986084) (lf 1466419) (lf 1466419)) (lf 136904298930329) (lf 14020088513050675347516)) (node (node (lf 2214797335) (lf 12348842040) (lf 2214797335) (lf 2214797335)) (node (lf 1548349) (lf 8560181070686570725444) (lf 1548349) (lf 1548349)) (lf 9003074085041039229124) (lf 3211569)) (node (node (lf 1335331) (lf 9396011020) (lf 1335331) (lf 1335331)) (lf 4899528773) (lf 1663147) (lf 3441009)) (node (node (lf 11611234443) (lf 10066542614) (lf 11611234443) (lf 11611234443)) (lf 132506252353743) (lf 2023651) (lf 1966192))) (node (node (node (lf 5435957263) (lf 117661569302606) (lf 5435957263) (lf 5435957263)) (node (lf 103916265447603) (lf 936839988267057190) (lf 103916265447603) (lf 103916265447603)) (lf 1024093) (lf 115457101795695841518534718)) (node (node (lf 12416458905) (lf 6493920523659648335884) (lf 12416458905) (lf 12416458905)) (node (lf 8523341883) (lf 972891875030270032) (lf 8523341883) (lf 8523341883)) (lf 1908841) (lf 3162439)) (node (node (lf 99517413499043) (lf 87970459942926) (lf 99517413499043) (lf 99517413499043)) (lf 15638012101) (lf 15906676909) (lf 3375485)) (node (node (lf 103915728511117) (lf 7969840199041750106134) (lf 103915728511117) (lf 103915728511117)) (lf 14430134419) (lf 958517) (lf 131956428636256)))) (node (node (node (node (lf 598033) (lf 138549069316126) (lf 598033) (lf 598033)) (node (lf 105015240155303) (lf 12348489754) (lf 105015240155303) (lf 105015240155303)) (lf 65427317907479) (lf 16712130775)) (node (node (lf 1812111379) (lf 138553766936676) (lf 1812111379) (lf 1812111379)) (node (lf 4228177943) (lf 114361557975096) (lf 4228177943) (lf 4228177943)) (lf 53332690018337) (lf 3244301)) (node (node (lf 52228882915351) (lf 7969786150348663422988) (lf 52228882915351) (lf 52228882915351)) (lf 13624713411) (lf 132506789388457) (lf 3473751)) (node (node (lf 1384489) (lf 891790797853736974) (lf 1384489) (lf 1384489)) (lf 12249124504285802479628) (lf 17114718415) (lf 131951999451166))) (node (node (node (lf 11476787339) (lf 125355869110316) (lf 11476787339) (lf 11476787339)) (node (lf 97318524526761) (lf 7969849211738563002400) (lf 97318524526761) (lf 97318524526761)) (lf 6510288983) (lf 136904835801273)) (node (node (lf 5838725143) (lf 9298194958719975735382) (lf 5838725143) (lf 5838725143)) (node (lf 136351858360472) (lf 120958896275516) (lf 136351858360472) (lf 136351858360472)) (lf 1013430876934635680) (lf 3195163)) (node (node (lf 104464276177038) (lf 7969876222341210996748) (lf 104464276177038) (lf 104464276177038)) (lf 12027736546106405347394) (lf 909355) (lf 3359079)) (node (node (lf 15637749925) (lf 103364025614356) (lf 15637749925) (lf 15637749925)) (lf 936862535504150670) (lf 1085498367919390896) (lf 138550545711156))) (node (node (node (lf 113811198713999) (lf 126455917625396) (lf 113811198713999) (lf 113811198713999)) (node (lf 12550840499) (lf 11006623780) (lf 12550840499) (lf 12550840499)) (lf 1117012018962432152) (lf 139104664395965)) (node (node (lf 3825410069) (lf 15235334214) (lf 3825410069) (lf 3825410069)) (node (lf 68723570810925) (lf 114362363281476) (lf 68723570810925) (lf 68723570810925)) (lf 1892455) (lf 3424565)) (node (node (lf 12013838499) (lf 81373390077966) (lf 12013838499) (lf 12013838499)) (lf 5436416069) (lf 8389533805) (lf 3391859)) (node (node (lf 12550758563) (lf 87970996813846) (lf 12550758563) (lf 12550758563)) (lf 1080987069898670280) (lf 1859763) (lf 117661569302606))) (node (node (node (lf 3288604689) (lf 136353267253326) (lf 3288604689) (lf 3288604689)) (node (lf 103916265447589) (lf 101166881374256) (lf 103916265447589) (lf 103916265447589)) (lf 69825498701911) (lf 17114775742)) (node (node (lf 10404224882845061103626) (lf 81373255860236) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 4228243487) (lf 127557308317776) (lf 4228243487) (lf 4228243487)) (lf 62129454243881) (lf 3375437)) (node (node (lf 125906229469349) (lf 91268994875406) (lf 125906229469349) (lf 125906229469349)) (lf 8560262142083443769540) (lf 8523751535) (lf 3473789)) (node (node (lf 6936768500368374268044) (lf 104463671476246) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 5973368853) (lf 16980549861) (lf 136354877866086))))))
set_option maxRecDepth 524288 in
private def p19864 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1abe3b486ae8deb1da437c46e58dea1b9238cc7330e311c0e39987028e9b1d6c3a647598eb61d6239cc7710edd1b7e3b886de8e2b1dc438a47298ee21ce2379c6f30e511c4637987108dfb1bcc37e400b8eea002a35fc7750d7d1a163b986848b9b1d9c2e6474f8eca173234cc7630b991a4e3ae85cc8a8b1d3c2a240218d320082348c69300411a1e348802080171a1c0054b8f8c9e2e3a163c651058d195632686548cb7193432d46778c9e19da269c4c109a52f662b98bd897e3131c5f84bbf83a22efa5d1c5a1174513a60da84e896c306cc5b04b778b162dda5a9c1b316a52d260dc8b4882cf132c0b344f5898e13d226cc4c509b1136e26284da89e7131c27944f1898e13c2277c4c709dd137626284dc97d715bc5f546858d0a002a60dc065007e30660208558982f008405986ad0d251556453884f047221021fbc55503c2077c2f183f587ea0fdc00c4b0d8b0a1392385c64f0b160ebc33b8b0d0e15305604583b3115f0104033482d915e1224247882c915f20a424688ae982717ec28d864098230e0c1e483ae97b3092c6064b1d826612f2538c993042229c226bc5fb163a135a325c01107122f62324c6490b9e192a607c0f902a92f8622a8be0938f03bc07686449387190432180fb056d25764e3895d074e270a562c99115920e9c5624c0d8b2a0f642df4c0b961e1cd23bcc4c30b12185c605472d8e5a1de2605c18d09c930262e9842b0c89301e2f785630caf193432b4c01898e3002602ca59137e09c454d46598c9a1962601c61b17393006288861d17e12ffe5fe818b046e085a5fec5110b2216ea384c75b0e112e163268b850cad10a621485e297f709a42f14bf98ca2072c17982c697ef15442df4bf58da61bba5f9c59507ae16e25f8c59109e12fbe2388b2497db187c226864097d713145f547438e861dc43834beb8bf6146c26b473b8eb61cea5f4c30310212f9e2c284e28d2b1da434a8020978b0f4c5e28020978f00845e3816c97cb1ce43b8877c97c703b401747218e421ace3b986b297c3115c0174bcb81ee2f2a3afc77b0ebe17325efc14317a72f4c35b46ad8eea1ab25eec021008e2f3c34941458d9205125edc09d01812d6607780c88d3b2d6434e4bd9869e0f125ebc3dd005d1b863b886e08ec31dc43b085cc8e471da43914bd58d8a1a8e3b986a297a71da43644bd185ee21c25e7c7750d392f3607c8bcb812600ba5e4c095005d2f1e3668692978b1a543b4870c9787022c0174bc181f600ba5dfc2430b2e08c25dec3f306460d2a5ddc5d908c92e062d08b808cfb18842cc867c9773194417b868a975f18645d7471d8ee21c725dbc0fb0382025c01746f18dea1bc25dac6e30e8b1d6c3a24b678ca20bdc5b346718c9e19c42e382c697672cb43bb4bb1805a0952396c77b0e592dae2618b6a975f02fc1514bad8676138a5d5c377005d2ea6132826716fd2e9e36286bd8ee61af25d2c6cb0d2f1a5c01046e78ed21b9a5d1c3090d012e862bf866e973f165c2df474d8e9a15125cec5930cf52e6e2b9838717152e6605f8a0e972f0cec4cf4b958c4619ea344c6890ef12e4e03183c08ceb193c33a4b9183c20b4a5c7c58b0ce91cc62c986808d17184c339445d8d161cc222cc57f0c2619ba211c43f0845094622c802b08b9093e1288025049d10e62b982ee886b10e42ec8434971b16343278613060219c25c5c5950ab12e261c4838500312e1e3278655170b1b545c1c64f0c1e161433844e78986139a32ec5f10cb92e06184867c96ff0e341c5801896fb087c1294b7b96de1e225bcc4c9099600625bbc611091219ba5bac77f0e031d6c3804b738ef21dec3aa4753961e1d4a5b8c57f16cb193c3384783898a17fc2ba84d88dab2d943c1468d8d1a1b525b7c7710e852db60e5821685770aec2a24b6b8676139a5b4c7450eb61c7a5b3c25d058d083629c85430b5a08341d7466f8c9e19ba37fc7830f0a1bfa5b2c7850eed1b4e3ad86d296c706542ce819896c306542ce8b3c8d2f1d4434b4b5f863a0d32274c4e90446065a14ac1b302b6061a145c28b0baa0a525aec1b5043e06525adc6ad16b31dd4363410587e6119a081c1050002040a055c079028102a605580a90bc52d5e12f82cc96ab17f405d4b4989d60dc45a44b5382b606125a8c1d50ab12d3e0db802e969b0c3c2d083129697009c0128b498332005c1a74b4781ee052a5a2c371005d2d0e52985a714912d0613f82b68d9b1dd43664b3d83662cf259fc0f702a52cf60ad819896770014010833d0d221bde3b986f6967315d42ff8664966f193c30983030ced1ba61bd802e8d1f2cdc32d87770d1e1ba43ae82c70a82173259bc5370a72173416387610ee21bb259ac0a701712cce011845a9663168c1e24b2f87e62c4c236838b06992cb63c286e887cb1cac25543df87be009c1f24b2b87920e0c1cf4aad8bc211b20a8c15108d924be555892f07262ab2594c25f05252c9e09c8225026d2c9621f84aa9647131426b4b218d6e1da43534b1f8ba611aa58ec3750c811cae587872a96370fcc58cc38708c92c5e3c386eb8ef61baa58ac3c909552c4e1c3874b87e611b215dc77b0e950ae615d802905712c4618e836b0bf60cca587c7850f052c36345878c82a30fe41fd8018829f053c0118150961711f41c1833b075914ae011802904a914a6294802d0a55) (ReplayFast.packedGroup 6 0x6dc0cc44ed814e03a406644eb89d613b43204c4982b6060a531c21514c513d627a8c4909dd17a626e81bf164516d62f48d408b6316d42d885589adf2ea40f082d4975317845d441e18aae077c0f081509adb024c6074c7b98f61e226b5c32f0e7935a63098b64993b17e464e4d678b2214442dc4d658d521b0a2e1c57105c632522e0c5c30a8e17023b3c4c30ecd358e07580ca98831954620862c9ac3096430c86929abf138c3168339087a10ca6aec013032914862c084c309fa14826adc0ed019d1cce39987769ab31dfc3ac85a897532ea42364d5787e610ca3aac1770ea935561a486250865051634a81449aa71d2c2ab82d4988f2b8c6238b029aa31bc43c78b649a9f0e1c1de46d780f608ec0238bcf0dad34fe69f862c8dbf2d9429f82c684eb1b7c39c876104ea0ffc3184d4d8c5e1ce43ab4d4b828e113c25e4d498b262e5234cc74d0d3133066608b648e7b13441cd87030e79351e1bb83369a8b0cec5bb84890f161c241d64d438ade146c26c82830c912ca62bf856107a216a23aac25f16520a3407980b48e6f1cdc3aa4cdb99b61e226a0c50309a134fe39b876c9a7b03e40a64d3b961e2d923a9c7530cdd31fe2bb8c7e9a7311cc69bc5f10ca91d1e3bc818d0e8e1b941514d35815a02bc699c6390c66178a698c0a90da134be039810b028134b6076863d0c6e34ae0668d29815e02b42f14d27807202140244d25867a348e37e86aa9a4309940ef82d28da303c405a418f89c2063c1a186fd0da1347e03e86869a3b03dc0438baa9a3715bc29743c38dfa1aea1dfc3bf078534662548b029a2f025c1f44d158046118264fc029193d344e12981c103861922688c0f702a9343e1b883509a1b009c0aa4d0b8b420c343404d098b4e2c22683c08d181d341665c80b508c617f40544d03805a094a680c1c506fa18fc2994cff8e8a1a6267ec15f030d33ee256845a99f306cc0ca4cf789aa14ca000c0b30002011a67ac42f019933ce26a833299e32f3c3524caf816632bc06040578066015a377c0a50202030435b86c08d3700d402381010d7a1a6a338c039010a019a2e4c6510b8a1d34377878b0ce117162e285c919df2d9458b82c699db00ec675c091009133a61c3846c99cf06ec0c34ce58be211cc32c4ce3821e035c66980a50d4e1adc0604ce189aa0cda66fc31100c60c4a66ec3f3086d336e39c862e99b314d45b24cd78d261daa66ac07500e628d2669c03700a93346040807712dd333e2ca83c0999b03cc1494ccb805600b415f4cc3804a330a664c0ed057d331e6208658998b183c5c18b7b0eb5330e01182be99831ce43c44cbf844a02241264cbd8c26322a65dc3c910f932de0ea8cb7193932e607a80ba996f17541694cb5811a0132659c0eb019d32c6043806a995f1ab435a4cad8b361562655c085009932a630082e304be19942a582d2994f06ac34b4ca58bce1962651c56509a5328635086b0993f008c1294c9d8af20b943324c9b8c0e322a64cc59b0c4a0d242774c9786061a2a64ac6010cc9324e3048760992307441024c8f83a208c2269c32f09a52d5e12f83f716ad32365c485588db31b6437382b09917195436a8672859b19fc34085db0599322631285e298b3166c62c4c878c3619fa59bc58b166d321605f833b084d320e07480c89903097c1694c7f830213625dac617031a1de45da82a098fb130c30b876090eb0bd443a4c7b8e7218c263cc6930eed31de5d28140982301442c78c10884702fc30c83ed084531d62ab820498e703bc0674c71836e066a166c551059931be07b82be98db008c1f44a099412043c4d24c6b8d5a1a42634c1810aee1372633c2e30cd531961f6840a881b097c2f1426d8e2a1ce43b0840d04da18c2631c7870d121952630c5630bde195262fc03f00d931760ea8b5698b703dc0174c5986920ef262bc3210661315631085990cf5314e27b833909dd314627b8c4f887a18b2626c6d50cad312e0af818296831c643c0447588ea30741e48b410f011c5e2b2843f0bea0fb4238832f08160e6c380871680b3077402c8230989306e40ca4c47880a273a622c5750bfe198a290c7670c5a1ccc3b544d78a42135a616c5751859310e2fc8b0b06fa1912620c6890ed930fe07d8462987b07142964c3b8bd213ec3174c3983820ada61bc231046607640cc4c3583b60b32619c4fb0eeb15943ba47418e822c22618c575164530be3598686985b17fc5914c2b88ca30a62a48662984f1684612c61b0cf5308e2d08b94984316843404c1f88161c6439e4c1d88ea30262b486548ecb0f243b24be7811601aa5e5c59f17292eb62218b02829b02540a64b4188ba12aa592c47316492c364bb811112d12c2e2fc86428f0b070c296477b87e611923bac32f09a11dce2b1865a8ee3070c298471d8c361c1e2cf867a88431c1c38e84208edf022403543bf8a9e0efa3a0caa70c562c0a15dc2bb0e811da6220862c841b163c106468f8c9a1a3a26bc4c509ad1d9e30a8bac8ecb161c585476389862c323aec5d918111d6e2618be68ea307045e5474981da0ada345c64f0d151cfe0de8b4089a3130426844e38986138a339c64f0ce5139626184e48e6f1dec39b46938f0a1a4a399c7850e7d1b3e3a886ce8d431d4435046db8ea21b6a354c7510d511c3e3a8870e8df71d4437d46f98ed21d2235bc7690d6d)) (q (ReplayFast.packedGroup 6 0x31a61e585a88e6f1604281855d065e0f2c2da87370b51074e13081d284eb17ac13a41d383a639da18fc4c50aee31a418f8ea486430c847514ea598d231fc751c37706613a861608b469d3f00a4011824c8adb15b43a649db838209324b9c9db025225ca4c6c98d13f2045c4b1498d8226043c4c64e9d83aa097c17082d298bb0b8462e4e9b83c22ea41694e998aae0b4a341c2d50aa2155c3418e978bb211b274acc9f1d0d3a4e01d8048863f0c7c2ac4e91811e0132747c61d09e13a36013802b02953a2e30584410c613a26016845e9d0f024c0a545e9866217a42988b229d0b022412a4af78bd62bda273c74509cd2e4e2d18b929d07076c18382d49d0315cc2df4e7f8da61b8a73ec05d077d032e05380ca84c717841318b7f08d939ee23384691cf30fec1c68018999b33341464e7782ee059a66dccdb1b012ffe5ff8c009ceb07442b985589a9b35342d54e738c9212cc2e04c4d989a2d925ebc3db17ad318e2af8c62816f03cc05b418f86ba063a290c6150a4134b62638d2c9aa3184c6a84c658be231925efc0a517bd37a601b8de88413035c1044d438bfa350a697c0e31a5d320e0538c829a8b162c6a247478c2e1d1a2e2c53b0b8939a612e8e689ad315fc6b44e5d86b639726f0c0df1bc137ae03b8dea9bdb01dc6f64de586c637926f1c0db1bc511ae1c5846a8d3b035c34e4d9d8ae6367268ec1c51a3939c616c87ba9cdf121c64b4e6d85be1eaa61dc609187530462428c109bfb03e46fe4187837a061a67bc1bf19ed39ae1ba83309be712cc6f945b58aba16d23b3c5870ecd32de1728cb680af01c402b4cd580ee3352668c08319a12cde2478b368ec7183c3b14bdb81aa2f6a3adc60f0eb535d61b58d749b7b02146de4da186ea3682634c60318d12d860ad8b6096bf0dac5af4d5185ee35445b34e6983920bdc1634c6398c635a2725c2631c9532561218c908a730b9c64a45358a6a14e46774e6786fa118a5e0c1c1178113ce2ce84f29ccb06ec0c14533838614ca143c0f301760a1c6fc4e6386ca020c3434e618122013272fc37908bd397620a83a5067905be00980cc82b3069c267815902dd396e2fd84d898331654129403f811201a401f8c189cb316542de8e578a920f02670c37719c139562a885570789394e04a81548403151c2a882009ca30c7c19846db8db61b2a727c095181d393604580688dd3070c3744e4b84c20062724c017030933e60ad8cf89c8f0c746ee4e4581160f82721c0eb179137162d08dc49c8309841318b889c7f022460d4c6588ee319271ec383073538ee2e985d90c891d7621a861f0eba10ca71cc5a10cf6175c2ac4d1581e2052a119c0271a2908ae11985510455360e2ba8d829c6f122c0288967134a10644cf446b87f211aa57bc61508821482576c9a515ee0e9c5764e0586be0c6c1d28e048e4b1a5c3928448828b02040a24d878052361a71ac31b1c2d38ce1d28e169c6300a4012814a9c5f0d7c34b4e2d86de00ba6f5c0371bd538ae31b863d015138a637b83429c4f1a5c712c6cb02850826084814283ff07fc2a582089c4703e41dc4d719ae2050a710c0fb057d387e1b8834e9c3b03ec31f837d08bd386e046804896b702cc5ad81409c330c741b583309c2f0d6419e4bdf81ae04245ef80c09c2b07140174e1381f2021c0a94e11836e0ada707c03300e20152706c51b1c1715bc2dd4e099a52032a703c36f0695381620e833c9c0706fc5a24e01814e33d2590cb211bcd37fe2cf86809bfb0de425984609bf7057c1344def9bde02d26fcc0a901690a1614282790bc500065e780009bef008c01384629beb008c0128277056d37ce1bc809507c137c618f83329bdf2d54054427b8c3e18741a7418784f2061a05bc0b704f60a1c2f1403b807600f42ac4ded8752045c02a4cf386ee33ca624c1b3189137ae1d380549bd3046c10880529bcf046c6694de58636138419f4da38ae6368a1dcc08d005d0c361d983b90ab1089e1868194843b087411385589bc710640604de1813e09c40594cf786ee33da653c0db06d2329a6efc0f501692cce0138b32807f00fc10e80688dd3025c374436186c21a5a6eec3730661376e01b80529bb30a1c6cc4ce380e6338a5f4cbe910e60bd44104be985ee2fa26ebc26f01be02ca6eac4c5098e227444d8dd389fa22626e8c085007201926e7c0791b9b00d40234ce7898a132c6734dcb81ea118a686c02b1a1937261ba83329b8f03a405380b49b8b0c343414ccd8572333415f4bc782b22f1a000c6ad0001370e044822504a537060e082be9b7f36ac05a4dbd807201a26ddc6b901810b060128023058136e6015802d058136de25886629b6b11e43314db381e202ea6d8c0710d2d36be197885c8d3b01e401a8109008e1a740a14dad86e636826d5c00d009136a606b80c09b4f012400680b69b4b01741e04da3849616fa6d0c4c509920cca6cfc3730665367612481c50b75366e27c87fe9b3303cc05d4d9786e6365604883e89b271e144e14d9181220f826c7c5530bba11b26c6c2430b75362e0e282b69b1300ac014852c9b0f00940aa4d85812e0f9a6c1c5ff0cd536062bf860716c931fe3018c7e8463151c2a582309aff1bec3924d7d82c609a26bdc577164533d60778cf49af303bc2178d7786de117a6bac31d066535ce1c383c09ae31b1c35680b29a83) (q (ReplayFast.packedGroup 6 0x226244dc8a711361804644417982f2228a33ec65104ba183411385eb0e3113c666c87ce884b087c76b422799b211043e7417f913e15bc78441798c06316431085990bd6183412e86510ebe1a4c6dc871b0e2613dc2058ecd09e20c9c19c84db084a05e40bf80bf0cfa089c40f4d518bfe32262ba8c8899df11dc3ed4cd99dce3162663c02307c1316607487dc96370fcc1c38b1b1aaa12b462c4caf80c62cc2646c3c91c7930ae01183e2985311e408245cd806e17325fccd2901912ee619384f718591dae30682a905b6331c318472984ba2fe229dc09d195d14e637582c783960b1a0e6c6251e1903a629c80e9177207341c3846908f21f4423f8b130f9d14e62f582f70c1a09743ed85390a7611bc2344539870e073617b860d01d23c4c5b240e98bd61ca429c860101d211e439481cd0ccd03a639485390c021e2439c81cd0c1a1f44333844508de18c40748729039a2ce2334cd550fa914e629c87870dd61eac7388e688a731ca40e685790a72179433245398e5215e429c866881d303a43e946698e5215e40e6876b0fa211e4334476b8c1a1e2439c84450c621d3615487ba8e531f6c2f387870d123ba236dc5730b2e36322e6c11b0ddd171623d8eaa8b7b0f342d645ab8afe16a22b6c58b0ad914ee29d83eb08d915063b6876b0d122c3c66c45358db605021fec59519190e762d48eb507390fc6328858d03961d321f7c31102750c7e0628bd684eb15e429c41cd8a820b5c2f58c2905ee183412e85cd0b8a14d413a83f107de1ce44318c2b063e229c2bf8d8107fa35443c5889f039e07343ac85ab18fd0c7e16b85eb1852150430682f704ba30ac2e2873919de213c2cb831f0fa2111431684f70ae6363218fc54105ae17ac614860d04ba33bc427859705ee09d443185c50e5230ac2b981d104860c7c44f8775194630cc27b8169114616f410184c707ba3a4a615c2c305d9150678a8db50bd60b5c17b860d04ba3c3c17385410fa211142e683eb185611bc788857f0b1621f2615c6011855150630085eb05ee183412e84790b9a0fac1f685410b1635440e48105107536d66da8f1585ae17ac17b860d04ba17341f58ce89b6b3c3c300860d1b6a1f4422282e705ae3c522a0c83910ee07246a884650b0a154c1c6838b0a8221ea78ac6010ae2198c2378f111e27162c3e64f1185ee35445b281c90f1a20e422e8b1589062c526dac5711b693c3e16b82750f752cb623c8b2c9e1b0d2421d4f0b89060f342554c298c1a14fa596c46708d2174c61448538b16122433b46578b1a214a29fc25d05ee14d432b853f16593bee0e8822e99ff15242a785ba83eb12e472f84ba83db07b40fa855890a7162c4294779898633fc3bc4ecb887a12f238cc4c1065e1c622a0ce4b0a81398e2f58eca96cf176433d4b2d8a6a313229fc7770a7e2cb45b3468583961a1266dc4c70a812c7e58f866297670e1c74b87068dbf02b40684685858e2ecc32d45ab89ee1a1466d862d0b5216ac15682ab1cc514ee77d85370a761b7c32a45b58bd60cbc2da4f098c063222764c55f0ca931e62608c7918c1322622085eb1d9115061f98c8884eb0aa417b825d0c0e19442e2854104e90ff61fe8d808ddb06f41008d9c8dc3063437686e105413c1e0778e6698a70e0c2d48c5307593c062618f008e3f34a406844e789ce1c7a782c47b02093c0e69382029e0313f46dc4c37845606e461b4d3f8b161b7a631c57f18c516d62818d3f0b693bfe32881c90adb0e0c2b64c338bd630ca77ecba91aa53bee326875f0ec21e1c3be8cd88d07176c3414db98bd60fb46dc4529898e14a44774ecb87da3b2a764c6930e261dac7644cef85f616340e58cee87fb140c26086070c9e17ac3c587890e761ce41fe87609df3193c26185850d313bde2a882049deb15cc1014cd999b21952779c441159d3bc62c5848f0cdd3bbe27d876298a332646288d549ddb15cc1024eeb8aba1d32774c477181103a62b280e89dcf2e54772c54f0e953b8e76a8b4d17293b862b886629dbf09f42f14e999d321d2a76ec47b16353b1e1f98ec70e95134e13582b881d30a9419785eb0e521c54269877502d218ac14580b1081d032e07480ca939b2734580840515c1173632785cc9a7716345b246f18afe157c62646df9a761dda2e2c6ed0b8917362a085cd0ec21bc42e2c7890dbd15062a085c49db72af45588405137d39d62cb8e749db30dd42314ed7836a093276ac6230cfd340e0138d029da72b044c7812913f53b0676082d4934b014424589a4985f30bc0604ed199863442767c0f902a53b362cc84ee9b73182c66b8768866f0dd419b4c3f9b7230fa649c4c319253b2e2208ec98ed23ad42054ec784c63b162a985e28d1f09742f8868e9d870da43924ec183aa0bba131c26104c53afe72585e28d1f0fb43474ebd889a3aee30f8cdc85a30b54168825f05dd3ae61b386949d6f0cbc71e4eb589ee0c9c5914eb38c3a13ba323c5d50bb6191a347c6190d1d0ff631683fd0b693ac62ab820284eb183412c827489cb15f427e860909c93abe04f80b29ae3027c06e8d708c5f13f4304862e9d5b008c6d54eab870e11a25fdc015002e2fea754c3cb1c791d3e1c38b9280b7016c04c471988161c643a74ea787e6178a3b4c5eb0ed13a2e2f58e8a9d4b16046344ea38b460e1c2ac4e77865e16d23b4c60b0ed1) (ReplayFast.packedGroup 6 0x134607484d10b9e3b9433d44d18b9e03a45ce8c4f18622eec5f2888689230514436432d865a141c26844478b02302a207c59109e90fc62b98c948743151c1de43818c12357a0f3c5b90b76025c1f041cd950a133c52a41c78112088476b40e98fba17946188607038e2eec19784770cb21df438a8739039a1dfc39d81870a12141c3808be50ac6139c2e980e9090e123c0f3838108d9079e1d0839b00fa2f120e6c4470c62037c20741c789ce2eec2e98c3101d2123c24685fd0c02079c0e388811116073445141e7860603a20e3c841170505a61b684bc81d31ccc24884e718622eec30080e9038e05a4628887682d330c430084e701d2071c5dd8cef18c21ddc58786070b162d941788d6f02d1071e4408489111503a63008cef1862181c5dd856503ce071c27d80e907e113ee2f285d50cae3a0c74c884f05ae31321f8c87110ce34fc63041c78aca181c260820b0b1a2d943c587870d12196444081c707063a741f8887083cf17541788d5302d30bc45dd832f0aca1804677866d0c9e30c42608bd118c22f943bf873b0cfa05a418084fb106e079c074886689f730c4074884510da2efc0e882430ae63c0a0e6cc991aaa2c6c78381cc892312441788c310c0203a41808811101e31740ed82d08923205c27d84e71862181c5dd85e5164a2fbc24887d108e61502248c5630822181c24a84910e4e0cbc32c847717ca1c3c3bf87770e761c04587818716ca141c29e83a1073601f41e94bef964a30c4303858b10862d92592c601103d15062a08bef102913ee27d881798622eec300881f18a2205a27dcc31177618042ea84fb05e2207c0748301101e206c4088b25186a0b5c6034b258efe1df43a287391dde0a6461d44fb903630c45dd84fb0c0e17942e985cf164931462208b41865e19645a08c64989f18044454be59cee2f9432c4c33961e2e32605c50318d12c966628b8306721e242198739189d21066058c328caf162c2c68b2489cf314461880e90c0221c462884e71862181c5dd84c10c0217542e98e831d3a33a432b8c590cee1e2c0e3c64f109e21040e3888098b30c044274c51986203a427386071776158c2f28477065e1964645877f0eee0c043808b0f0cde14f42c5839b078e2c94433874f10892c962ea85d31d0633a442341c7838e15b2301c4450fa1139e2738c31177618043018b25114e140c62846038c062c962738601192e207a301c6030f161cec2738c311776180461988a28c07173c2c8878b0e762eec301832f030e13dc5924c518f161cec0c344e7977630c430387610bca158c2738c8a8ec30c0c3ca44e78c0233ba1ddc3870ec1079e380838303ce15b211ac557077608d2100c573040216fa213c4e7084d31062e9846c96eb157423b832f16ea1962618c5fd0fb12c962778d7515c51cb62bf8674879b0f3469c872d1649141628286d696eb2dd47544c2b88ee061c5f2865a9833027c5adc0dd16b514fe309853e97df17942e98c50978f157c69c4bbb8c061f4a399c5d319d11956304855f09fa3102272c55f09ca1ccc32a4bb7861619fa5d0c02b00522e56296864891af17ec46b4b4d8a3617020f3c1e707411c5e1e483830e2d235e2c9861b11ad2c7e2cf83bc91d70dbc1a748d78ade146c7068c1309ae16e45db864291930dec70a489f870e32ba44dc3c908fa2fba44cc47f0c222e821eac06317262cc41ea834e90c7181c337485f83b23a8a3afc2590bee1d7a421c6d50cb1086e07c802f06de0de41df4161836a058410d819487631c241d841a183422f1a41bc84305ee20da42ec0891c7e30640354853819e032430f8d288f7f17e43314775951e26e42028a848edb012c6558e61007a0f023b5c59703a2090c781822e8ddb09243764529898a14a23b4c30b1add1d861eb8cce8dc301d46f446818c22214a33ec5f5194519662f88ee8830f17d43ba415f82be061a136c5ed04d9194612e86e10e5114de23c85370cc62c7c2e7854f0cf514de2a38549177619ea278c54717290af62e78b9c855b0de41f042ab8cfe1a042e785470cc905fe3108ecc828b183412e865119b2051415584f1055a0aa40bf84770f7d05fe0a2846f188a05fa156c44107da17ac31482bc82ff13c41f682ab0bd61834314825d0ca20ae462c82ad10ba13046dc84fb02fd0af6745876d0ebe235c47380fb1d120af2156c2a91d16235c66b42ab828a11dc07481450fba336412e865108de1f6c3008ee118aa1f3c3ea8f010fad089e33d8b4d0cfd05e60158c2a828b05141f684f0828b05140bc8c590bd6097432882270efa31f433e84410ed605fa113c65905b61eea0a2c60d04ba05e466c8629028a1f44128844511ce089a0a2c17919b217ac306825d092a089c26185370caa1df438a873911d619f42208e8b0ed2239c20582ad055612bc256836311920514470467d98b2336462a87ec844f17ac3288c790ec21df432a855b0f9e3c243e9417f98aa217a0bcc17918b23364314817f0fa2094422288e682ff130c4758c5508f2228a0bcc5eb0c1a0974328875f0eda089c31882a909e219f40bc88631aa221720bcc67d09e209742f586510c1a1a4c389822708160c9c3af876d0c5a13dc0bc889b02fe180461887d282f319f4278825d0bd6194430686930e263164113840b064e1d7c3b6862d09ee3c0444c8179113d22663008c3118aa)))) (q (q (ReplayFast.packedGroup 6 0x1c0c1cd467d865e307c33e4c6d805631b26a7c1bf038a0a42450cbeb114135160388dcc8e43036c224872103b931762418c5c8a6b0c0429a4d3f814a046c0804d15898a17ec2f142cd86160b32682c13919be04da67ac61d0a1e17ec3214cf186da0edc7224c8b8bf214445fe8d67161619041bc80fb191517962c285e4992f151c33d43d987b236925f8c1c3036a2fc263cc37b07d12fce30f844d18252f6630d864496f702441f14b0d8ae62f6445c8bf29137051c0a4802e8ee71d9c5bd8b76847b0c0411e472b8c3e355a36cc5f10a7913460768131192d08f60c684d083d3036436c823c834307a40d045ef8bde1dca0b4c44d0c3e3af46ab813102d22cba268c4d116f61a0238fc19b18e206e432445dd8bba17642e9871e8d0b162c308847d0cde1cac44d4115961a049c08a89de82a703dc0a9456584b61a120b6c07902d915762b28eb6888f1574223476b8ae61daa422c5ef18f10c161828844967f021c59f42358b4608d2272c5e709c916d617985b492ef03544bb48ed813e375a1c4c35711d901861c4806095ab0dbc56a4bb78c362eda206c0e908190a36074828c852703a4149428f81d20a3a302c0e90c091c662fa871898f3193463c4cdd8c1e3be22b6c64f0ad9063e0d3818e99b315847544cd786fa070c5e64ccf9bda12845ea8cae92ef027405948df8102237a19ec12901aa027420e833d1b7504b66678a4314a204b44bb4ccf999e2b4408a89a8999f046408b8992940b28144108485110528162438483102914f629e8c089407280c1d38a04972f01445cb4bc7978e1b5444c42c181ea372c160861f08b50b0607a8d04852303a414841538582054a4a1c35906ca250a050c1eb0141332620e8bde8157037c03c80070155331673687ba867b1aa437d8055000a0cf2657c1170285328e03886868077398402481fb00751d0e3058581067613f427187430759316e2ec86411c76071462d4ad786be0d9c56b4bd381ea2f4a629c5810eb21c241e58c52993303b442980e9056d325e3a48cc901d2214a0eec0db018101860ee8061008532560178bc10386190a645c0970dd22f043214c898ade146c72d4ad5885e33d400a834e9333151c2a882068d0b17cc16d8684842f072c10b4997831a13424cacad5132e26641d2899498fb16541eb8d4e98d315c4426c5f90cc916462c8884c8f7f15c43df4c658c3a14443204c618bde307262ecb150e56218a2afc55f0cb925d6091811b13b925864ba811f12c10f362af83cc98b3188c66e4c4f89161d0261dc33b15dd0f3623e83cc986b022c61a426784ce3a0a61ac36d076e0f8a619c851108b0bf44224c318e0e31541a84bd3997203a46fc4b8597a605023bcc6170ef12b6e2b28d6a95ab2e1456d83a715a92e161d583a915a523a62578154803f006c00f88e9018123b618d833c91d31ae437d833c91bf0d6434b48dd86ba1a5a373c10b1bd5154e46e8b851b42175c2a685530bba13146ba8433077a237c47188e911da0e943734b859b5a237229dc0d50a7523be2a6855307811bbe20e86ee919f158c2f78b848e6b23bc46788e28dcf105443b460d8966303a2b3c4b31c9d0cb66788046856335940804171814a03020b6c49b01ae050a051c0f11ca5028601a807b008d001e36486e70d8e1b3435680df035209c405982b1000e028c050860d0bd61a540b681710d26159c39a832c8e7b159439e4c2b810e2d1a60bc09d182d14d617b88448477038c03f8535047530a62ef8e829817021c68a4c07837206625fac02b005a0ada5f7c0f7056e00946884be588321c925e8c2bf005a118a5e2c2811b31232e47788dd099e232a5ddc5f517752cfe0998b3e97870bcc4394bbb8ac630aa5c0c09317012e0e075814a970304c40a94b79804e009429648cf8b4e233a265c4c5099607cc0dd818496d737dc5abc37907cd2d062a585510b752c960748b5693b7024c4ed4b0186f22f0a527ca4f160212a457d4b1b951a29740f4894a958f3b0416744a78a8e395a252c4a7094a2be251ec5690bce13f46ac8c0891731494293802e9153268c1d58aea8cab179c32a48a795fa2bc41d389a891470e0c6a248638b16218a445c36f06f20ef2440c46b1cf521362888eb290830dbc67a842f002a0d2a41bc8371082213445488a71102221c23f8890910311e4755887d0912221a426c8a91626213443e887189061f42426cc29114d210641b88a9109a21043a5848f070e21f2420c8411039213642088371152221c246881c908320dc454886d1ade21b4183884d10862e3241bc83710820c2c436484197662102427ce9b1752197c2fe4841908220723aacb7901d2178c1fc87550031210643e848b1dce221a41bcd6f10d9205e24e8a3c8e67105420c8a0e8e5301240268573007519ae2bc866a8cef2ebc73f8218842f162410b465785ee1a3a328cb8316f61d8a304c611091a19da268c61509a118060748553071a3afa2fecec508d9179630786768b6b185c328454189823baa29ecc330eed142617b8d68842f0bcc394818d17ea085a283c0e919f206540db828c89f706fc0c242d584ca077c16a44f59702093a268c58716d50af62508ac681d30af407485cf0e0e30c426884410c1603a45dd86010b9e16d45a08b9d11710af661884d108822eec5a080e9057a2eec61886010e6e229a273c14510cd) (ReplayFast.packedGroup 6 0x42e1bb810b12da043c4eb41cd839a2a5268cc37907d12e9e5d381008723178c32182771385042e08583909a27022464a4ce7940e29e414e8a9e95c32b8450e4b43968628da13ec27d189533563ed87d508ee19543ec4cd185de0bb412f830919f20a42651c79d0f321e5c57b87a092eb25d409b4c9787961e5a290c7db0fb21f343e785210fa906161478185051531d63d582390f5931c611c87aa988711c423b88948a43179c29042538b42094c58d49ef91be27bc7134c3d86ea39425afc02d16bd307e130829097f7009c011845e97130df42988b5f8052117a5a2cd03193e117a598c37518ad070e0e18d588e9b1d343ec4b23836a1eba458c3d1079622c258fc54918e92c6e2a38ef695df03bc69547e18b4a354c3f04aeb86de0d42574c5a1045d2b761e8883c95af15247584847908e08e441c4ad381ba31da4f7c36306ba2b4a4f2cce7037607cc62585e2921f07cc127490d921a243a44ecae906ae2b72281c5031ba62272032c0891ab208fc032806b002201041a78b1e9097212c06b80e313ca169c4f7490d80fe2432487c90d010601ec48749ed901e08e44064983877e0dbc4c1484b81ae038c4f644c989922fea281c5031b3519c604080d71c5e3892042c0850072212c3384a2787a220624c1c59f07820e161df8385069d237e04081430d921b2c34a88df15ad25c603f898282db05b44c1469f821204440898a2682db020c4b84057822605b2023c0330d2a015c34f8239008d2b8e03783e91219015e65186a300ad27a60da802e93cf279c1c989e895c328dc08489ea822b04544c98a43021e27fa53ecc1f1a3129ee0408a8c94eb248c1c98a8494db29141c98a4894cb29ec4f4829d14c929ae5358aff06ba2baa535c36706b22bca377c11f0ddd28d64c38deb15112436486807901022472486c90d00fa28d2533cb89166127d64fa896f00e22432530c085005d260e66a8cd11305296e0dd81c1052127d603c807311e521ae43588670ece21a202fc05f013127864f88a1f0236262a4e5ca2b14920424503497180ea25c24d3c9a7079620e24d3c2390796211a1b5c36b005d07ae48181eb13e90a4e3d78b3d0525050606e814091e301d403d88f0865b0cb4707484b9b8a01a241ec83d0472212a4bac0ef019925ae29a88508aef15dc2fd8b228af315e470d820292c31a1c359845b08222f6a3e2c36f085e03bc230467b84de14ea2efc3a71bd6348c1c445b58b6a177c0d781a314d5177e2da8a61034e29f22dac1a5036206b4533459994da068c53f44cd83623ae21ccc4191bc60f0c1a14391821204344b3437786ee25d44b0437792d6274c0948a1686432ccc60741a1826632c20b9c5471849007619085e28007186c2fc8629000612541bb8dc50cf62e740a481470a8e15342cc867f0cc619946db8d31026604c425786450c821c7c689873f038a362c5a2826b04ea09dc65a85e3064235441fa84dd0a5a0d540d0817315b2266c4a089c11402007457141a192a6269c4e58a0b15de0074581417382e627ac4d789e11212278c04180e1034105ce06d8391083205cc6bf838887232a244a28a5b14ea020c0d043778006186c2fc8c97095e2e746128c550c8a19042a3854d01ee2d1c33280271bea2de42f18c570e7e1372021c04306ee25541c8894086ef0e4c1ca8ae080872b7c4a5839915f5000e62180f70c3617e4001867b0a8e153c2c985990cca177c0aa8b79004e1b8c3204003829e310c30d85f900860c9c2a98d310cfe310c07b815501260254046861b0bf2190468e83770e3a04c45ce8c551b1630f45af826b099a13542da83f5129629744e48b1b0006281a2dacc43184a186c2fc8dc518aa151c33282d70e3a0c2c15285b50f890fd645383a9074a2682021c71d0c36371407b85f906ea289476a8c0f184a315459f8131004a02342a385510a9e2d7c15b8c710cca010c21d827704fe059c1fa4c978bf2186c64b8662988717e430d8645188630942a786e38e9628922efcb2301ee137413f8d8a89f7176c2ef85e1050a09f43718275167213ea371c7d9028a1b8a0bac18d09160cec0ba4c8b831a13925dcc2f30f592ebe0a287d891930dcc1f446e384be1f0a1c0c4fd07011b3e22684bc873715843ac870107362ee42d446778c3a322a2c7c4b9096a150e07b809511910ec60e884c50aee156219ec0e91dbd05d6028858f175e19dc3718543076105ce06d841908910076038833c800725dc35886a10d9e05d40b9801d0006011a642c0a506ca180c390417d81220dcc0788ceb1cc200bc008817d1b3d2d4e048837307c113a604b85b706f60f8a0f6c15b09d20ddc26a8b531be207b2633cd291ac5289607c845a944703a46334975821625d21f2c43f113211fc1f247e587da186464247af82c606622dac7e50b6a1eba485ca23144a0e4c48542178472085a6afce7d005d3566044802e9aab04fc09c8087005d06e60dc802e8ef309643bc472d8f161cb268ccd1915f9354e1e88cba8fc31fdc1e587e089f7176c13084fb16150c0618087ac9aa3272456f840515f128c650e8a2b0b4e28c2649c12b13ad307e250849f15f12a5e027870a94af00b4014845a8a7f17cc16d853e937b295c54b82711379061613081848c5b01b4035800f004a0652300c38b0c01138e01182b68827182c5b787391926138c209862c8e07)) (q (ReplayFast.packedGroup 6 0x8b654683a5151108161388a5e83eb2bf46848a928337066c56b83a0833b311419b419b95ae080c2a883bc8313151c2a5822c82f7090411f802e82c7168c72a8a6702c608ba0b6c28b09f60a3a065c7530b59006e0c281888003000407a801b0e3a167c22f8387111502ce0358a1913be047c528406b8ef204240868a0e8037000400d825101ea032c0fa8e5f09da169462a806b016605ec085846f17f62d7c575843d04aa094c13a80ba8197006c03585a50166000407a82048167342c5a2406b80362fec00080f51b7e01aa044cdab0da101ae00d800101ea117c1ba8251092a397c2d28c5517122d7c575806b121a02240658d53194502265a18c55020e342c0cd84ed057e212c2da889c80d7006c00080f50b4a31545c48e5f0e6a09442578bd30bb2119a00dcc250002153430d8bd2800331542d2806b0166000438e8dff18e604d4044400180d608cc2d2827f168a01ac63985a518aa09fc5c4800100d6006c08385a5016626341198dbd02da09fc51889d1168606742698c18833b01ac11980011b7a315457580ef00360334009819d020e1694059898d02da09fc00a8e6b13a22d0c2da80dd113a1254128427f80d6309407780cd002600342a781508467342c63941f187d628aa059c06b01de35f472f8d7d003609fa042c37d0ee101ae000806b010a1694047804d009207ec0f8803d1c722d12035c4610b4a0214059823300d631542d28b891aa508ce1f1859f0c5a0de4000808508c208cc62a852c87c718b41bc8001010a118411985a507c518b6042846104fd094e1fa82528a5b349c32580488a430fd440a40b381661e52042c71d0002186c0428461016635aa230c001011a03e4059814a87eb0fd445488a685230bb417581fd05210cae03b8083130d02ce0008d27026e006e00080b30002023400d8048846708cc04884ba816712bc6834065982a11a200dc00f110100062d28c55000202cc1958dff00ca1c1c2ec801b00d62c62032c983044a093c6818c9f00c90cae00d82510a6e315400d843d0a4105ee6b18c210edd02ce2d2801b016601ac0bd85a5003602cc1bc8bfb07c502ce0008c73003631542d28b89000202cc6a9879484ff12ec12842539052209c32a8822840b2fec0a541eb80f601f454640018002006c2d28bfb04a2315421e81eb06f212b41f1870719aa173c33341eb80023154685801b16be066c2d28b89168a38842da80b3020e10f44e8890d1686037466a8b39066e140c57287d3065631da000c01b0b4a2fec128800106f212b41f1817b8e0e176458c400198aa342c00d85a517122d140598251092a041c6a889d1121a2d0c06e81430d8e14dc3b482eb05da09ac0f180008167006c5fd8b5f04a203e46fe84af005e0dd40214089930601ae1bc84ad08c1006e30d806b184a022400d82270aa2320200dc06b02f60acc07d8c2501d2186c2a68aef003602cc5808136816701ac0bd801b0c7e16946138205049e041c135890d1686274460c8a308037186c61285470a9a01ac0bd82530b4a309c102824f020e18fc074808915de09ac38e8df31aa22744518809f006a169412781010d821abc4bb80b300361a6c4f389a703d5094e31f837518ae0cdc1428e5a840b186c612854d00d603a45778089184e05ec15980fb0a8e15442d2820504a6340c6ac8093026d085e572839312b105ee0448c2500d627bc147408980d603a46138c870c3616940bd8d03193e093c22d82e1061e25d40a4808882f701ac61285510a8e186c62a85a50c5a085c22a817b0a6e0bb20bdc0e9040609fc0bd81810a5a190a10bc62d05ae01ac6be847b04ea315461382168c5b01ac1358c250a9e1c746138c870b4a0b8c18582e118e6270c24a89f508d226344868aad0c5a27b431f8d5314d927b63d689ed18e22b824f6c9ed14c92ab6486826b021627b4556863f14d92ab66688a65992e29924facc250a9e12bc23449c380d60b8c23d8d7c842f1eac3e187ad042e1f52478c8f113e9268e1ba8c57066e39ac2fd84c8931b12b41ef473f86c60d7456c406b984a153c620806a8acb037407189ba87d7268c0918afc80d730942a785511afa11bc035846d0bc20b4c1f5408988ae186c39f808912e90fae61285470cca321c1788c270ac21f6c3dd87ad0aca1f0a035c06b1afa11e41f543cb87961f323bcc9d7022628ba39fcc250a9a186c695813687d701ac22a8c250a9e11b41f58c5718aa115c61285510a8e309c30d85a505de2634101873f0f5a190c27b87db0f761f5432685f30ef1263622b8c3903e625d432184dd16f125d622b8455192901ae38e8b33184e35f423d800312ea31cc0358d6a92eb1c742d283df14ae30946be847b0006153430d8aad0bc60fec62a8c27190e25d40cd89c3026a18fc4c64d7d984a301e2a78468955b30944f7c54f155926363f08ce691e7263451d48df801e301a17fc07d010601dc479417585fe05d244ec8df1c4e27bc44e4a339472277c14e8a329ad7042c3ca4a6d94622d0c6b889d092e329b448848f180fe23c2134ca1113d6169c503416d92e205b20b2cd7d04d205941174d63844a1dba6a9cb43146204244e58ae10b4e2842625c1bd1895354649189590b4e252a0b7c0ef02dd34c63f0850315fd27464e889b888c331b423049d193a2169c4e4428181d20a043214d1d835a31da1bbc1f71d21) (q (ReplayFast.packedGroup 6 0x238c2a983270bae131426385d10b4a11442298d130f0a23bc46588b081573c1410d80070b4a04b40ce8f050bf2114c30f84510156086c00381f91a26168c1d083bf0a9a0f041a4817b16460ba4164823483f3001c78285f9025a169412781f90cc504b60558f05000e1694330821704fa04b40f78ea2842f001c229861f08a23c1432f8d130cc202ac10d85a5042e0efc487824f06920d1c1738c95004a0cc426e8d92842f168c1c3821d1ae507de2788662833b09f40fb819c81573c14055800704360ddc0cec19d008502ae0558f050b4a001c13e82e7187e32e40f986610cbe086c10b8783066e1f8456f89c9153e297457f84cf04e21ef210bc37d1cce021429980ef0c4a118426e412d993e340c23140ab800e3c1430f80ab1616070432f83f3072102ae30f84511e0a198432f80070b4a3a9c0558c2318aa3b54487824f0f0a0b2417389a309b902ae30f8f050cbe3a9c1f9863f000e114c2288d1317a635b410d828b04c60ddc4f28217025a289c05542178592085c174428b8c3e0fcc00383770c7e2f4c6b6821b020e0a2c19e87e101550a2e003845308a23c1432f861f1a2635b409d8ea705920a2c17440ab929623844728a4913922a7c0558a5c851705ec188427d8a5637dc5d8846284d317e4231421b8b4a001c1bc8b131b09085e0bd8314800f363c0034165818e0a2a023ca71041e084c4bf4007800e053c0b28047000e03e473386390c3e04141be85a508f619840aa8b790dc60fcc5978ea7187a10ec26e80c704f90596023800701f2399c31c863f0c3e04141be8cf50a323c1437183f319b6155c300838d109e33f41f1416382c6059408e812112d105964b6812713ad058e4c989ff023628a2003c163008e001c73380ef042e1e540b289ca842f16940038df71a31058e00381631bee00f20cdc1c51c41058e2d28047000e399c0b18c6d020e104410b816587a21f420b1c047000e3c1a04cc535178625aa003c047000e086c13480c7085618e430f85e31a4e04ec3a58ee704c6153c0b24049806e19da003c21b04d210bc02385a5000e012439a8a37122229241c9819b19c22912024c10504d2001c10d80c7085e10ac023863908a60df42d2813b02c6263404c802f0a46351c4b84007843609a42178dc7008e18fc229837d0b4a14b409a87350092001c0df802f1abe016c3f08cf9153e2b2c14c8a78800f2434083800703371f84031819b15b901262d2852d0e6a011c31f821b04d210bc6e3810706fa2b8c0248a8d143a2a4c4dc8a7f1512027c250835916b60a9c713473581163462296c21b04d2031c21781051b8e10ac08380470c7218fc229837d0b4a04ec0b1898d013200bc0cf81bf0aca23c43a9800682c7187c5e581630bc50d0618d8357068113be3d687470fa9134e1ac8c7684fb06fc1458cb704f90a2e19e8dfa850312840a142698436041c2d2841105162c4c09b87e11a4e085a116c0790edd086e023863908a6214c2d2877916261e543f089ca842f24345038a490ede28aa023c2170b4a011c5898b6a842f011c0828df7045a041c01e8217085610c40778dc70f8a07d476c8463005a11ec6168269025e11b410d854f09de34c2134c9d11686243406e82690fa108b6082822d01de10c423d865f17f109a62508a8d104e2bfa116c0471bee00f411642179bee303c10b422d9bee3b3c10bc90d0ee1011e08280470c3e114c23d83f30bf20554012839080d7041c0a740478c3e04142d2806b0856011c5a18d19004a09a423d404981ba038c4db40478b4a114408280491b2a01ac217861f0502104468c83df00de022c1d18217008e041c2968b0b08f5011e116804712462a2454284d3130d08b64ac8af315ca134c4d540478e7e06bc023822d01ba23fc4e0895f09a70e240198d2300a908b634a8b3b0d0e1a9c37b80550712266a023c9c5128a268406e8046842f2f2c30f8337187a17ec32184d30a59012639a806b03ea10bc21581050c3e0a042288411042e11ec2fc8391004a00f6024803d0e95085e53589d101ba243410b8827151a08b454484a10286389c36284ff1c51085e57f8af3042e1284198814306321b1437b8e32904f29ac0d78c7684d317e41c8406b8c3e0a042298451082201ac4ef80b30b4a2d0c6ca8269142626c45ed86b90d522b8c68c83df01160e8c6f3896e84d3244403d89b314a62f6c06a81af0d72258446e8363148e3864522406b80d6187c14085a504d21e54145cd19011604da134c9d104d201fc53d426984d2104439a828a85030a0465c477996260f7a3b8cb4308221cd451882690edf035c0528b8501811d4e1e78c768e6b2d0c518810d03e91cae0398cae8cef02046674667836a2df21ecc59507b119562b8867681130234044464b889a1caa316c5d917a516d60758b80873b15841ce459f8afa28f22bcc0e91d8d14b631e852c8a9b0e8472083c0860b00bc7258d4e85f330cc18282f910e514b6229885289f703ec5e844d3827604dc215842f018e134a003c9c911c22a7c4728a5d000e0502269c13502c60f142a685e282c70b240b183ee82cb0b240b283ee88c3315c70c843a840b273c1028aa687d7022c5ab43e38af20ba21d0c3bf11de10a215fc35d18ed0a2e5ed827f8d661b140a042558fba21c43e6425388e21f42120c0371a7d08fe75588af08d108ce1be863308bd) (ReplayFast.packedGroup 6 0xa5c27245098a1214aa40fc81f12e6045c0898964903f2824525451787e6145a40ec2ed069223ca02cc04d1d22009402c45098eee2c3c28487c28abf157c3bb8b0f1ad111c63e784890f990bee3d187a50be21d84631412b85f620ea08cc111025611c408c890a8d3f0444238812b0d3e275240dcd8f0c6a0a1a263cb731d490166693804b009a08ac007805887f30e1c67483c1094e0fe42a884c6902b046409548118fb21f7e0a287c28f97123c24687de85eb0bd43e541fb83f63a42407cbbb0ff9145e693880e898f131c28b480f8216033c75680d0901b20bc5dd88348ee71e643ce87970ee61e922cec47f175907662c681d8892312442e04471821a11c2196c0710659108e2408422832716740c94755896634f230ac25f0ea9079e2a481e6884f185421347e58ba6316a11dc1ad04750e661ad83988cfb122c3f245f58bea19f23f0c09706f22f02264c0df099104b6226812c8f7300043eb408f811e1ca22ccccf9183e0652262c4e710fd10e6262859887fb198421c41d7801e00340eb83fc8baf20cc41885d710491cfe2e08d1b0b7d131e263838719591c9e01280291b4d001e0038000841f083c39f46318c0e330431841a7834e2372382c527063d10b624987050e4d08c63dc8a8c842b08c42164047808e2a0c5348215130d1ee65448987150a177c50e47858a962fda3c0c3ab19a51de60478e928ee30244749475391260aa442d443787e610d421b8625165d083e10787528edf2aac4de8dae8edb01dc3b5c3a919a510b60e8876b040510a621684288c5718ac761476b991e2d841154753842625ea10bc21710fd1d261b284488e8f2aec20c89f88e7f298c4c044e3804a138a39ac0fb08b51c163548e0e8dd732240f98e0c8dc731b472946d587be2bf233bc3c911450b460ed830704ce0b42335c415083a27da2e4c5d919d10bee11c884883b3072c17d85c8832707640c9462f81d218ba28bce1f077d0d162cd83450a2e3aca321c4cb19d118be0b286448c0303b4695441398ae104a2f1cbbb1179175e43186d5194917465dd88b28b8f2ad4559841713e5104e728846c852f18bc14b84128ac7166c74742d583be2d92133cc2904ce0c1c73a82d516fd154e1838d6e8a9b2af44fd8417158114e62fa8ada8a6716543b6452d8ac2314a295c5f11d9114a623d84668a3f165c1218e808a3320f444844f185ca19aa132c749026d077e1788d6e82cf077c132816689df005c703405996c60162267c5490a9e16e2265c5d30bb2190a1f1c231173d04461f18111148104ae2388a150256274a264cc6b11d913160d281ad14d112960d681af15310f9e015802307cd11ce2528a7d08e5129653e8a4c803706fc00d44a38a3e1474017446186e63942050ca9312ae273c5608aa711da32840504385870a118472c43858b2a0f0472c851107090f8e08883e285f30be429a8820892316547058d9e81cf036c07080e71359121e04b85b718f111ce528849d149111c608f812513b109061208d651bcd0b1e163888d08fa220a088cad10222283a196c0330659043e4c889fd021e2902147c263051d11861b883be88a710541ad8448888b2f54669443b8be2318a1f1ca17023a277217ec2fd10ea20ca16fc929120a0a7448a40ab8ad602aa0c9c193045d0b7616e82df0f710f462f38c9a878b152c11743a1887e1114444439187a211c41f2437788e2111462e42fd90da0bf440e428b8516293a0b2c2b502c90d3666287da86931f0c3d582dd0fb50d1e2e985d90c810b260158cc6858f120c23f8876855b06bc34b428b894a29342518a4884fb15cc5c54257860e3bf2125c5490a9e16fa124c4911149091e45282a910c108464af8211136909164b4821113c508d62ca83c4843b181c2f68e6f055231ea10bc2a910b104b66c7812c82bf0674177412d825a187c78285f91d4e0b2477e412d825a057c2298451033a08742fc861f042e3a9a10ec12d02be114c22881f884370914123802e83f30bb40cec249049600ba0bdc30b1da9057e77387d10c3e06742fc8ea702be0b246b7415f88a604b40ce857102be0c4c10d87dd162628140bd82f903f1086e5fe85970b7616fc2938b01186d07e6096815f033a1f741898b13140a05ec16b87cd0f86086c3d6417b8c3e17e475382570ae22ff422982d702f6204440d83c905ee183c26183830b161794385878b0f0e013c77f86eb101a0b1c5df880e833b06740af82d7112e225440c85f118863b742b488790cb61ddc5878b36833b06740af843d03f2121c76e87db0be211d43e6421b87920e0c243805118221c2c38285c70a7107e616b843d103e11cc672878108ba3b7458a8814833b04b416b88ab08e617c476e88830ad20f2432d877f0e0215746468327114105ee2b881f91029057e096815f07e61d2c5d4817a82cb0acc017415f825a3c14229815f0f9a15c42ca838707b206720afcf0508a204b41f9861f0bf23a9c0b2857117fa1f741d1821705ce086c2e08b410c860ab4048815f0405086e1d1861f1d4e0fcc22884f70a4e33f412b84c90f5e0d343b5843b0a6a02f4277421784c60ba20fcc595181a067645c85ba82cb187c6448beb02ca11820bdcd3319fd04b600387d68157158c41f408583923372003c5a5000e02ac26384cb025a02142a983270b4a14a44658dd4825b001c055821b0996))))) (q (q (q (ReplayFast.packedGroup 6 0x642268c730ca611bc09c82fd0ec20bd417d413986262b4452189ff02261e5208cc777161e11c2088c1ab14b1006e00d8c010b22144430e8019095a113422a84571ace17042b98bf10436071c0ca84a709dd02ae08888150d3d006e0558d6f003502ae00c844d08ae1154055821b0036300c2568653062e3a6c0af80e90272133c23685d91a26046209cc6330386046642781368157006c6b7801908ae12b42e088b90496300c0558b0d0a660f6402f83168157006425685c1089a13dc5a6801b180611bc74d82d70bde203a02dc7cb10bd006e00c8455089a006c63e804b802e0d3a00dc019089a300c22b8455095a194c025801b03f2086c0ce805b099e3a5c7488653069202ac31e86010272005c17c8e6b125d02ae265846c80b7194c1a484f70a3618e431981c3109e207409e817880370064256845508ae300c025844d0b82149c31c8633109e20bc6aa8b4d0b82351c31f85270f0a194c601846f0036147c02d82eb04023bb467e88250a2e1e5202dc63f051e18fc13182910232089a00dcd4709ee194c17683490156006c0c285f10cb61dfc3a2880f10d60bdc3b7404b86260c442cb851f043617043c288b90096016a0bccbbb0f3505a60748ccc822b15cc3de410f8ade128c2dc408584b6021200cc479003102f60208558811f2e8c3d6406798aa1f5200cc4bd003231540338d0b0ed2023c6a483d70f5a1f6c32687cd0f861f5410187ce811f00640338d0b18aa11bc047801918aa019c64381690032019c68587ad184a15ec2378c550ed202f43ed87cd0f861f543e7864d0ad2185c12e83830396130c1f685f10d3102f6685871d17961f6408a80bc811f04543d64067803212f404781790f2a2e74398830f05e217641eb8c5507b635241a88c0307ba11bc3e7810f1ab6033c0688029002600340cc806708da155c57484e904860d2412b8c4f09cd095e404868f0f91043e0858c1510660bb41a4810e844f1e8c3ce87930f321e5c3c8864d0407130c2c381cb0ad20e0c15d899682f3023c25e801901862ecc7718179019d030e0598794817b1edc3da87b1052e1eca047c4bd003231545d187ad01860f6c6a48c0307ae0d445f38d6b017a023c3ce87990f421e5c2208c3a811f080c3e6808f0f9d080e3ff87f10fce161c0c6833b07da122c21340c380322e8c3d68c5508de045400c8c550f2a02cc30d8ee7018504563ed87d50fae322c3ec410f8b8e19ac3a340fd8c36089a061c5dd1ab6033c36f86491a2a362200cc7db097a11bc08a801901861f7412b83db0c963af418f87050c9206dc076cc01165d030e00c846f0fba139425e811500320f5c3ee8bf3078e11bc3ca87cd0fa62cdc37f855c803312f408a83d708de00643d3864d0fea202c305844107da314432c88e70ffa1df42b787150e7209b473180e90f8100660618019022a12f41eb83db07ba11bc07e810f04060bac3ee87cd0ad2162c2f8826502722f8c07681c1019a33fc057846c84cb0c4413286db0099099630982f106220fc416e8c4c84070b4474d87ad002e0b5c177834b066215dc2c885690a561dfc3bb8745161e2e34101423d8f9a1f3c11e87d484071fd43f489971005043e1e3846f09ee149c28d873d17c6184c3e6838304ca04e402782f10e1612243e740fd87ae0f1c32484f70a36144439e85ef0f761f4c2be87c28187006425e811507ae0f1c07e86491ab61f74309876101860c4c3e683830f2a1f2c54b87cb021d03f608a84bd07ae144427b8668818735bc74d83170db60bba00cc115097a0f5c1ed83dd078e11bc074862f02ca319432484f70b6e16cc2d7851b11721ca436c873d1d2e155c1c5838d0bde195c1768203051205dc07e80c30031195e58f83490f9e195c3e145ef9ade3a6c17882d70ee617bc3f688cf0fd51dce5dd87e28e7b1fa43fe85f1065e0e0c39e45ef8d021e2c3c387450d121d9c2f787f88db312f408a83dd07b6059432484f707ae03a4632866988de1b6433487cb0ee51b663fa87e90f4a172c401466f8db21ed2284c61f01d2191413b883c822b11bc3ee87d70c2604543bb8b0f16e20bc46b7850888e315fc30984710cdd217e446848b1105075e6c781d68ee3363c3b844299b1e10a23bccd8f0ef118066c7860090bb363c42f485b9b1e2e6a13ecd8f04f9214e6c78e08909f363c695433d9b1e0cf200ecd8f0039212e6c78c6683db363c0f644d19b1e1342424cd8f193100ee6c7803a8c5b363c31642c19b1e0b0241fcd8f17a51ca66c78728907b363c75348359b1e2172419cd8f1ce900fe6c7803e850f363c143440d9b1e1032186cd8f06190a166c78284816f363c05b48319b1e38aa417cd8f1bdd16c66c785b09053363c69448279b1e34d2412cd8f1a6520866c78c1a8153363c05447bd9b1e2d422accd8f0ab119f62f288b48b9719f45b48766822b15a469b40bb9d0a045200bc011002e0e2c0a840b9817202ec00a85ca8f5306344f145cb80560cc229ec5cb084d095e3ec85e70fbe14f412b87ac89cb139432c8777161e1f643ca87cd0c0e3bc2272c3a30be215a41f984e50ec22e1a3d3c7cf0cb21ddc5878b770f9919a62b485f10ec232f22bec2db17750b7616e87a905b61e9a295c5ef0cb617cc3de408f88822692025cd8f1a4e023c02585c111be08ba272c6690f990a5e2f38ec90efa1ce4326857d09fa) (ReplayFast.packedGroup 6 0x41c02481eb130e0b7451b80e300e60afc1f082d90746248c70786a704021a5215fc19f151a0afc51b807301c62e9469742d99b2a36441da8728857f0d7c16d41eb8052009402481eb02aa28da0f5c03d009233c45468085033e00a4012810701ca349c071804919e2248c0f58a8d02860e4c3648e27099a2a141e78a951aea128c3fb42019c8e0ca454241cd9d56080201ec03d05ba28da0acc41d152500f65448085033e041c071803d124601e40ac84d315190566083802d004a00a40cf80851512287401e892300f201241f48a9302b22a540df84a314aa07341ad8357151e0cdc54241cd80f2038c0248e270d2e127c3588a8f1bc20b620acc08501c6067c08382be807b0094016804903ae00f454687d10952295c54740e589422a4a042ca7f05ba28dc17a808501ca2a2454681c505f6067c50e82e901021a1c35186e70575039653f82dd146e02145468081038a0bd417d81bd004a00b40148b4f14d2067c07286910d9a386454a8a55150a05640f1804c81cb035c07280dd13d62a3c70089b8810b0bd401680491b2229fc17a8091005a0094024810705ba28dc1f483a3037a07140e68a8505f600940168029169e29a454a819f009216942ca8d9d010a32ac50e898719a61a9c37a86f90d2a379428680d701ca2a2431489eb0f8a2a3a048c04916a6365c2ca809085f72a54024836706c60d745468a8515122d4c6cb831d09210bd653f81c5152a0bd41b1835d150a2a2418e802d06610bd6083819f05ba28dc491807918ee28dc174c0d701ba09b44f542dd8092361a16cc2c113710b4630f864516221d72157c04901d60ac40aa82411372287404f8a93012a0abc54642b18092053a120c0a70da102de218842b016d015e03984450e550126024810500ae27ac0248241151e03bc066801311010abe083812f130e0cac01b83a904f70ac402a424180ae27ac120826d9b8e26e20dcc37b0371090602484031521021603c8073124632ac4c34049810a2a3c25784ad151a015c4f58dc7137201244c384ad151a005c6938e6b14e9012651b8a93143a0374024408580ae27ac21e801909622a4c0428411082a2a24276805713d628745468365152603ac21e89b901c20904491808d1a4e261c19583a90246334c3538695033e0dac3ba424180ae27ac50e8a93151a03ac0f58241020e052409789870752334c1c986a7150a1a540cf836a8483015c65989ea810b10f400c84b104da090450e8923151a0d94549805713d603ac21e849513720384203877507fe02144c38087025e052a042c09f006a0ea4091832d1c1e10b41c783970d4e1a9470c86f50d5e1afc5448eaf01fe02141a1426d943a10f400c84b1151a0d9454984951a4e261c19583a9006e048c02a86a70d561abc39187110de60f4c24985610afe09044dc80e10d2a1d2475785eb0c0e142c1578d4c848309b402bc24100ae09ec54684ad003109ee13d82410032015a13dc2d9130e0b441208a3701ea2a4c50e83a919c6104420e8a891bbe20fc1b78d77002a09ea16ccd271246090451b8081092a0e4c5428e1915122a4c6648a1c85a3090451b808100ae11bc06b8265092a234446689b9013a0b4449181430d8a1b1c35986ad1b5225dc1f6861904b217dc3498713003210f41c9840a85a326e41208a370102015c2378265092a234446682d1151e2a4c50e82091ae21b145ef8cc90d46106c20f8a8904b217dc1b786930e26102c338819f054e29fc07d8a6105e90b4612083c71d9509061688a8d143a029412084af15262a3c08f841703ba1ad435c8bcf0d7e1aa416e89b90eea0b644918e1b0072386451a42d9814a07ac01a8dcd01fe14ec0f182d9058609ac1748a8085bb09042578a8f1526105c50e80a5023e077435c86a9092a0b4454680f10112248c0f582dd010e0bd63b5898685bb0d9406d841703ba1acc68f819f0e420e4c542836b17562a2454a83a50a020e62120ca9105a22a34549839512460b746938a1d130e0cac12042dd951a0ea415d42db9c322a12168c4b309622a3c54882d108022a12168c4b1052f11842344057946e099425c84bb143a029451b8a9115260a5c4918057006a2e9a14bc495146e28741bc8a93052e0f5c1688cc904022a22168ca3700e60aee6938986852f2dec1d182971992090454483b7130d0a5e05280d700e6261c61a8a89083a1bbc002801e852302040398a8d1602261a144c2db0f8509b66e389ea84cb2a4c0868a1c8123024439442639ba230544198caa83af33ac7308d951b2215cc0eb42579406259a117c59717ae086c2df422787ba368a076c44d0c3e089c5f685d3045e192407b80e908662fd470880ec845f11340cc42278a4a1444597864a840726544ae840515d908065de846683f72cf40ad8b631d6507e64148b58819f0f9c067419d889a00020ccc019097106560fd8778830b271c42941799a2a17ec26d8d7b0c8e0a14625413d9052034205ec019096d01b662f80bd00d904e63c2822e81fb03f43ca4119954e28e408989f081fb31cc0594063899e11b200dc01b00321134000806308de35bc74d82f105ae157c3ee401b80c6006c00c846f01fa2edc2a9866f100d03f62268c730f3e1fbc16188371731018e00d8019089a11bc07e87b90fae04e4178813b0fba14d42f8806302323b2209cc7d708761f7207ec0fd0036)) (q (ReplayFast.packedGroup 6 0x19645bb84f70efe1f3c3808e3d064e187c1f98f05089a05d20bcc0070f9a0f2c3c587870f1a1c043a2868908ba19640bf817908de04120bcc3f30c3e15842ae8e3d0ff60c9c0c98d5702f20ce427b850f0eb620020c9c43d089a3c2c3e8417f8f0e1a243c580070f9a0f2c2d286590fe6122445188010c3a14b40bf8c06832300cc3ee417f85fa2bf20bac1790fa5032e0ba80bf09160cec29e403398aa1f5406587cd000e00cc40484fd0bd616042b08ea515ee1d5c3f98b6f0e72188c1f9838080670f2c019846f0196167c3ec41738ac2131c32c40cb800e1f6c003803308f60bec6138c8703421eb461285470962067430d83cb0f9a11bc62a83830be21f5414887d30bf6135c32086450a46134444d8c590f2a03643e7805106762672019c0070fb600cc3e685810796158406584770cb21dfc380875919b216a419384f70fb2186c0ce8649050e2732065c3cb0b4a0f7c23b8afa809f001c3ed40338f9a001c67785eb079616042b0846b0fb6167c604877f0eb216a427b87d502fe3b9c00087cf069611041b68af4800f1f341e58007065e00cc39b87d30a6e1f441c185811b0611bc1cd872f0c0612ac2428795008b1da43ef4007800e1f3401985ff0e6e1f4a003c007006701143ec40078796169401983df065a001c3018af8806711e416b80450f9a0e0c1e587d90066013c62a81f70faa1d0c3e7404f87961f3402282d70066169429b83df0fa2001c23e848505161f3c3ca82f518b100ce3ee8033091204143e740338fb21f7430383830b02158443180cb0f1608dc0e487010e121d6410583af075a111c2d5804f06721f4c27b84fd0a1615d43c1839d0faa00cc27981930dae064440881e31446060a022c5f902e6011433141c998ea1eb427881d90f85011602284790fa1011623781730f9a0e0c2c083cb0b4a12541ef80450fa607243ee825507360ca20e4c4950bf20722022c5a5092a0f7c0b985f9008a07260018665000e11ca022c49508de05cc3e683830b020f2c3ee8255008a1f0c10681c90396073c0fe81e5058a1cb2106c64f08de158415741fd8fba0e0c2b087c303b207240e7832903cb0e0c2b087010eb20e7c594850503f9011632784c1070616042b083290e021d642a08045073e07f417281e50f55011619587ab070616043848759008a08343d6432b8ac20cac309845901961e2c0f28701165505ce0b9832f965a0cb612a83cb0b4a1b52195c56d06531e2c22c431f85ee1f0a17ec3df131a0b6a17dc19d00310bd60988ed485d32e4430a42dd8f9a0cec3ea42db89620062121c24303a23bd216cccb91b6612f2165ce9f1d0d0afe16583f6857b2c14508841716110aee2f3844308fa11d2158c2510b390abe260832f0e061512148c4f915b501163ac87010ac20e7c2d68045046e3242144c0eb029909b605b8c6884cb0fcc082846d095a092a045c5510a96022c410426384c62b342548ac884c7127c15e42318742207a065c57f01950826581873315e104e62cb8138840325f41d38a7683fb16042de41f9930a0e9c545415981d2392c2fe414188d2119c2a78b6681cb1f6c14487ba81b32bac687864081af28e450f810d154d02de0968508816307e42188c728147029c05b80cc8123155401640499bee04b4599402d812228dc01682b0807300e4547802d0092020403c8073151a248c4c3837904c63652048c265005a1e5201ecd2519a500e6132802d00922a4c24f8818805b28740a08987007a2a340518a370072248c03c802d151e02444f580d7020e01240528cf115122e146f1403d805a2a3c04889eb020e012450e8085152500e60a082ba805b028c51b8039007a05044c3802d160203d407d8a7f137205044c38049143a2a4c678809113d6028c51b8107151210745ed853b0d6a09ac1378271179e2a0452a80d918920a745344039812227ac0a08987005a041c02480b1151a2c0407a89b9007233c45ed8159151100e60a08987014628dc35986c501ca01e4491803919d5039604889eb014628dc1048a1c81632a4c04889eb014628dc04080d7009228741048cc917be1b24544841106de1cd453f84cd053a2a545a48a68812309b40518a37016203940408079151a248c0488775014628dc01680ef052103960fe80a301ca28da0fec0a3146e03740588a9300921b2439181fd151e1dd424f860308a6386454441fd8282261c0518a37152600b402480ef16022a3425087d08283050450e41eb8c6e38820a0c04f014604dc6e380a3146e26e403981070282041c01b89b9013e2e9a072c107028103660f181fd1b9e248a051ca93055e27ac01681070092028c54780f901b2261c0438b01026638b40178a8d15062a241ba841d150a381437e86bb05362f6c53f89b9053e1b446ec8a69002620c40548d410c4a094206cc0a3151e0abc4f5804901b2104420e8a8906de289206cc04f01462a3c08380d906f20dd41b7823081b30abc4f58a1d014a028c54780f9005a041c024802f0ace01bc54683a919a61a9c35b80c117b603644dc8a7f0da220c46e540a3943a0abc4f58417020e01240428a8d055e27ac05281dd0d6a1ab404a843d0092055468880a314fe26e420188ed0a7637845488a810eea09ac52a88c919c20b242ca83fd0b75021620b849d190900b60168a1c807b0394546402d807a02140cf8025005a) (q (ReplayFast.packedGroup 6 0x840188ab9012a03c43708a6f03722b0c1b481af194e0d846d88a59156205f449c403180420214510806f010e263c0188abd001227ec08d80a5158215341d48b2103b900c60108085011a24e4013839500622afa042c0850042025c3168466812f03c44744085801227ec51080a5157a036c1b28085012e24e468f86b31582153408f81dc813715340ee4085810a24e404bc089004102160cf802101e20e4c55880b903da2eac1418111158500c607884af0061015608f808480a70424116402194762b0401084950942127c55c8abd06f20b02018c1c9107d008600489fb147600f4010841117be2882010ca3b007a025c56080f5001227ec51d80b5107e0054510802119922ada010c36f039e23aa004c021001228ec56080310942126c24f8ab9157e2af407781788063026c55e8009147600f40188d7906de028c0778021001228ec27680cd10822b544df8a21002a003405680af104e073c2b18d711a2a34b40ac8295180900c60048a3b007a026c55e80a301de00840298ac1156e00c455c8359019a015451080150286015c36286cb1c4e263c37b870f1cd6067c1e98ab106360e4c19f893909fe29841be8ac28063002451d803d01362af405180550061028e0048073947601cc56040318042002451d81430d8a1af427680308137002421e809783321f42010c00914762b0403c8021157a01f624f87d0804310bc55b80ef00f210440048a3b1582015403e84a109362ae455f837908c6026c01e802106ae08845584021820e03bc0048a3b00422b0c31f86e9153634740164021820e0de407780091476008454d80a30fc226fc01681af15a5008608381b100a6002451d80211a3a1bf45408343012e27a42708a6e813701e4077800914762b0403e84a115720de424d8abf016209a423d407d8fa201e60048a3b00fa26fc06e8079097a10bc55b8ab908222b040398053001228ec560817f0d8a1bdc71a81531c2d01f603c8009097a10c441f407980120664256810480ab03bc0048a3b01c6037454d80a3137d014e004805314762b040c88a2080a7041c0298495001228ec6e389bf01ba015401e81430d8a1af4018c9bf1442027c0808031006a33ac49c40558012014c1d18ac1157212f41d2827a80a71f44029800914762b04250849f15722af41bc80ef08b5014e0048a3b1582014c02a8abd093e2064039c10d144101561d18ac1085e2adc1d283ab1572263c1bc8e4480a70e8c0048a3b158203143e884a10936127c55c8abf157a0de41408463131e0fac634847a807b01e403981fd1271002612080091582288476d803d1272349c4c78e190246026c3ca403d801200f42088abd00a62ae41b28ac1093a26fc5108edb01c201f470c8ab7074a026c3ca8055024a1c3455783d30476169454d82d103ee07b43158a5919ee2b0a04dcac100a62ae455b83a5025e0efc3e6405580122af40298ab906ca00f42088ac1093a26fc0708723089228843578eaf0f2a0494557823b05522a6a029c03d00120254029809b025e031c368805481370a24029c4b1020a00f66598009157a2b0409784ed007a014c55c809500ab3b6c230837311920f8470c823480a712743e8403d957a014c258803c80a708344df403d931e2ae41d487cd1db638641df40099582002425984af1572288401e8107025e263c01b80770752015435286bf0202027c4df87cd0c5a2c6201ecc73001212bc082400981d6026c0538009018e0532004c0a706f2390c510809b085e10440758ac1019204bc098898f155e0a0400486d1137d00264c78037020e02541bc8ab7007a00b4109807500a60024353835d0d5e2b0c2a181bf1536378452c403d838227a454d829914dd00264c78037033e015401e86a700121a5406f8a9b038a07040db8ac3041e063c53740a79442026c2178ab708222b0455c8359014e041c097898f00ee177c01e815395620c6473540a79582026c2178ab715720e941ac842b086210440758b590162320c00a80ad01d226fc0d285b5005a020c0d48ab107121bf414581531536029c143428b904e18f42528a9b050f037c01041a986ea372468a8462834b2b0455b8ab9074a28845578ed5059e04940d28e13077d069641582f71025026e07580cd18e628840d28939006a026c5608107025e263c03881a885032b041d183ab04f7210455b41a98fa21f3c23e827a834b02340758154814f2a6c0d281ad036206a40f68a6f15022b0c52c80a7156108ee2688025168d07b654d81a903da2962110c337167211ea106c403157d07f6693898e82b7056c6248cf916ba078c105823b005907b654d81a5035a06c45378a8103da2b0a0fbc9bf153606a46358de082c70dbc512842f13f6104407c81c915820ee47168939012a021c55c898f1da60ea470786a70d6e2f6c41f89be814f0c9c66b8edb19ae2af404981bb01e2029c70186e913f628846ae8ab71572088410f8419131e058c2ef41e5837e13547248cf283b30de42598a24839f1874312845e8343378c1e181a08393116c30f8462834310641a0419380e61e020c8c10d0f2905fe040828082f30de467d4175836a2f3201ec3ab007905ce06a835b17c9013e0288878806731d43eb4007800e1f6c01987cd0322013c42186070b020b54408404f8fb200ce01987dd02f2001c3e683cb0ac2013c23b8b7502e6) (ReplayFast.packedGroup 6 0x3772015c0eb1212037c01580da80a723e402a88fc8057121c4ac80f700560a74496402b89ee00ac0718918805700ac0f78c6d0b620e1c02940e3829e03ac0118425038e04fa06dc94b00aa255a064c91d00aa248205ac0f912a6036c06280b50962252a05ac0f7125a02d407880a30192038c47f80e10a75038e47f82711225038621f87d081b7037c1b28083014603ac07b80d301b5037e07c8952819303e44a980d301ee03ac05180c901060d9406d40dd925606b461740db921224b44ab80a5035a105c61740c992960314258823701e203e44a988ff18da0b242ca80c90ae216ec2028ce11281032606284b108f503164aa80c1028e1f4407880c9018a125c47e40c988060312063c8f5026624f2062c0c1028e03c407c894d11f61f444a78499128e102414b893e8183028c3ca40b581d62422051c0eb1212047c4ab409d997e370c11285731069026e01588ff080a250470c8331128a0c6472e40978246047c4b44091823626a2044c5470789021645288370e81011e02387ac80df1d040fa88a480c7098c51f8817148100c65898084803b01443e64015833203b400a83d7003a024c0438384803b16541eb80f71172052c2678b93012d00560cc8089002a03dc45c83470962018a00ac1990112024c0a48087002a03b40cc84b10b8214446878520802b00c40cc8093010e0224258801d0272170431d814901da18d40c286290a22343c0378c03002a024402d84f7092a2bb412b895d01b6026c04e80a303f205cc0d1820081472a1c5738a7303460d94392409d8b0e0cec3b3899f16de049c3c48608813722345cb88508123300c076805b0332024c04484b10b8218ec0a480ed0c6a06142888d0f041221da018c1990126021c04484b1003a04e42e0863b029203b431a81850a22343c60180a3012222dc01888ac8123024442a8e371181024618b848f06062b1200ec199011212c404985c10c76052407686350a22343c27b8b4d010e00940138c0301ee005404d818b0f5e00746c5871f05260f8c11782d705e2156c3308091013a028e1fa8822813b194440640918122027446388c30b9622ea04ec5e30ba2122c10140918122194432e8777161e016c5c7887a812320b4048878b0bca028c45f40918e761d143b181871189022604483dd096902260cc80f711720d1c04e8464802b005405e83dd07b605946cc401581e603b40448d9910362d5405a8bc50566350c1418c65002a2f5c04883350b82133c3a889db1d0e0dfc1ea835281230244376899917ae025a05cc573040d029e3ee823d0f59028e340867c813b12d41ed84b90b1e1d4467f409b88de1efc67740978b8216e42b989da8123165c36d82271171006e23c84af00361f6a042c0071009020612780908067093c019802c807b03dc01e407f8256221a03bcb1307f101ce0868192807301fc01c4071836607ea035c4ad05b5014e2a781e6807b03e45d0403b99ae1ba425a4031891a082200fc087025e2e0a005c30d1b790026271814a800b0014005801f001210d43e7400b800a002c70c8eda803f0014004854c800b00244fd800b137e035446d88d9002212540028a3b007a007c01881430d8a1b1c35986ad17b625dc20883ed0bee09641538d6115361b7470e827303562b0a018c01f0022001451d803d092a00244fd800b137e03540a18e270d8a00c43598ab917b612b45608abf083a102455b8e19156100c61ac835f156e2ac418e8e6a803f01cc002c00913f62b04002811f144100163ca80f90022052400589bf095e2afc2048ab106ea00bc0cf8ac109662ae400489fb013a03545108005039a2ada002c3590dde0e9420e8005003e2cea010c0771bb5004600489fb004200c40088a3a806301ac010c021001227ec00589bf00620dd41b78ab700762f6c20e8ac080772ac455c800913f61ae437d8e05158100c60108ab9001227ec00589bf013a035401880f9144a118c20880c10d7200ec54d829d14de05d40168083035a1a5c1ac8ab71b0e058a01dc00913f6002c4df80d50ea218fc0168ac301060d9c1564031944228ec00589bf00422ae4040800913f6027406a8031082209fc060403180421cd400489fb1476002c4df8ab901022a6c14d8aaf053a29bc60c826b02b63012010c0210ace28ea010c379144200244fd802103ae24e402984111666094423d8c691a31008655f802114761f4424d8ac080431d54510800913f6002c4df80d500422abc099898f0b9a10440ec402186f2025407c800913f600845a7829f14dd008600489fb05362a6a008c1131581002e510800913f6002c08f8ac0801700244fd80a5004200c455c80950016183400489fb01362af2005c00b157a008401885671571002e35a86bf0016263c00489fb014a349c49c80350201002e00489fb014a00840188ab9012a03c401b808500e201d449c8a810dd2002c558837319d600bc65a8727002231fc199400b80622ae401080f10dd22b0c35a800913f6002c537803b156e0db43a8829d153500ee27081a0801700840188ab9012a03c400489fb13d206d41b68ab70636068400584df02ae065c111803a810b00dc00489fb01b61ae435486b5014a00840188ab9012a03c46ed820b010a2a043748ac3194e29640dd802f06e60db45588ab7063606840d3800b09be29bc0ab8196810b00244fd80db0d52)))) (q (q (ReplayFast.packedGroup 6 0xaaa025ce9b0093077c025804905e22fa459687d100663b541ef825100b9012e17881df0e622fa2024c2f1190e2fa417882e3190e1e54181804510c900ce755803319d201640248b130cbe17640c28b2d029e02cc0254059965a3aac58982510fa200cc32f86610092053c5d9838719d211cc2ec80590ab20c342ca8c6d10a6028a02cc47303c233b402c831505f202da02cc38700c1012e0248794806700cc5968dc70092053c5d980890f2900ce0318045165a1eec0b684fb008a1eec074816d165a01243ca8063029e31a415980b104ea016401980bb009501660248bb31d360c4a025c063008a1eec0b680fb056609d44268099165a01240a780590312017c1498345009502667558b1302f1018e7558049176611bc0228063013231a43dd816d0566212475d8b2d0fa20f1c3e787dd07ca1f5a04cce9b1021022674d83130155018e0248b2d0fa201760a78472809701143dd816502d901261c38b1300c6009c02e80491cfa0f042cd804a8093018c02e8027008a1eec07a80c11626012463480f301d22ecc59686e31a2e04ec188889f109a02242758b4a80c72cb407a80c10fa2012463480f31766018c37183e906da227c04c8311016d018e59680450f7603043e8804901e62ecc1c38b9301320c44031815501e22cb40318d11051d030607a804918d22cb40608d1916262cca060c38701ea01244268547111601143dd84a700ba05943218633107e05b2024c5c9009102de5678ad1093e290a024c0f5165a01143dd80b701e603a45d980490c8a190415982b5018218046828d0d0fca0354043807680932cb407a80450f7602dc07980e9176601246078d0501de213a07ac81101e70114076cca90f7503ae2408b0280eb0bcc12e81cb0d1a1b9410c8b6d05420a8c03a81ad03d1038e17b8e69162e1a2a022c0450fb22cb42fc80e30fba1f4412980eb04aa1f34003838307921f5c63486550faa183c01187cf0c3e04b43208c1309ee14e43e940eb965a094c07187dd0c9e1f44135838716261f3c1f68611072210fc3eb857118d216542ac80eb0fa61c642fa825b02d61f0c64e87aa81d7322470686eb02ba3992071c0450fb2038630d8707165a1f443e680070fae352446b87cf0e2e1f4a022c0e1008a09ac3148b2d01c60fcc15c874d19d2095455340e381be1f7459687cf0c520ac2070cb2d0fa2038407580e31796001a070c0e101d6038c00086290f2a09ac15c87cf0886120455040e18c520382075c7d701c603ac07187950c522cb46a482510f9e182c1f6826b05721d3446a88d30ebe1c6c21140eb8c5235241d040e38fba1e54596860304390386135874c81bf2cb43e840dd95462a9420189ba807712ec25a824b099e03e401d40c78b4a093c63a802c815b006c00c407981b602e201fce8d1c6214c2014c029006301ac08240298052036c018803f0c462e740bd8248807f02b40148079017a352c25d8479007e112c1f9846d04ca133c10d81c307dd00fe22583f31d3633a43a582650a92153c01f815f08621032056c079097611e4237803101b6229412482c31ade20dc17880f281070d24041407980f200c406d83f3020a11b406f84af199610d41b884cf010a0b0c1244079805200c40988d6f102100c601480db0c3e3af407686cf0af204c47738b2d0f7635bc01888070a7e1f1a014c0db005203b43eb4029818e320c06d83f3020a005c23685490a9e00a407584af1d1a3a1c19885bf114a051441b8c4680530fcc063846d071a2cb405e843116b200a405680dd158e0bac072807881bb0fcc063846d071a02f4218802905723b9c06d831301c20b0c07b40c787e633a406e80db01c6031c1f984bb08de11e407a86231dc6103416182b901ef091c41b8aa681eb22941898145106e3a6c16b80b30bad03ce40288070ad20f42071c0c701ba03866a48317017a112c227821b04c9037e08284af086d031e06380dd820a12bc7468436807f04dc593803e81b70fcc674800681ab0dec5e4407f80fe00b2064c26103a605dc14681b702d1031e0558794818b042c09b8794818303a413b85fc80c321740308150817300040cc40b581aa305a052c1eb0bf9028e1188794813700cc15c8c6f04be3a0c718408385da001202ac31f0fb9014e18087dc808f08ac023402b91721702014c01702b1008e1f68765067610fc2104015802a1922010c0f111fe0314010802b01ee03e40148023126a101406d8930804709bc01187ba805324a420280db1249008e25880f701e205b423d402181d603e40608147004202e43e840218182051c07880f900a6008406980f901e203dc07580a3005603040a38083004602d402a893d0536037a010c0d301f203c407b80eb014600ac06081470106008c01482f101be1f4405a80550192252449b80c70d4e09bc010829d0f76082c2cc89168107014c052809b00aa252449083650106038406e40df9252015449540c98d6e10fc0b840b592520a6c49d80b505bd026e494891f128e24d40d6808304de132429d82df06ce250c208809a81732414481849d120d02d6333821f084a058467c80b880ab015420b89270cf624ca029c05311f500ae075890901f200ac4a9409b96922542015c95700560314258894b0146029420b81dd0d721bec078809a805702d407580f101be00ac48088f70192101448d80db802e) (q (ReplayFast.packedGroup 6 0x15cc3eb404f8a4e1f5a022c5250fad00fe1ed87d6807b16fc3eb40338b821f5a011c023173a0006047803300021c741058c8706161f5c0ce80290f2a00f443b80bf00f23154659871f0f5221ea01ec033190e0c2c000871d04161f5c0ce80630052008c62a8199007a038406c83f4800300cc643830b0e3a31543ca8ee7000221e444780cb110900060198c871dce0c2c3ca871d000100ce3b4803300aa00fc773879500031f5c000814f0166033c239403380aa00cc01f876910320ae43a9804f01ad00ce01f8ee704163a7402a87d7006601bc022802d0a320f34423403f9dce1da4011803f01d204f420680f70e0e1f5c000820b00c602240168239011a01441fd89a90102122c41d408d8fae097c1058877108e0b8406480bf0a0e091200ec74d003a262a01fc20b0fae3b9c000876900461c1c07b8199011200b40318e8d05721c1c3eb81410962315461881f1007e0fd42d38217155102263eb80010ed23a540cc404f9032082c658804f1315020e25980e081030b8406f407d80aa039203ac06b03ad01c6091876c80af045c02b406f81d613d2023c27112f1010e1d183ab10822a72015c19900f9009e2e0864900dd009655384a11471004662381e50409002600884af01f20094004802b008e010c0138e3107722c7c3bd8048804f00440158043004a12bc07c814900ba2d3c0134047805600440498bc10087112c024402b9d3600260218011005611540048149113612bc07c8b4f037a059c4404009804a010c17080f90011010e008802b089a0122015cc6f004a004425781b70572009e0e98880804b00940148010804b004425980f9004e330c6e0802501360122013c0110966115431b84af01f2012400282b3081a0ee45988042804b1704015819a802303e400883211da218dc096845117de1d441598165164a0ee4043805f042a07fc67c8046802300947688011025a2ccc68840259a222fbc07482d701f2009c012807104be029416985d9057e116a038c14f00ea0234049809517de0b5c59f808103fe2c6c58f81811b460f046808bef05ae024c046808103fe09e458d802701d22cfc66183110c6e3bec0388285064610a41a54075811a024c16b82cd0102330c58d8c24807b17ec0748199007a38c474682b71729019e5068b07023e28b202cc0b7081a01fa02ac0230e0d01263e787c300ce01243d682f30fba184405588431a75012603387dd082201543e8847f00b202240e8808310b61f64024861d00e902263ee87c30102038c3d5405980ce1f7405580550fa21f5c02c805f1132168c1c383b10f0e1f4c3448c6080ab019c3ee861101561f0c04487d700b2168c1c383ed00aa0ec405187d304ba211202ac0ab0be21f7404080550de1022603387dd0f86204403a861d00aa1f54261858501121f3416e848907061a043c587091dfe0eb43d583c70a3d02261dd8c7d07ae022466f8d271c32020405b892e810702ac0e8885b05761f32033c06701ca16843e18c25175d019e408861b0cfe1f0c12e82f10822020c3eb80011022186c6e287ad00ba03a45ec8641054a13dc5da80668107020c408408987ae147a041c61b00eb017c601857303c61f0c04187ad039618a42d282f301561f743098b8d0b1a14fc3c5878f0da601d45ff818d0fa9020e2cb805f0ae6147c41980f30ee20fc4044833d02ee020a072c30f01c903d607480b081cb1cc43eb8ed50002321c33f86830f9e1f0c3ec8bb91de5018e0318cb10031008e34180eb0616008c0cc862301f902160cc8c731ad5008e042868306160c2433c80eb0c42186c2ed85cf004612c40a040239c623a3439f82cb03aa04542b98e9d05a6133c07280230a5d0216341830b0c4632cc07580f50c42186c2ec85cf058611b400b81411c623a3401f85490bd212bc63782bd0a060212075c7d101ea0404221861b0c461da412880ea8203186c3ec40f78ed21e52075c0eb0f2903d631187ce800b01fc060800481e7165c2b9851f0ee2090a065c18d0b12032a048ca2f0122283a078c9d7025225b2062cb351b660312076c1db18bd03960f9807e81c319142a1864081bf097c17440038006171206ac0030a510306001834c8177000c78240b780060bb2055c0030fb502a600186048147000c677409980f62f72044c00305d5020e1928e788103000c1a4407f80060bba031cbe7196212fa030c2d90da203a4054405f8006020a02ec00305d60394002404b800611ea024c7cf0fba1f443e686770fa9011600180808067093c03f4003800600cc0034003808a037c0018033165a21f424183df19762bf2022c033000619b406f805d008a1eec13682c718d20b9c16b86550092017c025883880bf1a143e7405d975e0122025c87b0b0a0bdc7348b170ce90126001804501da0124437803310ce0ddc06f404980660114076886710ae037c001826d0d0a21a2011c4d909ba147472840038fba000c3b487c301c22eba001c00300660162001c0450f76000c01980df140a012456880030b860c4a001cb2d0fa2008c60187d7165a00cc1ef80231dce000c00084728047012c59687d10066017402f87cd0fb21f3c305802300cd017659687d100ba00cc02fc7dd0f9a0ddc3ec405d8066352402cc0070fad012e59687d10f2a01140198a050902121443b885907e6188c20684c48093012c5f4804905e2) (ReplayFast.packedGroup 5 0x640028d27010e052c0108035001230ac60580e7087a0094035802d004e283c55381ad00f610f457e89cf06ca026405a81e30021002601880051c623a34012879516061d540048be1089a2f34043803d0c6618e44258090807b07d4040403180622c0c00280f90296021c7468e31179a002471180190f2a033c0488313190603d4005807f0141006651780190f2a03c401cc005004a00de0148cb28033001400f8c2b00621e544eb8019143e0a7418b8229143500c600e802480570014043823e80473aac02d401d8046032200ccc93145100160128005003a1e5400c810b08ce04142ee40058f2a007408580f500ba1e5400e810b18e61e5400e810b004a03d4226800b000900760128199003a01743ca80f501650076012801d006200da00ec037004a1b3c00580c3017a03d4015842f00fe00741694037818600dc0128c73017900de012806b00c900ae2ea80b0804b053c3ca80b3004a02bc06a40258176034200ec5510aae03b40ed808b0779002e6b78e9d05721d340058b35003a1e540128c0b0231009600e87951d3a002c59a82b90e9a278200ece9d0016031474e806d00160ae43a68133003a32e40cc401d8fa228e424d804b1549002e1788e9d05721d3403687bb003a1da418387ad006e04d4099800b0fba160c51c87d90bda18c421e802a8017010c74e82b9020e1d340ea81e300a20094005804100f226ec51c892d0072027c34d40259d3a0ae43a681d503c6009424a803d13e228e404d869d1b7a24b2012c7d1004a2a7a01ec54f00a23a7415c874d03c612544f88a39007a1a740ca892c80873a7415c874d143d010602083b31c9900de00e806d1d3a0ae43a682c303c601cc01b813700e2287c24a806d1d3a0ae43a681991472010c2b2805680e33a7415c874d131500de0838131143e262c01b89bb13e2027c07f86c10d861adc3548bdb00e2104420b8a9f1bfa2a8a039c10705861f4450f89bb1316027c01b80ff0d861aa435080711a8a2a7c49680731a1a361c711807501b901ce4c58a1f026e28e424f807315461f1454e401d80fa1e54036801d0fba123401487ce80fb1e5474e82b90e9a053c06b406d9d3a1d3415c8aa6803b3a7400080550ed22e8c03e805100da1e543d682b90039033e5688121135101de03b864080bf017c06340cb8f0e1a2469c405f8f2a0c1c02f40c980520122000c5a5000100ee01d87d6802b00543eb40bf821e1f5a05bc5330fad029626787d68147099c3eb409b84fa1f5a04acc7d0fad024e67f87d6811f103c3eb408d87761f5a044cbd70fad020673987d680f316c43eb406f8a2a1f5a031c5130fad01562c987d680a3))) (q (ReplayFast.packedGroup 4 0x1242e985e10bb21b4474d8019001601fc01d803f01120c1452d80928033020c01d400d8052003405c8008801b003400280490aa60064035804108d1006600280070092154c00b800d003202f470384bb003601a4007838d08da176404780a68037006c5fd40078032001a006c085026e006400f80bd01de00740668013001a0fec02481511d360084056800a8043016400382330149007e035801d910205bc25c4019803e12547558ce9162601ac002874f020e0124161800b1ade3a6c063807f012a023405b826b003a04d458e8d7716be18b406980fb1d3e16644868a3302861b1436386bd0d5a040c00c89d7053a286a00fc01f015a3aaa00fc0c9000a35bc6748eab0266174c2ec806b095e01da00ec7951ade3a74099805f011900664f88977137500460378063005d002600e805516ce0352002c0190f2a002408f8005004a0044010801f181612bc7468a0b135e10142098a0080431e5400c8009023e048c01c8968802300147188e8d0f2a0064004811f024600940158021012e390c25a844d01ea0042010c0090f2a0504011401180ba38c4750800b00fe03044b18d211312320c0c1895b008e1eea004c025000a00dc00487950032283c08e8ad080130024048879480130014718809d002200140048c0b0f2a273c20180668023) (q (ReplayFast.packedGroup 3 0x600287d1000e11fc3088009009219b40008e9d0146014c3dd86730be61e1c3448c1c801300a405d4007800200243ee40018156001406d87cf0fa22f1c06d804900021f72002c00d000e003c257800b002a0114027889b0009002e007806b000e002400680050292051c005846d0a9e0e3405280bf002202a400980290c4d004e00b85fd02b22ea402e400b800e001400681470292003c03585e10bb20fec1f98061009203346b785531d361eb40058133009a01fc1358013113631bc2cc824d06aa339c21c802d05fe091405a82108027296c6a78032801f001c006846b000a05240a38881020a119c234800f0026) (ReplayFast.packedGroup 0 0x558005004a00243e780050006000400387d10f561f342b580cb16ed))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19864 : (runProg 6 (evenMask 217) (s19864,get4 s19864 0) p19864).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h32 h42 h64 h77 h78 h91 h96 h102 h106 h109 h111 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u2 := (R (R (R (R Z3997 u14 14) u32 32) u78 78) u96 96)
  have u66 := (R (R (R (R Z3998 u14 14) u32 32) u78 78) u96 96)
  have u3 := (R (R (R (R Z3999 u14 14) u32 32) u78 78) u96 96)
  have u67 := (R (R (R (R Z4000 u14 14) u32 32) u78 78) u96 96)
  have u27 := (R (R (R (R (R Z4800 u14 14) u32 32) u78 78) u91 91) u96 96)
  have u38 := (R (R (R (R (R Z4826 u14 14) u32 32) u78 78) u96 96) u102 102)
  have good : Claims4 f s19864 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4896 u14 14) u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1124,(R (R Z7271 u64 64) u128 128),Z1124,Z1124⟩,(R u42 Z2147 42),(R u121 Z2979 121)⟩,⟨⟨(R u4 Z352 4),(R (R Z5606 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1326,(R (R Z7651 u64 64) u128 128),Z1326,Z1326⟩,Z2408,(R (R (R Z3261 u111 111) u125 125) u128 128)⟩,⟨⟨(R (R Z621 u14 14) u45 45),Z6752,(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨(R u27 Z1571 27),(R (R Z7845 u64 64) u128 128),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2675,Z3675⟩,⟨⟨Z908,Z6972,Z908,Z908⟩,Z1871,(R u53 Z2809 53),Z3878⟩⟩,⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),(R (R Z4990 u32 32) u96 96),(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨Z1161,(R (R (R Z7361 u64 64) u77 77) u128 128),Z1161,Z1161⟩,Z2210,(R u121 Z3036 121)⟩,⟨⟨(R u1 Z395 1),(R (R Z5642 u32 32) u96 96),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u27 Z1363 27),(R Z7724 u111 111),(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2463,Z3376⟩,⟨⟨Z719,(R Z6826 u111 111),Z719,Z719⟩,(R u65 Z1694 65),Z2706,Z3725⟩,⟨⟨(R u4 Z973 4),(R (R Z7021 u64 64) u128 128),(R u4 Z973 4),(R u4 Z973 4)⟩,(R u38 Z1949 38),(R u117 Z2847 117),(R (R Z4748 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z5125 u32 32) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1211,(R Z7458 u111 111),Z1211,Z1211⟩,(R u42 Z2245 42),(R Z3099 u128 128)⟩,⟨⟨(R Z515 u3 3),Z5810,(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R Z1446 u96 96),(R (R (R Z7767 u64 64) u111 111) u128 128),(R Z1446 u96 96),(R Z1446 u96 96)⟩,(R u57 (R u53 Z2512 53) 57),Z3445⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R Z6862 u64 64) u128 128),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,(R Z1789 u3 3),(R u53 Z2732 53),Z3786⟩,⟨⟨(R u68 Z1013 68),(R (R Z7151 u64 64) u128 128),(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R Z2027 u111 111),(R Z2910 u128 128),(R (R Z4798 u14 14) u78 78)⟩⟩,⟨⟨⟨Z323,(R (R Z5348 u32 32) u96 96),Z323,Z323⟩,⟨(R u121 Z1270 121),Z7567,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2293,Z3204⟩,⟨⟨(R u4 Z561 4),(R (R Z6669 u64 64) u128 128),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1531,(R (R Z7814 u64 64) u128 128),Z1531,Z1531⟩,Z2623,Z3575⟩,⟨⟨(R u65 Z849 65),Z6902,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u4 Z1833 4),(R u53 (R u38 Z2756 38) 53),Z3837⟩,⟨⟨(R u117 Z1069 117),(R (R Z7214 u64 64) u128 128),(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R Z2078 u102 102),(R u121 Z2944 121),(R (R Z4852 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4901 u14 14) u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1128,(R Z7284 u111 111),Z1128,Z1128⟩,(R u42 Z2154 42),(R u57 Z3001 57)⟩,⟨⟨(R u68 Z366 68),(R (R Z5622 u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1331,(R (R Z7672 u64 64) u128 128),Z1331,Z1331⟩,Z2418,Z3331⟩,⟨⟨Z706,(R (R Z6763 u64 64) u128 128),Z706,Z706⟩,⟨Z1594,(R (R (R Z7852 u64 64) u111 111) u128 128),Z1594,Z1594⟩,Z2681,Z3684⟩,⟨⟨(R Z916 u66 66),Z6982,(R Z916 u66 66),(R Z916 u66 66)⟩,(R u117 Z1913 117),(R u53 Z2819 53),Z3883⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5010,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1172,(R (R (R Z7369 u64 64) u77 77) u128 128),Z1172,Z1172⟩,Z2217,Z3052⟩,⟨⟨(R u65 Z421 65),(R (R Z5649 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u27 Z1398 27),(R (R Z7732 u64 64) u128 128),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2472,Z3386⟩,⟨⟨Z723,Z6834,Z723,Z723⟩,(R u42 (R u38 Z1723 38) 42),Z2713,Z3757⟩,⟨⟨(R u4 Z984 4),(R (R (R Z7035 u64 64) u111 111) u128 128),(R u4 Z984 4),(R u4 Z984 4)⟩,Z1986,(R Z2880 u64 64),(R (R Z4754 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R (R Z276 u66 66) u78 78) u102 102),(R (R Z5238 u32 32) u96 96),(R (R (R Z276 u66 66) u78 78) u102 102),(R (R (R Z276 u66 66) u78 78) u102 102)⟩,⟨Z1221,(R (R Z7478 u64 64) u128 128),Z1221,Z1221⟩,Z2267,(R Z3103 u128 128)⟩,⟨⟨(R (R Z540 u67 67) u91 91),(R (R Z6345 u64 64) u128 128),(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,⟨Z1474,(R Z7784 u111 111),Z1474,Z1474⟩,(R u121 (R u117 Z2550 117) 121),Z3471⟩,⟨⟨Z793,(R Z6871 u111 111),Z793,Z793⟩,Z1808,(R u117 Z2740 117),Z3795⟩,⟨⟨(R u53 Z1032 53),(R (R Z7162 u64 64) u128 128),(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u38 Z2032 38),(R u57 Z2927 57),(R (R Z4823 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z330 u67 67),(R (R Z5512 u32 32) u96 96),(R Z330 u67 67),(R Z330 u67 67)⟩,⟨(R Z1282 u91 91),(R (R Z7577 u64 64) u128 128),(R Z1282 u91 91),(R Z1282 u91 91)⟩,(R (R (R u109 (R Z2345 u77 77) 109) u111 111) u125 125),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u68 Z574 68),(R (R Z6686 u64 64) u128 128),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1547 u78 78) u96 96),Z7821,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,Z2646,Z3589⟩,⟨⟨Z864,(R (R Z6916 u64 64) u128 128),Z864,Z864⟩,(R u4 Z1838 4),(R u53 (R u38 Z2761 38) 53),Z3854⟩,⟨⟨Z1088,Z7232,Z1088,Z1088⟩,(R Z2082 u102 102),(R u57 Z2948 57),(R (R Z4858 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4966 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1135,(R (R Z7292 u64 64) u128 128),Z1135,Z1135⟩,Z2189,(R u57 Z3011 57)⟩,⟨⟨(R u68 Z373 68),(R (R Z5634 u32 32) u96 96),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1338,(R (R Z7684 u64 64) u128 128),Z1338,Z1338⟩,(R Z2423 u45 45),Z3351⟩,⟨⟨Z711,(R (R Z6792 u64 64) u128 128),Z711,Z711⟩,(R (R Z1601 u91 91) u96 96),Z2697,Z3696⟩,⟨⟨Z950,(R Z7006 u111 111),Z950,Z950⟩,(R u38 Z1935 38),(R u117 Z2833 117),(R (R Z4734 u14 14) u78 78)⟩⟩,⟨⟨⟨Z175,Z5052,Z175,Z175⟩,⟨Z1179,(R (R (R Z7397 u64 64) u77 77) u128 128),Z1179,Z1179⟩,Z2225,(R Z3075 u64 64)⟩,⟨⟨Z440,Z5732,Z440,Z440⟩,⟨(R Z1420 u32 32),(R (R Z7747 u64 64) u128 128),(R Z1420 u32 32),(R Z1420 u32 32)⟩,Z2495,Z3417⟩,⟨⟨Z737,Z6840,Z737,Z737⟩,(R (R (R Z1760 u66 66) u102 102) u106 106),Z2717,Z3762⟩,⟨⟨(R u4 Z990 4),Z7070,(R u4 Z990 4),(R u4 Z990 4)⟩,Z2003,Z2895,(R (R Z4775 u14 14) u78 78)⟩⟩,⟨⟨⟨Z301,(R (R Z5246 u32 32) u96 96),Z301,Z301⟩,⟨(R Z1232 u96 96),(R (R (R Z7487 u64 64) u111 111) u128 128),(R Z1232 u96 96),(R Z1232 u96 96)⟩,Z2276,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R (R Z545 u67 67) u91 91),(R (R Z6491 u64 64) u128 128),(R (R Z545 u67 67) u91 91),(R (R Z545 u67 67) u91 91)⟩,⟨(R (R Z1497 u77 77) u125 125),(R (R (R Z7795 u64 64) u111 111) u128 128),(R (R Z1497 u77 77) u125 125),(R (R Z1497 u77 77) u125 125)⟩,Z2581,Z3506⟩,⟨⟨(R (R Z808 u78 78) u96 96),Z6876,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,(R Z1816 u67 67),(R u117 Z2745 117),Z3823⟩,⟨⟨(R u117 Z1053 117),(R (R Z7172 u64 64) u128 128),(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R u38 Z2044 38),(R u121 Z2932 121),(R (R (R (R Z4831 u14 14) u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u4 Z335 4),(R (R Z5519 u32 32) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1302,(R (R Z7604 u64 64) u128 128),Z1302,Z1302⟩,(R u42 (R u38 Z2359 38) 42),(R Z3233 u64 64)⟩,⟨⟨(R u68 Z583 68),Z6716,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1553,(R (R (R Z7831 u64 64) u111 111) u128 128),Z1553,Z1553⟩,Z2661,Z3596⟩,⟨⟨(R Z888 u2 2),Z6940,(R Z888 u2 2),(R Z888 u2 2)⟩,(R u68 Z1854 68),(R u117 Z2781 117),Z3861⟩,⟨⟨Z1105,(R (R Z7247 u64 64) u128 128),Z1105,Z1105⟩,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2952 42) 57),(R (R Z4873 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R (R Z4984 u32 32) u96 96),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1155,(R (R (R Z7306 u64 64) u77 77) u128 128),Z1155,Z1155⟩,Z2198,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z384,(R (R Z5638 u32 32) u96 96),Z384,Z384⟩,⟨(R u27 Z1346 27),Z7695,(R u27 Z1346 27),(R u27 Z1346 27)⟩,Z2456,Z3359⟩,⟨⟨Z715,(R (R Z6817 u64 64) u128 128),Z715,Z715⟩,Z1659,Z2701,Z3713⟩,⟨⟨(R (R Z967 u67 67) u91 91),(R Z7013 u111 111),(R (R Z967 u67 67) u91 91),(R (R Z967 u67 67) u91 91)⟩,(R u38 Z1942 38),(R u117 Z2843 117),(R (R Z4742 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5116 u32 32) u96 96),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1186,(R (R Z7443 u64 64) u128 128),Z1186,Z1186⟩,(R Z2240 u111 111),Z3092⟩,⟨⟨(R (R (R Z491 u66 66) u78 78) u106 106),Z5748,(R (R (R Z491 u66 66) u78 78) u106 106),(R (R (R Z491 u66 66) u78 78) u106 106)⟩,⟨(R (R Z1442 u91 91) u96 96),(R (R Z7758 u64 64) u128 128),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,(R (R Z2503 u111 111) u128 128),Z3427⟩,⟨⟨(R (R Z754 u77 77) u111 111),(R (R Z6847 u64 64) u128 128),(R (R Z754 u77 77) u111 111),(R (R Z754 u77 77) u111 111)⟩,Z1765,(R u53 Z2725 53),Z3778⟩,⟨⟨(R u68 Z1006 68),(R (R Z7117 u64 64) u128 128),(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2013,(R Z2906 u128 128),(R (R Z4785 u14 14) u78 78)⟩⟩,⟨⟨⟨Z310,(R (R Z5341 u32 32) u96 96),Z310,Z310⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z7530 u64 64) u128 128),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,(R Z2289 u106 106),(R Z3181 u64 64)⟩,⟨⟨(R u4 Z554 4),(R (R Z6565 u64 64) u128 128),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1505,(R (R Z7802 u64 64) u128 128),Z1505,Z1505⟩,Z2608,Z3547⟩,⟨⟨(R u1 Z814 1),(R (R Z6883 u64 64) u128 128),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u4 Z1825 4),(R (R u117 Z2752 117) u125 125),Z3829⟩,⟨⟨(R u117 Z1062 117),Z7193,(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2066,(R u121 Z2937 121),(R (R (R (R Z4835 u14 14) u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u4 Z345 4),(R (R Z5601 u32 32) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1316,(R (R Z7622 u64 64) u128 128),Z1316,Z1316⟩,(R u109 Z2377 109),Z3255⟩,⟨⟨(R u68 Z590 68),Z6742,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1567,(R (R Z7836 u64 64) u128 128),Z1567,Z1567⟩,Z2667,Z3645⟩,⟨⟨Z899,Z6949,Z899,Z899⟩,(R u68 Z1862 68),(R u117 Z2788 117),Z3874⟩,⟨⟨Z1117,(R Z7254 u111 111),Z1117,Z1117⟩,(R u121 (R u109 Z2126 109) 121),(R u121 Z2973 121),(R (R Z4889 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4897 u14 14) u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1125,(R Z7275 u111 111),Z1125,Z1125⟩,(R u42 Z2149 42),(R u121 Z2981 121)⟩,⟨⟨(R u4 Z353 4),(R (R Z5607 u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1328,(R (R Z7659 u64 64) u128 128),Z1328,Z1328⟩,Z2409,(R (R Z3263 u111 111) u125 125)⟩,⟨⟨(R (R Z622 u14 14) u45 45),Z6758,(R (R Z622 u14 14) u45 45),(R (R Z622 u14 14) u45 45)⟩,⟨(R u27 Z1572 27),(R (R (R Z7847 u64 64) u111 111) u128 128),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2677,Z3677⟩,⟨⟨(R Z911 u66 66),Z6976,(R Z911 u66 66),(R Z911 u66 66)⟩,(R u53 (R u38 Z1874 38) 53),(R u53 Z2810 53),Z3880⟩⟩,⟨⟨⟨(R u68 Z168 68),Z5007,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1162,(R Z7362 u77 77),Z1162,Z1162⟩,Z2212,(R u121 Z3037 121)⟩,⟨⟨(R u1 Z396 1),(R (R Z5645 u32 32) u96 96),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u27 Z1367 27),(R (R Z7726 u64 64) u128 128),(R u27 Z1367 27),(R u27 Z1367 27)⟩,Z2465,Z3382⟩,⟨⟨Z720,(R (R Z6828 u64 64) u128 128),Z720,Z720⟩,(R u65 Z1700 65),Z2707,Z3727⟩,⟨⟨(R u4 Z976 4),(R (R Z7026 u64 64) u128 128),(R u4 Z976 4),(R u4 Z976 4)⟩,Z1977,(R u117 Z2848 117),(R (R Z4749 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z225 u77 77),(R (R Z5126 u32 32) u96 96),(R Z225 u77 77),(R Z225 u77 77)⟩,⟨Z1212,(R (R Z7460 u64 64) u128 128),Z1212,Z1212⟩,Z2248,(R Z3100 u128 128)⟩,⟨⟨Z520,Z5816,Z520,Z520⟩,⟨Z1447,(R (R Z7768 u64 64) u128 128),Z1447,Z1447⟩,(R u57 (R u53 Z2518 53) 57),Z3446⟩,⟨⟨(R Z780 u14 14),Z6864,(R Z780 u14 14),(R Z780 u14 14)⟩,(R Z1790 u3 3),(R u53 Z2735 53),Z3787⟩,⟨⟨(R u68 Z1015 68),(R Z7155 u111 111),(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R Z2028 u111 111),(R Z2911 u128 128),(R (R (R (R Z4813 u14 14) u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨Z327,(R (R Z5350 u32 32) u96 96),Z327,Z327⟩,⟨(R u121 Z1271 121),Z7568,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z2294 u106 106),(R (R Z3205 u125 125) u128 128)⟩,⟨⟨(R u4 Z563 4),(R (R Z6670 u64 64) u128 128),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1533,(R (R (R Z7816 u64 64) u111 111) u128 128),Z1533,Z1533⟩,Z2634,Z3577⟩,⟨⟨(R u65 Z851 65),Z6907,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u4 Z1834 4),(R u53 Z2758 53),Z3839⟩,⟨⟨Z1076,(R (R Z7226 u64 64) u128 128),Z1076,Z1076⟩,(R Z2079 u102 102),(R (R u121 Z2945 121) u125 125),(R (R Z4853 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R (R Z4902 u14 14) u78 78),(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨Z1129,(R (R Z7286 u64 64) u128 128),Z1129,Z1129⟩,(R u42 Z2157 42),(R u57 Z3002 57)⟩,⟨⟨(R u68 Z367 68),(R (R Z5623 u32 32) u96 96),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1335,(R Z7675 u111 111),Z1335,Z1335⟩,Z2419,Z3337⟩,⟨⟨Z707,(R Z6770 u77 77),Z707,Z707⟩,Z1595,Z2684,Z3686⟩,⟨⟨Z917,(R (R Z6991 u64 64) u128 128),Z917,Z917⟩,(R u117 (R u109 Z1914 109) 117),(R u53 Z2820 53),Z3884⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5011,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1176,(R (R (R Z7387 u64 64) u77 77) u128 128),Z1176,Z1176⟩,Z2219,Z3072⟩,⟨⟨(R u65 Z422 65),(R (R Z5652 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u27 Z1403 27),Z7733,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R Z2475 u64 64),Z3390⟩,⟨⟨Z724,(R Z6836 u111 111),Z724,Z724⟩,(R u38 Z1724 38),Z2714,Z3758⟩,⟨⟨(R u4 Z986 4),(R (R Z7036 u64 64) u128 128),(R u4 Z986 4),(R u4 Z986 4)⟩,Z1995,(R Z2881 u64 64),(R (R (R (R Z4755 u14 14) u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z279 u66 66) u78 78) u102 102),(R (R Z5240 u32 32) u96 96),(R (R (R Z279 u66 66) u78 78) u102 102),(R (R (R Z279 u66 66) u78 78) u102 102)⟩,⟨Z1224,(R Z7480 u111 111),Z1224,Z1224⟩,Z2273,(R Z3104 u128 128)⟩,⟨⟨(R Z541 u67 67),(R (R Z6398 u64 64) u128 128),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨Z1484,(R (R Z7786 u64 64) u128 128),Z1484,Z1484⟩,(R u121 (R u117 Z2551 117) 121),Z3472⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z6873 u64 64) u128 128),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,(R Z1813 u67 67),(R u117 Z2741 117),Z3803⟩,⟨⟨(R u53 Z1038 53),(R (R Z7166 u64 64) u128 128),(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R u38 Z2033 38),(R u57 Z2928 57),(R (R Z4825 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z332 u67 67),(R (R Z5516 u32 32) u96 96),(R Z332 u67 67),(R Z332 u67 67)⟩,⟨Z1288,Z7586,Z1288,Z1288⟩,(R (R u109 (R Z2346 u77 77) 109) u125 125),(R Z3209 u125 125)⟩,⟨⟨(R u68 Z577 68),(R (R Z6697 u64 64) u128 128),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z7822 u64 64) u128 128),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,Z2649,Z3591⟩,⟨⟨Z882,(R Z6917 u77 77),Z882,Z882⟩,(R u68 Z1848 68),(R u53 Z2762 53),Z3858⟩,⟨⟨Z1090,(R (R Z7237 u64 64) u128 128),Z1090,Z1090⟩,Z2083,(R u57 (R u42 Z2949 42) 57),(R (R Z4870 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4968,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1137,(R Z7295 u77 77),Z1137,Z1137⟩,Z2191,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u68 Z377 68),(R (R Z5635 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1339,(R (R (R Z7686 u64 64) u111 111) u128 128),Z1339,Z1339⟩,Z2426,Z3352⟩,⟨⟨Z712,(R (R Z6805 u64 64) u128 128),Z712,Z712⟩,(R (R Z1602 u91 91) u96 96),Z2698,Z3707⟩,⟨⟨Z956,(R (R Z7008 u64 64) u128 128),Z956,Z956⟩,(R u38 Z1937 38),(R u117 Z2834 117),(R (R Z4737 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5053,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1180,(R (R Z7422 u64 64) u128 128),Z1180,Z1180⟩,(R Z2236 u111 111),Z3086⟩,⟨⟨(R (R Z461 u2 2) u14 14),Z5742,(R (R Z461 u2 2) u14 14),(R (R Z461 u2 2) u14 14)⟩,⟨Z1435,Z7749,Z1435,Z1435⟩,Z2498,Z3422⟩,⟨⟨Z739,Z6842,Z739,Z739⟩,(R (R Z1762 u66 66) u106 106),Z2718,Z3763⟩,⟨⟨(R u68 Z999 68),(R (R Z7081 u64 64) u128 128),(R u68 Z999 68),(R u68 Z999 68)⟩,Z2007,Z2897,(R (R Z4779 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z302 u3 3),Z5266,(R Z302 u3 3),(R Z302 u3 3)⟩,⟨(R Z1233 u96 96),(R (R Z7488 u64 64) u128 128),(R Z1233 u96 96),(R Z1233 u96 96)⟩,Z2278,Z3158⟩,⟨⟨Z546,Z6513,Z546,Z546⟩,⟨(R (R Z1498 u77 77) u125 125),Z7797,(R (R Z1498 u77 77) u125 125),(R (R Z1498 u77 77) u125 125)⟩,Z2585,Z3540⟩,⟨⟨(R Z809 u96 96),(R (R Z6877 u64 64) u128 128),(R Z809 u96 96),(R Z809 u96 96)⟩,(R Z1817 u67 67),(R u117 Z2747 117),Z3826⟩,⟨⟨(R u117 Z1056 117),(R Z7173 u77 77),(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2055,(R u121 Z2933 121),(R (R (R (R Z4832 u14 14) u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u4 Z339 4),(R (R Z5520 u32 32) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1310,(R Z7615 u111 111),Z1310,Z1310⟩,(R u42 Z2360 42),(R Z3234 u64 64)⟩,⟨⟨(R u68 Z586 68),Z6719,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u27 Z1564 27),(R (R Z7832 u64 64) u128 128),(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2662,Z3613⟩,⟨⟨(R Z889 u2 2),Z6941,(R Z889 u2 2),(R Z889 u2 2)⟩,(R u68 Z1857 68),(R u117 Z2783 117),Z3866⟩,⟨⟨Z1113,Z7250,Z1113,Z1113⟩,(R u121 (R u109 Z2121 109) 121),(R u57 Z2953 57),(R (R Z4874 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),(R (R Z4986 u32 32) u96 96),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1156,(R (R (R Z7331 u64 64) u77 77) u128 128),Z1156,Z1156⟩,Z2202,(R u121 Z3026 121)⟩,⟨⟨Z387,(R (R Z5639 u32 32) u96 96),Z387,Z387⟩,⟨(R u27 Z1347 27),(R (R Z7696 u64 64) u128 128),(R u27 Z1347 27),(R u27 Z1347 27)⟩,Z2458,Z3372⟩,⟨⟨Z716,Z6821,Z716,Z716⟩,(R u1 Z1663 1),Z2703,Z3718⟩,⟨⟨(R (R Z968 u67 67) u91 91),(R (R Z7015 u64 64) u128 128),(R (R Z968 u67 67) u91 91),(R (R Z968 u67 67) u91 91)⟩,(R u38 Z1945 38),(R u117 Z2844 117),(R (R Z4745 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5118 u32 32) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1203 u32 32),(R (R Z7452 u64 64) u128 128),(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R Z2241 u111 111),Z3093⟩,⟨⟨(R (R (R Z492 u66 66) u78 78) u106 106),Z5752,(R (R (R Z492 u66 66) u78 78) u106 106),(R (R (R Z492 u66 66) u78 78) u106 106)⟩,⟨(R (R Z1443 u91 91) u96 96),(R Z7760 u111 111),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,(R (R Z2504 u111 111) u128 128),Z3430⟩,⟨⟨(R (R Z755 u77 77) u111 111),Z6851,(R (R Z755 u77 77) u111 111),(R (R Z755 u77 77) u111 111)⟩,Z1782,(R u53 Z2726 53),Z3780⟩,⟨⟨(R u68 Z1008 68),(R (R Z7127 u64 64) u128 128),(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2016,(R Z2907 u128 128),(R (R (R (R Z4786 u14 14) u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨Z315,(R (R Z5345 u32 32) u96 96),Z315,Z315⟩,⟨(R u57 Z1242 57),(R (R Z7551 u64 64) u128 128),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2290 u106 106),Z3183⟩,⟨⟨(R u4 Z555 4),(R (R Z6567 u64 64) u128 128),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1507,(R Z7805 u111 111),Z1507,Z1507⟩,Z2610,Z3548⟩,⟨⟨(R u65 Z840 65),Z6891,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u4 Z1827 4),Z2753,Z3830⟩,⟨⟨(R u117 Z1064 117),Z7197,(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2073,(R u121 Z2938 121),(R (R (R (R Z4836 u14 14) u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u4 Z346 4),(R (R Z5603 u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1317,Z7637,Z1317,Z1317⟩,(R (R (R Z2400 u78 78) u102 102) u106 106),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩,⟨⟨(R u68 Z592 68),Z6743,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1568,(R (R Z7839 u64 64) u128 128),Z1568,Z1568⟩,Z2668,Z3647⟩,⟨⟨Z901,Z6961,Z901,Z901⟩,(R u68 Z1863 68),Z2806,Z3875⟩,⟨⟨Z1118,(R (R Z7256 u64 64) u128 128),Z1118,Z1118⟩,(R u121 (R u109 Z2128 109) 121),(R u121 Z2974 121),(R (R Z4892 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4899 u14 14) u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1126,(R Z7280 u111 111),Z1126,Z1126⟩,(R u42 Z2151 42),(R Z2998 u106 106)⟩,⟨⟨(R u68 Z361 68),(R (R Z5618 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1329,(R (R Z7666 u64 64) u128 128),Z1329,Z1329⟩,Z2410,Z3317⟩,⟨⟨(R (R Z623 u14 14) u45 45),Z6759,(R (R Z623 u14 14) u45 45),(R (R Z623 u14 14) u45 45)⟩,⟨Z1573,(R (R Z7848 u64 64) u128 128),Z1573,Z1573⟩,Z2679,Z3682⟩,⟨⟨(R Z913 u66 66),(R Z6979 u111 111),(R Z913 u66 66),(R Z913 u66 66)⟩,(R u117 Z1909 117),(R u53 Z2817 53),Z3881⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5008,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1163,(R Z7364 u77 77),Z1163,Z1163⟩,Z2213,(R u121 Z3039 121)⟩,⟨⟨(R u1 Z398 1),(R (R Z5647 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1394,(R (R Z7729 u64 64) u128 128),Z1394,Z1394⟩,Z2467,Z3384⟩,⟨⟨Z721,Z6831,Z721,Z721⟩,(R u65 Z1703 65),Z2709,Z3729⟩,⟨⟨(R u4 Z978 4),(R Z7028 u111 111),(R u4 Z978 4),(R u4 Z978 4)⟩,Z1982,Z2859,(R (R Z4750 u14 14) u78 78)⟩⟩,⟨⟨⟨Z228,(R (R Z5222 u32 32) u96 96),Z228,Z228⟩,⟨Z1215,(R (R Z7467 u64 64) u128 128),Z1215,Z1215⟩,(R u42 Z2254 42),(R Z3101 u128 128)⟩,⟨⟨Z526,Z5855,Z526,Z526⟩,⟨Z1449,(R Z7779 u111 111),Z1449,Z1449⟩,(R u121 (R u117 Z2538 117) 121),Z3469⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z6868 u64 64) u128 128),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,Z1797,(R u53 Z2736 53),Z3789⟩,⟨⟨(R u68 Z1016 68),(R (R Z7157 u64 64) u128 128),(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R Z2029 u111 111),(R u57 Z2920 57),(R (R Z4815 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z328 u67 67),(R (R Z5351 u32 32) u96 96),(R Z328 u67 67),(R Z328 u67 67)⟩,⟨(R u121 Z1279 121),Z7572,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R Z3206 u125 125) u128 128)⟩,⟨⟨(R u4 Z564 4),(R (R Z6671 u64 64) u128 128),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1535,(R (R Z7817 u64 64) u128 128),Z1535,Z1535⟩,Z2635,Z3579⟩,⟨⟨(R u65 Z854 65),Z6912,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u4 Z1836 4),(R u53 (R u38 Z2759 38) 53),Z3840⟩,⟨⟨Z1079,Z7227,Z1079,Z1079⟩,(R Z2080 u102 102),Z2946,(R (R Z4854 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4908 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1132,(R (R Z7289 u64 64) u128 128),Z1132,Z1132⟩,(R u42 Z2159 42),(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u68 Z371 68),(R (R Z5624 u32 32) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1336,(R (R Z7677 u64 64) u128 128),Z1336,Z1336⟩,Z2420,Z3339⟩,⟨⟨Z709,Z6781,Z709,Z709⟩,Z1599,Z2692,Z3691⟩,⟨⟨(R u27 Z935 27),(R Z6998 u111 111),(R u27 Z935 27),(R u27 Z935 27)⟩,(R u117 (R u109 Z1917 109) 117),(R u53 Z2821 53),Z3885⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5027,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1177,(R (R (R Z7394 u64 64) u77 77) u128 128),Z1177,Z1177⟩,Z2223,(R Z3073 u64 64)⟩,⟨⟨(R u65 Z427 65),Z5720,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u27 Z1404 27),Z7735,(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2491,Z3413⟩,⟨⟨Z725,(R (R Z6838 u64 64) u128 128),Z725,Z725⟩,(R u42 Z1726 42),Z2715,Z3759⟩,⟨⟨(R u4 Z987 4),Z7042,(R u4 Z987 4),(R u4 Z987 4)⟩,Z1998,(R Z2883 u64 64),(R (R (R (R Z4771 u14 14) u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z280 u66 66) u78 78) u102 102),(R (R Z5243 u32 32) u96 96),(R (R (R Z280 u66 66) u78 78) u102 102),(R (R (R Z280 u66 66) u78 78) u102 102)⟩,⟨(R Z1229 u96 96),(R (R Z7482 u64 64) u128 128),(R Z1229 u96 96),(R Z1229 u96 96)⟩,Z2274,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R (R Z543 u67 67) u91 91),(R (R Z6489 u64 64) u128 128),(R (R Z543 u67 67) u91 91),(R (R Z543 u67 67) u91 91)⟩,⟨(R Z1495 u125 125),(R Z7788 u111 111),(R Z1495 u125 125),(R Z1495 u125 125)⟩,Z2560,Z3489⟩,⟨⟨(R Z806 u78 78),Z6874,(R Z806 u78 78),(R Z806 u78 78)⟩,(R Z1814 u67 67),(R u117 Z2742 117),Z3806⟩,⟨⟨(R u53 Z1041 53),(R (R Z7169 u64 64) u128 128),(R u53 Z1041 53),(R u53 Z1041 53)⟩,Z2038,(R u57 Z2929 57),(R (R (R (R Z4827 u14 14) u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R Z333 u67 67),(R (R Z5517 u32 32) u96 96),(R Z333 u67 67),(R Z333 u67 67)⟩,⟨Z1291,(R (R Z7587 u64 64) u128 128),Z1291,Z1291⟩,(R (R (R u109 (R Z2347 u77 77) 109) u111 111) u125 125),Z3211⟩,⟨⟨(R u68 Z580 68),(R (R (R Z6706 u64 64) u111 111) u128 128),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z7824 u111 111),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,Z2659,Z3593⟩,⟨⟨(R Z885 u2 2),(R (R (R Z6931 u64 64) u77 77) u128 128),(R Z885 u2 2),(R Z885 u2 2)⟩,(R u68 Z1851 68),(R u53 (R u38 Z2763 38) 53),Z3859⟩,⟨⟨Z1103,Z7242,Z1103,Z1103⟩,(R u57 (R u42 Z2086 42) 57),(R u57 Z2950 57),(R (R Z4871 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4980 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1146,(R Z7298 u77 77),Z1146,Z1146⟩,Z2194,(R u57 Z3013 57)⟩,⟨⟨(R u68 Z378 68),(R (R Z5636 u32 32) u96 96),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1340,(R (R Z7687 u64 64) u128 128),Z1340,Z1340⟩,Z2454,Z3353⟩,⟨⟨Z713,Z6813,Z713,Z713⟩,(R Z1603 u96 96),Z2699,Z3710⟩,⟨⟨(R (R Z964 u67 67) u91 91),Z7009,(R (R Z964 u67 67) u91 91),(R (R Z964 u67 67) u91 91)⟩,(R u38 Z1939 38),(R u117 Z2835 117),(R (R (R (R Z4738 u14 14) u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z5056,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1181,Z7428,Z1181,Z1181⟩,(R Z2237 u111 111),Z3087⟩,⟨⟨(R (R (R Z488 u66 66) u78 78) u106 106),Z5745,(R (R (R Z488 u66 66) u78 78) u106 106),(R (R (R Z488 u66 66) u78 78) u106 106)⟩,⟨Z1436,(R Z7751 u111 111),Z1436,Z1436⟩,(R (R Z2501 u111 111) u128 128),Z3424⟩,⟨⟨Z748,Z6843,Z748,Z748⟩,(R (R (R Z1763 u66 66) u102 102) u106 106),(R u53 Z2721 53),Z3775⟩,⟨⟨(R u68 Z1002 68),(R (R Z7106 u64 64) u128 128),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2009,Z2901,(R (R Z4780 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z303 u3 3),Z5306,(R Z303 u3 3),(R Z303 u3 3)⟩,⟨(R Z1234 u96 96),(R (R Z7511 u64 64) u128 128),(R Z1234 u96 96),(R Z1234 u96 96)⟩,Z2285,(R Z3179 u64 64)⟩,⟨⟨(R u4 Z548 4),Z6515,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1499 u77 77) u125 125),(R Z7800 u111 111),(R (R Z1499 u77 77) u125 125),(R (R Z1499 u77 77) u125 125)⟩,Z2602,Z3543⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z6880 u64 64) u128 128),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,Z1818,(R u117 Z2748 117),Z3827⟩,⟨⟨(R u117 Z1058 117),(R Z7179 u77 77),(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2061,(R u121 Z2934 121),(R (R (R (R Z4833 u14 14) u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u4 Z340 4),Z5583,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1311,(R (R Z7617 u64 64) u128 128),Z1311,Z1311⟩,(R u38 Z2362 38),(R Z3235 u64 64)⟩,⟨⟨(R u68 Z587 68),(R Z6728 u111 111),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u27 Z1565 27),Z7833,(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2665,Z3620⟩,⟨⟨(R Z890 u2 2),(R Z6943 u111 111),(R Z890 u2 2),(R Z890 u2 2)⟩,(R u68 Z1859 68),(R u117 Z2784 117),Z3868⟩,⟨⟨Z1115,Z7251,Z1115,Z1115⟩,(R u121 Z2123 121),(R u57 (R u42 Z2954 42) 57),(R (R Z4875 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),(R (R Z4987 u32 32) u96 96),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1158,(R (R (R Z7342 u64 64) u77 77) u128 128),Z1158,Z1158⟩,Z2207,(R u121 Z3027 121)⟩,⟨⟨(R u1 Z389 1),(R (R Z5640 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u27 Z1349 27),(R (R Z7717 u64 64) u128 128),(R u27 Z1349 27),(R u27 Z1349 27)⟩,Z2459,Z3373⟩,⟨⟨Z717,Z6823,Z717,Z717⟩,(R u65 Z1689 65),Z2704,Z3719⟩,⟨⟨(R (R Z969 u67 67) u91 91),Z7016,(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,(R u38 Z1947 38),(R u117 Z2845 117),(R (R Z4746 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5120 u32 32) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1208 u32 32),Z7455,(R Z1208 u32 32),(R Z1208 u32 32)⟩,Z2242,Z3094⟩,⟨⟨Z493,Z5806,Z493,Z493⟩,⟨(R Z1444 u91 91),(R (R Z7762 u64 64) u128 128),(R Z1444 u91 91),(R Z1444 u91 91)⟩,(R (R Z2505 u111 111) u128 128),Z3441⟩,⟨⟨(R Z756 u111 111),(R Z6853 u111 111),(R Z756 u111 111),(R Z756 u111 111)⟩,(R Z1787 u3 3),(R u53 Z2728 53),Z3782⟩,⟨⟨(R u68 Z1010 68),Z7128,(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R Z2024 u111 111),Z2908,(R (R Z4793 u14 14) u78 78)⟩⟩,⟨⟨⟨Z316,(R (R Z5346 u32 32) u96 96),Z316,Z316⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z7556 u64 64) u128 128),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,(R Z2291 u106 106),(R Z3184 u64 64)⟩,⟨⟨(R u4 Z557 4),(R (R Z6626 u64 64) u128 128),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1509,Z7806,Z1509,Z1509⟩,Z2611,Z3563⟩,⟨⟨(R u65 Z843 65),(R Z6898 u111 111),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u4 Z1828 4),(R u53 Z2754 53),Z3833⟩,⟨⟨(R u117 Z1065 117),(R Z7199 u111 111),(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z2076,(R u121 Z2942 121),(R (R (R (R Z4837 u14 14) u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u4 Z347 4),(R (R Z5604 u32 32) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1319,Z7641,Z1319,Z1319⟩,Z2406,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z595,(R Z6745 u111 111),Z595,Z595⟩,⟨Z1569,(R (R (R Z7841 u64 64) u111 111) u128 128),Z1569,Z1569⟩,Z2671,Z3651⟩,⟨⟨Z903,(R Z6968 u111 111),Z903,Z903⟩,(R u68 Z1864 68),(R u53 Z2807 53),Z3876⟩,⟨⟨Z1119,(R Z7262 u111 111),Z1119,Z1119⟩,(R u42 Z2138 42),(R u121 Z2976 121),(R (R Z4893 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4900 u14 14) u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1127,(R (R Z7282 u64 64) u128 128),Z1127,Z1127⟩,(R u42 Z2152 42),(R u57 Z3000 57)⟩,⟨⟨(R u68 Z365 68),(R (R Z5621 u32 32) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1330,(R Z7670 u111 111),Z1330,Z1330⟩,Z2411,Z3319⟩,⟨⟨Z705,(R Z6761 u111 111),Z705,Z705⟩,⟨Z1593,(R (R (R Z7850 u64 64) u111 111) u128 128),Z1593,Z1593⟩,Z2680,Z3683⟩,⟨⟨(R Z914 u66 66),(R (R Z6981 u64 64) u128 128),(R Z914 u66 66),(R Z914 u66 66)⟩,(R u117 (R u109 Z1911 109) 117),(R u53 Z2818 53),Z3882⟩⟩,⟨⟨⟨(R u68 Z170 68),Z5009,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1165,(R (R Z7367 u77 77) u111 111),Z1165,Z1165⟩,Z2215,(R Z3050 u91 91)⟩,⟨⟨(R u65 Z415 65),(R (R Z5648 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u27 Z1396 27),(R (R (R Z7731 u64 64) u111 111) u128 128),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2469,Z3385⟩,⟨⟨Z722,Z6833,Z722,Z722⟩,Z1712,Z2710,Z3754⟩,⟨⟨(R u4 Z980 4),(R (R Z7030 u64 64) u128 128),(R u4 Z980 4),(R u4 Z980 4)⟩,Z1984,Z2878,(R (R Z4752 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z249 u2 2) u14 14),(R (R Z5236 u32 32) u96 96),(R (R Z249 u2 2) u14 14),(R (R Z249 u2 2) u14 14)⟩,⟨Z1218,(R (R Z7473 u64 64) u128 128),Z1218,Z1218⟩,(R u42 Z2258 42),Z3102⟩,⟨⟨Z532,Z5868,Z532,Z532⟩,⟨Z1469,Z7782,Z1469,Z1469⟩,(R u121 (R u117 Z2544 117) 121),Z3470⟩,⟨⟨Z791,Z6869,Z791,Z791⟩,Z1802,(R u117 Z2737 117),Z3792⟩,⟨⟨(R u53 Z1027 53),(R Z7160 u111 111),(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2030,(R u57 Z2922 57),(R (R Z4822 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z329 u67 67),(R (R Z5510 u32 32) u96 96),(R Z329 u67 67),(R Z329 u67 67)⟩,⟨(R u121 Z1280 121),Z7576,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R (R u109 (R Z2344 u77 77) 109) u111 111) u125 125),(R (R Z3207 u125 125) u128 128)⟩,⟨⟨(R u4 Z566 4),(R (R Z6685 u64 64) u128 128),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1544,(R Z7820 u111 111),Z1544,Z1544⟩,Z2639,Z3583⟩,⟨⟨Z859,(R Z6914 u111 111),Z859,Z859⟩,(R u4 Z1837 4),(R u53 Z2760 53),Z3841⟩,⟨⟨Z1082,Z7230,Z1082,Z1082⟩,Z2081,(R u57 Z2947 57),(R (R Z4856 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4924 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1134,(R (R (R Z7291 u64 64) u111 111) u128 128),Z1134,Z1134⟩,(R u42 Z2162 42),(R u57 Z3010 57)⟩,⟨⟨(R u68 Z372 68),(R (R Z5633 u32 32) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1337,(R (R Z7681 u64 64) u128 128),Z1337,Z1337⟩,Z2421,Z3341⟩,⟨⟨Z710,Z6787,Z710,Z710⟩,(R (R Z1600 u91 91) u96 96),Z2694,Z3692⟩,⟨⟨(R Z940 u3 3),(R (R Z7000 u64 64) u128 128),(R Z940 u3 3),(R Z940 u3 3)⟩,(R u38 Z1928 38),(R u53 Z2822 53),Z3886⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),Z5046,(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨Z1178,(R (R (R (R Z7396 u64 64) u77 77) u111 111) u128 128),Z1178,Z1178⟩,Z2224,(R Z3074 u64 64)⟩,⟨⟨(R u65 Z428 65),Z5723,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1409,(R (R Z7740 u64 64) u128 128),Z1409,Z1409⟩,Z2493,Z3415⟩,⟨⟨Z736,Z6839,Z736,Z736⟩,(R u42 (R u38 Z1729 38) 42),Z2716,Z3761⟩,⟨⟨(R u4 Z989 4),(R (R Z7052 u64 64) u128 128),(R u4 Z989 4),(R u4 Z989 4)⟩,Z2001,Z2891,(R (R Z4773 u14 14) u78 78)⟩⟩,⟨⟨⟨Z281,(R (R Z5245 u32 32) u96 96),Z281,Z281⟩,⟨(R Z1230 u96 96),(R (R Z7485 u64 64) u128 128),(R Z1230 u96 96),(R Z1230 u96 96)⟩,Z2275,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R (R Z544 u67 67) u91 91),(R (R Z6490 u64 64) u128 128),(R (R Z544 u67 67) u91 91),(R (R Z544 u67 67) u91 91)⟩,⟨(R (R Z1496 u77 77) u125 125),(R (R Z7790 u64 64) u128 128),(R (R Z1496 u77 77) u125 125),(R (R Z1496 u77 77) u125 125)⟩,Z2576,Z3493⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R Z6875 u111 111),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,(R Z1815 u67 67),(R u117 Z2744 117),Z3808⟩,⟨⟨(R u53 Z1043 53),(R (R (R Z7171 u64 64) u111 111) u128 128),(R u53 Z1043 53),(R u53 Z1043 53)⟩,(R u38 Z2042 38),(R u121 Z2930 121),(R (R (R (R Z4829 u14 14) u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨Z334,(R (R Z5518 u32 32) u96 96),Z334,Z334⟩,⟨Z1300,(R (R Z7596 u64 64) u128 128),Z1300,Z1300⟩,Z2348,(R Z3232 u64 64)⟩,⟨⟨(R u68 Z581 68),(R (R Z6710 u64 64) u128 128),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z7826 u64 64) u128 128),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,Z2660,Z3594⟩,⟨⟨(R Z887 u2 2),Z6934,(R Z887 u2 2),(R Z887 u2 2)⟩,(R u68 Z1853 68),(R u117 Z2780 117),Z3860⟩,⟨⟨Z1104,Z7246,Z1104,Z1104⟩,(R u57 (R u42 Z2091 42) 57),(R u57 Z2951 57),(R (R Z4872 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4982 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1151,(R (R Z7304 u77 77) u111 111),Z1151,Z1151⟩,Z2196,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u68 Z379 68),(R (R Z5637 u32 32) u96 96),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u27 Z1343 27),Z7688,(R u27 Z1343 27),(R u27 Z1343 27)⟩,Z2455,Z3355⟩,⟨⟨Z714,(R Z6815 u111 111),Z714,Z714⟩,(R (R Z1604 u91 91) u96 96),Z2700,Z3712⟩,⟨⟨(R Z966 u67 67),Z7010,(R Z966 u67 67),(R Z966 u67 67)⟩,(R u38 Z1940 38),(R u117 Z2836 117),(R (R Z4740 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z5102 u32 32) u96 96),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1182,(R (R Z7433 u64 64) u128 128),Z1182,Z1182⟩,(R Z2238 u111 111),Z3088⟩,⟨⟨(R (R Z490 u66 66) u106 106),Z5746,(R (R Z490 u66 66) u106 106),(R (R Z490 u66 66) u106 106)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z7753 u64 64) u128 128),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,(R Z2502 u111 111),Z3425⟩,⟨⟨(R (R Z753 u77 77) u111 111),(R Z6845 u111 111),(R (R Z753 u77 77) u111 111),(R (R Z753 u77 77) u111 111)⟩,(R (R (R Z1764 u66 66) u102 102) u106 106),(R u53 Z2722 53),Z3776⟩,⟨⟨(R u68 Z1004 68),Z7107,(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2010,Z2904,(R (R Z4782 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z304 u3 3),(R (R Z5327 u32 32) u96 96),(R Z304 u3 3),(R Z304 u3 3)⟩,⟨Z1235,Z7522,Z1235,Z1235⟩,Z2287,(R Z3180 u64 64)⟩,⟨⟨(R u4 Z551 4),(R (R Z6529 u64 64) u128 128),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1500,Z7801,Z1500,Z1500⟩,Z2607,Z3546⟩,⟨⟨Z811,(R (R (R Z6882 u64 64) u111 111) u128 128),Z811,Z811⟩,(R u4 Z1822 4),(R u117 Z2751 117),Z3828⟩,⟨⟨(R u117 Z1059 117),(R (R (R Z7187 u64 64) u77 77) u128 128),(R u117 Z1059 117),(R u117 Z1059 117)⟩,Z2064,(R u121 Z2936 121),(R (R (R (R Z4834 u14 14) u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u4 Z341 4),(R (R Z5599 u32 32) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1315,(R Z7620 u111 111),Z1315,Z1315⟩,(R u42 (R u38 Z2365 38) 42),Z3237⟩,⟨⟨(R u68 Z589 68),Z6736,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u27 Z1566 27),(R Z7834 u111 111),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2666,Z3642⟩,⟨⟨Z895,(R (R Z6945 u64 64) u128 128),Z895,Z895⟩,(R u68 Z1860 68),(R u117 Z2786 117),Z3873⟩,⟨⟨Z1116,Z7252,Z1116,Z1116⟩,(R u121 Z2125 121),(R u57 (R u42 Z2956 42) 57),(R (R Z4885 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),(R (R Z4989 u32 32) u96 96),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1160,(R (R (R Z7352 u64 64) u77 77) u128 128),Z1160,Z1160⟩,Z2208,(R u121 Z3028 121)⟩,⟨⟨(R u1 Z392 1),(R (R Z5641 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u27 Z1358 27),(R (R Z7722 u64 64) u128 128),(R u27 Z1358 27),(R u27 Z1358 27)⟩,Z2461,Z3375⟩,⟨⟨Z718,Z6824,Z718,Z718⟩,(R u65 Z1692 65),Z2705,Z3721⟩,⟨⟨Z970,(R Z7019 u111 111),Z970,Z970⟩,(R u38 Z1948 38),(R u117 Z2846 117),(R (R Z4747 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5121 u32 32) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1209,Z7456,Z1209,Z1209⟩,(R u42 Z2243 42),Z3098⟩,⟨⟨(R u27 Z512 27),Z5809,(R u27 Z512 27),(R u27 Z512 27)⟩,⟨(R (R Z1445 u91 91) u96 96),(R (R Z7765 u64 64) u128 128),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,(R Z2506 u128 128),Z3443⟩,⟨⟨(R (R Z757 u77 77) u111 111),Z6858,(R (R Z757 u77 77) u111 111),(R (R Z757 u77 77) u111 111)⟩,(R Z1788 u3 3),(R u53 Z2729 53),Z3784⟩,⟨⟨(R u68 Z1012 68),(R (R Z7136 u64 64) u128 128),(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R Z2025 u111 111),(R Z2909 u128 128),(R (R Z4797 u14 14) u78 78)⟩⟩,⟨⟨⟨Z317,(R (R Z5347 u32 32) u96 96),Z317,Z317⟩,⟨(R u121 Z1268 121),(R (R (R Z7565 u64 64) u111 111) u128 128),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R Z2292 u106 106),Z3203⟩,⟨⟨(R u4 Z560 4),(R (R Z6650 u64 64) u128 128),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1518,(R (R Z7807 u64 64) u128 128),Z1518,Z1518⟩,Z2613,Z3566⟩,⟨⟨(R u65 Z845 65),(R (R Z6900 u64 64) u128 128),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u4 Z1831 4),(R u53 Z2755 53),Z3835⟩,⟨⟨(R u117 Z1067 117),(R (R Z7201 u64 64) u128 128),(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R Z2077 u102 102),(R u121 Z2943 121),(R (R Z4850 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z351 4),(R (R Z5605 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1325,(R (R Z7642 u64 64) u128 128),Z1325,Z1325⟩,Z2407,(R (R (R Z3260 u111 111) u125 125) u128 128)⟩,⟨⟨(R Z620 u14 14),(R (R Z6747 u64 64) u128 128),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u27 Z1570 27),(R (R Z7842 u64 64) u128 128),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2673,Z3671⟩,⟨⟨Z905,(R (R Z6970 u64 64) u128 128),Z905,Z905⟩,Z1865,(R u53 Z2808 53),Z3877⟩,⟨⟨Z1123,(R (R Z7264 u64 64) u128 128),Z1123,Z1123⟩,(R u42 Z2140 42),(R u121 Z2977 121),(R (R Z4895 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19864 ok19864)

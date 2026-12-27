import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s28815 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3440975) (lf 90119) (lf 90119)) (node (lf 12416524453) (lf 9371972904725949218860) (lf 12416524453) (lf 12416524453)) (node (lf 98531217821732469624815622) (lf 1130488178395004942) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909411) (lf 999887088542007322) (lf 909411) (lf 909411))) (node (node (lf 11476770955) (lf 3539325) (lf 11476770955) (lf 11476770955)) (node (lf 96218744414351) (lf 116560312827956) (lf 96218744414351) (lf 96218744414351)) (node (lf 52232104501263) (lf 140752723410980) (lf 52232104501263) (lf 52232104501263)) (node (lf 958563) (lf 1153022670682914852) (lf 958563) (lf 958563))) (node (node (lf 7748434236364146507923) (lf 918828887084204060) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772698647) (lf 963872582355566650) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 1153018271025725452) (lf 1761367) (lf 1761367)) (node (lf 16980484285) (lf 1153035866567475262) (lf 16980484285) (lf 16980484285))) (node (node (lf 6375563279) (lf 138546787336220) (lf 6375563279) (lf 6375563279)) (node (lf 138551150198956) (lf 117661971955796) (lf 138551150198956) (lf 138551150198956)) (node (lf 1777873) (lf 828750302298963988) (lf 1777873) (lf 1777873)) (lf 3522847))) (node (node (node (lf 1335443) (lf 3211609) (lf 1335443) (lf 1335443)) (node (lf 12550758563) (lf 1135002771930923054) (lf 12550758563) (lf 12550758563)) (node (lf 7047028805) (lf 1022420479438716948) (lf 7047028805) (lf 7047028805)) (node (lf 1859755) (lf 1153040262198132762) (lf 1859755) (lf 1859755))) (node (node (lf 81000834017446539126980612) (lf 94566925910060) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318524526761) (lf 1144013269855240244) (lf 97318524526761) (lf 97318524526761)) (node (lf 8191291231262545068174) (lf 1022439173015715888) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2023635) (lf 1153049059096592422) (lf 2023635) (lf 2023635))) (node (node (lf 5838921751) (lf 954862082686615580) (lf 5838921751) (lf 5838921751)) (node (lf 101716906541208) (lf 113263388508236) (lf 101716906541208) (lf 101716906541208)) (node (lf 122609976533143) (lf 6789077437138304417806) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445881521099734106334) (lf 8191327260602071187536) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 11476967587) (lf 7527055302971760164908) (lf 11476967587) (lf 11476967587)) (node (lf 4228341807) (lf 9372081013107238862932) (lf 4228341807) (lf 4228341807)) (node (lf 59930430971941) (lf 1153024868632461332) (lf 59930430971941) (lf 59930430971941)) (lf 3408175))) (node (node (node (lf 1171591) (lf 3539301) (lf 1171591) (lf 1171591)) (node (lf 103915460059277) (lf 117659421818926) (lf 103915460059277) (lf 103915460059277)) (node (lf 5167996995) (lf 1022439171270885398) (lf 5167996995) (lf 5167996995)) (node (lf 16980484325) (lf 999900283084193848) (lf 16980484325) (lf 16980484325))) (node (node (lf 927820697673220230) (lf 102263507337270) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12550824099) (lf 13825065014) (lf 12550824099) (lf 12550824099)) (node (lf 1728595) (lf 1022435875957178438) (lf 1728595) (lf 1728595)) (node (lf 16980549845) (lf 1153030368069730352) (lf 16980549845) (lf 16980549845))) (node (node (lf 12416393367) (lf 918836583665713180) (lf 12416393367) (lf 12416393367)) (node (lf 105015911276699) (lf 9371981929517390020684) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564384921) (lf 1153012773601722382) (lf 14564384921) (lf 14564384921)) (lf 3211529)) (node (node (lf 8412490009117514285188) (lf 94565516623916) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1441185969646010416) (lf 1035953265466703962) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1892455) (lf 891800697216483350) (lf 1892455) (lf 1892455)) (lf 3277113))) (node (node (node (lf 1187973) (lf 3457393) (lf 1187973) (lf 1187973)) (node (lf 34637904994343) (lf 12080037940) (lf 34637904994343) (lf 34637904994343)) (node (lf 13758980293) (lf 124807321747518) (lf 13758980293) (lf 13758980293)) (node (lf 8523735087) (lf 936857584882286662) (lf 8523735087) (lf 8523735087))) (node (node (lf 11879456909) (lf 1144030862041055239) (lf 11879456909) (lf 11879456909)) (node (lf 103916265447573) (lf 917558) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327403610133) (lf 6051198665889813790732) (lf 64327403610133) (lf 64327403610133)) (node (lf 1040507) (lf 1153035866164822072) (lf 1040507) (lf 1040507))) (node (node (lf 10403070090) (lf 13825064988) (lf 10403070090) (lf 10403070090)) (node (lf 4094074925) (lf 9298122896727891165262) (lf 4094074925) (lf 4094074925)) (node (lf 69825364451407) (lf 1153029266276384782) (lf 69825364451407) (lf 69825364451407)) (lf 3162391)) (node (node (lf 1384489) (lf 954857686519414828) (lf 1384489) (lf 1384489)) (node (lf 55531042086981) (lf 139653278580836) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273498665) (lf 1153024868766679062) (lf 57731273498665) (lf 57731273498665)) (lf 3178821)))) (node (node (node (node (lf 286731) (lf 3211601) (lf 286731) (lf 286731)) (node (lf 15637881001) (lf 11543642156) (lf 15637881001) (lf 15637881001)) (node (lf 7896134315035445444742) (lf 1022421578547707918) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 811051) (lf 6936768489915630878746) (lf 811051) (lf 811051))) (node (node (lf 13624270987) (lf 3441023) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959783715651750) (lf 117659824472116) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912858300615) (lf 1022421580158320678) (lf 114912858300615) (lf 114912858300615)) (node (lf 974931) (lf 6789194543922755797030) (lf 974931) (lf 974931))) (node (node (lf 46731190542357) (lf 94564040146972) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730989123407855638) (lf 1144016568389943354) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106488855) (lf 1153024868095590412) (lf 48934106488855) (lf 48934106488855)) (node (lf 14093884496544902529086) (lf 7674737355146901635140) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6375858199) (lf 1144039658134208540) (lf 6375858199) (lf 6375858199)) (node (lf 4228341807) (lf 116555749474388) (lf 4228341807) (lf 4228341807)) (node (lf 1712289) (lf 972865490375082004) (lf 1712289) (lf 1712289)) (lf 3260709))) (node (node (node (lf 106501) (lf 3359067) (lf 106501) (lf 106501)) (node (lf 24741897609229) (lf 9297996778346138517550) (lf 24741897609229) (lf 24741897609229)) (node (lf 13490512069) (lf 1022439171136667668) (lf 13490512069) (lf 13490512069)) (node (lf 9224444023323630321834) (lf 828752502127525924) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 774698310208405636) (lf 918829990421299246) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 797232803100295312) (lf 954865381221548086) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 8781650092016033906830) (lf 1022420481854636088) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1859795) (lf 8560118009296671146032) (lf 1859795) (lf 1859795))) (node (node (lf 963853893275631750) (lf 98963563118620) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638710399003) (lf 116561923440716) (lf 34638710399003) (lf 34638710399003)) (node (lf 8191327264458147414166) (lf 720660612304289806) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9408965512754617893054) (lf 1153049062854688862) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1351717) (lf 95669054717996) (lf 1351717) (lf 1351717)) (node (lf 69823216672815) (lf 1135024762163773526) (lf 69823216672815) (lf 69823216672815)) (node (lf 107598678076771388835266596) (lf 8191291198819703324692) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3309873))) (node (node (node (lf 204807) (lf 3457383) (lf 204807) (lf 204807)) (node (lf 103915728511117) (lf 11677679662) (lf 103915728511117) (lf 103915728511117)) (node (lf 13758980291) (lf 1130507970409906202) (lf 13758980291) (lf 13758980291)) (node (lf 16980484269) (lf 936852087324147772) (lf 16980484269) (lf 16980484269))) (node (node (lf 1187857) (lf 442373) (lf 1187857) (lf 1187857)) (node (lf 33538930286629) (lf 1144030862041055286) (lf 33538930286629) (lf 33538930286629)) (node (lf 5839151171) (lf 1022435876628267088) (lf 5839151171) (lf 5839151171)) (node (lf 16443416757) (lf 1153049059767681072) (lf 16443416757) (lf 16443416757))) (node (node (lf 14563877013) (lf 12482723868) (lf 14563877013) (lf 14563877013)) (node (lf 9224218816401005428890) (lf 139651667968076) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12765696389844702937114) (lf 7010591488410552565774) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3326217)) (node (node (lf 1368103) (lf 837764094731173932) (lf 1368103) (lf 1368103)) (node (lf 175925887434800) (lf 126451354222682) (lf 175925887434800) (lf 175925887434800)) (node (lf 108203214782563297027211302) (lf 1044923084547358742) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3440955))) (node (node (node (lf 1253521) (lf 3424627) (lf 1253521) (lf 1253521)) (node (lf 91276186993368266130636814) (lf 102266661453876) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130306155323589) (lf 124808529707088) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040911023) (lf 999913477223727184) (lf 16040911023) (lf 16040911023))) (node (node (lf 1204243) (lf 1089626) (lf 1204243) (lf 1204243)) (node (lf 134702322458773) (lf 1144052852273938486) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311307530389) (lf 1153006176397639692) (lf 119311307530389) (lf 119311307530389)) (node (lf 2089211) (lf 1153049060304551992) (lf 2089211) (lf 2089211))) (node (node (lf 102264984453258) (lf 1026937269984591900) (lf 102264984453258) (lf 102264984453258)) (node (lf 8389107757) (lf 1144027563506221134) (lf 8389107757) (lf 8389107757)) (node (lf 8523604055) (lf 8191327224318187470862) (lf 8523604055) (lf 8523604055)) (lf 3326231)) (node (node (lf 7046766631) (lf 8412679162496524402732) (lf 7046766631) (lf 7046766631)) (node (lf 125907840311491) (lf 139653412798566) (lf 125907840311491) (lf 125907840311491)) (node (lf 13282128667113555558440) (lf 1153035863883120662) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3293509)))) (node (node (node (node (lf 1138821) (lf 3375445) (lf 1138821) (lf 1138821)) (node (lf 3959808043) (lf 139649520484396) (lf 3959808043) (lf 3959808043)) (node (lf 8486466157489704943750) (lf 1044959917650018318) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941731) (lf 1153024869035114522) (lf 1941731) (lf 1941731))) (node (node (lf 1155085) (lf 98959536390151) (lf 1155085) (lf 1155085)) (node (lf 8781505959233624260750) (lf 1144013269855060020) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912858267791) (lf 140752723427366) (lf 114912858267791) (lf 114912858267791)) (node (lf 679987) (lf 1153018272770555942) (lf 679987) (lf 679987))) (node (node (lf 83418980840614172431630340) (lf 1135001672419213340) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3825655861) (lf 12483166266) (lf 3825655861) (lf 3825655861)) (node (lf 119311441748119) (lf 1153043559793541132) (lf 119311441748119) (lf 119311441748119)) (node (lf 141304358953199) (lf 8560262135479863541828) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1288081174635429902) (lf 1144040757645852700) (lf 1288081174635429902) (lf 1288081174635429902)) (node (lf 516151) (lf 125358553464916) (lf 516151) (lf 516151)) (node (lf 1859683) (lf 1153011674492731412) (lf 1859683) (lf 1859683)) (lf 3309863))) (node (node (node (lf 1155205) (lf 3490139) (lf 1155205) (lf 1155205)) (node (lf 59926403915789) (lf 7896134300734210031662) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027399365) (lf 124805308399638) (lf 14027399365) (lf 14027399365)) (node (lf 7584194637) (lf 855780696961564720) (lf 7584194637) (lf 7584194637))) (node (node (lf 1171471) (lf 954862082686615559) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 1135009369000722486) (lf 1466419) (lf 1466419)) (node (lf 12396576851988690042896) (lf 1022439173821022268) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007157) (lf 7305757426680649449520) (lf 2007157) (lf 2007157))) (node (node (lf 1677910037) (lf 112155286749212) (lf 1677910037) (lf 1677910037)) (node (lf 94905178115550791936065562) (lf 117661435084876) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9076798001593970114710) (lf 846764700405825550) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260675)) (node (node (lf 88253503491431971867082756) (lf 810742496966901804) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819316910) (lf 1035945569556414550) (lf 12819316910) (lf 12819316910)) (node (lf 134705812644005) (lf 1153049057888632852) (lf 134705812644005) (lf 134705812644005)) (lf 3473717))) (node (node (node (lf 335889) (lf 3309929) (lf 335889) (lf 335889)) (node (lf 6936768500368374268044) (lf 11677859886) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 927853687049044106) (lf 1022439171539320858) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7584211047) (lf 972881983854805054) (lf 7584211047) (lf 7584211047))) (node (node (lf 3288473613) (lf 12483338298) (lf 3288473613) (lf 3288473613)) (node (lf 93091568025198314593337380) (lf 1144031961552699446) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14295916739) (lf 1022439175700070488) (lf 14295916739) (lf 14295916739)) (node (lf 8523800631) (lf 1153024871048380472) (lf 8523800631) (lf 8523800631))) (node (node (lf 1269787) (lf 112156226453532) (lf 1269787) (lf 1269787)) (node (lf 4094124077) (lf 116562057658446) (lf 4094124077) (lf 4094124077)) (node (lf 2072789) (lf 8560117990604973473806) (lf 2072789) (lf 2072789)) (lf 3162383)) (node (node (lf 88859811120682653817520134) (lf 9371783753541599313964) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13624713411) (lf 139646433362010) (lf 13624713411) (lf 13624713411)) (node (lf 135805324288167) (lf 7010555464011580047382) (lf 135805324288167) (lf 135805324288167)) (lf 3350935))) (node (node (node (lf 1646745) (lf 3187075) (lf 1646745) (lf 1646745)) (node (lf 91277957943849737030778894) (lf 918833287546896436) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15906480325) (lf 127558583844968) (lf 15906480325) (lf 15906480325)) (node (lf 62129856913489) (lf 140751985180760) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10403094675) (lf 917509) (lf 10403094675) (lf 10403094675)) (node (lf 9002839869819446395028) (lf 927843785336537146) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443449557) (lf 846764700271607820) (lf 16443449557) (lf 16443449557)) (node (lf 14020088513050675347516) (lf 8191291220809935880252) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 33537050976269) (lf 1144030862041055260) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570810909) (lf 126457662455886) (lf 68723570810909) (lf 68723570810909)) (node (lf 17114587343) (lf 720658413683654676) (lf 17114587343) (lf 17114587343)) (lf 3473693)) (node (node (lf 3825606697) (lf 9371909854331165917228) (lf 3825606697) (lf 3825606697)) (node (lf 8412634141899923931268) (lf 139654889193596) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1049465172316979368) (lf 1153049058022850582) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3260743)))) (node (node (node (node (lf 1204359) (lf 3424599) (lf 1204359) (lf 1204359)) (node (lf 12550774955) (lf 9297969756748374245422) (lf 12550774955) (lf 12550774955)) (node (lf 5973286983) (lf 1022407285298987028) (lf 5973286983) (lf 5973286983)) (node (lf 1958115) (lf 8191246166121964421146) (lf 1958115) (lf 1958115))) (node (node (lf 42334217707533) (lf 1089564) (lf 42334217707533) (lf 42334217707533)) (node (lf 7583703087) (lf 1035926877858742324) (lf 7583703087) (lf 7583703087)) (node (lf 122609439662223) (lf 846773495223779376) (lf 122609439662223) (lf 122609439662223)) (node (lf 2007267) (lf 1153024869840420902) (lf 2007267) (lf 2007267))) (node (node (lf 954846693886673028) (lf 1135002771930857500) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11511025036863824265240) (lf 139650460008506) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 135804250415255) (lf 8191020979543525720078) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304358756543) (lf 8191327255104513048646) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 2617548835) (lf 16912449564) (lf 2617548835) (lf 2617548835)) (node (lf 1040447) (lf 14227996756) (lf 1040447) (lf 1040447)) (node (lf 1892579) (lf 7010591491709087449108) (lf 1892579) (lf 1892579)) (lf 3457325))) (node (node (node (lf 122887) (lf 3375461) (lf 122887) (lf 122887)) (node (lf 90673421238057828838834188) (lf 954858784554647598) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15638077641) (lf 1130507970141470742) (lf 15638077641) (lf 15638077641)) (node (lf 7315693613) (lf 999895885037682736) (lf 7315693613) (lf 7315693613))) (node (node (lf 81605370723237347941498886) (lf 12080701492) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3691405347) (lf 112156226453558) (lf 3691405347) (lf 3691405347)) (node (lf 14027448521) (lf 1130525565012131902) (lf 14027448521) (lf 14027448521)) (node (lf 7852564565) (lf 8560136023695180660784) (lf 7852564565) (lf 7852564565))) (node (node (lf 5972893717) (lf 7516635164) (lf 5972893717) (lf 5972893717)) (node (lf 105016045559963) (lf 1144026463994593356) (lf 105016045559963) (lf 105016045559963)) (node (lf 1549287205854838808) (lf 1044923084010487822) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3514795)) (node (node (lf 99517413531813) (lf 9371756731943835041836) (lf 99517413531813) (lf 99517413531813)) (node (lf 17047216302) (lf 1144031961552912470) (lf 17047216302) (lf 17047216302)) (node (lf 9003074085041039229124) (lf 792721505414152214) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3424567))) (node (node (node (lf 1187975) (lf 3539307) (lf 1187975) (lf 1187975)) (node (lf 8707709974640019669132) (lf 139649654702126) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249124497688531386436) (lf 124805711134758) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8523735143) (lf 936856485370658884) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805715087) (lf 116557158760532) (lf 10805715087) (lf 10805715087)) (node (lf 103916265447603) (lf 139646433181750) (lf 103916265447603) (lf 103916265447603)) (node (lf 1744981) (lf 140753059471464) (lf 1744981) (lf 1744981)) (node (lf 17114783975) (lf 7674737348549831868472) (lf 17114783975) (lf 17114783975))) (node (node (lf 6107127827) (lf 1144026463994478620) (lf 6107127827) (lf 6107127827)) (node (lf 33539064504349) (lf 8412679181188222074958) (lf 33539064504349) (lf 33539064504349)) (node (lf 1826911) (lf 1153025967741452302) (lf 1826911) (lf 1826911)) (lf 3195157)) (node (node (lf 8486285992611741450374) (lf 9371864818334892130348) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8338874188302428700867) (lf 126459138850916) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394278) (lf 7969822184643240591382) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3473729))) (node (node (node (lf 1812045835) (lf 3416479) (lf 1812045835) (lf 1812045835)) (node (lf 131403519221927) (lf 113261777895476) (lf 131403519221927) (lf 131403519221927)) (node (lf 1695823) (lf 1022418281489170468) (lf 1695823) (lf 1695823)) (node (lf 13577312605488510992432) (lf 8560036937906308562980) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12013723795) (lf 1144052852877934716) (lf 12013723795) (lf 12013723795)) (node (lf 31339772796967) (lf 954865383100809274) (lf 31339772796967) (lf 31339772796967)) (node (lf 16443416773) (lf 999887087602483212) (lf 16443416773) (lf 16443416773)) (node (lf 17249050869) (lf 1153043563014766652) (lf 17249050869) (lf 17249050869))) (node (node (lf 1812127759) (lf 1135024762163740700) (lf 1812127759) (lf 1812127759)) (node (lf 139100906021037) (lf 139651802185806) (lf 139100906021037) (lf 139100906021037)) (node (lf 2105567) (lf 6493947549655459119124) (lf 2105567) (lf 2105567)) (lf 3408159)) (node (node (lf 11879653543) (lf 1135001672419590188) (lf 11879653543) (lf 11879653543)) (node (lf 1630279) (lf 1022431474018287628) (lf 1630279) (lf 1630279)) (node (lf 909421) (lf 846764701211131930) (lf 909421) (lf 909421)) (lf 3457357))))) (node (node (node (node (node (lf 155655) (lf 3457359) (lf 155655) (lf 155655)) (node (lf 15637749925) (lf 1035922479812231212) (lf 15637749925) (lf 15637749925)) (node (lf 98531217821735768226848774) (lf 124805308334094) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 909387) (lf 1044923084815794202) (lf 909387) (lf 909387))) (node (node (lf 13624254603) (lf 3359103) (lf 13624254603) (lf 13624254603)) (node (lf 105015105904783) (lf 9371900851529957670964) (lf 105015105904783) (lf 105015105904783)) (node (lf 100949364644900102929465414) (lf 1022413883576811558) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 958547) (lf 8191201135623248773156) (lf 958547) (lf 958547))) (node (node (lf 1220629) (lf 927836086473162780) (lf 1220629) (lf 1220629)) (node (lf 65424767508503) (lf 117660227125306) (lf 65424767508503) (lf 65424767508503)) (node (lf 52232775721031) (lf 7010591487311040937996) (lf 52232775721031) (lf 52232775721031)) (node (lf 9445872513900345131196) (lf 1153040264614051902) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6375858203) (lf 139646433181724) (lf 6375858203) (lf 6375858203)) (node (lf 138551150149804) (lf 9298122900026426048596) (lf 138551150149804) (lf 138551150149804)) (node (lf 2105561) (lf 846764700808478740) (lf 2105561) (lf 2105561)) (lf 3178789))) (node (node (node (lf 1597587) (lf 3227993) (lf 1597587) (lf 1597587)) (node (lf 12550758539) (lf 1144009971319881774) (lf 12550758539) (lf 12550758539)) (node (lf 5973352521) (lf 1022425976996937748) (lf 5973352521) (lf 5973352521)) (node (lf 2056395) (lf 1153043560733065242) (lf 2056395) (lf 2056395))) (node (node (lf 81000834017453136398098436) (lf 11543814188) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 97318524526737) (lf 138550545711156) (lf 97318524526737) (lf 97318524526737)) (node (lf 8781587041621250719886) (lf 1044959919931719728) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2023603) (lf 6936804530807277813808) (lf 2023603) (lf 2023603))) (node (node (lf 84023517546404981246148614) (lf 963869282075574300) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416516248) (lf 9371873843126332932172) (lf 12416516248) (lf 12416516248)) (node (lf 135804653068439) (lf 6936651389728249266190) (lf 135804653068439) (lf 135804653068439)) (node (lf 9445881521099734106302) (lf 1153043564356943952) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12013838499) (lf 7822203208151649861676) (lf 12013838499) (lf 12013838499)) (node (lf 69823216705583) (lf 1026938369496268886) (lf 69823216705583) (lf 69823216705583)) (node (lf 57731139018789) (lf 1153025968144105492) (lf 57731139018789) (lf 57731139018789)) (lf 3440943))) (node (node (node (lf 1237127) (lf 3359079) (lf 1237127) (lf 1237127)) (node (lf 103915728511141) (lf 9298122879135705120814) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107537483) (lf 140752723296278) (lf 6107537483) (lf 6107537483)) (node (lf 15906676941) (lf 140749837697080) (lf 15906676941) (lf 15906676941))) (node (node (lf 7600842263877932630150) (lf 116557158711350) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12550824083) (lf 1135020364117164086) (lf 12550824083) (lf 12550824083)) (node (lf 5839167571) (lf 1022439174492110918) (lf 5839167571) (lf 5839167571)) (node (lf 16980549813) (lf 1153035865627951152) (lf 16980549813) (lf 16980549813))) (node (node (lf 14563877015) (lf 954865381221548060) (lf 14563877015) (lf 14563877015)) (node (lf 105015911211163) (lf 13691125836) (lf 105015911211163) (lf 105015911211163)) (node (lf 977398781112287384) (lf 6936768483318561112078) (lf 977398781112287384) (lf 977398781112287384)) (lf 3227913)) (node (node (lf 8412526037914533249156) (lf 11543167020) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 175926021685304) (lf 125351842578522) (lf 175926021685304) (lf 175926021685304)) (node (lf 57731273252903) (lf 936836693490270230) (lf 57731273252903) (lf 57731273252903)) (lf 3309881))) (node (node (node (lf 1253509) (lf 3482023) (lf 1253509) (lf 1253509)) (node (lf 26941189316623) (lf 1135006070465806388) (lf 26941189316623) (lf 26941189316623)) (node (lf 112713566560397) (lf 138001461280830) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449731119) (lf 999907979665588294) (lf 7449731119) (lf 7449731119))) (node (node (lf 14026940557) (lf 1035945571099918422) (lf 14026940557) (lf 14026940557)) (node (lf 101716973625493) (lf 139646433361974) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308436063486623812) (lf 720658413146783756) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1007707) (lf 8191327247407931654200) (lf 1007707) (lf 1007707))) (node (node (lf 12483518610) (lf 1135020364117164060) (lf 12483518610) (lf 12483518610)) (node (lf 4094074909) (lf 9371909873022863589454) (lf 4094074909) (lf 4094074909)) (node (lf 6376087631) (lf 7969885230639977381902) (lf 6376087631) (lf 6376087631)) (lf 3211543)) (node (node (lf 2751782949) (lf 116559775957036) (lf 2751782949) (lf 2751782949)) (node (lf 97926090784102505085681668) (lf 15435956326) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129454243913) (lf 8191210135125922136086) (lf 62129454243913) (lf 62129454243913)) (lf 3195205)))) (node (node (node (node (lf 548875) (lf 3244369) (lf 548875) (lf 548875)) (node (lf 1400875) (lf 1135001672419770412) (lf 1400875) (lf 1400875)) (node (lf 8486430125394151096454) (lf 1130507969604599822) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 614443) (lf 1153018271965249562) (lf 614443) (lf 614443))) (node (node (lf 11476885643) (lf 3473791) (lf 11476885643) (lf 11476885643)) (node (lf 8781442908838841073806) (lf 1035926877187555380) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912858300559) (lf 1022424878693253158) (lf 114912858300559) (lf 114912858300559)) (node (lf 974899) (lf 6936768496512700645414) (lf 974899) (lf 974899))) (node (node (lf 46732801187861) (lf 1035922479140667420) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407757334) (lf 1026922977138868282) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 52232641372183) (lf 1153025967607234572) (lf 52232641372183) (lf 52232641372183)) (node (lf 14093884496544902398014) (lf 8191246189211708604484) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 6375858191) (lf 126451354222620) (lf 6375858191) (lf 6375858191)) (node (lf 516155) (lf 14227816532) (lf 516155) (lf 516155)) (node (lf 2105505) (lf 999887088139354132) (lf 2105505) (lf 2105505)) (lf 3309861))) (node (node (node (lf 172037) (lf 3391835) (lf 172037) (lf 172037)) (node (lf 26941055082509) (lf 9371783754641110941742) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027399367) (lf 1044959918052671508) (lf 14027399367) (lf 14027399367)) (node (lf 1941613) (lf 846768000148668454) (lf 1941613) (lf 1941613))) (node (node (lf 918813498284261508) (lf 954858787440328750) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 97318457409680) (lf 963872580610506806) (lf 97318457409680) (lf 97318457409680)) (node (lf 1712209) (lf 1022421581366280248) (lf 1712209) (lf 1712209)) (node (lf 1859763) (lf 1153022671488221232) (lf 1859763) (lf 1859763))) (node (node (lf 117657945956486) (lf 12080021532) (lf 117657945956486) (lf 117657945956486)) (node (lf 94905178124558541550665770) (lf 9371900864724097204300) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9076798002144061571222) (lf 1153006176531857422) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 17249067261)) (node (node (lf 55528894275619) (lf 9297942734051098345516) (lf 55528894275619) (lf 55528894275619)) (node (lf 8523341879) (lf 1144031961552732246) (lf 8523341879) (lf 8523341879)) (node (lf 130307766132933) (lf 1153035863748902932) (lf 130307766132933) (lf 130307766132933)) (lf 3375413))) (node (node (node (lf 335879) (lf 3506535) (lf 335879) (lf 335879)) (node (lf 130304007577741) (lf 1135002771931217966) (lf 130304007577741) (lf 130304007577741)) (node (lf 13758980235) (lf 1022425977399590938) (lf 13758980235) (lf 13758980235)) (node (lf 15906480301) (lf 999902482107449404) (lf 15906480301) (lf 15906480301))) (node (node (lf 1140973581) (lf 1089590) (lf 1140973581) (lf 1140973581)) (node (lf 33538930286613) (lf 117653784674358) (lf 33538930286613) (lf 33538930286613)) (node (lf 6107586627) (lf 1022439175163199568) (lf 6107586627) (lf 6107586627)) (node (lf 2023543) (lf 7010609525898806263864) (lf 2023543) (lf 2023543))) (node (node (lf 12416458905) (lf 1135009369000722460) (lf 12416458905) (lf 12416458905)) (node (lf 9224227823600260169882) (lf 7896161339924160348238) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12765696388194831515674) (lf 7305739393590442262542) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3195149)) (node (node (lf 56628540203047) (lf 837764096207568940) (lf 56628540203047) (lf 56628540203047)) (node (lf 4765294659) (lf 15435874394) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777095) (lf 140748227002390) (lf 131407277777095) (lf 131407277777095)) (lf 3473723))) (node (node (node (lf 1384593) (lf 3539315) (lf 1384593) (lf 1384593)) (node (lf 91277957943850287122169894) (lf 9297996781644673400884) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912724033677) (lf 124809066578008) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718415) (lf 1044949473497514064) (lf 17114718415) (lf 17114718415))) (node (node (lf 1543675923) (lf 737287) (lf 1543675923) (lf 1543675923)) (node (lf 6936804533563976614036) (lf 918836586081779770) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14295916741) (lf 747685508469276684) (lf 14295916741) (lf 14295916741)) (node (lf 2056379) (lf 1153025970828460092) (lf 2056379) (lf 2056379))) (node (node (lf 15944730714125) (lf 1035944469373550620) (lf 15944730714125) (lf 15944730714125)) (node (lf 8389107741) (lf 1026933972255146062) (lf 8389107741) (lf 8389107741)) (node (lf 8523604047) (lf 1153040261392826382) (lf 8523604047) (lf 8523604047)) (lf 3162395)) (node (node (lf 3288670245) (lf 963864885774172204) (lf 3288670245) (lf 3288670245)) (node (lf 117111747322053) (lf 16912449648) (lf 117111747322053) (lf 117111747322053)) (node (lf 13282160193960214593576) (lf 8191327228716233981974) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3342661)))) (node (node (node (node (lf 1204357) (lf 3424597) (lf 1204357) (lf 1204357)) (node (lf 3959775267) (lf 810743596478529582) (lf 3959775267) (lf 3959775267)) (node (lf 1646665) (lf 140752723230734) (lf 1646665) (lf 1646665)) (node (lf 2056429) (lf 8191210137324945391642) (lf 2056429) (lf 2056429))) (node (node (lf 42333143932939) (lf 117656670355484) (lf 42333143932939) (lf 42333143932939)) (node (lf 1450033) (lf 1026919678603984948) (lf 1450033) (lf 1450033)) (node (lf 122609573945487) (lf 1022418282294476848) (lf 122609573945487) (lf 122609573945487)) (node (lf 111830139851395718072385586) (lf 7010591501604692099110) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 99516071190675) (lf 1144008871808172060) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339772813353) (lf 1135009369001164858) (lf 31339772813353) (lf 31339772813353)) (node (lf 122610110881991) (lf 1153049057351761932) (lf 122610110881991) (lf 122610110881991)) (node (lf 141304358953183) (lf 1153040265016705092) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1288081174635397134) (lf 917532) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 8523341879) (lf 9371972926716181774420) (lf 8523341879) (lf 8523341879)) (node (lf 827491) (lf 6936768486617095995412) (lf 827491) (lf 827491)) (lf 3375405))) (node (node (node (lf 1220741) (lf 3539291) (lf 1220741) (lf 1220741)) (node (lf 90671650296583557193433100) (lf 927837188266770478) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14564270277) (lf 1022408384944848918) (lf 14564270277) (lf 14564270277)) (node (lf 7584194605) (lf 882802294725836848) (lf 7584194605) (lf 7584194605))) (node (node (lf 3154255887) (lf 98964972716084) (lf 3154255887) (lf 3154255887)) (node (lf 3691421747) (lf 1144016568389681206) (lf 3691421747) (lf 3691421747)) (node (lf 101553901283135817486237712) (lf 1044959920737026108) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8389566565) (lf 7674692308155511570480) (lf 8389566565) (lf 8389566565))) (node (node (lf 3825410071) (lf 116553870131228) (lf 3825410071) (lf 3825410071)) (node (lf 94905178124557991190806554) (lf 9371909871923351961676) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1777753) (lf 855771899660582926) (lf 1777753) (lf 1777753)) (lf 3326211)) (node (node (lf 88255274378863047984037892) (lf 810742498443296812) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139650796044462) (lf 126458199326806) (lf 139650796044462) (lf 139650796044462)) (node (lf 128108474179749) (lf 720660612841160726) (lf 128108474179749) (lf 128108474179749)) (lf 3522869))) (node (node (node (lf 335897) (lf 3359083) (lf 335897) (lf 335897)) (node (lf 8707709976289488486564) (lf 1135002771931398190) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1679437) (lf 1130525562596212762) (lf 1679437) (lf 1679437)) (node (lf 8523751535) (lf 999903581619077182) (lf 8523751535) (lf 8523751535))) (node (node (lf 5435957261) (lf 13691297868) (lf 5435957261) (lf 5435957261)) (node (lf 93091568025198314593337364) (lf 125351037190198) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295916691) (lf 140752723837016) (lf 14295916691) (lf 14295916691)) (node (lf 7986798679) (lf 8191210153817619808312) (lf 7986798679) (lf 7986798679))) (node (node (lf 3959660571) (lf 112157702848540) (lf 3959660571) (lf 3959660571)) (node (lf 4094124061) (lf 9298113889528636407886) (lf 4094124061) (lf 4094124061)) (node (lf 2072781) (lf 1153022669206519822) (lf 2072781) (lf 2072781)) (lf 3211535)) (node (node (lf 88859811120685952419553286) (lf 918828888023990316) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13624729795) (lf 16912449626) (lf 13624729795) (lf 13624729795)) (node (lf 128108608413863) (lf 1153018271696814102) (lf 128108608413863) (lf 128108608413863)) (lf 3375425))) (node (node (node (lf 1646761) (lf 3219847) (lf 1646761) (lf 1646761)) (node (lf 105015240155307) (lf 112162266251316) (lf 105015240155307) (lf 105015240155307)) (node (lf 13758931085) (lf 17181728928) (lf 13758931085) (lf 13758931085)) (node (lf 62129856716849) (lf 1044957170078908510) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12013707411) (lf 917511) (lf 12013707411) (lf 12013707411)) (node (lf 9002857884217955877012) (lf 113262180548666) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564368533) (lf 855771899526365196) (lf 14564368533) (lf 14564368533)) (node (lf 1711436586065756220) (lf 1153035866433257532) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1279055281468424212) (lf 117653784674332) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 68723570745373) (lf 13825343566) (lf 68723570745373) (lf 68723570745373)) (node (lf 140202699579599) (lf 6789077440436839301140) (lf 140202699579599) (lf 140202699579599)) (lf 3490077)) (node (node (lf 7046832169) (lf 1035922479141044268) (lf 7046832169) (lf 7046832169)) (node (lf 8412670170696942895236) (lf 127558583541864) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1049465172316979368) (lf 747685509408800794) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3342663)))) (node (node (node (node (lf 1204363) (lf 3473751) (lf 1204363) (lf 1204363)) (node (lf 11745452195) (lf 954858784151748654) (lf 11745452195) (lf 11745452195)) (node (lf 7047028807) (lf 1022408384810631188) (lf 7047028807) (lf 7047028807)) (node (lf 1958091) (lf 8191291202118238208026) (lf 1958091) (lf 1958091))) (node (node (lf 42334217805837) (lf 139646432673799) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583703085) (lf 126455917625396) (lf 7583703085) (lf 7583703085)) (node (lf 131405532684431) (lf 1130506872374657072) (lf 131405532684431) (lf 131405532684431)) (node (lf 2007251) (lf 1153025969352065062) (lf 2007251) (lf 2007251))) (node (node (lf 954862087049461892) (lf 98959670804508) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101716906541208) (lf 9372080998813587701818) (lf 101716906541208) (lf 101716906541208)) (node (lf 122609976631495) (lf 1153002877996924942) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204310388927) (lf 8560262136579375169606) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 2885984291) (lf 17046683676) (lf 2885984291) (lf 2885984291)) (node (lf 34638576148527) (lf 1144030862041284692) (lf 34638576148527) (lf 34638576148527)) (node (lf 1859779) (lf 8560117993903508357140) (lf 1859779) (lf 1859779)) (lf 3506477))) (node (node (node (lf 188423) (lf 3424613) (lf 188423) (lf 188423)) (node (lf 90673421238059478307602444) (lf 116559910174766) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15638143177) (lf 1022425977131155478) (lf 15638143177) (lf 15638143177)) (node (lf 8389501005) (lf 140749300826160) (lf 8389501005) (lf 8389501005))) (node (node (lf 113811198713999) (lf 1135006071070359604) (lf 113811198713999) (lf 113811198713999)) (node (lf 12550840499) (lf 13690830902) (lf 12550840499) (lf 12550840499)) (node (lf 14027448465) (lf 1044959920871243838) (lf 14027448465) (lf 14027448465)) (node (lf 7852564533) (lf 1153024870511509552) (lf 7852564533) (lf 7852564533))) (node (node (lf 5973155865) (lf 442396) (lf 5973155865) (lf 5973155865)) (node (lf 103916399648923) (lf 125358016593996) (lf 103916399648923) (lf 103916399648923)) (node (lf 1549287205720621080) (lf 140748226936846) (lf 1549287205720621080) (lf 1549287205720621080)) (lf 3547567)) (node (node (lf 125906229469349) (lf 918828887084285996) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228325425) (lf 138552827412566) (lf 4228325425) (lf 4228325425)) (node (lf 9003074085041039229092) (lf 828750302433181718) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3473719))) (node (node (node (lf 1253511) (lf 3285391) (lf 1253511) (lf 1253511)) (node (lf 8707709976289488437388) (lf 837768490630168628) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12249124497688531386380) (lf 124806382223408) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7449927759) (lf 972885282389688388) (lf 7449927759) (lf 7449927759))) (node (node (lf 11879456911) (lf 1026937272199315540) (lf 11879456911) (lf 11879456911)) (node (lf 103915996995749) (lf 15301640246) (lf 103915996995749) (lf 103915996995749)) (node (lf 48933972369429) (lf 720654015100207116) (lf 48933972369429) (lf 48933972369429)) (node (lf 17114783959) (lf 7969885253729721565240) (lf 17114783959) (lf 17114783959))) (node (node (lf 6107127819) (lf 954876376337989660) (lf 6107127819) (lf 6107127819)) (node (lf 33539064438813) (lf 8486466157483194499150) (lf 33539064438813) (lf 33539064438813)) (node (lf 52232909938767) (lf 7305793436785970806798) (lf 52232909938767) (lf 52232909938767)) (lf 3227925)) (node (node (lf 1035920284480454790) (lf 927836088755142700) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1613893) (lf 15301738596) (lf 1613893) (lf 1613893)) (node (lf 9076870067985174806694) (lf 8191183113528157863958) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522881))) (node (node (node (lf 2885787659) (lf 3441021) (lf 2885787659) (lf 2885787659)) (node (lf 105015240155279) (lf 7896161325630509187124) (lf 105015240155279) (lf 105015240155279)) (node (lf 52232238784583) (lf 1022420480512458788) (lf 52232238784583) (lf 52232238784583)) (node (lf 111225344864161882050265136) (lf 6936768495413189017636) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 14161207443) (lf 810742494416699420) (lf 14161207443) (lf 14161207443)) (node (lf 31339772796951) (lf 116560715481146) (lf 31339772796951) (lf 31339772796951)) (node (lf 14295802005) (lf 140748226920460) (lf 14295802005) (lf 14295802005)) (node (lf 17249050861) (lf 1153049060572987452) (lf 17249050861) (lf 17249050861))) (node (node (lf 4228079639) (lf 1144031961552699420) (lf 4228079639) (lf 4228079639)) (node (lf 139100905971885) (lf 9372081009808703979598) (lf 139100905971885) (lf 139100905971885)) (node (lf 1826977) (lf 1153006176934510612) (lf 1826977) (lf 1826977)) (lf 3440927)) (node (node (lf 12416524455) (lf 1144008871808548908) (lf 12416524455) (lf 12416524455)) (node (lf 47834057990211) (lf 1022435872064864268) (lf 47834057990211) (lf 47834057990211)) (node (lf 893027) (lf 855771900465889306) (lf 893027) (lf 893027)) (lf 3490125))))) (node (node (node (node (node (lf 548871) (lf 3490127) (lf 548871) (lf 548871)) (node (lf 12416589993) (lf 126455380754476) (lf 12416589993) (lf 12416589993)) (node (lf 127008023060679) (lf 1022408384407977998) (lf 127008023060679) (lf 127008023060679)) (node (lf 909355) (lf 140748227035162) (lf 909355) (lf 909355))) (node (node (lf 10403045515) (lf 3383707) (lf 10403045515) (lf 10403045515)) (node (lf 105015105872015) (lf 963869282344288308) (lf 105015105872015) (lf 105015105872015)) (node (lf 100949364644900102929465358) (lf 1022418281623388198) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 958515) (lf 1153024869706203172) (lf 958515) (lf 958515))) (node (node (lf 29139004465171) (lf 954857684640038940) (lf 29139004465171) (lf 29139004465171)) (node (lf 34638307581975) (lf 102262098313274) (lf 34638307581975) (lf 34638307581975)) (node (lf 65427317923927) (lf 7231952416195958210572) (lf 65427317923927) (lf 65427317923927)) (node (lf 2089087) (lf 1153043563148984382) (lf 2089087) (lf 2089087))) (node (node (lf 4228046863) (lf 125351842578460) (lf 4228046863) (lf 4228046863)) (node (lf 1564735) (lf 9371909876321398472788) (lf 1564735) (lf 1564735)) (node (lf 1777825) (lf 855771900063236116) (lf 1777825) (lf 1777825)) (lf 3195173))) (node (node (node (lf 1597603) (lf 3277145) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 837765195719196718) (lf 1417261) (lf 1417261)) (node (lf 7047094345) (lf 1022431474555158548) (lf 7047094345) (lf 7047094345)) (node (lf 2056363) (lf 1153049058291286042) (lf 2056363) (lf 2056363))) (node (node (lf 112711552835723) (lf 95666437537838) (lf 112711552835723) (lf 112711552835723)) (node (lf 797232803100295312) (lf 139650057355316) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 8781650092566125297806) (lf 140752723509296) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2056419) (lf 7010591507102250238000) (lf 2056419) (lf 2056419))) (node (node (lf 83573018345606) (lf 98962086723612) (lf 83573018345606) (lf 83573018345606)) (node (lf 101716906541208) (lf 954875277229064268) (lf 101716906541208) (lf 101716906541208)) (node (lf 135804116066455) (lf 8191029986742780477454) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445881521099733975230) (lf 1153043564893814872) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 11476983971) (lf 7895990184446622285868) (lf 11476983971) (lf 11476983971)) (node (lf 8523341883) (lf 117655261102166) (lf 8523341883) (lf 8523341883)) (node (lf 107598678076773038304280644) (lf 1153029266679037972) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3457327))) (node (node (node (lf 1368199) (lf 3408231) (lf 1368199) (lf 1368199)) (node (lf 97318390243469) (lf 1035923578652672046) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107553867) (lf 124805308432410) (lf 6107553867) (lf 6107553867)) (node (lf 15906676909) (lf 855787294031331388) (lf 15906676909) (lf 15906676909))) (node (node (lf 927837190414786694) (lf 8926216246) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 837768498751226002) (lf 116554273030198) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 6107603027) (lf 1044959921408114758) (lf 6107603027) (lf 6107603027)) (node (lf 16443547861) (lf 1153040263674527792) (lf 16443547861) (lf 16443547861))) (node (node (lf 10805780629) (lf 102260621656092) (lf 10805780629) (lf 10805780629)) (node (lf 9224227824150620029098) (lf 1144026463994773580) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12765696389844703002698) (lf 1153018271159943182) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3260681)) (node (node (lf 8412526040113556504708) (lf 1144008871808253996) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 175926021685296) (lf 15301640282) (lf 175926021685296) (lf 175926021685296)) (node (lf 108203214782563847118798918) (lf 972865490509299734) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359035))) (node (node (node (lf 1384581) (lf 3359091) (lf 1384581) (lf 1384581)) (node (lf 34637904994319) (lf 1144013269854765108) (lf 34637904994319) (lf 34637904994319)) (node (lf 13758980237) (lf 124807724400708) (lf 13758980237) (lf 13758980237)) (node (lf 17114718439) (lf 140750777221190) (lf 17114718439) (lf 17114718439))) (node (node (lf 11879587985) (lf 14362386518) (lf 11879587985) (lf 11879587985)) (node (lf 134702591025301) (lf 16912449590) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308434414017740820) (lf 1153003977374351372) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1007675) (lf 1153040264211398712) (lf 1007675) (lf 1007675))) (node (node (lf 12483518602) (lf 1144027563506122780) (lf 12483518602) (lf 12483518602)) (node (lf 8389107765) (lf 113257214591054) (lf 8389107765) (lf 8389107765)) (node (lf 8523604059) (lf 1153030365788028942) (lf 8523604059) (lf 8523604059)) (lf 3277079)) (node (node (lf 3288670247) (lf 9371900847131911159852) (lf 3288670247) (lf 3288670247)) (node (lf 97926681115941660810297348) (lf 1135033558256975974) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129454227529) (lf 1153025968278323222) (lf 62129454227529) (lf 62129454227529)) (lf 3227973)))) (node (node (node (node (lf 548899) (lf 3260753) (lf 548899) (lf 548899)) (node (lf 3154485291) (lf 1144008871808729132) (lf 3154485291) (lf 3154485291)) (node (lf 8486466154191170060422) (lf 1022431474152505358) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 109412288176133264657432618) (lf 7010591495007622332442) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 13624369291) (lf 3506559) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959783715651726) (lf 98963563429940) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 122609573945543) (lf 1022435873809694758) (lf 122609573945543) (lf 122609573945543)) (node (lf 811091) (lf 7010555472807673069606) (lf 811091) (lf 811091))) (node (node (lf 83417800140907063963435012) (lf 94565516541980) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93696104730988573316399126) (lf 125356808634426) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103367511432038939215151126) (lf 1153035863212032012) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14093884496544365527102) (lf 1153030369411907652) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1288063580033433614) (lf 15435874332) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 8523341883) (lf 1144030862041104468) (lf 8523341883) (lf 8523341883)) (node (lf 17248755873) (lf 140748226986004) (lf 17248755873) (lf 17248755873)) (lf 3326245))) (node (node (node (lf 303109) (lf 3440987) (lf 303109) (lf 303109)) (node (lf 33538393350157) (lf 918829989012013102) (lf 33538393350157) (lf 33538393350157)) (node (lf 14564270279) (lf 140752723279892) (lf 14564270279) (lf 14564270279)) (node (lf 7584194661) (lf 828759099197292592) (lf 7584194661) (lf 7584194661))) (node (node (lf 918828891447050372) (lf 11678031918) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318457376912) (lf 102260621656118) (lf 97318457376912) (lf 97318457376912)) (node (lf 62127843434573) (lf 1044959920468590648) (lf 62127843434573) (lf 62127843434573)) (node (lf 1728691) (lf 7010609521500759752752) (lf 1728691) (lf 1728691))) (node (node (lf 117657878806662) (lf 1135006070465789980) (lf 117657878806662) (lf 117657878806662)) (node (lf 94905178124558541550665754) (lf 963882476483821644) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076770979996205891734) (lf 792721504877281294) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17249059068)) (node (node (lf 55528894308389) (lf 9371729710346070769708) (lf 55528894308389) (lf 55528894308389)) (node (lf 8523341871) (lf 1026938370301657174) (lf 8523341871) (lf 8523341871)) (node (lf 130307766132901) (lf 8191327227616722354196) (lf 130307766132901) (lf 130307766132901)) (lf 3391797))) (node (node (node (lf 598023) (lf 3539303) (lf 598023) (lf 598023)) (node (lf 103915460010125) (lf 125356003328046) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893198019) (lf 1022431474957811738) (lf 13893198019) (lf 13893198019)) (node (lf 1135037413527748780) (lf 140750106132540) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 3288473615) (lf 442375) (lf 3288473615) (lf 3288473615)) (node (lf 31339638464533) (lf 1035945568885194806) (lf 31339638464533) (lf 31339638464533)) (node (lf 6107586579) (lf 1044959922079203408) (lf 6107586579) (lf 6107586579)) (node (lf 8523800679) (lf 7231970454783723536440) (lf 8523800679) (lf 8523800679))) (node (node (lf 14563942553) (lf 1144016568389681180) (lf 14563942553) (lf 14563942553)) (node (lf 1548349) (lf 954876376740692046) (lf 1548349) (lf 1548349)) (node (lf 104576584825607806998102042) (lf 7674674275065304383502) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3244301)) (node (node (lf 88858040197222780681601030) (lf 102266124582956) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97322144410151951708749891) (lf 917594) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 131407277777063) (lf 1153012774138593302) (lf 131407277777063) (lf 131407277777063)) (lf 3506491))) (node (node (node (lf 1646737) (lf 3252619) (lf 1646737) (lf 1646737)) (node (lf 91277957943850287122169870) (lf 9371783757939645825076) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15906513101) (lf 124809469231198) (lf 15906513101) (lf 15906513101)) (node (lf 17114718383) (lf 140751448309840) (lf 17114718383) (lf 17114718383))) (node (node (lf 1812111379) (lf 15301910628) (lf 1812111379) (lf 1812111379)) (node (lf 9002857885867424759972) (lf 112162668904506) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295916693) (lf 792721504743063564) (lf 14295916693) (lf 14295916693)) (node (lf 2072701) (lf 1153029269363392572) (lf 2072701) (lf 2072701))) (node (node (lf 33537051025429) (lf 116555749425180) (lf 33537051025429) (lf 33537051025429)) (node (lf 33538661785629) (lf 125358150811726) (lf 33538661785629) (lf 33538661785629)) (node (lf 14967038159) (lf 1153043559927758862) (lf 14967038159) (lf 14967038159)) (lf 3375389)) (node (node (lf 3825541157) (lf 117659287601196) (lf 3825541157) (lf 3825541157)) (node (lf 125908377247941) (lf 17046683760) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108541542600) (lf 1153040261929697302) (lf 128108541542600) (lf 128108541542600)) (lf 3162439)))) (node (node (node (node (lf 1335429) (lf 3490133) (lf 1335429) (lf 1335429)) (node (lf 3959775243) (lf 810743597954924590) (lf 3959775243) (lf 3959775243)) (node (lf 4899528773) (lf 140754333843470) (lf 4899528773) (lf 4899528773)) (node (lf 1941707) (lf 1153025968546758682) (lf 1941707) (lf 1941707))) (node (node (lf 24740957921293) (lf 7516422149) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288719405) (lf 125356405981236) (lf 3288719405) (lf 3288719405)) (node (lf 113813078204559) (lf 846773493613166640) (lf 113813078204559) (lf 113813078204559)) (node (lf 2023669) (lf 8560118003799113007142) (lf 2023669) (lf 2023669))) (node (node (lf 117110136283283) (lf 95665028186140) (lf 117110136283283) (lf 117110136283283)) (node (lf 3825655849) (lf 1144016568390123578) (lf 3825655849) (lf 3825655849)) (node (lf 135804250415303) (lf 720657313769357326) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304358953151) (lf 1153043563551637572) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 10551960982613441822734) (lf 138546787516444) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 516143) (lf 126458065109076) (lf 516143) (lf 516143)) (node (lf 843875) (lf 1153018271562596372) (lf 843875) (lf 843875)) (lf 3391789))) (node (node (node (lf 1351813) (lf 3318163) (lf 1351813) (lf 1351813)) (node (lf 90673421238059478307651620) (lf 113261375242286) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638012101) (lf 1022420479572934678) (lf 15638012101) (lf 15638012101)) (node (lf 8389501029) (lf 936845490254381104) (lf 8389501029) (lf 8389501029))) (node (node (lf 5301739535) (lf 12080685108) (lf 5301739535) (lf 5301739535)) (node (lf 3959857203) (lf 927853678659469366) (lf 3959857203) (lf 3959857203)) (node (lf 12396716465226540187664) (lf 140752723607612) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8389566549) (lf 7969840213335401267248) (lf 8389566549) (lf 8389566549))) (node (node (lf 5972893719) (lf 117653515976732) (lf 5972893719) (lf 5972893719)) (node (lf 105016045559987) (lf 112157702963276) (lf 105016045559987) (lf 105016045559987)) (node (lf 12691760790363645214744) (lf 936836692953399310) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3416479)) (node (node (lf 88255274414891845003001860) (lf 98967589650476) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17047216314) (lf 14362214486) (lf 17047216314) (lf 17047216314)) (node (lf 130307497435301) (lf 8191048005539336503318) (lf 130307497435301) (lf 130307497435301)) (lf 3359031))) (node (node (node (lf 598057) (lf 3391851) (lf 598057) (lf 598057)) (node (lf 8707655931444491223180) (lf 1144009971320356910) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535388921869) (lf 140752723329050) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584211023) (lf 1044939577892864062) (lf 7584211023) (lf 7584211023))) (node (node (lf 5436219409) (lf 13825515598) (lf 5436219409) (lf 5436219409)) (node (lf 93091568025196665124454420) (lf 126450683035702) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14430134467) (lf 1044959923018727518) (lf 14430134467) (lf 14430134467)) (node (lf 7986798647) (lf 1153025970560024632) (lf 7986798647) (lf 7986798647))) (node (node (lf 6107144219) (lf 13690830876) (lf 6107144219) (lf 6107144219)) (node (lf 8389107771) (lf 9371900865823608832078) (lf 8389107771) (lf 8389107771)) (node (lf 16980287693) (lf 1153024868229808142) (lf 16980287693) (lf 16980287693)) (lf 3244303)) (node (node (lf 127005338427555) (lf 918828889500385324) (lf 127005338427555) (lf 127005338427555)) (node (lf 14161600707) (lf 17046683738) (lf 14161600707) (lf 14161600707)) (node (lf 135805189808295) (lf 7010591492808599076886) (lf 135805189808295) (lf 135805189808295)) (lf 3408193))) (node (node (node (lf 7379454317793767374980) (lf 3375485) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318524510351) (lf 9371864822732938641460) (lf 97318524510351) (lf 97318524510351)) (node (lf 15906480269) (lf 1022408385884373028) (lf 15906480269) (lf 15906480269)) (node (lf 62129454063665) (lf 140752387833950) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161191059) (lf 16912523388) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424645268) (lf 7896161328929044070458) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311307415701) (lf 936836692819181580) (lf 119311307415701) (lf 119311307415701)) (node (lf 1711436586065690684) (lf 1153040264479834172) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1279055281468424204) (lf 117655261069340) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 103916399665325) (lf 1135020364117442638) (lf 103916399665325) (lf 103916399665325)) (node (lf 1827033) (lf 1153003977911222292) (lf 1827033) (lf 1827033)) (lf 3522845)) (node (node (lf 7046897705) (lf 94565516918828) (lf 7046897705) (lf 7046897705)) (node (lf 8412670172895966150788) (lf 124805308317708) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108541313192) (lf 792721505682587674) (lf 128108541313192) (lf 128108541313192)) (lf 3375437)))) (node (node (node (node (lf 1335435) (lf 3490135) (lf 1335435) (lf 1335435)) (node (lf 12550791339) (lf 95663551856686) (lf 12550791339) (lf 12550791339)) (node (lf 5436416069) (lf 1022413882368851988) (lf 5436416069) (lf 5436416069)) (node (lf 1958059) (lf 1153035864151556122) (lf 1958059) (lf 1958059))) (node (node (lf 80999653353768227677749252) (lf 139647037456412) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7583703057) (lf 9298194940028278063156) (lf 7583703057) (lf 7583703057)) (node (lf 131406606491791) (lf 1022421580829409328) (lf 131406606491791) (lf 131406606491791)) (node (lf 2007219) (lf 1153040263003439142) (lf 2007219) (lf 2007219))) (node (node (lf 954862087250813060) (lf 837768490630152220) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12416614568) (lf 7896134317226884448332) (lf 12416614568) (lf 12416614568)) (node (lf 118211661586583) (lf 720658413281001486) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310257855) (lf 1153040265150922822) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 3422855203) (lf 1144052852273938460) (lf 3422855203) (lf 3422855203)) (node (lf 4228341815) (lf 138552693194836) (lf 4228341815) (lf 4228341815)) (node (lf 1859747) (lf 1153022669609173012) (lf 1859747) (lf 1859747)) (lf 3522861))) (node (node (node (lf 319495) (lf 3457381) (lf 319495) (lf 319495)) (node (lf 97318390292645) (lf 963865983809404974) (lf 97318390292645) (lf 97318390292645)) (node (lf 1663051) (lf 1022431474689376278) (lf 1663051) (lf 1663051)) (node (lf 8389500973) (lf 846777895753318456) (lf 8389500973) (lf 8389500973))) (node (node (lf 113811198697611) (lf 1144013269854748677) (lf 113811198697611) (lf 113811198697611)) (node (lf 12148170915) (lf 1144026463994478646) (lf 12148170915) (lf 12148170915)) (node (lf 14027432081) (lf 140752723673156) (lf 14027432081) (lf 14027432081)) (node (lf 7852433461) (lf 1153025970023153712) (lf 7852433461) (lf 7852433461))) (node (node (lf 10268893333) (lf 138546787041308) (lf 10268893333) (lf 10268893333)) (node (lf 103916399583387) (lf 9371972922318135263308) (lf 103916399583387) (lf 103916399583387)) (node (lf 14564384981) (lf 6936714440123032567822) (lf 14564384981) (lf 14564384981)) (lf 3383707)) (node (node (lf 125906229502117) (lf 954857684640120876) (lf 125906229502117) (lf 125906229502117)) (node (lf 4094107697) (lf 139652339056726) (lf 4094107697) (lf 4094107697)) (node (lf 9003056068993060733092) (lf 846764700942696470) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3522871))) (node (node (node (lf 1384583) (lf 3375473) (lf 1384583) (lf 1384583)) (node (lf 1433647) (lf 954862082686631988) (lf 1433647) (lf 1433647)) (node (lf 12249124496039062568972) (lf 124806919094328) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449927727) (lf 999906880153960516) (lf 7449927727) (lf 7449927727))) (node (node (lf 14026940559) (lf 14228168788) (lf 14026940559) (lf 14026940559)) (node (lf 103915996995733) (lf 15435874358) (lf 103915996995733) (lf 103915996995733)) (node (lf 46734814781461) (lf 1152999579327774732) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781975) (lf 8191246182614638837816) (lf 16577781975) (lf 16577781975))) (node (node (lf 6107389979) (lf 113255738097692) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860077) (lf 963883577471844430) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825364451415) (lf 7674728318260832927758) (lf 69825364451415) (lf 69825364451415)) (lf 3277077)) (node (node (lf 1035923583082487942) (lf 113261241024556) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 55530505150531) (lf 1144039658134306916) (lf 55530505150531) (lf 55530505150531)) (node (lf 1908841) (lf 8560117995003019984918) (lf 1908841) (lf 1908841)) (lf 3547567))) (node (node (node (lf 9597722763) (lf 3473789) (lf 9597722763) (lf 9597722763)) (node (lf 131404458762415) (lf 954862083089530932) (lf 131404458762415) (lf 131404458762415)) (node (lf 44535523106831) (lf 1022439172210409508) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312605488510795824) (lf 1153018272636338212) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12013756563) (lf 94561624227868) (lf 12013756563) (lf 12013756563)) (node (lf 34638441930775) (lf 9371900854828492554298) (lf 34638441930775) (lf 34638441930775)) (node (lf 134704470204565) (lf 6936768482219049484300) (lf 134704470204565) (lf 134704470204565)) (node (lf 17249050813) (lf 1153029269497610302) (lf 17249050813) (lf 17249050813))) (node (node (lf 6375563287) (lf 7516930076) (lf 6375563287) (lf 6375563287)) (node (lf 103916332548268) (lf 963886874530332756) (lf 103916332548268) (lf 103916332548268)) (node (lf 14966988961) (lf 747685509006147604) (lf 14966988961) (lf 14966988961)) (lf 3473695)) (node (node (lf 15637749927) (lf 1026915280557473836) (lf 15637749927) (lf 15637749927)) (node (lf 56630687948871) (lf 1022439170599796748) (lf 56630687948871) (lf 56630687948871)) (node (lf 893003) (lf 936836693758705690) (lf 893003) (lf 893003)) (lf 3359055))))) (node (node (node (node (node (lf 155659) (lf 3539279) (lf 155659) (lf 155659)) (node (lf 15637815465) (lf 9371981911925203976236) (lf 15637815465) (lf 15637815465)) (node (lf 127008023109831) (lf 1022413881966198798) (lf 127008023109831) (lf 127008023109831)) (node (lf 811083) (lf 1153012774407028762) (lf 811083) (lf 811083))) (node (node (lf 11476787339) (lf 3408255) (lf 11476787339) (lf 11476787339)) (node (lf 7010555477762724118670) (lf 963869283820683316) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100949364644899552838074382) (lf 1022420480646676518) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 974947) (lf 1153043561404153892) (lf 974947) (lf 974947))) (node (node (lf 29139004497941) (lf 963864884028997660) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104730989123407855654) (lf 12482986042) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232775720983) (lf 1153022669072302092) (lf 52232775720983) (lf 52232775720983)) (node (lf 14093884496544902529118) (lf 1153049060707205182) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 6375530511) (lf 15301640220) (lf 6375530511) (lf 6375530511)) (node (lf 4228341815) (lf 1026937269984641108) (lf 4228341815) (lf 4228341815)) (node (lf 2105553) (lf 936836693356052500) (lf 2105553) (lf 2105553)) (lf 3227941))) (node (node (node (lf 7158066364012550996100) (lf 3342681) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538124898341) (lf 102266258800686) (lf 33538124898341) (lf 33538124898341)) (node (lf 7047159881) (lf 1022435872601735188) (lf 7047159881) (lf 7047159881)) (node (lf 1663147) (lf 792723705108496420) (lf 1663147) (lf 1663147))) (node (node (lf 112711552868493) (lf 837765197128482862) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318457409704) (lf 9372080995515052818484) (lf 97318457409704) (lf 97318457409704)) (node (lf 8781650092566125265038) (lf 140754334122032) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2056403) (lf 7231952435987167510576) (lf 2056403) (lf 2056403))) (node (node (lf 963853893275631750) (lf 1026919677798285340) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1531963) (lf 954875278705459276) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061571270) (lf 1153003977508569102) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445881521099197104318) (lf 1153049062452035672) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 12013854883) (lf 783720899202629676) (lf 12013854883) (lf 12013854883)) (node (lf 4228309039) (lf 14362034262) (lf 4228309039) (lf 4228309039)) (node (lf 107598678076773038304280612) (lf 8191246162823429537812) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3522863))) (node (node (node (lf 1630343) (lf 3424615) (lf 1630343) (lf 1630343)) (node (lf 130304007577765) (lf 95665028546606) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893214411) (lf 137999447965722) (lf 13893214411) (lf 13893214411)) (node (lf 16980484301) (lf 882808891795603516) (lf 16980484301) (lf 16980484301))) (node (node (lf 927837190347636870) (lf 126452763508790) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1482805) (lf 14227767350) (lf 1482805) (lf 1482805)) (node (lf 6107619411) (lf 140752723689542) (lf 6107619411) (lf 6107619411)) (node (lf 16443547829) (lf 1153043562209460272) (lf 16443547829) (lf 16443547829))) (node (node (lf 12416393365) (lf 102262098051100) (lf 12416393365) (lf 12416393365)) (node (lf 9224227824150619963546) (lf 138552156323916) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12765696389844703002650) (lf 6936804512115580141582) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3293449)) (node (node (lf 8412526040113757855876) (lf 7822257251347178405932) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 175926021652528) (lf 1144039658134208602) (lf 175926021652528) (lf 175926021652528)) (node (lf 108203214782563847118798886) (lf 999887088273571862) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391803))) (node (node (node (lf 1646725) (lf 3391859) (lf 1646725) (lf 1646725)) (node (lf 34637770711055) (lf 837768492777685044) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027432133) (lf 124807858618438) (lf 14027432133) (lf 14027432133)) (node (lf 16040911055) (lf 972891879459455056) (lf 16040911055) (lf 16040911055))) (node (node (lf 14027071633) (lf 737285) (lf 14027071633) (lf 14027071633)) (node (lf 103915996881045) (lf 17046683702) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564368595) (lf 720660612170072076) (lf 14564368595) (lf 14564368595)) (node (lf 2072827) (lf 1153043562746331192) (lf 2072827) (lf 2072827))) (node (node (lf 102264984453258) (lf 963886874261880860) (lf 102264984453258) (lf 102264984453258)) (node (lf 4094009373) (lf 13825163342) (lf 4094009373) (lf 4094009373)) (node (lf 6376054863) (lf 1153035863346249742) (lf 6376054863) (lf 6376054863)) (lf 3293463)) (node (node (lf 3825541159) (lf 963864884297777196) (lf 3825541159) (lf 3825541159)) (node (lf 97926681115943860034904068) (lf 138553901154406) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 62129454227497) (lf 1153030366324899862) (lf 62129454227497) (lf 62129454227497)) (lf 3260741)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342673) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3959791659) (lf 138550008840236) (lf 3959791659) (lf 3959791659)) (node (lf 8486466157489772093574) (lf 1022439170734014478) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1958125) (lf 1153022670011826202) (lf 1958125) (lf 1958125))) (node (node (lf 7453250302387237781643) (lf 3539327) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959783715618958) (lf 12080332852) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405666967751) (lf 1044959919260631078) (lf 131405666967751) (lf 131405666967751)) (node (lf 811059) (lf 8560081975002093977638) (lf 811059) (lf 811059))) (node (node (lf 83418980732527781374738436) (lf 11543085084) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1515577) (lf 126456320278586) (lf 1515577) (lf 1515577)) (node (lf 103367511432038389123694614) (lf 8191327223218675843084) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 115457101795695841518534718) (lf 8191291225207982391364) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1288081174635429910) (lf 1135033558256893980) (lf 1288081174635429910) (lf 1288081174635429910)) (node (lf 4228309039) (lf 1026937270790029396) (lf 4228309039) (lf 4228309039)) (node (lf 1153043564894748832) (lf 6936714443421567451156) (lf 1153043564894748832) (lf 1153043564894748832)) (lf 3162407))) (node (node (node (lf 565253) (lf 3473755) (lf 565253) (lf 565253)) (node (lf 33538124849165) (lf 112161863598126) (lf 33538124849165) (lf 33538124849165)) (node (lf 15638012103) (lf 1130488178931875862) (lf 15638012103) (lf 15638012103)) (node (lf 8389533805) (lf 846773497706807344) (lf 8389533805) (lf 8389533805))) (node (node (lf 918828891648401540) (lf 837768495663366196) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318323159184) (lf 12482723894) (lf 97318323159184) (lf 97318323159184)) (node (lf 44535523155985) (lf 1022435875286089788) (lf 44535523155985) (lf 44535523155985)) (node (lf 9224480056518695862450) (lf 7231970450385677025328) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1253401) (lf 1144013269854748700) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550600218) (lf 963882477960216652) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9076798002144061472918) (lf 828750301896310798) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3162371)) (node (node (lf 55528894341157) (lf 7527082324569524437036) (lf 55528894341157) (lf 55528894341157)) (node (lf 140200551866543) (lf 125358687682646) (lf 140200551866543) (lf 140200551866543)) (node (lf 134705812644037) (lf 1153043560330412052) (lf 134705812644037) (lf 134705812644037)) (lf 3424565))) (node (node (node (lf 204817) (lf 3260777) (lf 204817) (lf 204817)) (node (lf 130304812884109) (lf 126455514972206) (lf 130304812884109) (lf 130304812884109)) (node (lf 13893197963) (lf 1022435873004388378) (lf 13893197963) (lf 13893197963)) (node (lf 1957999) (lf 936853186835775550) (lf 1957999) (lf 1957999))) (node (node (lf 5435957263) (lf 954865384510095418) (lf 5435957263) (lf 5435957263)) (node (lf 33538661720085) (lf 14362001462) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430150867) (lf 140752723771472) (lf 14430150867) (lf 14430150867)) (node (lf 8523800663) (lf 7969840217733447778360) (lf 8523800663) (lf 8523800663))) (node (node (lf 14564139161) (lf 954875276826345500) (lf 14564139161) (lf 14564139161)) (node (lf 4094124085) (lf 954876378217087054) (lf 4094124085) (lf 4094124085)) (node (lf 1745101) (lf 8191183109130111352846) (lf 1745101) (lf 1745101)) (lf 3260685)) (node (node (lf 88859811084653856798556166) (lf 9297996777246626889772) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13356277955) (lf 138546787516506) (lf 13356277955) (lf 13356277955)) (node (lf 135805324288199) (lf 6936768487716607623190) (lf 135805324288199) (lf 135805324288199)) (lf 3522875))) (node (node (node (lf 1384601) (lf 3449251) (lf 1384601) (lf 1384601)) (node (lf 91277957943850287122137102) (lf 918833286070501428) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027432077) (lf 138003608764510) (lf 14027432077) (lf 14027432077)) (node (lf 16040714415) (lf 1044953871544025176) (lf 16040714415) (lf 16040714415))) (node (node (lf 10134659219) (lf 15301640199) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759956) (lf 9371864826031473524794) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564368581) (lf 828750301762093068) (lf 14564368581) (lf 14564368581)) (node (lf 1711436586065756268) (lf 1153030368875036732) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 33537051025421) (lf 14227767324) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570810925) (lf 1035941171509903438) (lf 68723570810925) (lf 68723570810925)) (node (lf 17114587351) (lf 1153049057485979662) (lf 17114587351) (lf 17114587351)) (lf 3440925)) (node (node (lf 7046766629) (lf 9298122878036193493036) (lf 7046766629) (lf 7046766629)) (node (lf 7822338331541218279556) (lf 1144052852273938544) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108541542568) (lf 1153043560464629782) (lf 128108541542568) (lf 128108541542568)) (lf 3227975)))) (node (node (node (node (lf 1138823) (lf 3408215) (lf 1138823) (lf 1138823)) (node (lf 11745468587) (lf 98967723868206) (lf 11745468587) (lf 11745468587)) (node (lf 5436416071) (lf 124805308383252) (lf 5436416071) (lf 5436416071)) (node (lf 1941675) (lf 1153029267081691162) (lf 1941675) (lf 1941675))) (node (node (lf 42333143965709) (lf 7516422151) (lf 42333143965709) (lf 42333143965709)) (node (lf 62125695688749) (lf 9371972909123995729972) (lf 62125695688749) (lf 62125695688749)) (node (lf 122609439694991) (lf 1022420481317765168) (lf 122609439694991) (lf 122609439694991)) (node (lf 2056437) (lf 1153022670817132582) (lf 2056437) (lf 2056437))) (node (node (lf 810731505810817156) (lf 11677319196) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3825655833) (lf 138550948364346) (lf 3825655833) (lf 3825655833)) (node (lf 119311441649815) (lf 6936642382528994508814) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304358887615) (lf 1153049061109858372) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10805772432) (lf 139646433361948) (lf 10805772432) (lf 10805772432)) (node (lf 8523341871) (lf 9371981933915436531796) (lf 8523341871) (lf 8523341871)) (node (lf 1876195) (lf 6936804515414115024916) (lf 1876195) (lf 1876195)) (lf 3440941))) (node (node (node (lf 1613957) (lf 3514795) (lf 1613957) (lf 1613957)) (node (lf 90673421238059478307651596) (lf 9298086850338686091310) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14564335817) (lf 1022421579084578838) (lf 14564335817) (lf 14564335817)) (node (lf 7315693645) (lf 972874287273410608) (lf 7315693645) (lf 7315693645))) (node (node (lf 5301985295) (lf 12080021511) (lf 5301985295) (lf 5301985295)) (node (lf 3959873587) (lf 963882476215304246) (lf 3959873587) (lf 3959873587)) (node (lf 14027448525) (lf 140754334220348) (lf 14027448525) (lf 14027448525)) (node (lf 8389566517) (lf 8191201142220318539824) (lf 8389566517) (lf 8389566517))) (node (node (lf 3825410069) (lf 6040240156) (lf 3825410069) (lf 3825410069)) (node (lf 105016045559979) (lf 13690945612) (lf 105016045559979) (lf 105016045559979)) (node (lf 12691760790363645214744) (lf 999887087736700942) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3449251)) (node (node (lf 125905692565667) (lf 9297969755648862617644) (lf 125905692565667) (lf 125905692565667)) (node (lf 139650796044462) (lf 1135024762163953750) (lf 139650796044462) (lf 139650796044462)) (node (lf 134705543946405) (lf 1153006177068728342) (lf 134705543946405) (lf 134705543946405)) (lf 3408183))) (node (node (node (lf 79791760605869320014184452) (lf 3457387) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8707709976289488486540) (lf 138550143057966) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535388872717) (lf 124805576917028) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584210991) (lf 140750240350270) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956877) (lf 963886877416013908) (lf 9731956877) (lf 9731956877)) (node (lf 93091568025198314593222676) (lf 737334) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14430134419) (lf 140752723886174) (lf 14430134419) (lf 14430134419)) (node (lf 7986667575) (lf 1153029269094957112) (lf 7986667575) (lf 7986667575))) (node (node (lf 50031738724379) (lf 1135019264605519900) (lf 50031738724379) (lf 50031738724379)) (node (lf 33539064504365) (lf 963883575995449422) (lf 33539064504365) (lf 33539064504365)) (node (lf 16913170636) (lf 8191210130727875624974) (lf 16913170636) (lf 16913170636)) (lf 3178773)) (node (node (lf 783718705347707014) (lf 112161729380396) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14161633475) (lf 1144052852273938522) (lf 14161633475) (lf 14161633475)) (node (lf 9076870068535266394310) (lf 7305739397988488773654) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3440961))) (node (node (node (lf 1006739467) (lf 3391869) (lf 1006739467) (lf 1006739467)) (node (lf 97318524477583) (lf 927840486801653812) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707800064226900869260) (lf 1022413883442593828) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13577312605488510992464) (lf 140753058922600) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10403111059) (lf 17046741118) (lf 10403111059) (lf 10403111059)) (node (lf 34638441930803) (lf 954865381624414266) (lf 34638441930803) (lf 34638441930803)) (node (lf 134704738771093) (lf 972865489838211084) (lf 134704738771093) (lf 134704738771093)) (node (lf 14020088513050675347516) (lf 8560289152679581302844) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1279055281468375052) (lf 14362001436) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 139100906021045) (lf 138552290541646) (lf 139100906021045) (lf 139100906021045)) (node (lf 1827025) (lf 720660612706942996) (lf 1827025) (lf 1827025)) (lf 3359007)) (node (node (lf 11342766245) (lf 11543461932) (lf 11342766245) (lf 11342766245)) (node (lf 8412670172896167501956) (lf 1022425976460066828) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 128108407095464) (lf 828750302701617178) (lf 128108407095464) (lf 128108407095464)) (lf 3440973)))) (node (node (node (node (lf 1597579) (lf 3178841) (lf 1597579) (lf 1597579)) (node (lf 11745452171) (lf 11677384750) (lf 11745452171) (lf 11745452171)) (node (lf 5973286981) (lf 1022418280415428628) (lf 5973286981) (lf 5973286981)) (node (lf 1859787) (lf 8191327230915257237530) (lf 1859787) (lf 1859787))) (node (node (lf 81000833945388945089052676) (lf 783720902088310828) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 91882494582086001678942224) (lf 12080513076) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8781650092566125297862) (lf 1022431476434206768) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023651) (lf 1153043561538371622) (lf 2023651) (lf 2023651))) (node (node (lf 1237015) (lf 918833285130780700) (lf 1237015) (lf 1237015)) (node (lf 12416614552) (lf 927853680941187148) (lf 12416614552) (lf 12416614552)) (node (lf 135804653068487) (lf 6124994650483552600078) (lf 135804653068487) (lf 135804653068487)) (node (lf 140203773386943) (lf 1153043563685855302) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 11208532131) (lf 6641611587432091074604) (lf 11208532131) (lf 11208532131)) (node (lf 69823216705591) (lf 139652204838996) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876069) (lf 8191201126827155750932) (lf 1876069) (lf 1876069)) (lf 3359023))) (node (node (node (lf 581639) (lf 3506533) (lf 581639) (lf 581639)) (node (lf 95119232770189) (lf 963865985285799982) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302231115) (lf 1022435872735952918) (lf 5302231115) (lf 5302231115)) (node (lf 7315497005) (lf 855785095008075832) (lf 7315497005) (lf 7315497005))) (node (node (lf 783705509597364358) (lf 1144013269854748679) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12148170899) (lf 113255738097718) (lf 12148170899) (lf 12148170899)) (node (lf 941365585509941392) (lf 1022431477910601798) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16980549861) (lf 1153029268558086192) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805780631) (lf 139646432886812) (lf 10805780631) (lf 10805780631)) (node (lf 105015911276715) (lf 126457528238156) (lf 105015911276715) (lf 105015911276715)) (node (lf 119311441764553) (lf 1153011674090078222) (lf 119311441764553) (lf 119311441764553)) (lf 3178761)) (node (node (lf 6641602578041397330052) (lf 94564040228908) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1441185969646010416) (lf 9372081014206750490710) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 9003074083391570215076) (lf 855771900197453846) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3211577))) (node (node (node (lf 1646727) (lf 3408241) (lf 1646727) (lf 1646727)) (node (lf 26941189349415) (lf 98962086740020) (lf 26941189349415) (lf 26941189349415)) (node (lf 14027432139) (lf 124807187529788) (lf 14027432139) (lf 14027432139)) (node (lf 8523735119) (lf 140750643003460) (lf 8523735119) (lf 8523735119))) (node (node (lf 10805715085) (lf 14227767303) (lf 10805715085) (lf 10805715085)) (node (lf 103916265447589) (lf 1135033558256894006) (lf 103916265447589) (lf 103916265447589)) (node (lf 48933972254741) (lf 720657313635139596) (lf 48933972254741) (lf 48933972254741)) (node (lf 1024123) (lf 8191291218610912624696) (lf 1024123) (lf 1024123))) (node (node (lf 85232590957988797898440714) (lf 113257214492700) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723570860061) (lf 117661569302606) (lf 68723570860061) (lf 68723570860061)) (node (lf 6376087639) (lf 8191237152325639897102) (lf 6376087639) (lf 6376087639)) (lf 3326229)) (node (node (lf 1035923583015338118) (lf 954857685043019820) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 55530505183301) (lf 138553766936676) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129454243941) (lf 1153022669743390742) (lf 62129454243941) (lf 62129454243941)) (lf 3424579))) (node (node (node (lf 10403029131) (lf 3506557) (lf 10403029131) (lf 10403029131)) (node (lf 105015105904807) (lf 954862084565925940) (lf 105015105904807) (lf 105015105904807)) (node (lf 52232238784527) (lf 1044959919126413348) (lf 52232238784527) (lf 52232238784527)) (node (lf 974965) (lf 7231952429390097743908) (lf 974965) (lf 974965))) (node (node (lf 14161240211) (lf 837764092583575580) (lf 14161240211) (lf 14161240211)) (node (lf 65425170178103) (lf 963872580879171642) (lf 65425170178103) (lf 65425170178103)) (node (lf 9002984002601856041108) (lf 7231916387398939181068) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16980549821) (lf 1153030369009254462) (lf 16980549821) (lf 16980549821))) (node (node (lf 4228079631) (lf 737308) (lf 4228079631) (lf 4228079631)) (node (lf 138551150198964) (lf 963886876006727764) (lf 138551150198964) (lf 138551150198964)) (node (lf 17248805025) (lf 792721505279934484) (lf 17248805025) (lf 17248805025)) (lf 3490079)) (node (node (lf 11879653541) (lf 125355869110316) (lf 11879653541) (lf 11879653541)) (node (lf 98530627489893313900199942) (lf 140752723214348) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 892971) (lf 972865490777735194) (lf 892971) (lf 892971)) (lf 3408207))))))
set_option maxRecDepth 524288 in
private def p28815 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x378a3d3c6d10e151e7e36f8883110e1cf439a8875105614be2a485470bfa1a0c37744d381ee0582268c0f7025912a67e2870c855713442698026836f2a3c1558aa50aba2a242b08a79036e08644da821d142e0a541cb86610dc2188430e820b14c21b448118faa855706dc10e8a17043226d411182210c4e188430e85590dd622e454782ab066e29842af8563151229e436d84a920461c840ef852f0e560da455142ab942e26d42ac88b90e521b645308a9b03be072c14a838f1d1a0a9e155806b054d06de0db8a890abe2a3a0dbca8f204e2a9436d85590dd61b8c2b18a790cd61ca43908385075e1cac50b8a61153e2a8c14c86570c5e40ec8119037087a3fa454a87b50cf217740db88750e7a1e7c414884304de02c40c090290d12152a0dbc6150dd622e445a86f50dde0da435886b50f4e26d454081b7099e40c416186ae8f6b217442f873d0e6a1e7c3da887704de1bbc0c3867f20153fa6317865705321acc377887510ee1cf439a879f10be09bc33c8fe90162177c2538407153540ee54f8a61142e22e42cb85990b3a2a5454d81df0bda072c2ef8c8ea06f1b8c3759023206e40e637a86ef06d21acc4da8fcf152940de43a8877110a1cd43cf885f04de3fa4715c0b1094914be2c58e2a8a5314bc3508528a06b198437086d107521c22819c86f111140c6227844d004d40be37086ef205b3eb481544a9880e1b742ed84a9093e0a1406e80bea0571b8436686590e1140a68118fe9094e0fe42038a9b0b9316542e44fe989562a7c7f482990cf9408e0e481cb20462a6a813c565151d40962cc86672047101c36e85daa043111c7ef501f8de61bd435a863b203b2a042a78a72a0370ebc391501983fa07dc2dd50178b3216740ec5015863e1c1a809c5450d1a1832808c73d10a61832418c60d04d6215443c87a08e731ce4418500f90ea1bba806c63b2011402e342830ca013158437090090dde21d439e882911063d52804c561088a197c370867f0d061c1c8008544a00f21e4415500586d624aa225c44b0892009a801c70720033d744154fff804605821ebc08d07ae03fc0134ffd86f219241294ffb8586009a7fcc29b0cf13fde2ef85c69feb1a243834ff38b3616740134feb8c8e190c5518feb15291fe643187f89fe33eec3834fef8c6612b421f809b08b53fb632986e11f761c227f5c6b30de13fa631586310c52111c5394fe78cf23f9643b887910bd3f8e797885c9fc3221442e4fdf8c963e4a7eec1210a1d3f6e0aa892a9fb3221c39a882b11061cf443a86ef0d0615127ebc6531fab1b843844fd3853619f27d5cfab0e113f4610e828c9f9f165c3228f929f9b0ea45304fcb873e29827d6cfad11053f264da837312551e9e35886b30b762a5239dc73b0f4d3f1e3378a789f8b0e4c53047a38b8e1e8c7e1c86f108d3f06108826a9f7f083414b826a9f7b0ff42e44fbb8da229827d5cfab04d53ee637185450d061bca7dbc2b706551c1e37087069f6b151422d8fb3905222143fa4fb18a8e1bd47d7c8291f5b221443a47a590c61e927d5c7a510c6222a093c0c7018a006c03481269f53075c33481da9f4f01140eb86691ee93e9601880f3022d1d1642d874485eb0f3c2054279808a173413c81d885d700d40fb819f038503d6175869d05e902a60188249015103ce07a80f30d5d3e8e15d83449f431a8c35685269cdf39ac73784251ccd39ae21384231cd5398620c84231cc13e7e019814700e93e760cf81c09f370bbc17586c7040617ca7ccc04707a6111c2044f9783f207dc1294f9598ce105c6344f938dd608643144f918b32192c5138a350dd6086433384470c513e1610b8f848a3f011428f4f8f83e607bc7134f8d81e2045a7c5c3b10cda0ed27c4c0f1028e045a28fc1db004a103228dc51f0a361aba7c3c14b032d3e16334828a9f07011c21780749cef39dc33a8e6c9f0338e438c8e3a9eff1bac1da4f7d8b321ba436c86ae9ef73ddc055864b04a53de606f81969eef00c4054478590e61e127b9c0451ee53dd60fb8045033e076a7b9c1db002a01d27b8c04503f207723f6c8710fd91bde36f8f6f0a920cb441486850e7a21d437b4f6f8dbe1f143e6873d0e7221d441885470a921a0c2fe86f69edb0cc47b5c6910a953da610c825904a60d2403f80e101553d9e0d7836d04713d9637386410d7e1c0a7b1c6e10da20eac3874f619ec21bdc43a873d0f8a219419586090d253d862fd85ff0d260cac3cbc86910de1f2239bc0ef023508e61f086b90136164c2d4883b0e6e1e5c3fb82390c1611727afc8850f893d7639a8886847318fc11c4f438b261aec31c8f429eb70c441e14f5985760bca7abc59307c21ae422e85a9012206a412c45b98b2e16e27aac6e10cbe111438386890a893cee0aa8f3a9ea70db40d7810b1b1d3d4644783c50fb71cec3ed4f4f82ba0cca7a6c121031d3d2e0de8f498b2e0fb42df436f8d6e18f41b786f09e830cb43428f409e8f221c3e3c8790f8d08e604d82389e8b0ad41954f43835e16a27a0c32f0bfe1bc279fc4350be93cf6370882910561cf439a8875110e1bbc2fc87069e77110c2a4431f8c1a221c43c8854863b0c7c037831c9e730adc1984f378dc63cd626285449e671b8c0ae832e9e631f4c797c88511053cb61b3809b19e13cae1b3809b02e917be034806f055d17b62f680730bdd) (ReplayFast.packedGroup 6 0x2a942b888569f7b215c2ac835d1546191c53984430c9226d41078641152a164c54f86e50c56184430785dd0bbe2a6c36c85d707f23edc2b88a789f6f1954256860d207e120a402c8371009215e1ae8aa30c8e29cc2218649136a083c3208a950b262a7c372871f0c56184c3078fb71512412455286530c1a215c431888b0aca3fc27dbc35d1546191c53984430c9226d41078641152a164c54f86e50e3e18ac309860f1f762a943908fb70db21f2c54d88630ca2412a7ddc6530aba1b3c80a4fb786ba2a8c32489b5041e1b9438f86130c1e1c9c1c28a61056e0d441954f6d8dca055c7b648838fba1f3a1aec8830ab20d744da864b14e61b947de8875110a20a4547844302ba1522441cfb7154a3ef443a888511063eec54f86531f953ede7fd8fb69093218c4244fb786ba26d438f86130c1e1c8453082b720922a243658727070a191454a86b30dca3d842638a8e86bb0d7444288751f790d761ae8a8e9e731b941cf8fb686bb1f14107835d0dca057479c471f953e1c7c55284a914d21b843158fc51106221443a8feb1f8a220c442887520a22a542c9888b10c6215c38f8aa50ca62a3c2548a690dc218ac221860d041e26d43248feca0a31c7c55284a914d219047f6cfbd15453f1638f8aa51f8a3fb27f5ca730c96191c7f589b506ba2a8a384c6e10e121a2c1954fcb8dc23f2c384471f8e3e2a3a79ccf3914c140be7af8874a04f0a4c1444ffb86be24aa38fc71f14d21cac5518fbd10ea3f2644287c510523f1e1aa885e9ed71b941c38fb690bf1b941c5815d10be0cb43058f6a9f7b1b9431586ef0dea1acc1ae8a950c8a26d242fc38b1e651c7e30b8a8f10be29e422286150e3e2a8c36f81b70c56183c7de85491052221443a90389f7b3f6c547485f951e3f6c30b8a8f10be15cc54484c70c2a1c7c55186df036e18ac2a38829110a21d437786f50d662a543228fc88e3f2a3c2548aa51eae1bac2b8856f0e563ed47de86290cda1c7c54f8a171eaa0de414c82a7072a3af27deca8914f222e42cc859b153610441fe8cc69f6b12a45528f570ade2a24263857114f2111437181b70c56191c3248a73153e26d4256892b01363ed27aac6eb0e061a741a247fd8c663f4a39ec8850ff91cd62ca8fbc895312a44158735110e1b840db8fc5204d12a637081b7095241a43018a8f0a8a1a241cc870a895312a45398f35154606dc830452f9f8a1b8481344a98a5e18ac79a8aa30dc2192c4da8a9f06d2194c7f58fad0951193e06d80c08a5f3cd4551852f142e087437590630c9e165c2cc86ab152a2a6c1a586b30c6a0e14817464f8dc241441a69063151e06dc375852f142e08747e385450d121a0c79a8aa3117222d437988750e7a220c7aa90690e1629e432783850c520d2c226844f05823fea834c1b71fe1419e090830ca0cb0ff42e2506382a23cd48318aa2a0a33cd4551905102a2418e0db8a8f1feb1e7c7fa50619fb22a3a828cf35154614bc50b821d0dc206dc37588b9116a0d1c1a483850d560b041618a610f4e2a3c7ec8a73089641443144fc7887a11147e38628a0bf177c33c4f35836e1b8454f86530952221c39a882b1e6a2a3a809c09b07c211727e6c369052a0f1242ac43500e91c364158855202514be0db8fcd0cc21b8438688870e6a20ac547852f1e6a2a8a79dca731e7624aa297c1b71f9a1984370870d110e1cd45478fdb0a5d1dae438876aa0bb1d1402b505b840617d281fc85510f21ffa3e1c8350f85407e7ed8546a03b131c286500f8a7a403a7abd03f069a3d5c5518a8f0dc606dc80f88750e7a20a47ed901ca0a32a7c3179050a0b31bac1d78726a0af174c2f950558e7a1e4a829c6531f614146336866f154a402453c504f8d460d1281fd03f125541363298706a03b1b8c2a485470886407281fcf571546217c0db836b1df13d5e547885f036e154c2a8903f125629cc540882908861cf43fa8839209a3d9454a863707c2117404d89b5043219247ab504d836e2a3c81f88290e7a1fd43c985511502154c539844312560d341bc86ff0e0226d404d863f08ba0f6c1f08a950b2e16fc0d4823b05362a7a825c8570c19412636d8720a08f04840c9c0b70325411636f86cf0e15217e42f8a8e90ef1cd443b5041895a19f27dcc6e31106221c39e873510ea20ac7dc85fd0de940fe3718f358aa615445398a8108863cd27ecc6e3088618ec7ec503b843a18a242fcfdb10bd40ce375821d075e19b439486a306954076262901c9f631b8c3cf8fb11fe940a68198818a01f133c29550058dd608741d7866d068a1a8c3944fb190521c1c39e867f201d217e0db903f154614bc39a885f108a1f543bc86eb200a2a7c31790411f62285c14c9045070a1c5c80583c714c240ec4da818f032208641818121016202dc544902914f141160db9045071e2982822c58b1ca53ec637181b70dd608741d7866d0e521a8c36d834515120d342638fb0a087221441450418dd6193c32886571536285c36c83af0e5140160db903f15461e7c3718aa51fea20a439e8875095217e480286f49feb1b8c2a485470c063fd2297c6e3105621dc297503f8dc606dc3958aa5153e194c25488870e6a20ac2a48443207b154c53944a9836e12a281bc6e10e19409e3d38a60a047197c386500b8dbe18f41b482950dea3fa61e28fab90ee21e43ea47b58242)) (q (ReplayFast.packedGroup 6 0x6c601681b087c700bc1f143e5805e0f92050c02901410276014809c813f00a404f41238076048a088c02b022102e601c80b8839f00f40e741d1807a07420e6c03d03990f9e01783e683a700f40e9410f8056043a200c03f08010ffe01f83fe880700fc201470b8dc21c2a3cac8790f291d1e4428746906f22144214777910a1dda398c85b0e611f9e42d87e68f13216c3c4474f90b61d3a406c85b109d1fc642d880c8fdf216c3f847e590da1f923adc86d0eb51f7643687ee8f7b1f743de47b38fba1eca3cec7dd0f391e063ee87808eeb1f743ba481d906e207240ac83710291fee41b87fa8eff20dc3bf4773906e1dca41ac8632095209e4318860879b21bc1e647af90de1eba409c86f10251fae437883a8fa31f443f5480f8fa2209a3f9c7d1101d1f8e3e887f28fbf20d442847a9906a1ea23c8c8350f211e2e41a878a8f1f21cc3f1472f90e21cba3a4c8710f1d1a4e43586928e8f2194349460d90b218321e6c7df0799015e3a480568e831d1c02b473f8e82015a399c73f00ad003e399800e8e631cc4007507587c218dc35c845d012209640d485a88f9f1f3c3ee888f0e1d3fde32885951fed20ae2b283a502ba0cb434886e1065e182c34586050e1e221c43c882b0a99408e370902286571b9419543338dca0cca196c6e506590cc637283308ddf1b7c37746f58dbe1bd2387c6e10e1d152637185488a9b1b8c2a645458dc615122a3c6e30a8d152e371854a8b4f164c2d345a98b2616a27b3c63f1ecd0f4e02383d28913011c24450638082418a7e2c0431f89193e020864ea0b319b482c50498dd2412213cc1f904f13e9e0fb8fa69f5301147d440a981c202a280cc59720310bd602382f49ffb08647fe44d1808613427d1c6eb1f453e760fb8f9c9f1300cc7c44f8d80663e320ebc04503ad076602281d883b701140ed41df808a077a206c0470819104602384108817011c2054409808e1022207c047081d1c9637487248e4f1ba439347218dd21c82394c6e90e51077602281dc838300d40e0434b8dd60d2a056c031015902ae01880aa87b3166c1ec411b8066046a08cc0330231045e01981168187010406140c78082031a2edc5990bb51cde01987368253010c094412d808604b2095c0430255031602080c4817f010405f40c180820302057c031015d04960218124823b00cc08e45bb8b2e16ea2dec5970b7917662cc85d88baf16642eb41bf806a06fa0e3c035038d070e01a81c2838b00d40e243f1806e0fc21f7c03707dd0fd601b83f487e700dc1f943f7806e0fda1a2c6eb06890d1e375834686931bac1a4436f8dbe0dba2dfc5970b7d1c0e3738702a02f011480b472f8e5e003a839c0d5082e3faa838c121147d39de73b8e3aa0df02fc04380890c51282e02b810d0eb21d024d5ca0b05320a6c4d54a0b94a60a54505506d94ae0a645f543d5881a166c1ea86aea0d7135426b8026a0d3188430f808f1fe5419e7458ea30602373a244c48907a70f4c20550638112030274dc639035e08d26d4cd5904c63a6a6d3c4cf09fd34666d48d1908fa369a82ac017003205822e3c5950cba1b540e585c68f8b41543e250618d6618d4378c6df0de11ec63d8879990c61e62828ce851b420b347684f45888a3cda6f9c16b18891bce36f86f29afb08447a24ceb9be633ac0b58d7ca09f363467d816b1c0940fe263855d0a8d200e4318802a0731574383502d99e205ac6fc501f91021f6c1e0501b8dbe40b43785015841e0d447b54fed852a3fb27fdc2b306220c1a3cbc7970d251e8e32e86d503961e8c1374fcb83c6323a13ac27504f60d2a051c0571f96028a7f8cf5f0fa53fb6106826a908f211c4378800907b218c41e474390da1d0c02b4feb896a3cee79d80569fc30fe42514fb580ae3ed40d8476190e21d82433c87910ce1a4a3acc8730eb114ee20f853a9fb7015c04e8fcb8e961d027bfc6e91efd3f160a181248f7321bc3dc49b786c60d9c4db486990de21a434947ad90f21eb2411c86d10451d4643887508e9721cc3a54fbd829a039403a4fbb81ce01d27dac7850e813d7629d874580ae1d144124f3b9e761d0a7abc8231e7721b4405478790da1e1a798cf31078105960a7807482c7059400d816290af04cc09d850c90a73cdc35a85fd0ddd20a619786130a991c8e31e83690de91c7e374866d2035184e3e787dd106512a637486d90cca1c8a1aec6d720cd06de1ae8a69151e06dc7da8aa2836f2a3c371835d14d206dc31586150c1e40e443a888510523cec1ae8a6909522a9430786130c2e1c7c4298819075e285c32589b5054e0da414a8eba90a70d3454786e306ba29a42548aa51eae06dc31586f510ea22144148853088a29e42b98a89098e407a429ca8f0dc60d7453481b71fb6152240cd04f0e451c36416850f0c8f21bc40c435d951e0d745518649136a083c3238a73153e1b94315844310ae15647dd8a8910a629e42b98aa50ca63fc47ae870c90a73eec54488570ab20d74551864714e6110c32489b5041e190454a8593153e1b9431586110c1e19542568fb70c1a0fe4429888510ba19dc2ee85df15361b742eb4fbb86ba2a8c3238a73088619244da820f0c822a542c98a9f0dca18ac7dd8aa51f7a3f1453c8655095a183433b8fe110a53f1631586e506ba2a8c54f8641152a164c32489b5041e191c53984431f76) (ReplayFast.packedGroup 6 0x2a7c08584e507c22f6a8a6d14d14fd42be371896d215e24a2593c6e3164d45ee4168813105e20f45cd8bdd168a265c26286b90c6e0f8427285a90206042c0d48aa10d863d628bcc5470a8a05542218952a08f2d148238996a2bb2e6c262915ca2ef199c36e84070bad455e21d85f6a29b1ae4549514b87561e9a898c60b0665443e887856d22ae131c88c8b010a9e0574898510fa21e153c89b914c85730ae48a58155098a25b28bac3ad0e1545ce1d290370e1618143458332a2cb0eb43309036a2931ad437951258d861c0a88ec3a10422216288bc2170c51443e15c815d15f23d145784f5b857244742a34f4182aa262e2628546922b19b41d78728912f45942a4489587c216a242bc1bd05e512be89885490ae644ba1fdc3651eb50c2e2228663090d0ae62a38549098a11145a741598af205620adc33b0d5d0566570856f0ae20e44570910f0a9e44940ac815b02aa225444b895312ea257c09086d7098e41e4417882d10061ee4323850f203a262c1fc841907f61b6433285db0e3e072448a830d0616445c15c831510ae12bc7a0512595c244c441987811e9a2ed2887d119229620b441986470f024524838815512da24544af898b0d6a111405b86d90cca4492838d10f20e1452639c887f075e20642549127069a4524378837522e318f45045071a0e2063a887cf4d221e2d728b5d16b1cad45be1b5916d9cae381419c8e4ca2d70ce4702513f856e0e7489f5169888a197c8008548a2cf0eac090884f22cb44340c751638e76183284fc6c7213d458615b9112a1ab12dc223866721a9457e36385b8a24721d42219122a2bb151c0aa8996a2b701f401351598daa2f8a8abd1370a8d45468a8884e964f2c9c8578a70a2ab153c4a950b38d6e42ca8a9cb750cbe111444390070a9245460aa8994a29f29dc8578b4ea29b44bc2a4465f8cbe3d8a5d8c6d71769262e5d8897512be451c4c5514b8a8a151c222815512bd45265d886df105a1ce4323887f15320acc35b8869227617ec859898a95332ec453b8a871532451e09083fd0a1d2ec636a86d71761451609e8124a27f20cc39c8883111a21643028f62a15f131436882b30d7a44fc8578544a28706f42dd5141839609aa857c6030c0e42bc7b1513f8da220b439c8869111a18047b1513d8dba176289dc5950daa21a289cc2c103ad44de0ae8155128d1e7e3cf870aa26b088c1a351338bba1762898c5490a8e110c2638b2ea25f11142218b1ea25b02c4146510f874e443a7a5c6c51e9544ae0c7910d0a8d44a605b866304d9449e35a8b98a24b198c41787390f4a200c43f84870dde0fe42ff85db039209c2891d0430a91448615b835ca23f184c2a4511d8ae6446288dc62704ad446626384c516fd445e22280b70cc6121288ac2b70659444e7b7832ca223050c095510f888a02dc2a48191221b1e04419510b83f6077240cc66d043a2062884c06d07e1441e305854ca20b3ebc2a451038d920bba880c14b064543fe1b586f4a1fb054c19650fb85760bba87cc33902c5434e2b590d2a1ef04fc09250f58eb21cfa879c1bd21e319142df50ef8bfa1bba876c2b5066143ae1a890e9841e0cba873c66f0c51439619c83b4a1c708641a24f3b85761aba259cf3b0965438639c888d0e15437e44388770ddd437631a86b30ddd031e04380c6a1b708647d14f3d898a3cf286cc87f21af1dcc0ba50d5880e127a869c3992045434636c86650e41433e0a8834aa19b18f41b486f0a0531ce444690289e7b1ad44298f3d0a8a221c866502987321c2a286d0290a191f763ee880aa19b180c38350cb8bba0fe42eb50c9821605ca7d6cfad0de1431e085837109ca1bc440a887ea18b0f3c20450c38de24306817832ca103054c84050bf8c6a402285ece6d1cca11f469d50bb83fa075a85cc87f0ddd42de26f8daea16b401c2a250b386e21bc2858c3e30fa2015a857c867110d425e3209096a15b021405f50ab81ee212e0a08124903b3efc011840a900b111426388451096401c402881d0a9a121c0bc850ea153191c41650a7828e045a852c21d06891f3e1d287cf1055428e04280c6a14303cc08b4fb78c6e3eda832d0651af9427e0de82eca13b3ebc378509b8c7a1bc2429d00710ee214a84cc1230ec21cca84bc6bf0b71193e042864ea12b02140605093896e111c24f50498cda4122848c66d0e4d423e2d2908d89c6422e40a883ea11318ec37750879f5e1bca840c2112101421631d907921073ebc377508186be1bc4817832ea0ff0374062507d900620ba83dc66b209141e6263907788861512839c66b0ae21c82837c4450a89419627188131059412e07b8124a08f055481fc4430a913efe294852709ae04927dbc3e10b493e9610385f49ef719ac3904f6d81b60312250c61b09413da61e7840c9e9f13bc2a14f418e5e1cca6bec4431e6d221601f9072814700a405148798722411a414c6e5105121ce21f8fb690e31bac7b4486f8dbe3d82436c04120dd21ae2218f6c90a71b7c4294865828a3e92431c0311ef5218636f8f408f4716543d1485b8da6419240cc6e9103108e631f823890b31b947a742758dd609d2428c6e51af9213e370903e8e471b7c391484382820c6a41dc6571f7d049e02181268f4f1b843d3432f8dca0cba2d2c5930b490436015810c8b8b16542e241b3805a06ca0dac02d0369))) (q (q (ReplayFast.packedGroup 6 0x3d447ea521985763d6417681470231485e31790fea42b3f8c383514386aa1bd289bc6452285213635a86ee861b21343de830c9f3310342048f99226d484e07d80f90d5d484603e80d71eee02ac8db80bf241f111c33791eea41b19a4144520b804243da904c0d9032d481e27987e8a40b0734399520389be48060758110a3ff183c30d8476a3fb11d42328628a3f70b041108348a3f310541e5810f23da0f8a3f4c14502311e2e3c587e8839f170c0e74321828207ec19041cd8e92073412e80bea3ef00a40698732891710d4245862908d316ac23483f08a2b173c28a840ca3eb052c06c8854a3e71d2c3c780a107ce08942cf81c6a3e31b1c2df44a789be0f2c1f144a18942129a3d4c6650e510a7e3a087a9053d257e037895ea3df192c88b4ded8a1637b28f6c7d10ebd47ae7af91e98fa60f0a8f3c6751e51479621d85f4a3c7053c19151e181ee3f127f3c62f1fcd106e20d8742a3bf01cc15651dd87f63eac8edc62f0d6e0d9437851d9827203ac2848122a3af013c02883188187124406151d58b660fca8e9c0fd0d5d4746075810ea39f12ec20451cd8406008407982e9239716c40e151c983ee075a8e3c5b30bed001e0868007013947162e785f2a38703c408c51c181da05ac08751bf80fe02aa8dec5af0bed46ee180819903a11d4e3a58752817301dc05c51b989e604628dbc07d01ae0302384cf2f1ebe1c228dac6e5236620d43e5888b0e1146ce343868f23633f547a3832aa35f07fc0e14fe79fce1bba8d6d031226d46ae10081c0a3530acc18882d090ab00dc42a51978d721aec540518da31a465a8d3caa506c6266a8d2c6e30dc22f528d1c14705c20c928d0c14705e5467e03880730645461e0359186a33b01ac0348324a33705041915199a31a283c8cbc355139946361b48351162d41ae835852aa18f1adc863518780d20c8a8c2c07106453da62148f68a2fb06640d8517b848a07028bcc34f06c20d8c47f49e98c6a18f44f451618c7a1bd20c9c21922c2064a8b7c149023945a610c8346a2cf2e6c5a28aa117ba3d9c50651618d3a0d228aec09b02ed45561618348a2a7037c0575151827e04aa8a7c0d9018944de3338628a25f01fc0b05119810a0582889c0d7015d443e361837705761c0c30b8348a1931af4857c3110566042c169415982b22f32814c391205141c61a582c302593d6e2688dbe964f2a347b389f4963f0ebc10e871f0d460d2a44bc3730d6a426a3e7c637112912be3a7875c85730ad41a7832c82b305642a882b902c644dc0ac84af10661dd4441857b0f9e225c1cc8a99876a37ea44bcb15132e0e2c8758353141a37e41bd8a988f9f12bc58f857b0af220cc441882d102620bc3fc82b902b215bc2b887cf112e2c2e1c88ae0912f0d348979137112e2b8488a812116011f3e0b191371eca2c2c1c590eb0f9e445457047cf86a60d3c4869187125112be15c913702b212bc8ae85490a8e180c34484c515f225b41a987ce963f154c0ac495f80d20ab215cc1590aa2154c8bc81590aa615442bc82b9105e20b441987390ff21dd4838895f163e0d341bb8379164e05547ad8ae0975b08741a54b2795c242bc593817302ea026c4d9810b13c12c7e88c88130dc63d945d68703163e185c0a88155069225b44ba898505621b3c2c986b910d12eb688c86b10d86264c5cc917d16852c7e7b2888d0e0618ac3248b1f15c12cbe221845c963f459c7b1897516fe2cbc4f58bad0c06404a4afc739111a056415c85790aa2154c838882d102620bc2b6895f06ee432458f8ae0a19305548578ae0963f1b8c8b4914e92bf3d944af86b10d86264c5ed8b9916862a7c1f084c513b7042c272495f9eca44bc3fc87030c5619248c2895f169e2c7c5b5901313b541c64198775132e0554838834d06ee2a62838cf6522f5411e821876c9eb742bc4cb4a99932e2e6c8648aa0857305642bc85510af615bc2b882b910661e0441686470f72446457083911eb60ddc54c907102aa25d4494902982421b5c8c84a9995c20e441d784a9063a2a641888e3e9eb70ae441987810a8a41c440cc155132515161d78818895f12bc2aa8f5a832719241bc870282b305640c9910f162605742a2917317dd15162b78571176e2dd42228ae1071605740908896832705640c98bef15c205642a29151176e15b48a945458da240a20c9c1590af215bc2b88bb716ea131c2228545105a20cc323878115c20e4409086d70a1e0ff45f286d90e3e064c529504582ba444a0acc15915c24584588415982b215ec2bc918d09b2153c8238155132e45541cc8fd9201a41144af856d12e9411e8b787391fea411a8b7c87f22de0e644cb8b4506d6465631d86f4a31b155c229919502aa265c8aa839910a646344438739206e180c79b5195a32a1ce42a38ff5098a2e6a8cac87f22de0e644cb8b9b22930dac8a4516fa31a45bc4cb5155a2aa25b28c9c0f70251464618882b30611463e1ca820d225145861c8815d22c14636446887f206e1c2c2fc867f0ddd462e0ae838b10c1444e1aa838b222546260b18e0490c30d54430516186aa45828c3c6c30c921c0a8c2c65f15c1460e0d483db0b7d45ce4198739110622348b9518180d20462585caf9128e2bac58584c508861ae431b83e109ca117404881712059453635e914ca2ff452c5705179857245e42b69118a2fb) (ReplayFast.packedGroup 6 0x1a6436687030b16144a53dc7430e7e1d34003c759000d144e32486cd0c42144c93d825304b2081453d814706454a0e27d847307e929ee35585970b361a641799273064a053c0a08a7b08e60fc289bc4df170129ee354869909fe1a7c29686ab05e6317c60b8c6718ae30c489b8c6b0a120b3c53d527b8c921a6436687030b0e49ea940c0db04f60ab293fcc5f18e2305c5fa8171188149ee32486cd116e0b8c28986990e06165c2cd85790aa2154c2c183f524e1307630c861f093e307461452718d3e1aa429386190c3e127c60b8c6918ce31ac89b927118d9144e32486990d9a1c0c31085870a2649ec129927d85c622da93dc6490d9a1a6438185870a2649e60a38f97840a0c8a602c03d00723012289c5990b36144c8cf840a8a27192436686210b3216742898e6f9f2e076a289c6cd1cde144a7f8cc5f18e22fd4622816f188139be10286ab0b2e167434c8c5f18e2305c620817117ea45ec179831c8a2719243668621044a095c93c84990a26320c7378c6b18e2305c6348c5b18b2300c09c802b01aa19d401e8ff09907320c65181e5191d320e0f981e91905144e2168512a4f3186430f84a51857035c03e8553015530762cc8c2b184a307460d8675184611ec2e18b6ea4ef1fe422d527598823362939c07100e60c92938c47b0a062d2a92fc145032d1b3692f837906f61bf42a8857b0c321a7c39086cca34b04fc0cb46cd869a49643668cd897b3051408e46cd8b221664620927117b2465c3668b0f15362fa45e582b502ae042c1c68885865a05cc3b987cc8d9b46942ef8bcd153e2c445f684c5056a0e34366886911092f668d285910b2e16645868bd9152a2f145f082b502ae1af4262838d0d9a1e5c19652718b2e16645cc926f9722177c5ca526d81e2046a935ca9b152a177c54f4525827a1492934c311127522de2cb859d116d499e00d80aaa4cb168c63252638fce1d92930c03f007630ea92fc6fd18e549762cc859d03b549662cb85990bd94956305854aa11f18dc1f0908ea49f32f426f8cd2a26f319426f8c6aa0af165c2cd84ef07e5144e2cc859b0a2610327f8c263053d35be233843107e135961808c309a7f2a3c1888ad68bab00cc2ea4c418b2e166460ac9871326177c4c64c13828e04724b5c5970b3225b44b585df12d12e5e2cb8599172623be5cd85df172d237e44387c7065922de10081c2910b2224815480d8d76168c16847ef98ba315c1668c168fbb330c668850918811d1623e88848bab03c403f8ff28a3f13cc8b744fd9066220c1964405870e4054190cff107890ba63639136822f10bc82b40038076000c693404d8e8a14d2025c7dd0961012620c83cb09be100429b87ef1049000e08b859f007a35046098c15007e359428f85d50006484c2e98d6f0b82013402585e9101a209402482e90251045e202803d1a820c846a98c13182a00fc6b2851f0baa000c90982eb1a7e22dc92782cd022e346a001c03f1aca00f46a0851f0ba635bc20280030d8a0c841758d5309fa34fa458c6450b71147e01e8d41007e359460a8c131162076c01081a711be147428f812891bf00fc6b2803d1a8222c47ba8d3f080a000c36283211aa613f46b7842f0be513f636288ef1ac222dc27e82cd1a3522c601e8d411eea34fc01e8d4103f6354c0378405116e0b3468d852581de045a202c03f1aca304c60a80030d92495469d42e9827e34ea024c00309b200fc6b28049009a140428b85371ad5000e292803f1aca237c28b8d6b080a0ba468d80031ac20f3c3f486c724b1000e1748d1b007e359446f85171ad6140401e8d4109be000c458925b0b3e0bac69f82cd0642354a001c4df0a02000c024804d058e044439bc75f101e14d2174c405007e3594292803d1a821cdc17486c71a7e1fa46b088ef1ade415e0fe905691df168c47747e9879e0fca202c03f1aca237c28b8d6b0a42140401e8d4100e61014217842b08523dd40ed8d6f1ac234fc01085a324b6137c68d87e90b1d496e0028049009a14d41f292578fce209246fc03f1aca495c6b5925b00e210a40948d6101de237c68d525ba4ae35ac0968525004603bc68d92590d8e0fcc6b088df89be237a92cc525007a35041908d5311be22dc26f82cd1ac234fc2db83f2a4af00fc6b28143085a150a92ac13f0256049407c851c8a4b34ec09f803d1a8200fc6b28c15182614942ea92130249149601e8d41007e359460a8c1321ee008c01080f903b61474039840c8a3b147429286ae8a3f01c4037851ea4a707ec0ed525181de04f4094524f827a050468d82cd1aa542ee2ed90bb0bad49362df82030b71492e3258258a4930364856522387c2488a923c14b064949163688fd4a48711cc27f524186ee449291fc4c72471216e2ca885aa47b04fc094523b9f5e152a7eec3f91fb948e63778faf20dd42e639c862f217114c62039177246a14c42ed8fc503fa00840eb5237828204aa7f0cfe10a1d44e60fe9138a46b101c36e8526a0731b3c81c50b78c8a095a78acf15216e3c92919c355218548c60ae8db6a45f220c4478fd49e931b147a4522d8bbe19447fc522b87720d12195cfd50c0a0caa914c29b04693fe63198ff8a44f15c48685225907a20ba911c5a508b248863fd883ea3071fe43cc8459230608d290fc29b07814876107832aa437050410483229e97192c7a54f518732)) (q (ReplayFast.packedGroup 6 0x2cc6e78e2f027e08fc6c9804901d2006464b8c9b238a215475880c9007e4a4a3f0d2d319f91f4601f803d1d624c0474545ad9a864bdc75b423f8166373c0118c971936104c8818eb1238a3abc20f841d1d6a3acc0a18517239e4b1a059cc9719361f84758842f238a3abc059841f083a3ad40e9ceb31c5e030e0a680e7258d02ce9688c9b192e1f8475891c51d5e10bc6c980211d6a02cc2cf81d3037e1f442d6859f09be10bc098803b0056012400d8023192e326c7cd83e70f1e208439f80c3047e02ac7cc85010a6d030e67e825701a6032c10b8eb30186350a7cdc01b08a602ac67e84571d66161c75d47d189be04c401d802b0092006406480570fa20f9c71780692566039c67e84571d65074e05985b11b26326c64b87e11d6247147578131007600ac0248013058e0afc90182ef0eba473482e40b39936325c3f08eb1238a3abc2178d93026200ec08f802b009203a401081c3058e0afc90187570eba1d843a4905d0192498c7cd82ef0b82174c34d8e8b20ce040409181d30a0e02cc9528eb6a4c7004c8e6c0c926063e0a8e2c42f003600640098021004647542d982ab03860afc36491c50d5d1f866c98131007600ac02480e90036006400980210046440c9688eb5016a3abc21a91d50b664ae426c82ab03860b1c364811124861d742338cfd20ba0f960698eb2816b1424098803b0056012400d80210796137c8e59203058e070c2cf83e50fc21e3c3f680b50e7d472e284803b0092006c3ab875d0fda417405ac3ff019211e405a92e6a207106439bd2d11d69014e098803b0092006c21c84351d663abc8fb92b119f9012601081e100aa4abc6e792ff1d4607b40fa8e7b1d720124217843b086a3ac475a8eaf2206364c39b82c70626070c2cf8052a2074bfc75181f51d7207b473d81e71d1607840108c971936440a024d2ff1d4607d475c81ed1cf6079c74581e10042325c64d804922074c148e64049a5fe3a8c0f38e8b03c2008402481da80a7137c1e591d924c60f92024c02325fe3a8c0f68e7b03ea3ae488191d51d5e364c0f38e8b255e373c02985c10ba63ac48e58eb50a1201228e5d1cb25fe3a8c0fa8eb903da39ec01081e1038616b40df81e71d16006498482571c5e4c2e0a692b2a3974bfc75181f51d72078415f82ef0d8e17da881d2ff23960afc88151cb8032004c010801b05564bfc75181f51d7207b473d81e10386472c2d992d109fd4c26010821703ad17362e685f4a60f3a2c982c5d103b51cde284805500a6480c26f8736a607052c7175257a4ae14d2980c5d303b54bfe0f091011c5d4bf60eb8e8aa54b4a946a152fb82d64b6297cc43507e54bde24c80c0916306fc45881c2a5eb05ac979ccfd01be4bbe23980aaa5d34bbc67e52afa55e4ba2978c019002610c47dd52ef88a64bb606f80aaa55f4abc975c13f1c5d4abe0fa8eb903c200840f38e8b03b6174c758802303da39ec64b8c9b0ba2484c95786c923aa3abc1e582c70b8203bc6c9805500a603a49758eb509be04443ab87ed0802140409552eb83da39ec0fa8eb9192e326c0f0802103ce3a2c0ed85d1242616c48ab52e99d4605040f08322a5cf03046a152e588a6115c971c0ab19f94b860ed8e8aa5bf136426f83ef1d5d4b761e7842907dd4b6e0698457013d4b6603c809e8ae71b6c2b98850a5af105c1ff52d5841201d2969d2111a854b469658e2ea59f01f406b80aaa59b19ac39352cb8b1a3aea964c07f10c546e607891b8883700fc20d52c78026006403a41a383460b12962c0f302314b0e20b847b0961001e3a58006a5830f441f852bf90ce21142e450b1807e0f2c85852bd8bde085c4af52bb8cce17627c4c2e11f11020604080830c514ae62d983f0a3ab10d48ea529380564a4a95bc02b0272108c94952b581ae3dda959c03101be01d2428c66b0e510e261a7838910a11c261c6820f0e1141ee2b9907a9e631b441c983111e623f5224dc495093618a2958c41300da1f842538453015508ee07682cd021908ce11985ff04750f4e21785d307a5471e21a91c6a55f16c417552ad804a070a955c737021d46e60a491b8a553126420452a783c606640da52a589324252951c06900da150a950c02f083e417294fc6c30d7e070a94ec25304b20384055529b840a210a60fc0851fe5306660c8c7919520b3c60f52998cea31a24b5c6a90d320f6c26f84ff12d54a5e60b813918d549ee165813702193f2e93d8fcb18fd4a56167917ca52741743ae810ea523035c03e80bea51f00d40188258a35f01e404e46cd8b2e16748d745138a26192434c86cd0b061c0a946c0d5019a3032289c59b0b2e144c945c5530aa20fd2944c13d01de0462289c5510a26192434c86cd0e064a2c2c58c6b18ca1aac2cb859d0d3200bc20f9289058e0bb417781b9006a45ec2c585990b2e17b42ce8c5d18be31c45fa813b03ea31040b78c4501e2046402d813d1fe630c4042803b1806032c82e87c106320c040ed8c58a513165c2ce928d0b16317462f82cb0592305c62b928903854a362c585990b2e17b4935cc710b2e16649354c19a51a30841648c18a51b0b2c1668c7aa517144c32486990d9a1c0c2c59286a51301bc0dc811ca50f317462f83bd18b5144e28991858b32165c10491850be54a1623780aaa3430c748d08322a4f707bc0f48c749f6b06647da45138c92) (ReplayFast.packedGroup 6 0x3ad4213800d1b2603a412d906702120c6c16391b7021a11e43ab87ed0805096e6e7802103ae0a1475682fd22023a8a118c02100123ae411f80b51b9e4b4475a800d1b26096c0eb823101a6032c7598d4325e20a140a58ead05fa3a8a118c03b02be109c015804900361ccc3f6840308f208c4973425b816a373c01d80091d724b4475a8427001a364c015804901d2419c08492f106363acc16380d3141508fe2e085c325c108c60c3857b1d6d057e213802b009203a4011806d0192037c06c841b252633f46a1874d029f4b7c03b8453013d02d66e7803b00123ae49688eb5084e00346c9802b009200840a78eb10a1238bc05a8eaf02be032406f80d901ce106c3998cfd1a863acc3aa87ed08fa02e4201825d0b864bf205ad2d11d6a002475c8427001a364c01583cb016a472c73d91032405057e0af825a83a711ac055415f8036065c0af81d1a5de33f20afc0091d724b4475a814b1d4601c401d8427001a364c015804901d200840118c971936034c8fb905d0ec22094091853702120bf496f8fa903ae3ab4230847104fe18a20a7cdcf0036053c036842b08523acc75792e502be4b4475a8d9309be00ec0048eb9084e003401580490042417439f875d0f1e480c0dac3e7058e167c2d181c31cf5057e64b8c9b00a7034c029414f9b9e00ec0048eb925a23ad4213800d1b2600ac024801b0032004c010814f0a0238bc2bd8eb720d61b740ed815f0ece1d943b487c320ba203c06480750296042475191d7021614da0a7cdcf029e057c75b857b1c5d057e9688eb5001a03a400c80130a0e05f40c38189024638bc7048d431d5a03648568285021201d20a7c0230076002475c92d11d6a109c0068d93005601243b2876920ba203c08b8eb70a0e109c29c41178812123495480fd9d66033c6a140c381c64a1204ac73323ee014e06787e0801b1cdc6c940099b260064004800d0272014a006c00900320034029ceb5239a38ba006c0090fa2014c6c9804901d2004c0118095021e1d5c3ae87490fce030c07e845308e63abc20f84a707ce0f8c758859f001a10bc7c181170be63a2c2e081d11c5e042609f814b20cd03f66c980530fa20024011809524ce030e02480e90192038c95b8eb2812b136426f8eaf086a11cc1f740099b26014c3e88cfd012a00249688eb50272053c074810f0eba012408480c3258e3ad409c80d3019638bc75980fd1a85053e02480e9082610e41f29292821303a409c810f0eba1f4402480c901874a848de8eae8013364c39b8cfd012a014c6c980e90032004c08780090192034c0658e2f1d66350c21c80c300ea3ad407ec13f0296042407e8eb08213373c21c87570ec200ac00d8023192e326c8ec91c520ce0f2c06080bf0b9a0a042458eae81fb006c059c4910181002667e809500a603a46c9810f0eba1d3c3ab876b0ec21f440598e7b0056012400d8019002600840118c95192e326c94984130012114c08492b7083e10647598eaf1d620fbc1f882ab0b56053c90986af1b9e03f4704930100f23a2c04e8199046208a4398844108b2460c3fb87cb079a132426581231ed6057a0a7cc9719361a8c2e7840d0816147428d84911b9e3adc0c38d428213364c0598e7b00a633f404a800908a61f4407480492526104c0118eb502123abc27783ee8213104c20e81d280131f4407480492526104c087875d0f121d3c00c80130046325c64d809f0012002c03c80771c12350c07b80ff01fa373c35781091d6a145475884171d66037403a814f1d460b340da859f0bed042607480492526104c087802b00464adc8e28eb31d6212442e7840a812b1f4402980b31cf6364c015804901d2006401184d925a23ad409c84df1d5e10d41f7845308ce3acc069842320ba1cfc3ae874b021a027c16680771d46350c8fa8e2e80a702cc73d8d93012a04240858e2f047e33f40b58e0901ee03fc07e8dcf1f32014c01d84d9005601240108023192e326c26f92df1d5e119c1f98eb30b3e16bc06984230d5e1cfc3c292a7260d08fe00d801901be02ac8e68eb509be08fa8e6c43b261545f626f92df047f11cc75740959c5e364c11f8f9b1b9e02cc73d8095258e3e640738eb3019204c401d802b009203a4211905d0eba0444881c2c7059a491c75140959b2602cc11f8f9b1b9e440c67e8131007639ec015804901d200840a6814b1d6a3a8c16681110eba1e2404a81b122fa003474591c526023ac28e2c41923950256024809520ba108c12dc5891d650946128861704b5440e0988e7b009203a400d801900424acc06f8f770296218c1128ea3042e0b34088875d0f1245f497e4f9b803203dc704816b1c5e33f409f92b2847f01b4209842f087210ec21a8eb11d663ad4757813900a608fc6e7405388763ad421a8eaf085e3ac41e584391d66104c036801b0a12014c3f692d710ab11e423e92e6847f00ac024801b192e326c07b8e0902d633f490880ab1a86114c88140b39b2600ac024801b0032325c64d80b31b9e03dc704823f1c5e04fc39b8f9b10aa05ac67e92b301be4844055846f25ea10bc6a184531d663abc7589103819e42c27cdc02309b2475475784df1f334b2c75a48559b2602cc6e787370fa238bc09f823f009203a400d8019002621549498eaf019201d47c184391d623acc8fc80d308a64b8a39bc1390e6d1f4601087d090ab)))) (q (q (q (ReplayFast.packedGroup 6 0xad41ab921c92d714cc4b54c978b3246b2398c62f0e6117ae31785ea8803107c20048058ac620121eac04707a921e62b3887890e718c443947498da21d2218dc62f06350c0e31783028e130d443844c9581de45125b4c20923c92d8e30091b290b71bb48c64855898a4192421c6532489100e0218402847704dc11d482583c64a52253c419094d1fb609a9202839f07a40e747e989b245320acc55902b11f9e2b2913e8fc710cc7a7424581c20912248c203092111a621c8468888310bc22047e18406471a3efc43525711f460fe93008f53196c42d419386f2064a05cc0cb01711e3e0ff917a8cbf15ac32f44e181ae13823c5c07d25691e260a291c2800700e4001476b88521fa23b4c43320ad1d9636c87a88ec71b1c879475f88524312244c42b09111d560cf8fa685eb10a417a474f806a3e723a4c39f245e3ce239bc3650532407c8ed4731a1be491215ec2bf057917ae7d692448bd31f3439c854a8b9b47bc23182548b5b04e4955457d86f6449229dc5610a9114de30983308a3b17e42ff91b082cb08140b2424583fe0914157442190ce1edc18342e5828e047417292c481c7038c05741b38842168c0558f7708a608941f3878b0365145621b854289c301f48db866f017d136e0df915f038106ce0f485a3033206ca264c6150949124e102895f064512462d981c282130384084448f81b642b2246c0e308de46fa045c08d011618a2245c08d08a111062e5848f08150af615e8026804b00940e0441b833e4722209c63b08861162201c13f1f75100692b83e287e71bac79d43e5857a0afc81843cd887e116218dc29b219a3f9433e4303853219e2147c42b08150a1e1438b630ac62eaa143c5670abe2da2140c6e90cda1c8413fc69f0c51096e147861d050d08fe32b826c84631654328901083a715c456141d1911e3d8a0dac59b0b2e0fca0afc13f2095053e06c9094821301fc7bb40ff9ad23c8423e8f1881fb04c48e840b5a0ba209429c409f87de4b741e8849e812b102495d840c80a703fc8e9400d80ee0032024c5ed0c863d22006c0cb013d00067178001001301bc0358196800338bc000814500124b1c0788e0901de373c06c81791a8500267cc806d000203bc6e780f11c12006c0048eb102fa05e42d64009800203bc6e7841300da162475980f11c12006c010850900123abc21a8eb9001a1fb40bc8d43047e030423c8402801b002475780ef1b9e04d4209806d0076012400d91f703a100260778dcf0a12104c036801b079600243f6885507fd002601780ef1b9e04d401d8049192e326c04a4001809203a400d80190026364c01580091d7200349688eb5084e02d407b8e0900a638bc09f80011d66039c97880751d5e10ac26f8eb1007e42c4949845302d64b8a000c0b51c5e04fc9688eb51b26000426f8eaf01fa00fc01c8eb11a8610a406c92c681fb006c6c980b501ee382471792d11d6a000426f8eaf25ea014c0048eb9084e0034015804900461cfc3a580fd00da037c96f8cfd08a64b6207ecd9301d2006c05a80f71c1238bc9688eb50002137c75792f5001a002475c84270092014c015905d0eba0434163873f0e9600849778cfd00f2027411281bf1cf60b344218ea2800338bc02980b501ee38240048eb925a23ad4213800d1b2600ac02480e90036008464b8c9b00023e6c0b5806d19fa4bb490892ef08a6350c757803920ba1cfc3ae878f036a0442000c0b51c5e04fc02980091d724b4475a8427001a364c02480e9003600640099293021e00fc01c8001000a1d747588d430e9e1f9c06c807508523abc96d92e907c5014e05a92d11d6a364c02984df1d5e38bc064801b027e4bc4977810880a7032405a80190026053c02980fd1d6202d407b8e0900123ae49688eb5084e00346c9801b004210c475783cb02be33f495887ed03a608fc20041d3a5a23ad407e8eb10a063adc2be8e2e82bf032406591c11a861d5c06087ed08f2124c1ff85031d6d014e64b8c9b00a63aca07ed2d11d6a364c01180fd09b2137c757842925ba45f4233810987ca33f207ec0b501ee38240068d9301d2325c64d8109021e47047cd8cfd242210ac07e4109819202d400c801302123abc214814fa5d601d208bc42b09221022084c75f101e4b4475a800d0a7502d60048eb925a23ad4213800d1b26012407480231b9e00ec05a81091d5e137c949814f0a02141c2848eb71d62045c2158eb301a6033c67e8d43093246da0a7c4272555042605a8dcf00123ae49688eb5084e00346c9814f021238ba0a7c03b0056012407480230a02141c2848eb71d6210a4204811708f212343a192931d66202c96f84530961042600d92f302123ac421480b51b9e00ec0048eb925a23ad4213800d1b2600ac02480e90046057c751814b258e032406c873f2526350c3a5814e82bf3ac421484270056012407480231932325495584d909c2136c96f83f30b3e057c2338eb282bf00ec06991f70e821d843ef81230bd217ac17d83010606194495f4109816a373c01d80091d724b4475a8427001a364c02480e90036008c0af810923b21d8c3b08759021e4bbc67e91f71d6610c423392de8213364c0048eb9001a4b4475a8dcf007602d40af842700560124010823f046233f40848d4303a63acc23e80cf08061f8c02b41d38036074a084c02100123ae411f80b525a2) (ReplayFast.packedGroup 6 0x22ec49e849312be123c8e180e501ea0bbc12282470d323e4c21e808d02c203dc4cc8bd3098a152c41987db078a263e4c781711ae2362c0c38d14931f33e466d818719c524f619c87170e56136449e830f1332263c6bf92890f12470c8e48f809aff162c6bf498f8b9e040c07a81bd04321bac26c81710b06162c71b898f19da137c03680a707ee38ca49ec93d230e42b47c38f8101ee472a4c7cc5b02e2263c6764d03828e470a4c7d1fd237d22ee48c8a9d06820ce438b81fb04321cac37584d9063a41d4936898f12be039471e8d8118ba26640858171117633bc125824523fa21c254ec1fb0e56298c4c78a6312be039426c811d20ea0c744cc8aa302163602531c21905760dd41a4498f8e560c7483a893d8b1638b248cc1fb1c1a1cac26c8d0324da473418e90751b3215e43b28f711d2624640858a1914c6072c54e4919923224f40e5898ea1b7162c71f4e0d86ea436a681c21909b20d2c1a382bb0586473418e9075023609246818d991c1a05ac4cc51cd863a41d475251cb9096461c8568f80a39301a485651c7898a158c8d8c4450a99410632a9040a2bf158c6be4f819f0236e40c38d2ca0eb2a8c1888ae483f71cac0fd907522be26aa83ac1fb0e5641d41d791b11331471625b84a4a3630a9c2c58e2f06ce283a8d3cf8700d6440283ac1fb20ea457e2bc9004a0eb0a9c8d645b98a0e25e2146c21d068d07ee26c872b070616e419c833d0af21f643b282bb20ea26ac3368915051a0a2434a808503f51f663b282bb054e17bc336891523861a543ec50758b720ce48d64bad83963a320fdcf751b9e05840ed80f103f60bc23eccf9705e206ec8a645b98e56162c1c182bb037226ac1538e310fb226542dc8bce8fb30d344cc8df5078a3e040aa81810fb227e452587a5041a08fa0dcc3af1759000600081b90e593b2e35c83e11d963f96262917c9f3b257c07241b983722fb211cc83d0ff241d20dcc5130c920de410c8fe50576436c36183490aa6054476681a9037a06e48d382391f3a03c4177832300d246fc12b827d1f262f8421e862d17aa2d24262854b07c23b2a7cec5130c9205847ce807f04fa095a11cc21905760d2476681b909b2457c8e18238a34f1ae45f0517d8886152a8afc06912be46fc12b47538ea602e27f2c37922c60c742c591a71c793e9e04080aa9d9f46a449f4ecda53a01fc12c400180021cb2765d2250b51365e1e8862887af0384057400187ae41ac37584d90dfa0004153821d0b06154c37c86fb1b2e0aec7f283489b2f17bc7cb82a709b2458c08e8a111f4e3b2c6548ecf1b2e09f426f86291d9a0f441fa423986460bba000c6fd09b200042a986f90b1628448be899717ba457c5a283671eb208e401081a9243145f626c829b1fca38bc7d3d17d2361000637e91fb09b2154c37c858b238a0aec7d38349004608741fa89ad0002471c1b3899aa38f28044ec83e11c6547168af91b314220a6c71751b3a36645f61b383631371449632b867887af45f41eb872c8b9f162c71745b982aa37d21ebc5870b1615e435f85530c8213641eb91c514220a6c5f643d79d5a165c37582a7043a471c82a8fff218a3c847c1827d04f618a404683d708a20fcc250912525ba173c2dc50c5a0be43141f74fff803e3ffa8e3c21d0b2e1bac1a48347057609f482f90c50c520f441f751c5933638bc1b38a10a37b37d40b78ceca36724bc1b08912a3630d8449751ad8b1638c28d5c643231b152c21e8628a2fb45f41bb872ca307015c3f984b0a2fb1bf41c1517b80da295603881968f5b0b4c1e187ad0fa926b652a89ad1419458e552831115cd457e5508a0d132e2f747b38b44a04f0724813514d8e9e0a24148914583fe419241bc83710b94416144825b0cde4252771c5ef01cb03940cb4edb840e0aba52ac29b052a29526eccee31bb2142c76d506ba20a41aa89fc4c50a95449696e85b9085e437a4d6c29913594416395910387222b9a87ec2c11b9e0d2a879c3ef21bf49342fa85b8a18b417c0398435037e16ea85ac633046d41ae1c88ae4a033086432287650cda245434a906b05123dd480c90b18b763cfc2df506b8c8a090c2dd85bf1f4b10d47d2506786460bc20ddc1bb1eea0a24148906581b60aba82fc5bf249a06fa82bc8490b9141263b5847690870e4c421470b87321594385502f8732159481b460d8886183441a8883105e21aa7fad039098e157485a88869fcb373c7ac4fbb80fe02b27d6cff9202221727acc2bb1f4e03c47ac91ab05dd3e9e15d9219038201bc100811905dd3e7637386490c5202340b04307860e09ac7cdc7a50f7505060a0812895532aa41c68f99870e2b22554cafd07262aa27c1c21d1f453d563318295041a3ad27a7c56f20913d263688f2f1ebe3f543028f6a9e771b4456345a78c6a1acc2d343038cae0c0a790c03500ca00cc031832301e93c66221910521b93ae62b281551fe93ad6222916322513ab66e791fa8f8b0d3c3168ead0f8a3262759c65306c20a6c7984eb186c20a541068e9a9d5f0d541089061205e3daa756c1af041e48a2751c3550de221d47af838d0da23dac3028d429d1715940ae90370e1618143018689105139ee14c905e9c1319742ef83029b9f007401081609b27192410c8f548f3b1e744404d439f5a3f5267ec5651711171e2ef85c699370ad41ac90fc9933)) (q (ReplayFast.packedGroup 6 0x13142a591c70c1610f4136826b1f9e02c40e481cb05ae173c2ec8b7085af13147f28547238e2cec2af8b210b8e2cc48bb8b3e84ff1ad413f82d713ee10141c88ad685af2b5c35a83c71c1a2a3c1b291db056621ec3d782d6878f18bc35a8385075e292414c897f06d6407c37742d785a6042c4bf427f8c5e1ad426286ef10fa21d43cc8827208609fc1e382d72032366c82187652022442e37489c315ba287c916866d043a24548198adb0d3e05448d550118c5e0a6432b867d09561d9436f89c315ba0da4916820d0b2a2b6c80890b50c8610f42228091158211dc33585731ed2127a80cc385080a270a16bc6b50c5e1bbc43a90430dbe0b5c952876515762b747f2865102a22eb4752d033143d2eb64e18abb15ba083422191d0878f1ad431786ef10ea410c1e38bad0ab215c47a2925713b92eb635a862f0dde21ec3d784c50dbe1d945d68365056644ec169810b13192eb635a8765175a3a9431786ef10ea410c43e8849098a1ba426c90190cda087448a90330d961a7c36d81510a8e152c21e8603088a18a40db86430fb20a240e490c70abe2eca863cff70b922db41fc9262a0331ad431786ef11021f6c4d4836924890f1e31786ef11021f6c1c283af080a26a414c83c69d4b1ad431786ef10ea410c43d84c50dbe0b5c95287651d4a2eb4159913b167e293c7f2815120653a9616b86b50c5e1bbc44087db10ea410c36f8765175a4a54118c7652086131415d8231122a40cc36d81511fca151c2af8b308463410c5178a4f08863f94118815104160d2a5d6c25d05320e3c15384051d4a28148858bac85af1ad431786ef11021f6c43a9043070a0ebc20289a913ae0a647f2921f1af909fe35a862f0dde22043ed8875208621f441384c504fe486494e82d71b3715642b88f4515810b5e953876506ca383435a862f0dde21ec3d784c509b20c749508a1f200a40cc49d901924da042c8638adb0bda0b5c2d18d9aa5430d9444087db25414a9e7068a60a53b0e141d7929d254d486635a862f0dde22043ed8875208648645308365254a2aec7f281512066287c950c29907914a7639b8a1e84ff15e435a862f0dde21ec3d784c50dbe09fc1b282b322760b4c08592a1070a0ebc39b891684ff4a7432582190d6a18bc37788810fb621d4821887d104e21ec26286e90dbe4a9c7068765153644ec158834b02a2152c8e3843d14f219ac13f8850a54f0e141d792a7245e245a953c717070a0a6418183c106d624ac53181511882152c21e8fdea53b1ad431786ef10ea410c94e92a58ab215c46be8f4516414a7635a862f0dde486444087db10ea410c43d87af098a1b7c94a8365056644ec169810b253a4a863b2898ca53b0e148ee529594e63f946be81512066285c14c921ea43321d48218e0d14c60ebc0a88fe5243228ba949c3691f014a1614c893ca4c712dc24f5257872210168668fab0809491e317884ca48b0a6c1e4522f86d60f0a914c36b24430e441e145a781da04320cec6df0b26169c3a3819d0361487e0c183c6a4330a6444087db243148762b1906ea4330e541e352038cea0f228fcc3950e6d10161b4921e80031014000855317e147d60349266a3e315646be40f381e6046a8f5c15d1fca184c15c40018002101458c8b4913360d4c5ea8157238a20cc44191d315cd086e10f821b004d479625683cca3b31b5c434508ba11616a2338c3e10d72164c2218631107a1fe441a8fb70ce211628ebcb15168a265c5e8835302ae4714419888315c6474e1c39114a3a3165480851cfa4422cba8e6c157238a184c19751cba0863f928e4c54b0c160cba8e2c1571fc944ce00d8118a1b747c417883db02061392835c66f093d4126038806f0bed14de29b8fe48f3708dc0ba87730f351f263e4854b0c0e21a27d2c5ef1f2d3e4e0b584e49beb195c3d28827107637d47fc4e338f4a209c13586791beb07248994d978ec60ba47d285cc9453199436c85d8939f19ac2e74405800210143958b1715460ad41c58aa320ea1eb44cc48058dca20b44198869110618241994405880a0a4c3958001139e0e2c4cc835302a60f143ea87c7222a2b923d4c3fd100a1ea2428c57110a1273e3958b168b9f111c8e245cd842e17346cb44058e56000451485cf1c662fac5078ae5053610122e7c72b0702273c589894b06ce0a6c2e74a29800228a43958b1713322b940a98353071619b437491150f9a2f4c3b9873909b213147f291c70a8e152c0ba8b4716ee156421e80910c96173425b9049093d173632582170b2e1d8c0de85cc9b2f165c32287631b2e37d27c0c29b07893dc68f591149c6f00d4018825094530004514872b14ad28a63958a29162e2664836821106a6054c71b893c9d27054c0ae89808bd313140ae84430bd23cca22ac4550cf936668f88d990b7538de3ea87c7065d38ce1a98351122137d63b182e91b3310d41f74a2987160e5451448578d8e215a6bfc68f10692a768ce8f86927b0e541e24919813618fc11b48bb816e158c0c841fb9c7237d40be8db8811b44a48e390070f41000683580010e5602340fd83af20d911466988dbd030e392a1e8c3d108a11eb635e810b06c61eb20fdc72b117607ea046c72b03f602341d788bb9c1a41d418e90da892739046dd81871a5d09166fb8e4102fa36ea046c9190e2e1c640fd872b09b22a740a883390682) (ReplayFast.packedGroup 6 0xcae370832a9ed7157479e4d918ca618bc6a14b6386d61bca349c6fd1b210cae5b1869310d2220c444832a96c718245b14f619dea3bb426f8da08d4f18f41b48d42814301dc06580a089ab14ac29484d50815086e29585290d4e1aa426b84d5008e086a79bc6e90cda40ea49ec7db12793a9603691de9d1b420c16b4e49a21a22ea723c1531c0938ae77c8d55030e37826e8c33d0c51173626185cc9b370e2c197421b843618a26cbc151131520a6222815d0716158c4144d7f82ba3f925d6c1531bf12cfe0b88ce6961b0de48714a158cca175a502c6490a26445a4e6c2992249233621983f691931afc44ac6410b7d17a61078351071617a2437c037006a16fa42dc6db0a4d21366788e4908ae391a3ecc36506d624ba3e0c20d052a24623dfc08101591dde43a90431fca131443d881310fa1fe47c98b2e8e333ebc86e45cd86aa1b7c1c382b70dae3d82181c2b70d6a0c0a05ac427016916f66bf83308b7713140ab854a8607130c18143c782ba054c4c1433b8af2162c725419d86960d1c15d8382831b0f841e6400180021bb43968001031a06741aa86b50de621d47af8ae123a6054c4c942ff8cc620d20cec001031a0e2c35a83550c5e1bc443a8f5f208621ec0ce85590ade0bfc7e48ad685ff0d5435a86df056e3dac304860b1e6e2e9c26191d8833b1ad41aa862f0de221d444087db05fe0f1c17d819d15ae0d5435a862f0de221d417d887b0676130c524866d0e521b6c5d3419d86aa1ad431786f110ea21f47af88810fb63e0417f887f0ee620f437484d90e2e101446688c9143e270c0a98c9b245e0cb453083c502e607c409b86910d160a4c14e83190b9a1efc3e08adb0f0a41742f2819c880b054c8e943c78d6a0d5431786f110ea3f244bf433b8eca1b7c15b913b10de293c365866d0e510c0e36b886e85ff0d540db42fb9ebe410c262815723910be602280470bb506de14c83c4831b00040db8b1115c20be45e686b51412433443a9043031a15642b882fe831b0e4450486b5219a22043ed899306061d9436f84c517c621ec89d86b5219a22043ed830310ea1ddc8218369245e055416b900b078a0bec5b98a5105260634335821d22590c0e1c283af1f9a294217fcf4516e50be657086b513260dac379887b0f5e0be470690af153d0be635a836b0de622043ed887f0ee621f441e8219070a0ebc528922f127a0fec1878293153e0aec5318375213e05445ed81750c6a024412b82510c9606a444a8b4285ef1b6c2b7891485af158c7a2427f91021f6c1e1426b942a0a544d9423193ea0a5452341b7800206dc31786b509b22c1c26286ef10ea410c118827f155e09ac4e6885b0d6a18bc377829b11021f6c1c883c484ff1b643b288510ab23d14579426b8c5e1bbc43e884910f61ba436f8b0f0ca21b5489d82b314d209ac513866d042e365c58685df1fee409c7f3426b904e212418185c70bba0ba45864231836e0e1435a862f0dde22043ed8231139a216c7c042318e2e1ad43178b070dde21d482184c50dd208c4513894902c605547f2854b15da10f48f7858b188908c612e83b083771b1c1f941b784fe18bc0db826b109a21f443a8827208606ec1188ad7098a366c3b28a1f206605448858fe5157508c60dd8579046109b61ca912884632b5c317884d10ea21f441387990eca195c31786df20222eb20ddc62f109a22043ed887520860c4413681bb0ab215c411889f707224a4a118c4c51e8a151c51a8a7902a20aec0dc41bb84da0c44317884d10fa209c424887510f61bb426c87650462292454789f7179619b410e89150536194491686950cf22f142ee81bb0b7616f4238855684631d9418890430c5e1ad436f84c505ae08c417f82f7227621a45278607206605442a54231898a410c187862f0d6a1b7c37684d905f219b410e9033200a2cfc48a815106760e0c34a86cb0a9608c43ec86070c861d1c8a682fb05e24a246e842f9898a1d941888813061e18bc35a86df054e26a450b8a4f057608c4916913b149a0be4363864321b6106c74642d7898a1d948218293053626a44da8a050cda08748198b3f051208c432886d502a2185432181c9238e431a136c25d054e0e3c14c91ac84d70e1438c87150e2e0ebc13589c32016287a135c3850c5e0c4442688810fb609ac94989a884d718bc42688810fb60a6413583c712fd09ae32b82990c5e1ad426286ef1fce21f443a88810bba1e9441390430fb619f4255826b02a20f1490e834d06d226d44ee82bb0692082c3138e2b04d909ae2a5860b04d607240e58fcd0bb228120dbc27f05ae06dc923887510fe410c3b9840515ae13149538f9106ca24ec085817302a23a9280cc15502e510160db924711021f6c2024f918ab215c42a38f4502aa2582202c299080906de70682190c5e1ad41888a8f036e131437788751102410c3ed892b1676285c59f85590ae23d1453c4b3f8cda1ba4819891502a21a7c8c64b3b85320f1a16bc27f0c5e1ad438c87150e2e0ebc16b8a1f05321bbc44087db080b0f1c49d42d7875e0c3c31786b506220b5c5248a17098a0aec5318375213e1bbc0a88a4d10ea410c7f2854b238e28bc21e8f911fbe293c2f689170bbe0dac65942d7870a18bc426887d104e0c0c2ee88810fb621d482188490f4a0a641e3897f12560b5c0a88a62878f0dac49e42d78cae))) (q (q (ReplayFast.packedGroup 6 0x181c2e68299072a02dc2f5800104da15642b190d115ae2f2c2ef87a284db0bec29886070b9a17ac31a86b1229a0a6405b86550bd61ac486e8fe710fa17742ef87a5100609b4305848707f218245e5460785fe17ac298863505f61b2435886950c0e2bec48a82f70ab22e2c91f8b808c0f17ac298863505f61ac434a80010e3e3e2c2ac856f16062c1c26192388b9b17ac31a86c90d6228ec7468a4885ff17ac29886350d62181c746860705fe14c417d86b114922b5c0008f4f0b9a2e9a303c5310d922b1c1ce82b7171617ac31a86b102ba48ca17fc5eb0a6218d436f85930d9208443038ac7056e2e2c17f87cb2239181e10885eb0a6218d436f85930c0e14c42f5863507421ac4840897e8c0f45cc16b45e78da61ea2298c6c317a61b0c3648b9d000217ac5f5862d05f6164c34a86e30a62295c8368657072a41cc5bb8f551d6a283c1088b1714c6054472491c68a631b0c3648b9d0d621a54336871f0e422c5c57285590c0e1b5c2b78bba88270bec2f586c30d921a542098b9d17d62d1c31683e10a622ddc5e9915f1f664792298c00120e5104e364841316522e2c3648b990bd61ac42988b510ac61954256831b1e32278c0a8815d14c62bea298c4430d921ac4844887d10ea209c82185e517020bec33586c9173217ac358869b0d2a15c442883850bce152c34890c115f60ebc51d85311729179e0aa896e8bcb157c83c441380020bec34a90730bca104c2f5863516ce2cdc32a84ad087e0f841e687f70fea1fac39e8fb70bba177c5e590d10c1215648e845e5979a104e2f5863505f60b1c3588695098a179447888f316860f842f3882f105a1ce441e87f9102621fc3e78fb708262cbc27284e30de2109c0f780d3027205c41178a7a8bcf0b5c6be8b730ab200047bd45e58bd61c642f28f410bca35f44aa45e58bd61a5486e887d107a0b5c2ac8001215108a643d881310fa1fe441e84c50c6a1b7c1f086710f9e3edc59784e509c6066c2f385e5045204e40d8878d0a7142a67bd90d121522dc42ef8fb6a15341cc59042fb8d861b245cf8bf117aa0bec5a48bdf25bd0bee2f586c9173e1b0c5f882fb16322f545f686c70d321cb486e887d10ea209c82182d716f2266c854836b17d217b42ef922d1df60dd450850a9888e43543338bbd1fbe157c8548a1097bf05544cd42fb8d862fc41aa85eb20c221d4573838713361b245cf82fb17a92e567048b948bd71b1c56d86c717be17ac1b589868bd71b243638b910d2a17ac972887520861c14000907316da0b5c5e245eb8d8e2f7c3588be1072617ac5ed52e597be1ac437952e3885e080c2fb52e18cce14c296fcfe51f5e4a7296dd2390bfe09c25efc6c30d8e2f7a45dc39511754b5e2ef8bdea5ab08a422e52259afa48943e752bf82c64afa969c66b093d4b46329902e8e0f194c2b486cf0e0d420e31d86890cfe420c83b40fd895e03f27a8c65305360d9c7a852cb82aa380221cc43925a94b1e0b18565257f05547114ff588863fd295cc3e11b494ad615986bd10cd386e25685631c354ac61888736a55f200c2434fb5873225320f1c1e31f690426124810882cb10cc01b804101b60592955cec51b2a137c75f4e719cbe39c426f8d8ca55305147c652a785860d2a90cc13901da486213fc27f20c1007600f801d21894a961b1899c844702b47dd82230691439e10e90e6a0df131c2ad906ea5430d4c1a88912906b110c41a4e8b874a3a2a3e0c3670f8143f611090fca3d715b48f541bb8b2e06ea3e7c6b90f9d4a7635a9088940b1b9c5024fb78d723eda6c9c3791b25481601e9204a52b01ac2fb4a1593a615f45374333898a0cca304c6d914290cc6416883310d2220c3048330a52715bc36d8f8b8e423e2c39244bf80e212fa93bc4ab24ed21be320886e897f01a425f4333873a0cca820c631208143061aa90c10de5498e1a983551339495e489857d125d49564fd857d152147be1a991eea48f0d4c1a7892ca48b0f3c1f851318f8e401c898854c901f067c248478d901e1e327a3c6e5041e18cc41a47c98dce1f222bec6490af93a2e4158f471d1548be2b48ba8a43f026c31f845aa43b0bd427f5219a1ea04428f5c4cf23d547be0ab9114a3d714f491a51e982ae45f28efcf4923d1435e10b828a848f435c3e6423d847a091c31451d982de33ea8e8c3f9090543562b690d4a16f086485b4805816e0c2a3e4c66f14090cce15b86e302ba20143e48332a28303e409650cb8abe181a2f5c6530bd542a644b815522811bbe31786ee8cef10fc33b90cb0905415e909812ca03b415c40d430386be0c0a398c6530e610cce92a833290b304842af8155203a42a42a34607873a0adc37284c502ba20142a6860b0c0e1e5c42c4805873a0adc0ae8804909f213c8d6d001207116f61ad820f0c6616f28d5c07f25d9463e0d7836d1b1d237e0a983a511be3f528c6c0b1052145ce41782ff888a0bfa1f4c61d04ad0f661f483d8a1df401c43b90ef227d45368418f44a2833ebc4c5512d81b20302894c6db0d5d44961da8e56a22f1c243c942db85b61aba885c20d052a450285dc4070dba199c85d50db8696431e3518728a15f0a548c7503ba08605547f248318b2a19740e58830a04f05447f25003a00635f280fc15d0aca45cc2a35011871647aa805c20522013fde8008f938ac23d127c8cf4723a5) (ReplayFast.packedGroup 6 0x2f342b28f63111a1dfc5e6818f0aca064405885cf207e2d0a0e8c195176a063c3688bcd0aca1c14528866122ea221c447900707723fb439d81cb17c506565e6881902422f34263818f0756159413781950f521e0430181d084df2f34263818f07561594058826f0a9a0ac639c888d0f4d09be1868a510cde04845e684c7031e1b442b2843d0c06110c7b18b43111212dc3238fe0831f2fb45e6818f16220c2c5da855f15c22ec4090826f072229441d782b10ae240cc2688de285632f342af8ae1024210841d7821d16e60ac435187130f6a0d2a158cbcd0abe2b8409084210e562fac1d7866d098e3f3441686470a1e0fe41fe8be30bb607241584421875e2f342639059163e12a42b8815117c62dcc22283fd0e1a1532137c30b08422b82134c26f0c0a09a2210cbb5061b04841ca8bcd0abe131c7ee912b17990c2e0c78b1117da1b6c2b782f714a20e541858b730cd641cc3d1872b15c22e645f584cf0a7a403c8f5885b023e2f8c8ac83f9061a072c32e85c90d0a211443b8b6313250c2e185818f16222fb417b8a51072a15bc36d8bcd0dc6158c05b8663100e2e6400087a321a2183c5f18ae10b2a1b540e58421153e49045f586b505ae20bc3d292da88430acc35e83110841201e17b8a51016e2f342b18445072a15bc36d900f023e20643d4430b831e2c445f682f714a20e542b786db179a13043448691098a2e6429e900f023e0c345b9856306150c3642d83f9246a2f8c57081cb0cba0c342e4430b89822fb42b78bcd098a2e6429e885b07f21b6c807811f031e2c4417b8a51072a02dc18588070f0220640ca418f95c20e2c5e6815d17da063c5f58355222a220c4408a08831f0adc1c58bcd02ba0c9c3959293176a131c2af812122621de40c74ff7863a3b527f6cbcd23d642ec86a8b991e72409c5a14fe786c6360a585c2b7073e0d4c19647b596e61b6c38a8bb515c213442b38b0b0f69282637a8a090de50ac639c887f105a1ee47f38b111fda1a1415882b3214a2a7c1a68e0d22e21bc27f6c82d0f720e441ae4fe7873a44827a5c44520de41f42434bdb817e42b489a4a098d6e2a7c3598bdb224e18f431d8a091e962d0a3d3c7a715c11cee1c7873b0f7a3fec54f8e0d1fda28227eec81917993f3617b821d122a2ed47e6815106962b8416182bb072204840968a9f063a0c446ea4fcd8ab215bc4288bb5179a2dcc26391b09f9310ac206470f8d9e15a438747358da61cd27e3c35902ae43b27e0c5630a913eae2cc85970be5326e1c58c9a9f1718bc3784f6b8c6e1acc3784f558406070279cc2c104420d2a78bc4431c910dbe86c836e9d6b08a417982ef04024402418c20d052a20c2746d0431e5e15242a386030d121c3a724c549208e3caa39ac65b0e6914ee222853a9beb1af408582d49b2f046c9369154927b0a6449e88809a870e448ee4b959c7e0ce46fb4737871e1cda42bc37514c60aec42b909f1e96340a55dc07f004d29ee870854894af498c4a6836b16352736114803500660bc2479c22900ca00d4019806320cd0b9611482ed05ca0bca2ecc5db25c61762478c20f23991fde263815d0a991ea63d4854c85f7434417d427f86d609fa3f5d0cd1f563f323d4c8330f0206523d1c56f00021c823cbc09702e91e361d586a68eef15942b48b7c8e33058c8df821904ad1b2650f839f144d1b0e30592d48d2f03848df468b9276195e36b90ca8c0f13141f084e48bd70f848e787ce8baf407428744138dc20adc3cb8f38847f0d7c0a98d430d16430a114c229179a104c11f86b10b9b17343988ad68b9b0e4c56b441384521b0c5e942fb8bda3ca2114c23f0bd61b0c36486990d2a0bec1148b9d17d61314316865308262eec367855d2072400c4458889168e1e9441386470b9a2f9c33385d714ae41b41cb89cd1bea177450785d9204207247e08b168baf1b0c2e68be70cce1a6434b8695241e283c7fc85dd0bae3f7457245cd8bd618b436186990d2e39ec9168a57241e283a209c5eb0d8608a45f5823f0d922e74382872d05f61b1c2b684130b9a2d1c86a85ed0aca3ca22e6c4c50bd61b1c36486b10d361a541f0908f0a6648d429385ed0ed63c5a209c5dd0bbe45dc5f34229847e17ac16386b10c6a104c86e88751e5e14c42e686070452210c55d460796860f843bb89928b9b173417d823f21aa181c32c865317c5181e11f85eb21ba21d4797902e8b9b08fc20985310bd6437443a8f2f25a22ed2298c6cf1ed5104e11f86c90d622e64563833b87261cc217dc23f0bd61b0c36482fb047e17ac361833b16ee15847fb823f0d86408c1c98ae4867718d480490dd16e621d4797884315810bee5ce90bf16a109b63299036847f17ac364869505f614c431a826d047e2d445b98b670002437443e8875104e410c7e48af30e3e28d41ca86571cf62dc43328df521a227742ac8d9714c508fe19d841305f619ac29885eb0d921a6434a90730ae221442e780b100022e6486e887d10ea1e948218f5f047e3f1c57d423f870a19ac81083af13c628ec1068297047d0cee17d86c90d2a41cc17fc001171509b62f585310c6a1b24358826d17323a345e6426d85fe17ac29886c90d6209b457d86351d1a2c1a136c5310c0e173405b84790bd618d436f85930d920e541368b8b0ac63d544f18a6306ea428c4b7836b06763552136c2fb0a62)) (q (ReplayFast.packedGroup 6 0x3da43b59069094a13ec290810096c723e43da8c4d0162312c23e8c4b0c3e23e43da861909461da4627869f0d5215ec2938c510e8b140c4c445a5816223e430c861f0b3211ac2d285e185ea3da42b684a48b4b06d42bd88f90b2e166c94188f90e8a187c23586190162128c2f0869f0d5223e406f876908e6149c05785130b16331c6698c55185a140c0b685a48e8b11ac06f8c511986332c5b18cb116da30a4015876908e62a7c66880af19aa04e4126824918fa32840f586750e892db62cb859b25052d8e2cb859b02da4a0c61445e188d6166423c82f50af62d622bfc57f199d11ae2cb859b086211aa0dacb6d036a02c447c86190c3e16643da84a505ea17845accb63199611f466145e191f21da42cc82f50d521a7c29385e10fba262647c898916e51f765ac87dc96e72d841b585a496b32d64281850718752d66660850b187d178609f91928b4b165c2cc8b5916b62d8431a86b30de221f441e87a10b4906d65b681b5007202c447c869f0c32187c35485970b3231b460b802b0f6a129463482f5019e11fc6338f950ed231ac29381390a062d645ad858f16e62fd40b88c5f0dfa2d8431a86b321ba21f441e85a50bbe17847f54b738b2e166c03f847322124bba07bc04301ee28025b6c57b16e52a7e35485970b361a6421a8a9f25f112ce2cb859916e22db42ef85e109652dce2bc8c72836b23e407884fb036a01c408c4b6388fe120465f4b1b8d3e1aa402180470a592aee020915a94b303bc7f94a57a2663dda1d9c0410765282e2cc859b1f91281e3a591ae91f323e46324a018b3a166c0188aba83f307e413bc277202d273603c80d10139264613d90ac91f3162c65e489d81be3e1a3f3c0d91f0d1f6601e81e90e7d1b36355869904860bbc36647a981d6282a054c07d01511e862ef81d0832b440c57381950b2e16642f688f88ddb16642ce867b83f2076a0cac1950e5918e606c925e8be330c40bc8c02876700cc2ce859b010a03c4013422786720dfa0cac227032a0ddc28983b30c32187c2cb85990bda227465d8a5917c22c645088be903a218e480a86d50ca20a6c3e58ca31092209c13d85c50cf630441fc847d0956128c5bc41958dda17c428985971402166450381950b3a071463c87a10bbe17b465645f18dda165c28981950b3a071463c87a10536324c2f881950fce32b22f8c5f11db51bb61888aa4844f089c0ca8ca90622065455286ab1952166434c899085131aac2cb859d0d32273417682ef0f1e1ea2113c2270512144c8d942898fb24a9455342278d32065435582ed0b2e1674144805d0382144c11342898d560ecc3108b6306920a243768a5685131aac31083b316c60d242cc8699032a0bb47ba861916e628ac58d85130f4e0ed41444b6396c62dce950851324c52d8e355862116c648ac5154b63832a1aac4e6869905de03c47f980850b320bb47ba86190c420a2c3d382a3192a497c588cc5d1aca31624c8c2ed05de3dd464a8b10876716642ce825d03be2d8c1d9899119112d8e2cc859d04ba077c5b18b7304ba06541dc8cab0602318461b813f01c92dce12e8b73172e0ee46308c9d2492098c6044b9784ba188435583b906952dce2cc859d04ba077c5b1c3b919112c4661a8301190d26465f48ae7039629620cad18511f21cb40ca89898b2e166c94547138e26319a47cccd9113b1f9c0e847b58b2e166c6b7471398b2170c63842e385c633622c8c5990b3a494a171cc910b86331a113c89d11f106560ca8201116e0b8c3548699044e478c27f4227844e065410088b705c62e5c38991e314a1089e2ce8597032a08040e08513230a1cb466c4195832a1f9c3da8001044e1644396918513121bf4659498986ce0dac58889e48b23154439687b4844f1ed411386fd0e59089e3da9185000225c463f8bf3032a32cc3968597131218b42cc89910ca216442898555122625644c1822708863eb2571c2e1182506560ca8ae2900f201c63847b5a30a336465e8c810b461ed25a1c0f1223122761b5889c9623144c5d04b0b823a429c2a792668f432f743d08aa0840f081c7d547a78b2e16743d345f38b2e166410485f2953f490c1f845f3886a17ca528d24f185928365fa8c5b0456315a164cc5718ba0b2462f4a099be6305a4c9c001174122260f681f118ed21161ed84fe903311147e0446b88d60fc227acc750b46322a219c4f50865201e9328c568be3165c2cc806d0be11f9e2cc87e6886710cc0da47e78f6a177c5f447b58b2e2f823d8c67519491ea607790688487165c2ce82430f4f07fc0e047a398e24a6462d47a1835e28323cac2b50d76083c0d78e9b0f620b4239dc0f7183d1c4e0008b968be301ac2f8470d8ade1c9232fc62f201119663ca87a08993183c2644647886a027a302cd0d1c3a05ac6d545cf885a10dc24f45c986e23e2a287c5030a1237ba123c35b0136091c287427186ba3e6c138450f86b643a2210c15522d90c3622181551c910c2e0e4918c85630d8c085901884df0d4c74541d195c206560c7819516e6197c4439007179a206429d4195831e2f342b28195176a3f740e88b110fce09bc5f186591ec6221c3e38b0b132509be5e690d523d62d0c6bf8b9883a3063c1d58bcd0aca0ac40ca8bb5179a063c2b281d117c643548f58b431afa2e620e8c18f0cb2063c1d58195176a15b47ee81d10cde) (ReplayFast.packedGroup 6 0x5841a5432989fa151a0b3c3e1013633fa033c8f700ce0ca4009801102cd0ca603383290666233c461806300263d3c09488d7024248c446c433391a2232c7a788e50dae0f2c47a86b5066623a21e5c28f11da23a435c86568653000446e406791ba23dc0338001163d019e10e88f7075e000403342f586f209da033c66d00c60184032806709523dcc148801322310b2635c908e854b0f847a1428f8d7e21ba13bc2170c924a3a10dcdc70b1637ba0fcc4292489078e1cc838b145507367bd90d1081d07068b78229258906ce27484f70d5d028e31b922280a30144787847d1e150146240847f1e11013e0278c310b16310a027c04f0b12013c0648f8700a2013c00383db0d521a64051858509fd028e02781cd0146454c061c5130aad028e028804f039a001c1ed86ab0b2e167434c80a30f1e0bc42a985850b16030c089cc1914a22a02061c2490705028e02781cd00620324051807d236e02fc34f86190c3e18442cc859b0b0a15ec10d849f14aa1032028c04f028a0142051d28d180e033c64f40518192065a027c1cd0192001c34f86a90c421aac2cb859d03c6013c622805118d2033c06a8c0318b6010403e81f9039e1e3c0548c590202315c62f83490226147c63580a3040a304c7cf84d9036631c40e0842f18c2319c2968329060a142455540a398be0b245888a5b06be246a028c04f0186311413b81cc809f0734027848d18d1013e0e6804f00a203242cb859d0145078e0e6804f00a203242cb859d03c60a3c63480a3819e03546018c5b039e0ecc3c7899101450a3e0e6848d03c7073462281e304ef073c2f841e383c6030e0e6801b0185078e62281cd019218843558c69019e03546018c5b03f21e2c0548c590a26317c1a481c118c20c141948ab082271aac34c82ed02263e5a0e7c0310b3a166c55d41cd839e07342c080d318d2163466741cd839e034c34f86a903c614b4295856d039a15fc63441e383c6081e2c4858718e5078e0f181cf0196034c30c861f18d230f4606857b1996127c064817d212a31320f1c1cf0196034c00383db0d5216642cd86991416104461e8c0d19921264665850702fa31341d984ff226e30920e7cbf50b162ffa0e0c07d038107362cc859b051d070613d80be836b0f2c1ff41998b2e1674641878f1f95059606d8990821b010c52c40d7884612c47ab853480bb01747d5400785ea162c0da88f91806001c21a82070be61ed447c81b51806035c00384351f5631746348c17026e07f41018c5918ae1fbc086876918d5043601e8c5b01aa305c015853308462a7c23581e281af166c2cb800709f64be2003c7b50382035c63485970b36001c069928317e9001e0038c5703f231640cc80db01ae10cc6358c7118d210940f7802d008200dc2ce859b021a2fd403e802701de30c409a9205060249e462e410d98b200f46388c69084a315c0f7802d02ca1d043c8810d18ba316463881ef0b2e13ec3b592890e2646ec618410d98e2109462b81ef18b200f401681650e821e4404881990c4208147cf842918ce073c086825d2346492c1524165886631ac09d813518ba30c41028f9f021a0fac944410d8b2e166c27d83f481af31c46348425182e09dc5fa80d3021a035c09b813918ba059463540d7800e315c0fc8c59033200f463881ef005a00dc2cb859b0e7e1d2c3ac81cd188a4bec06b91c0839b07e462c80db0082021439d8c31240a0c144c88c60821b09dc63880070c42165c30885990f46283412a89fd0f42280a06bc4d908a60fd2051cc6118ae07e462c819901d201f406b8c170d5218843558699186204041828109039a317c17983450eae1e0c1678825021a0d6c52d400798e2001c62e81f50f6a31a421285970b3a166c3b48c6b02760704366878f04861e9c27d83b317ea317c11283f50ed63114069845318ce05bc01f80a283831e8c0e8400798e21ed463485970b3a080445b927d03820b1c16f8c170ed231ac09c800704ef11cc96740078056317c11284250c4218445fa825701a605c400387d904ee316217ac2f518e511ae2cb859d044a3d5450642f591f20bd425187690d3e186430f86a90b2e15ec259876b08d512ce30c88f90d3e15ec30f86a90b2e166c2a783f1085211ae293849f198e333c6698cd708f61d1217ad25924e906d60da846b11f2128c2cc847905ea165c2f68c41199a11f466244a38f6a23e2235c1b511f21ed447c80b10c32187c23586190c3e16642f0446b8946258214fc0df24bd09fe06f814d032d06d647c81b50b4a3114259846b18d2033c01c80b10c32187c2cb859b0ed24a0c2398c6b153e305c1fa83f11cd604e46388c73005605b426c806d0852317c05784a318ce1bf4112824d049211f462b8c5b1f1e1e8c90c8b6b16ea0a7c166826504fd12ce62280390162186430f85970b362fd40148a09019605bc2198c5f18d61ed429084fb15c6398463484a318ce0fd497c8c5d08fa114c638813b096516960da80b111f2186430f85a50ed21ed429084a316e62d8c27d92890af61f745ac89888f6333643d88cce96c723e4058852116c62dcc30f87b50c32128c5b6857b11f21ed43b48bb102d62fec5fc8b9717f92ec647c87b50ed230946148c27172f11f43a24b738a421da434f86a90af6149a5b6cbf702d6308a290c7b5006e186430f86a90d56165c2cc804705ea))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21ca30dc6150c36119404092ec865f083c7a387cb065d1a4e14d8295145919e62b285468b4b19fc34485a48cef07fc176432d8d220cb2338c20f0ca60a6c88b90b48caf110c91d9088836f0d540db45d18ba23dd20dbc62f0dea22043ed81b68c1b1b8c41a4607815a02bc00d91808a1b15a4090850d0ad23d8a300c02d005e1aec2d445f38dea3ebc837410d8c8a08641ba8a63037a215c766401180220432201c01108050f9600883e4857b004415e45eb8022325a2f3c0111f79178600890308897004422542ab80220aaa2e4c0111fe517160088870804f00440134075802201d2274c6eb02c50ea6481890b09d224221d1c6c907520e8c55745bd8dd244a22d2d0870a8d0766336866503b115fe94f870286e334ec0c28dca86df0dc41b7455b8ab63d2a0c6c637031914b62ff86c28a431ad48a644138dae104a1ffc62d07fd0fae1f580068a3f1bac873435786ae1e5227ec6b70b9113de35c860689d3196c2f344dd8c6e17aa259c6b521dd127631b8eca85e303b417840b381ba02ca0dac4150369023e227808e892f1b6c386446b845243ea1f9c22907e50bb611482ec85e708a417942ef84520bba10dc03b043506de1d081b688731b942de443384523d62209c4c710b10ffe3288e7a87d7040c4b5439f8dba4b821cbc6e30ce10e260aa88ba86f71b1c6cc432987263d22192ce571cea062c69d432386d60aa218dc35f08090bd624e84970c510bc60b6927a806f00440238409206200da169c22905e10abe116816f139907060088438836705240d981c085530d941b488fa851f00a4065873284ef083414b883b0cb2246212bc06d00d617d210fc5c5108e120a0d0c6b51715063e32a8827100612b433b416786ae0c9c5c981af02ce1eac7af8aa91931059e5c986bb23522b2205ece570776390a047c21f017a023a04ac64904a2095c0d081c280cb410c7af885e80a347bc309917c806f102404a840d0b961292018c6b5213a44fa008c011115a00c40b388d0806300c401b80510ec623b40328eaf119500c60b3805100620c920b3c3ff00a1019601888f480c306146dc4051806223d40e88011115a22d41f591f8806b131c2a5403380a235746af847b1ab500c614788ed002222b444c8277006600dc2a888dd00620b4c45a810b0aa64ae44694031913200d40c7855111ba019400880610552228c14b80310aa6234a018c031006e059a156c6e30c1909de01a872b11ed00d61578035206a232a01ac277051e23b4008806100ca0ab4157803511161e6417a88d11ffa228c75888b506ee3c8217ac1d1055e09dc44787db110e1f1c1cb8389116a0b4c79088a3069a3e0213bc27711e90b4e008806100ca0dec1568e3684ef0c6c16982f504ee07440088323114e22941cf873086370b4c17a82770652104c18d8433114109de35886b50d6609dc46d431b83a2104c14b820d05ea18bc3298031006e10cc1cb90cd06d20c6c353901b10fa12ac36588c723fe38ca219c1d107521cc2209c1d105ea0ca41698653002222ac452889f0d6a1b443c643c18d6a1cc2194c01100c200c401a80650c960864156825485eb0bd4191c39711960b4c191873103a10c8e35a88dc85eb074400888a905a622ac94e88751e5e210c45242d38866074416982f50d621bba17ac1d10ca611ac27488e485a7232c43a8f2f002240d445642af802222b213bc035006e190c2df422b8ca619e2033cf2f0f55018e31f90128023004403384b311ba1ad413b88a3219a22043ed887b0f5e0da431e86e100c6019446583230da23a8c1c988d10d4e0ffc30088b507d60acc16983c110d20a4c26e822a84ef019c25988dd0d6a00c401a821703a218bc13b929d0de2234c1a6924a84ef074400888751e5e210c465406789660044018803500ce09dc47a86e711ba234c45182172496144c17a88e9069a0dec907889911a2131445a88d502ae0e3415a8561065109de47a82af082606bc2598033006a23741b082771132042c34944138b2612cc00888dd116a1ae47908377069a234410788e9098a232c3688412855f0a3c476427791ba00cc01a84f71b1d019e47a828f11da004401880351196019c451821703a209dc324825506f6194c1a682931e6222d2033c4fd07c208940308031006e01940e882af0536019c67f422b806200d401b8e7f1a0a08ac75344fd8966237227bc10b113113a60198037099e14f427f44b38866004401980370aa223a447a889909662394267853d09fe1ac4844887520863ae2259cff50947194c0e8446b9fea23a2219c54f11a510be01d909887ff0aec479406781362262008c067002223da199c3911e990c961c08f20858b362467b816b1bfd004e31786f48023018c0308197002208a4019803711e61ab400984fe82d306040bc8dc6802b34dc0be8d1c802719b447986a30aea160c390401180ca018c192833307d600544608013002205a41ff88c4802b0ccc1f5806500c60c940098011002a22bc0b483ff1165005619983eb002a004c1628063024a0194192842f06fe00cc01a8d811c520b3c71e442f87221ba401980310026004401a86c102d209146dd87ef1bee33bc6c08e3f0e3a0484357816b099e224a1ffc15d1bed0fae45a831111950f2e1aa924686670ebc019803706661a741e586ad09fd0f2e35185830e3d0cce10e80130022) (ReplayFast.packedGroup 6 0x7b471641e38746078c58c839b15cd119672083bd1c95113e7eb8fe3045510b67398e390cea39a20ecce3901aa39a20cfc299053626920a4ceb71dee19d47784089a42a19f2024c5830aea43440248149033e4b3433580892546076428a8543085a173c22780bf04f6242a22dcce719c605f467c44519c0a372c0be8e7485070374856419f8b0615d4024828323724944228819e85070224024827f8292240a0cfc0490292022428a85830aea43440ec890a811313cc024407791f23872024d11100ee160c2ba8049011211d423282830a9e067a044c0490b0615d4868827f01124b3213fc077009203848df827f0b0615d4228c45100290a0e84882730501012613f80770b02160c2ba90d10dd201248db84e125223dec96682830d3e47f48898e7708b613bc0ec40498b0615d4868889f1cee01fc02482570155116e0ec845b0bda13c4878427f84fe01da437c38106fe09341694727819e03546a2428b9b9639d40c38d3a80ef44442ba8583051601dc96690d10113160404446a1a0aa0052044c42d04f60a9c752895f011101de2c18575051601dc228c8ed21223db203bc5750b0a01dc0b1801480ef16042c288a10b0615d482c8015064a0ce42288077122d0a2e2c0828a8c1f0ce442f428b8b0a160c2ba90d105163dec34a86a30d42257421d81d908b617b45b4886f09de1544878838310bd139e87c885e8517161414585830aea43444ae81d904ae116c2f68b6909de13c42a880c521e241641c0885e851744442c1857521a216144ae843b03b217d42f681fd0aa2139c27784f1249a231c30786170e421c9c14586a3076221bc46c838308a125762c1890b8b0a39da481d2a3032d23fe06880d31d8523ee317863112ad11464c7845091f3359c0c08f2280ef160c14c8e3b054e067c11284d900ed0e9e38e834084e30e9c1384049887607642fa82030091170e2e18ec88be317c462245c98082484403e85c891ef05ac0b68d0891eb37c46e986751bd1170e74885c31d8123ce33a8f0691db09ec7b6485f90be38ea474cd011a2619d468648e59b2a36c433a8daa91c709241eb419d833a0e02455c1610bc222aa46ec0c10029236e15d822291b30e0c8028917053238bc46bc32312220d8449648d586720e02469d00502c5172635586a90b9123466e48e7302fa380a389c00112dd142e2cc8c6d18ba319c6188c590e26142c1808acc919f050c2a148cb807e00ec6e041d9887617d40378542833f3a944af854282df067c0ec416982d205bc59f8d76918f191486f48c585ce095212cc6110c420962461c71507e5230630a911a87d3183c1f448bb9b0e37f40b58cf4916b0c445604871853621c2145c66d051522ce14d8299133d22be96b8be688b710ec82d42a1a12e10ec44a41e583c207740f2408981b6116c15080bf018a007c044840d25a5228e45180d501a233d2456c02b005a00a467048a79c6238e40c48db886830d04357442d894210b44534807900e28344ff48ab810a1292454cd391b92061472a4899913234d22e4c1010b91229601d88a4912b17d42f682031129229e33584a509421134206448189023b623a8c6e90e2a0cd4357428f83d607c471440b9851e1d4405c48a5807a00e468f437186e2395a07ec13702723b9203bcd3b19f601dc07e445b8082116a451cced01a638d2450c8a101a6033c66d48a199ea032c69a489f9c0a34ec0bc8dca9133370c0c38e68912707fc10282d290e70a6c14c89a681fb33ec6c680fd1b951ef63de883290e30a644d4486f845208247be85f490d30a644d0485f90be3932433cddf1c1e05e46a9485f877a390a42cc5ab0c99215e20b8f1a908f03ac091483b827204c46e248358a12238a412c6110c3e11da0f2c825106a07cc0f28e94906b209474481e91d5120960f381f503e23a3a3f7ce9703ca3aaa286c6cf0a1919e64438155200e19e23ecd179123a0d4447d416f82da05bc66f4169a05a360a00ac7d902d200523eccd291b66061c70040fd81fa02723e5c2bb129109c60e5856707fa09c23e3c57125991eee0ae90431ebe441c79947b78536268a225c6bd13b507062258fde8297052c07381c08a8f131c2af85468f6b085c3a7c5970c8a18a216dc22905b514fe3348a04886b133c29f84fe86bb03c48974271816e198c1ae82710f76182c957427988e646fa11ec19f04f2011421a85b30e9e08f422592c08f47484c91e43a98752241a339c4c30dae451a0edc6b90d7a249a0d3c1a703b5116e06d80748873026c319820f088647140ab882f10661fe43cc888308b6246433984388f2b01140fe80748f2305c46c5478d858605823c1c4bb097201d23b5c6b90d7a2a5a3b4c5650ad625723a2ccf31c8a05c46c2474187c220bc41687f910262cbc0b884f6845f08bc2d189fe8e7727240aa88fe8e63382c70e870d8cea3892156c35b0559156e1fe855a82cf2a0c4f2816715f91c260c48db6855b083c31f82ac8e07299c1598aac8dc33e4442142e585ca08a40378201258a0bba338c56507320ac40aa8e8d0ed914761c882b30dc6131c09088670f6e464222ac3e1211a1f3a1c9c653041e0a6c1c683510e1219c48da885d08a90ca61c986d106aa0adc194851d0d9321d48a142098406082416946c78c7e3f4a361d197152a1af45c842df85be06fa360c20504020942353c59507fa)) (q (ReplayFast.packedGroup 6 0x17e64a824d028e15e402b8015236e114c354869f0a562ed444480d517c6001c01786190d561a942cc869908f2424c1ea807324ba2ec45fa4057a59e0052002cc730af21aac0028243021209241c1805f17d900164128c730af200142ab84530d5621bc06a929717c6001c017869f0b2e16642ce85ed0e5a24540ef929103ca301402b87f303ed09f66208c7083ef001c1ed8c69180631b423f827c800b31cc2bc859d03ee001434f86190e5a43e43944005904a15e42ab845317da164406a929717c6001c2cb85990bda3f2c8cd807317e646dc23c85c90a022fdc01e8005191a100460d4bf7800e00bc5fad18318d12fce2cc8825000e0f6c2cd84e1081649c25f6c6ab0d5204040e7801497d312bc5f442e18b2e16641704beb8b2e166447182e18bda1ec40e8414785c246740a344f589ea323a5f4c8250aad2f9e0038c7b0b4632ca0f4cbe703ea07a46424be7995a079c647422f800e165c65a8cd917fe08bc640424d8b2e167412682e703892f364b6898507c2254a100c00707b618442ce820109b51f6631086ab0c220bcc12987d881ab31a406a8c5a87d732bc65983eb184122265e6888903d631e25f1c007083a107c6644bdda4fa4a1a2e4c6a5246e17225edc4df02212f364448c928187030c3034b5996b215ac6074bb598d604d46184bb1807a00ec61941f7849a07da253c007187a32fc66484a718490d6e62f8c4502da305a198c35b06612e5e68a817119b5017e449919b05a5017602f805c9727325482744a78fda47b425349fd83ea079c0f68e788fdf27f43f74a1b8722286a454c16b1ae921668de8e2e88e311c442c45238a461aba182c305085d215e71886751ca901860308675115110ae726842b1b1910d6212842310ad0bf621a8e4c85570aac17e4b0582aa054c58240959eca025255dca8f17162aec4fb4b73805600bc6d243059daa0c1474b4435a3b23812218c48d115d10ae0b68e0487db133c21584310a4e1a5421a42fd87da1b1427f426782660bf2130c2611d7a3a441338d4496df106420f8f0c88c7118c1e84b6d88ae035a585c5290a561b74205424f8dd63742120c241049e18a2438c87103a1280e5858a8085fb0bf421748b5916a29e241dc83b140604d46b8440189be10023a1c7431cce107c72c47438846107472d427d8962108c3a140e181c209f47d34743883a109478840398e8600fc01c8d628e871d0c8c1880b01fe4b0c23f8d6296d7108c2588f5711652da62a9872c936f0c8c4db48c18a26230236ac3630da92d8e267921d10b52cfe211804c9167108c29c426b916609aa460c2190c920fa4460862896233674707816b1a0d2c2e1888ac694d70c4456746d586a60dac53543078daa19741834387870e0c447b84ae393ce026c5964acd9f66018a55ec2b322762dba2f9c5f313f51536263854c95772f147b38b3695631ebc30f8abc95571a4c4ea49eb852a27aa554c36306ce26d2424c001171917ce04d8b38860f072c1c782b306220c1a243c36b0be50c2e1fe88031092121c185873494571b445654991a2c246544eb491980022caa435caa50d6e2fc22a1c4430a851e4e06991828663083c48c879320863d7c43542ad88860ab41ad83308d0349b48df88ae88730d6c21c43318d020cc2028c15700a122be6c68a2b1c991a3e944904e8d1b22bc5f54051870e0142343c36b13210cc634686870d1e0cc42a54a9f90ee485a32cc38f0cb1296e0ab832d23911cde188873694b31ce443f91948dcb3bd46f085071df119663e086592215019e42180670c3d063e318818e86631b941984a2d898e47a2515c17119f528966c08cef02d637da506ce4b0f2233e205cc0390171282e7d48fd08a2b145475e484791ca211c4744a099bf205f46de49cd939a394a502c5070a0637024edc9db1bf606246d94a03907636224fec1e703e23a42422c22920ad209634c86a9108a001a257c00707b62092146c28d17b50bc617889fd02f63492157c2af1d8d0bc60bf89fc855f34446d78ef91dce0bc425782ae93fb355c70981791bc5045e09a8139027635ca059c0b3003e045a4edc17d030636fa381ce051a7605fc72b42b7856e1c0a4e7c3f707ea01cc95649cd9c0205ec6e346cf8d9e24d63688934934f01b494a454d8ca646b42a6484f8ca6213a232c4651c71269639c854c9347388c688816b1b5d00666c58cf902d6380200bc019002e010402181610be1268602080470941267e2f084a493233ee48a543ad871a0eb215bc2b7056a297a1d6c3ad1449263e7d282d2931318bc829496b8db61c92139c27304fa18a24aec1811a6509866d4826104ca3502485c1890316349a481cda31a1605ac70a48f391e623e647c817b02fe349a47ccd2b030a36da479cd591bca05e470a41a385b6068a46cc5e120d5211e0b587309063111c969480598de311c0c18c628cb74b3c44f4147828e2c2a311c56310090e4e31883928c3f0d8c864461b826248022e7c571139d1126098884687b3188c30d42df88920f620fbc20105bd05be0fb816e847f0e9411f421f8cb6087a144c0430511150e1c7883080c338c40308d2c8a2b23cc780415b82b6058a278c38b1f690b2626282c888eb36bc23a8ee6817b02f471d44e18c3e1864252415b8dd6056a23ac2cd1d0d0e8e79191e71d8d0e6e7828ee707763b1a147c28f1c4e) (ReplayFast.packedGroup 6 0x163c089c55900bb255402e899a8153155c08980a917a50a7609084d11b8d02a60aa8113168e0e1c14e830917761b6c8078c951b4e08a4551836315ca2a8c1c8831101520c7471e8b95162d0c260aa855f0a8e39747348e011066115c3ba8cf902ea1a5c8df834d230e119214ecb470af215c45bb81df895a39b2089c1df0226136447388eb06d6004c3a1887511023d7c3ed928514922b5c18d839124522c1c1e28317062a0ebc14e8f5d1ca1044e396858f0ab2044c5ea42e382aa151c40c854908862c72144c55902aa151c40c854908862c8c2b68b3283bf077c2bc872d02aa0a2426786db201e047c64a8da70d6208a436282e302c61b541bf8df885c71bbc44087db05ee0b8c59d8a2e85c7055437788752086206444087db10f61ee443e88270cae0b8c56088b524510b8e2b99235070a0b8c1848adb143e382456e43098d221a24188830885c72a5454d8e09142d0a260aa862f07aa0a24171855f16060d7c1f5c0650d910f560aa8b31076743fc7d7854685c7055431782890abe0dac87f887f11021dcc3ed8acf1e5605d491489ed012203541ba884c83bf163c2ac81df0ae215bc317815505122c842438b3083bf0554171835b0ada077c736438797e22d1c2b284430a920dce39c888d22962b921adc56513110b8e0aa82e30aca157c5de42e393122ef45a4908505c621aa179d25102010bc60aa90b910310bb627e8a7285c7110c2a48f190e7221fc009837314221d8c5f042e195c2159434342a194be072c545428986d6448c009427d84fa25ec2af898284fb15942b4897284b31594917424d8cb6413a125c72d0b1d044e1b58112828f051c50642439caa37240c48e72845f00041ca8a1a84473f5c3878934840f215c727420185660c443d641f781ee0062089c01310ea3cbc08940e1800a03820f4c42b11c6413a0efcb49095a2de20e7c9db139906660008b9c832b2c642028ae6828f062c5cb8d30828305040a38183031634a20a3c1411c0205fc69b41419ca625746fd40e187ae092c07040efa09e395c96780ee8203413c9678100827b1c143894113873209b2084c00112e103de96780f70029040644f80f7825647d409640ef870a1c0a06aca6b1511030e2ae854c81530d3c1c340a782a20bc203ec9a111b101ce21b83ec80bf020c231405d9fb2420c82640578dae1472027c6d30bad011e35f82a0808b18dc3a040178ace19ca008c6b908a9001e4aa83e1130d00160038585000e00142c58b1b00ba011c02280430b32334c62182e3106a331a003c017000b081c00285830b0a31ca002c0050a26001c2c58ee305c1001e00285130aa2001c1ed86ab0b2e18442cc859d002231cc37e85ed009e017c8e1926d1a0601bc26d82ec809f16642cb85ed24fd00e644990648023154c2898551000e0f6c35586110b3a030c7dd83d7015e01b40358fab09b6004437e822306b61f641f540118a260f5c1704005800a162c008814501ca0b82008cbe90022015c00240118072001406f858b002246ac2ea854f000e0f6c3558f8705de0b843668112802300142bd858b053e004201cc00501be162c2bd804f234a00e202bc13f1ef1013e06f858b028a2fac2a78a5704920b8201cc01102120b82008c6a90d3e14ac30c8721032a1aac2cc859b0202073c27084110fba2d64412800707b629445a54005800a004464a8be8800b015c2bc859b0b321aa434f852b00720014008807d014e0ecc27084110fba2ed40278be30d5631ac92c80a90f4e035462e82ed0dda27f493684d900e503563d386ab0d3208148d040a9a50e001c1ed859724fa201a053c6210d560d248cc8c5e80fb1aa434f852b0c42165c30885990b3a166c12c85ed24fa39bc02f83b309c21044285405f8b32165c2f68ff080af004425780050aae1364412805705c21e9c92c822e80af188430885990b3a096493e8e6f17622ed40278be3000e00bc635925903d23d7201ccbe90023001401c85d518e615e402b9289002204f4292854f00fa017c7cb828880bf004403e84e1250e03bc34f86a90c4218442cc859b24fa094c057806d0816149c0a0405798e615e401c85d5000a1a7c35486210d561a942cb86110b32167434c852b00be029c2f6878f24f20bb473780570a9e047403883d50a15029e00280390baa017c310861117ba094a02fc78b0be100e600286210d56165c2cc859d007203dc1ad834900be17b43c782f325363064493891d07962f9a02fc0f706b64a1c90d827c8073001435585970b32167401c85ed0f1e0bcc0a34039800a4a1c002805f01aa077c94b86ab00fe02a417982010af22804412872d0aae114c053803911a642b201cc2c70d521a7c29580e9009e2f8c003802f0b3216742cd84e10822498425392530332307439f80390eb22f6a054c621116e02a20efd185250d035635585970b3a03543c782f324b2051e0a38c1924d5051e10286ab0b2e16743c7869923410356412800707b6165c2cc85ed0f6229445cc40a9a33a218a02fc6a90d5604040e785f0800b017c64a800480e7001c01783db009a00f427a925a800b31cc2bc86a90d3e14ac02f80050b2e16642cd807307663e242708411015217b4376850a815301cc34f86190c4218443968729044e231446a407398da31140be8c3080bf2fa4002cc730af200142ea805f11c602a42a792890029))) (q (q (ReplayFast.packedGroup 6 0x2e0c4c59001205d03de17080a982aa0d6a048c1550765017e0aa898b0a8e2e12026c39d060500e6317865302aa3ec201ac557000a017c3748039015213ac27c80350ade1b6c8079213009a266407c897f129201861aa83ea809b001436d82f707e6245c18e812512be01344ca9075053238b2026c6db036e074201ac0a909f213ac02f8039009a04042bc83db02c6015c4ab898112f2252c74989950886157c01a88fb1c360e2c709882f1066258c3fc888308ba0ae404880611259015e4bb897f0abe25548428685208a2522026c0a909f213ac02f8039022615e4026875f00ae1994093404d800a1ba4335812908520f3c20681f90db21d947be81bb122a0e14088875105820b0c8a0833f122e03dc2f085eb01621d3c2d582a71452072402689ab03f50136153804d064621f443d87a50f7209a40a3893912ea40a44944147833e05242af8872825319ac0938057933203e40e8805712ed049e36c8f7d0c12176c48a913880af00144bf8955131a015c2ca86511186082a089c05f007204062c7810102b1015e4bf898d127624ac2ca86b700ad04062c7810103be2552080c57112c103e6317863b12a5017602e897e80bf00e402f824a81df15944bf405f9332156402f80ef0ada1152077c983133a044c4cb405f93361b3c0e8805f110e4132041c6d11275017e8038436809b0aa44c8403d8c9e02f201cc557015213e427584fb09b203bc01c856f0db6163c8078101000a044438b85bd01f2216c0fc83cf0db614043748125109601bc034812f01060ec4093803d015e017c3da403d800a22ec1628169144a108c1c0837f03461ed417488ad07a6418c67588a1007a079c0264127800a0ec438b85bd0dd248d409381a7259e02bc07090d681070b0419a802702d2020c7e780ae8223090c0b141018eca15cc5b140f78cd6267a01cc03902c603bc080858f015213e427584fb09b2044407b8141039e04b4095801b00d2030207bc0050ebe058c37487150d5e00148a088cb107607dc07b801511760b140b488ed06fe228c16d82d9051e22b45028b3e8223058c27c84eb09f60442093c16900c20dfa088c0f702d20e041bf80610eca21440e78f690d4604ac969820900e20ba49604061800a1ba438a83b10d5e023c1f282bd079e4b4a01cc0ef0202163c05484f909d613ec09380a901de136427d84eb09f204042c78129007213ac27c82430eca3da426884fb022201849678fbb04f20d7c8c3907509250186002824300c224540ad90a3028d01863b286a30e220182088cbcf16ea2edc5f2856307fa398a030c0611ca639a408884ad168d04461c88ac28073163c12187651ed2134426c84790cd62144250831b0d4603a43b2811103b200e45e7855f176d076618e90751c7e06246dd403986be082401c820682231d947b48111063a41d472041298252049e81981d90482050409381ce848300143a880f702d1076600286e90cd6076438a87510d5e3ab40b482c3259e267a0ecc66b0eca436c7b4862725a504a60ec800504861ba4094891502b6014c851816100fe051a094c0051ffe122c37486a30e22093c094824121c5093e38886a30eca3ffc245875f05260744030c4d1049e226403085630ace12b4596424f8c9e425412b820680c300147ff848b1132051c1278061063a22d4249406186be082432680610b6a263a149c0051ca628341a6824f0c561bd443a904305c60e447318abf15aa0ff45654243800a1ba438a834083b3001437484790cd60c6c07482c300a63df438a8f6925a6128430a843d0c4e0d149678f7d1ed213440a881d904860e0c0e8834d09a2373c00988810fb60a4c12a8491040d0a4e1a68293079234fc2af80d484870d7c104803903a2081e12182070312129c45341d987b6044418e8e411a7e121c2a4873910fe0bb40e841119b1639a441d82c706be082408884350eba1fc401c81d9085a12d2080c0a906e2058c2bc84fb02010dc605480ef0ae215e427c84eb09f6056408083a709a212a41b8864f212a095c73b42ad82ae0ab21afc2bb14c604341ba82ef1ffe467c1f8420984123cfa0a3c1470e890a2608d811d00460fba077c0ef070d096612c83ec81df02a41af80ef049509365e8855f177103be2bc80ef02c612ba077c0050af20dac37581591c9a155c27584f9051209340778101066a148a144c36b002621d48218e4d02a245ac1cc839105122b621afc4db015108fe1af823f0cfe1a1446f44db89f6155a1f7c07107dd12be1da80ee894f19d46e14487888618ec2a4882f0e721fe443f8b2f0f224652027c691009d0e9e00286e9074d1196869896082533eec094432992920ca449d44639fb2452c49d431792aa25fc18b897688ab25544bf900d12c110de4aa897f20f225da1c3cbd302aa0e1a208c819221a0e22094d2cf015a02bc00a801b00d204a2200c36b06ce27ba1f6cbbf0abe2f5a1eac56522c50e3e2b48b568637373c455431589a20dc20dbc0051276245c1c781b712920fcc958892a8417110c15d8e0d121e1c8c43e88750c1a410c10590cf00690c265e0876313e502a60e88557015226644bf830912aa0c5418b89770db6403c64a8da70d6208a4377892b10ea22041b287db00ca252417b9285122d0c5e2af9079210a1ce435b86b310fe24ac4c387230ec6243a18ac5790ae2077c4b043098e5a) (ReplayFast.packedGroup 6 0x387a039c05d0032005c2bb858720b2245c04390d108a2325409681250db601cc0a0c54f08ce25bc4bf89610ac63c52039c4bf00e6155a092c587025601c4037895f081e17d40ee8124825b434482c891708a212e483d812b025a01bc4af80230bea0774206812583a2263414c85c2810f058c00b85870aee006482c81a309a2412c855849712be183a02ec05d0032005c2c38577024a021c09285870aee155c25f814902823d3c0fb4141a0fe0ec40a04149a1a2416483f815a824b161c2bb90d11ffe058c0a4905904b201c4205828b09a21b6c24b90f90249056e00a8c9500e604ac34a8b62810f153c25e845f08da11bc0ad907f0182021c140415b8d1e0052092d0d109aa3efc855895f10bd01ce64a812b024a01cc40e405d8032005c2c38577259a41ec25b815b17a641ec5728bbb0242157c14e805c82b7056c13c83af04e509e60e881911491056e0ad827382c607da0add05903a2056c0c88a4082b705540ad85468497157c7114019849600645e94269a15a0a2a0cacf5f0329095e2b5838e8497092c00c897e8497095c00c81d115ae092c42142598292412c145425780322f52127c0ef21ca22ba125c88710ee04a20fbc2f308a1068e141828a81df39d40778dca8293037484a40ef8312395a02ec1f724a2371a00cc0191332006400b805d0a9e12dc0d180ef029215844b040ef92da197c4ad405d8032266c077846300ba254a0d1c97112ca068c4cb424387162a62120c3b51c25001600290a0847b0014139422f800a1efa0e0c0050381088600287a28417001411e4209800a0b92103c00507b1077e00282f483b3001428f41d7800a16f20d9c0050365074e002902081e70014079408b800a022a0e4c0051e6d06ee00283f2810300140404053800a014a0dbc0050935069e0029212834300149084199800a47f20a3c00510d904f6002886480bf0014314404d800a1aba00cc019002e15dc2c385651ce900665f880f7002e00642a7858708ce0dac0a3887f0ee62e7c80c81031ce100d60aa88188033005c00c85770b0e058c1da8141259e2e4c0e7401981ee005c2c3836b02aa3934881916a802f005c4bf8017133200d42a78017003204f401a854f002e00640d081990b1e15642b7804d0d6a017a0d0c019002e00d42a781990e0a153c38981a0834718bc2b185208343153c2c7855903422584290862f02b106862c7856f12b6259c837882d0e721ee443f90dd0e4624cc4b489052052043449041998ae204f42c7405f92ee1a2c4a4404d92b6259c4a1838b088a131c1aa815d105217fc37b4019802e266401a80170032013402f824a8293020c79e405f8ab214c44298977110e15b4232404d8a9e25ba00cc99b002f00d42a7805f0032052400c8bd3006a017c00c80170b1e058c2b7854f03322b5c5d3804d160d06667238af6802f00645e9801900be00d400b854f02931c1417f4017806a017c00c858f0ade15c42ac854f02922d9c56b8199075e1c7c2a284a90d960d345d38005043a0ebc33686b50dbe130c00b881b102e21dc44b86f120c218ac2fc85fb0bfa3cdc95a830b08c20c245454017802e2f2a0ccc58f0ae22d9c2a7856f02921ba40ac81a3033204840d086d9032200146a18dcb108a284a0d1c191147906860c88a448333005c54f881683230dac49e921682932df45a68ac502420e440a48a39075e3d6c58f414987221b5c090836b10f21df43bd87790f4a1ee443b90af232241844ef8a7d021a2e1a0a3c6f30026449a00cc05f006a00642a781550e0a05240cc858f252615642b88bbb028e20cc3c0833315c905262a787050332153c0aa858f0ab215c42b7814716ee20bc41984450f02052433683af095208742ac81590caa2eec199830b15bd05262ac815502920e245218333144105262ac8b610666074a00cc05f006a0064382854f02924a4c1b58129000221d40328afa829300640b181550a9e06840c8814883430554382858f06d604a40008e0110ea157c0328af480331c142a780190ade0bdc2c7800106d604a4117887f11021dcc3ed901907860f14081830f140611ac1ba81d1250a1eda00cc1550a9e00640c8c81902b71ce443f8129a42e074200cc1490b1e00642af870500022e0200cc1490e0a04a400c80011695006600281550cd6173c8108019080227a437a88752086262c5c04129800a05240aa854702521ce433585cf10fe408486e80190e4627fa00cc0050dd2484422388310cd6190c28f849b10da11dc110806b00d23da40eb86d90eca4aec1a185af258a00620a4c5590ae22d7c094c1550a8e20cc3c083331581049e0aa841081f30ff4311405f824e2f4c09380f900be00d42a7856502aa04a41b981479032262c5a9412781f200d42a78b690b1e03dc09341298ada092a093c1a10b9a056207cc05f006a153c07c8bd71742264c2c7856d16f6055416b88330eea1e041588aa7231200141148bd70ada2dec0aa85590dd60aec28d8ae90722064405890bc81f31cb401a858f01f22f52088c3c71c0903e62a781d10ab204043778875208605544c58b9e80bf00d4396854f0b1e017c0888bd3022203e40e841118ab2049c0d0811103a1049e0aa836b0732044e2d2879e80bf15642a78bf117aa074431790ff10ea410c02f41118dde21d47978707174d040635a8b9e81f3194c12c8155109e)) (q (ReplayFast.packedGroup 6 0x7de0fb8ac5015224ca0fbc6b50dde114443a81511e5e0d6c0fb4233a59e093a118c65306761a0c2864201932e25d44b6853112f907fe2af856716c907de3838aca83bf15942b48ba483ab13c489241c980a605820e2c28704ae1594143407d89ae075403e41a38abe158c5a541778d1229ea0adc5651afa1ce4446826c82b321cc118414983a2243c49d8eb31255046e34988691555006614c87b680030064000811b022304444bf81630e56391c58381118aa605644aa81590aa615440888949202235fc2f488330f020574395929302b615f448d81491245056e0ae88fd120e05262af83328223250c1c5815d0e564a4c4b381490abe15f4088415982aa058c3958e048237006408d80008293253c490893312ce131c2af90290f7a41da08dc11b02831cac2a98545163e41643808fff0ae2122c0e4411b8aa61544395812d0182046c0a0892b122e0a9c18e9269052a38b20a0c72b025a243a08dc5510aa61cac09680c1023605240ad82370282056459a8ab905360e4430f83110f5e1f5c1df4159821604b406082371ece45743b8876f0f321ebc3e0861f143a2b4c0ac8b1e828308dc3738a8d14de297c14d809b07220504380916b02a22c7c1538a1319da09dc11786650541056e4d889bf072208020a4cb8913be2c9453e829b013608dc0a48151163e0a9c5628ced062202bc8ce8e2c8293026c31881750f361dc410687f914723fbc82c85711699046e2a8872b0aa604b406081550292056c08d8a7305621dbc3b687af2086187c16b8547156a41ec55b415b8e5604b4060815b135e0ac43b787af0c3e26ea0adc1550e5604b40608fe510661dd415889b482b3190435f8056829305542a8872b0aa604b44f18b290237110c04d863f1e2e3cac2ac877124ee163a088c94f120a110c88f90ea821317a448940579ffe373c862402182aa3f9441987751e56068a000c0190042058c000805709e204242bc897f09e215944a4815d0481042600c85510aa6058c4bf810912da254c4a390110bd224a42be890c821315941368887200e04240ae884f1c46262c29d89670ada256a084c9411afa250a02bc00102c6015c2bc86fd02122c1c1a98bac82131594965405780020e6489240018aa61544000894d12b2260c4b88109202217a492b400182c6154c2a880570dfa2124000815515fa0d4c6fc405782c6015c0888aee80af015c5c68b0906a60f1c1c5824724aa038e15a810b1109015e0b1815500ae15f407184c51fca20cc3ba82b114da03ce0288a6481c7090c57e405780ae13147f288330eea3cac4e8806380a2271202bcafd13ca0e2c12340218032154c2a8802100ae04244aa806312fd015e01080190aa6154409680c100ae038c4a98901123e3acc49840e38aa2154c09680c100c625f448489251d6624da031c3990aca07441368887200e35f44b740579336008600c85530aa200840318919166e15940ad8603205e221c803805680c7154c2a886e7025a030407186ff00c6046c59a8b2514de274c0858f511b1a1b2c079406380c62ce2071c5510aa6038c096c37903ed046e0ff855101c703045548e4c81830ddc756814880c72cac031837714ea0ac4558876e80c72d145958ead1eca07dc59e89d902920a6c53a81c501c63d4a010c0190aa6154403180210df215e437d85870dfa05dc060811b0432365c5c58a8f02163f9a08dc2bb14c604342e28fff03520fd47068385021a2e2c5e283e10f9e397441c85690ad63cbc5d38b672056046c2038bca81833ab409680c1157504b646d8f2d13ed046e10c86e709423e840d08b0d0692059446040e3a4da365c303811d257a2162060d05f218a0a2400f8fff015a05a2010c063003208cc2a8855304960de437f83770e021b9c0608a8d171227d409681590216026c010858e81830e6472b90f9066e2e2c0719289023a046c228889f00d2006c0ef80c081c736340f4810b1c760a6c4d840218aa6154407182590042046c66f4259a0be0a2466f424b9d5a07dc0a48e4d046f0d8c1b389b0846705dc03141ff82aa0e648b541f79d5a192410c81931d9a15fc03581ff0e3105de221815b8aca05542a48739111a1594968917e82933d940ad4063803215440318001173d018e2a9855100c62e345e88149044a192410c81930afa0de476692551b2e3d944e783631ec1052631885f313f60d9c14d814106ee2a440858f6702ee2f1c3b887f90f3208dc11981a90a5a0f6c464414199e20f5c71740638aa615440a4858f01c60504255844302aa3f9441788330ff21dd4031837706f2092a031c1551fca20cc3ba882f08863ab47b282b103ee05547f288330eea3d94158882f0ff2110c17e84330346018c54b41418aa6038c2a88155028233ec702856301362d544f284bb0afa0de4340424ba43e068e15889b88293154c2a885590282068c1bb83790291068e7568f651afa20cc3ba882f08860ac40d181f78c9208642be8239152d068e7b2814902b710cc88741418282192410c81930afa0de476686811b9e01ac2bf41499afa20cc3ba82b102aa3c5c4dc4141861a2792096cb89164e2f0a071c48d0326038a043c431085501ce4fb857d151d015e5948f41166d0066039808700ba005c00c85870aee114402b8c95252604ac0a084be80af12dc83d897700ae26044a58e930495049670c8db50a12) (ReplayFast.packedGroup 6 0x194c14d89050aca0e6419b815502ed02264f1831b062e0ddc2b284430536194c31685930dc6022451d820d063e4592044c2bb088618b42cf821d1f060d241c28f3b02a2113c04480c30bba49bc2568b8122ee2d4218bc31715010d7e1af8371151a29c44d98a93098a110c0aa8acd22f90dc6085837113fe2f0c2b2836d1b3d0dc6085918f13ea15946d7435f93c229fc5c78cfd06da06bc741402f8aca00ba196c32d17b20002092c55f02490d0e179834286b745441a2cf271be2141c794434386862c1c2f288330f022c1c2af8aaf1292055419943439e9e2c0a1a0ce230af6381219fc1550a8d0cee14d8280866f19e4817432d8aa245ba14cc6b92116138a119c29904650c9e4c5854908862ca2051c5df01450c8e503882080330064140432182a6366c1c583208637154c59443179d662b1a186c2f30af90c2e39580c08613056414043039c1a3fda17fc327074a054c0b18e1485f3266435a81d1067624ea03ac56d00e90bde29e896e80eb101c03a41478c3a185c06e814685eb0ddc7b282f38b16160c000404d8532002a020c041009904a60208128802f010400b41b5808206d202ec04100b900e6020803880030104000414b8082052a155c0410555070602081c085db0104985405980824aca021c0410bcd009e013804185da15e402c80410086415444f42ed80b2010402186a0836706cc17740898ca60222172cf250a1e3c7a171cdeb02f235a20f0cea1026704cc0f0405b9e0211f477f405980b601640cb42e1972611420fec72b21a101d68bb843b204a07f436e866705f247ac849854122ae1e0c03a849f0942191c30a80bb073e106c34d85be85b70a9c4d6800a85b30c4402242c58e46266215ec29512190aa64f58a3e85430a6448b404d84520af4026429d8b8e20dc1ff428fa2f61032030c3cb00c21b544a540618daa0d941aa891c808b0644534892b02a6018454a826d15462a3c2a88553150229cc7f280451066220c2028a6080c309b4551903d032229a4495815304da2a8c0308f65069a2a3c2a88a811fca20cc441828e84db09b4547428f832229a48e98a6084db06445348355053a2a940ae828f04da21d47b7918a851f01842b1855f14f241ec54441d594b217920c8c1d5142e24ac0468aa3032207420eac08d1256018445c81d5154a017482c41d595460dac54785651f720a3a046c92b00c23cd4552812d136a02340a08a16811b2a3c0aa8551150201841ca820d052a023453c92271536298432e8659207904a62bd81d480c32a3c030892b0aca05542978887200e3ae481f8aa314e615544c58a8080c32a943958aa3154a01845348a8f03a224ac0948155032221d450b904305ee151c544429d81ee24aa030c29d00c22a8c3958aa51d162a3a14ec35312550186547806103a10a262228288852721fc8c5428f8aca14ba144c35502ba09b41c5887510c23e2c3e6868313490a1e22b879285070e641c58aee829317bc07281e8811f05244cd40818102023a140c2a70015069e0d38519222109361c6824c84f30ef400541f9884647da0f0c1e7060210ba06bc7691306158c4b2402f950a15a4548400b80163b142c28e3a8017002c6e980430a66000409f904b0016374c0218533000215ec7058ec70016374c09f818124123512005ce3b0016382c2bd817d1d8d002e140800b2492036492f8d95194e0684680811f0af616140b18ec70a52416413e817103123aec19c8ebc8017492406c925f1b2a04c42c48ca70342340447f814f0cde0a1c06b800b1d7e3b0c01d8499092a3b1c017854f03f215443da858502c63b140ec8507167e11c42da8ec903de39f206bc4d9005f002c75f85890af616147638ec5051e3b1c3c48d951d86329c06c81a12492053c680866f08f223fc017845314aa027a017c50702622daa005c3db0526002c2c292aa80170a4c6ca81310b123b0c1448ca704f2002c0d08d0111fe15ec2c28ec701ae3b12005c5891d860a4c6ca813104f20a2420e802f00761c9c2589183101620240f0875b0fca186c1f383e3058e06b40058e7d23e60a0c680427988f2053c6a2847f04f10a0e1418f78852709e45a1828f830e3512144c45308ae46ac6804287994e00a40d08d00850704fc6e982819a8a061c13cc57b1d8d035e28380d6846308c46a78edf08fa3b72118c2311a9611ec6a6423188fe120207fc2311bb100ce0198d1909be03fa13bcd410602349a139cb7f20f62d3a0d3c1a71f8906d683d8049000104b62a9812c8097105c22b804b036901762bd857500b908d631e909b0f3a08d2136cf5f02ba0e2c19687ba84d33ecc0c64259869e0e3418891de84af0a6c4eb424f8d6e0d9437983ab11021f6c1fd424d86a23e02125c3950fd5018631780608487008c1bd424185360e641e2423786d2433414d8fe8846729343d08a4e846314242838edc84030f1c4a68155161107562ba80008073000401c80918092074201cc001046215d4299911108a20a2c8dc84e90342093c0ea820100720242118c0010aea153c27784f304624444119905908a20a2c0fb848f2146461c27392cc84670c5c2288233051508c600085752222058c22841f784d211420efc1df049900e601c81f712f62eac1b58391084107de0908dca80730cec11886b50071024631781f7127e2b440488ad880731ddc4b3803916f9)))) (q (q (q (ReplayFast.packedGroup 6 0x3d2065c02d1bc2393407892071dea04d43c484fb1dda13642bd8b430a9e3be43728d5523563424065847f16d903d60be8ef8805b00b4726403f834222ba016cc95005a368409f819701be23dc07a402d820a3be40af8e11196e00b468481a103023552016c58522a2140477a85891de6108c6d0815f1c2203b42d68f6109b204e401580d302ce4b6422992dd1dde00fc035802d016202d474287e11df5059e3a685851dea1624779842322a214046d08139020f208c29c41058af6393207ac15f1c2101ae8cd806b1f0d02c676881ed1d0a3b4465b81e703e207d474c8ebb1df6082c01180b0805b368401681a91da2414407a81ed0476224487a40b1901e475410582bf022a0bba051c419083e3bbc1e78eec804b080c2d9802523a9017e1e7844108d21f442e981a50912017a050c229034d025e76981871a91001635182dd0009023e3a980a080672584019808f1332266c806897e811f00cc4cc80970ab225840478105122e15bc4bb80b10ffe401c05140b18cda156421f865509060ff44c686d901610416082856f12ed041636f8559087e19543188105131a1a9c1fe848310021cf47e1885d0e6a097c33e41058ab21b6433280b1831e20bc051d07912fd013e13881210ace0ff40274097806626640478961012e028c2e084d9016225dc36d82f7099e14ac64a897f16c6158c36282f3182a0bea058c5c1087e19542b386d307fa087c24185dd182a24ec400873d072204843dc885d23221b1c13682e9121d028e4c682f321a1025e019899912c225bc94e88752086457c4bf4033813200cc4b0843f011e18c4395897f1eca15444c3896f0d720f8405183cd131a025c3fa4099806625840478098813b005c487409993361544179897f12de3d947c98269130d025e82191f103f900ce4b0808f0dfa04a4010897f0066266c2b08f22806715444b7897f025210fc32a863103fa158c7a2882f0ff2200c1e6818d090a120c1ed898701620fe4464804700660b9c1964093802e2412010c5810041023e2568960802f005c3298399011e1f4c7978222811f0e6432980170d9e3f54126894912ee15a4446877f044a09041b081910576023c12e82f30675023e1a68917043a0d2449d81510665005e00b80970bba023c4b091771319023e049888f0fb6221c43b8097044a1c142e0824d1292305404782f50589005e14d865321a6222c41387fd208212ac4aa855305360894382872d05f2002c17b8ee3002d025e319829b045621747978093908624ea03dc66b03a500862c4800080233ab40e1400f954a2e7c007801117e2266c1c391da80232fbc4cb86350711003e2a980111652003c57e81b103362b2415980c3174218dc221836506223dac43e887b11021fe43d787db101a11649018b9a802300841f084c5001e066c008894d089608048e58810802300841f08443098a00440cd86bb0432025c417882d0e7220f4409887f0f9e01ec27282cf1ed6024c4ce409780422f7c7f2409386f2192411c4021836217740cd895902aa024c16b854716462ccc8bb8020812720cc3ba82b080432d042ef8b44801f06c40cd80210b460264408800f1656256403dc4c50895003e04c88110fea06c401085a3033606b40d585a1005a0ad400882250d76167c221800f098a2cbc22584f7062e138c22c80d3059e109c44d873f0e9646bc04e807b0a6d003e22188e112e2055c597809708b2024c2128c9b0f9a1ce48f48a2d207e206426584cd170a003c1b987f324de12d204cc099020a066a04cc19b0132410c8e2899a81333d7c8218b2b12b23f1c30585ba8043008430580992086041c59585bb12b1041e04c80210c1617fc0cd82b50022089435d81052086164c37184c507c212743e784dd244a47143a38299107e14143fd881508b20c5c0698323116504167af904312e20d647cc8a5a8133008410982150bfe066c15a81b10d7620e43b687ab013216a430087cf07be0f744b888e102ae0d6416a82d1020e04140fa872f0f2e1cca010c19b0362008426284c716522e14221897102ae3f1c3e68739207e0dcc47740218042066c41c80990f9e25c48f486131f8d02663d582b5165625641ac8df48043066c7af8fc712b2066c7af8fc7208635fc4b840119692167c1b781670362066c0108f670132226c008409983e607d41ab894c80230a9441f88150d760c5c26281af0022137404c8029244a157c05a402186de167c0b3802112250dbe0cd86bb06de25c44ac8913035e0a9442087b306c23b3a1b7c19b169200844f280c301362e840aa836e871342cc1c3c87f0ee60ac21bdc55f0fed07be2b681ee86e715642b1815d16aa152c26081ef80ea48d20d8cb9f1692066c7db883f102a0f84262844b1335066e53a8a8303363edc41c90430361066e53a8a83033620bc0d8cfe502aa24ba0cdc59f15061dac31b83e1088622f445f883d0ff21f3c22c8b2f03de034c21281b100f614b40cd87850f0e1cfc3a68317013a40ec40841b183622a0a18bc4c507c213dc09c84e283630e5c550419b833614b40d842d985b224ea061c1d101130224179812c81130c5c5cf808917160c74501837306e2154c0618b2886e717bc07282f31c850dc6179800a8113022417a8b90811302245cf83178e560c5c1d7831f8252424218bc72b003105de22381d8811302245c540c38886) (ReplayFast.packedGroup 6 0x1fbc0f981eb1dae3ba44078e808157041c07581290156089c1cd40eb81b20474005855901560dfc113833d01d60eec6ac40eb8ab202ac1c1800b01ce03ac1dd8f0081d7002c0f880d90006039c23f83bb1b4604dc07584230b0a3c0a075c02901923fac143851501d63bf208ec00b02520474055c0ab0019047611383bb1a15041e06c8b11020e04740c081291345047668d816b19b9041e00581f101ce181406c8003019235ec6958ce9005605c409b800d06fe0e0c09485850432268c710847f08463fac14388471c2e03ae4d387e10c8a0952074c58b0a4a4aa40cb80d901d236dc6958187068103a629280e9030205f469340e981d205e40948d6c81d314940948dee80b7162c0948585001245ec0cb80e701ca43442fa805900b6154408e80e880b703940cb80e722f6002486885f5005a048c06c80c900b2074402d92a90a4a01fe398817d11e9016e86885f50246211c01b88e506fe089c82c896b259a04ac0ee81e5081e23d403f88b50312016a03fc13101d600ac118807f01fe2d6c2f1830481d315440e8884711ca058c06180df82160112066cb8b0abe158c13940b5951a157c2b18a8720f629da055c9b701961b52052c1e3120501ee2c589a2806f239447481710019004610c805306920b0c356869d14c647ec065800922f600dc32580a5038211cc12980271162004416f85cb118d00de06580df1f0e086402983490d3a1a8c0cb814d0b16064c2c482070d5a0b0c87b852b22f61bac0d08a63027a47ec0558557003e13fc1f886451f9e094c3aa87df006e048c25081c5033e401403d407f9aa2061c6ee407b801a002c74b81ad1aa5014e2c580cb01be066c0cb814d113a0d74235917b234a086496486eb034246ac03f8553033205dc0b7900500f6199438d88a509aa07343f7800d001605846e7801101d2014c15585b70b622dcc0998107019a06ac0d68e9d1b9a3a7c74b8507016906b6131891706c60dac50c41ab868a37c40f08ee8833f22d42b18d3e82ef1bac10c80cb2356037c0cc92c90eaa032c06f91ab033622748d2864b077205dc37581a11f0a065c0a6917b001a002c7ff840b0a5207140d8419b819645a4871807f0f19048e1d181d0820f35846a98d6b020e346c26f82cb14b9004600480108197066c06581230e5a09e400640cb833e032c235819b024632543968ddf10be3b9c92f80d9030e354a065c251216e032c10185f722ae45ec00040cb8356066c10c81230e5a002c00680cb0d460d240cf83e9216e09441de81a50e5a002c00683bd1dce217c0d682eb02be377c2c2892b182a3b940d7913d0b7106c61de8ee68357066c10c81230e5a067c06586a306924aa442f40cb833e066c128812307d242dc0d581b103860bac2ec85ed0e5a06b406541c38356067c53181bb05761bac0e141b18356067c1f490b704a21bac0d885d905d6298c15d81bb038706cc00084ed0f1106c685b819b02463054346872d06d600320d7c3650e5a00320d5d0b704a20fa40cf846b05d617642f6819b02461cb4006800b035a0ef460a81a5801a341c0b88d9c833f1b0488086c123c600020cdc3e9216e066c0cf87150db206940d586c1220106ae80281aa835b002c1de8ee8835707442f6800d00160ef41198ee8834b08640cf83e903361a8c1a486db09a21c54802885f230e07da0cfc3e905e61c820cdd0c721c5064612b8a70812f025c6ea405b80b63562017c1df033e2eac13e819b17522b2c36888431ea2223c0c887db061a4884188802e833f066c5d4827d17560d8c017830d06ce06420cdc27d06d62eac5158bab03be09f40cd83991b21066e5d586530c5e08fc57f86b70d6600bc5d1810d1ea206460c885650ad2279a0c8c9fb0abe27c20c7c017130906364be8017121105b6395907a82cf08f4153414b876a0bfa0a3c20f064104ee153811b001504d648b82a1057904ce5b78f13082a3c72017c705005d047e2b1828881a7067c154404b81a6012a07fc11f01fd025638284f0811715f404a40058d3a0012040c08b0101048e37588c0821f18940a340b5827602d2083c2771aa5041670a816d1b4503d62b28a66819f0e6410040b18ec207e2051c1530e75021e21d879480bf03648d2405582d6169a016d19d032d0036726800d005a355406780f4805b32dc0d0800d1a12034c07a400d820a003409a802d000204a43f38e2a801b003402a8135005a37840658da101d600ac76881331d32017c1338eeb000204a477c8e2b02fa036414290ad1c21017e76881351dea00b46f080cb1b4204c40588eed1ec214d440f88210ec21d6422483130fd9015609a8ef5005a37840658da101d604c402a8423083e109c20c80a31de63bb477d8eef010e052c768805f02461d9c3e1810720a20c62083c4670fbd017e0168de1196e0c0402f8e98801b393409a800d020a00b42bd852912ed003609a8ef5019604140878f6109b200b46f092dd08a6119c2398ef31a12108c0b3857b1df205f470881070e9a202c00684b11aaa11e40a74107826a3bd40168de101963684098810682cf04d4000410f826a3bd40168de1019636840758131196e16b40878423083e109c20c87571de63bb477d8eef0ec2112402f8e9906023b440a58e4c820b04d401681050dc904d62c28e4c8197393406580f58b123bca065c02d1bc2032c7088e4d0af6)) (q (ReplayFast.packedGroup 6 0x1cc1798551018206340b181290aa60d9c14d800d00163b8c47182e080db27ec4c18bd1028e2c22025c067002e01144fb8bc512fe0db417981d100960a6c00681770015019e2a982f3025a058c2be8021002e1b9c08e897f03a2019c10b806d1856024c04c80011cee17b482489a7010e0ed4906409985e615f408e81290aa22e2c00b858525da45ec0168207003e0fdc09f853f0f92102c78a85290389024e12482a301c207a40068197020a04fc47c406d825202aa033c2f30afa04742a88b8b025a08944bf83b700ce042c92a839901e9019e1db81631af608041cc8da280a3024c4b640178132019c1798f65002e1904920834d0aa6014403680a30402064c04dc09b0c660a6c3cd8175041e1db48e58b08814701b404c82f3002e1904920855323ad01b6028806705e6005c3209241061a154c35f85510dce028c07180e9015e08bc056806d0cd2007c87940e982c62c14674809b166a09bc57540e385360bcc7b286412482154c2a8800b0bde058c77181e902320b9c12140a380a2026403382f3002e1904920830d0aa60a9c05180e30016046c14b8439144d038e05182f31eca005c18682a700a20264033864124820d342a983ad0016046c14a88f1144d028e1798017061a0c22028c017061a01444fa8017061a0bcc4fd8f650c8249044e48067069a028c37089be80a3026403382f3002e1904920830d0aa6131402889d100c62762028c099098a019c17980170c824904186855301c627544e580511381038e04c80670ca603a204cc06705e63d9400b864124820c341a68551171602644f289e1138e055c37089bc81330bcc32085511eca005c92080670aa62ca45c581290136026457c8afd0536002c47185651a21026603382f30aa22e2c2a98b29055a190400b9241094605645cd406785e6005c3209241061a154c2a8806712e22ca44a18905072625b2044c2a7026a0dc2033c2f3002e1904920830d0aa6019c4a6805712b1019e17985510aa63d941a68017061a1904920806701122504745895081130bcc7b2834d12fa15946be8833110620ac4a34067833e025402b83a5072603ca02bc1091305005e17985530d7e3d942a8864103a2019c1be80570112038c0cd819f0132076422690c51e720e144cd801701e7056c48440e38332019e0e882f30252154c7b2855106f2058c071809500ce2bbc5848a6d04022bf415890471fc9019e0338b8b02aa159408340678ca603a45338067155903a62628336812b250c4a68945128202540ad40e385e63d941a685530aa2038c49580e904b23a2c49b40e993062564808897081c70bcc7b28379044a0d342a9855101e62ca414180e301d229d2071c15301c609bc50a40f385e63d941bc814b0aa22e7c1c5815305e63d941a680e315221314079419f92b2005c480419b854e0a841b8419985e6154c32085510d7e00740568f65023a04a405c80aba09e2a7405540f582520bfc07a8f04811b19c40464193828e2bba0acc29b06362e2c1988afc805f15a42b2802e828f0d4c14d8146829300cc4aa404b82b22c1a002c3791dc60de41eb83770dce0a9c10e8701000a05240108129023a15440008e75209e39b446690f91cbe0c942b1855f0c9e06dc67d804b1cc900161bb837907ae17bc15386e7000a413c87c8e5706f20a9c0a4817702820e645e340059f1a32540028275113d05de2a8855306ee0de477182a7023a2e2c2cf83d7209e00040a090f9119a395c72f83e107322ce20a4c6410aa23d9435f9241023a154c05c83790291001e003896e82e30ee41a3828d0c3a189c252416fa2f600242fa4073858e01ca093c1270afa154c4878551004204a44eb81550182058c70d412782e205dc093816f0aa605041a18aec82ef28440968b1882e301141c5815d05721f3439c881882df26a40968a26824f05bc0968127129105be093890e82b30e2c3e240c1825a030209ec1fd02b204f41c5815d02de05b42a98bb316621654328844302e227b41a8832e82e315f42a8804520222e020b7c15d071615445a8816f13ba15f40228961069e038a0b7c5e90aa62c820acc1fd025a4164438815913ba2dc45608a350aa20834183830b0089056682c812d03fa1b8c0b68553159e2ecc4f68a41166218cc2a1413d95e605b458140a5a332029209bc15f23c20002099c0d3001503fe07f8dd91bb6140c6eb413182b226ac0ea80d2825719ec148411d8aa20cb2083c6fd1c4503f605b8af081d72544019897c810319bc04040e982a6038a03ac56d080e01d485d852924160002047c131011d039e1028676814b0e04006408f807600ac3d4408b899e075a02dc13f00b6162c672405b82fa162c0948d10806f028c14d8b04805b00b4072917b0012065c02c80d901ce016c2c580e9011e04a42a88553006e029437f87010116269c05c80ab962234fc1ea89a28117074442390f902c6373c505825a806f022c7b281c7134e00dc1af9166814b023c074858b00b6065c073917b0012016407281290aa2154c37f870101560b6c1bc83b702c60292055c0ab0246269c4d180b9a1f2058c6c980568157002c0558379076e058c1cc8902815715940ac408f81d2162c0cb917b0012016401680e501ce03640058107015636740d28ee11aa6341c094858501fa0e0c1138ee71dca089476a847f0846099404780b908ae) (ReplayFast.packedGroup 6 0x428c70a405381260254046807d010e111407c907d06f501165138b0f01fa2bc42ad8b00807b0bcc24b804905e6041c029849702521c94022803d02c5014e8a78000809f2e945238b65009e2f2200fc0670001001e36d82f3003e00040248533000e00e457080a70826020a00fc03d075e007c19c871d05e600347ce800b00a6037c1b58134803f00f436d9151075e1c7417980070db20744024807502422b5c2af8e2305ca05e46b680d9017e007c14740759b6e37bc0c0855f1a4e0c2406c8a631f0e34fc6ef403d820e0bcc3518075037202d401e90fd017900f60a7803c817b087433686d902563f4205ac0750d4606e410e866d020e1b648c3909521fa494c14840758db60bcc3518107020a01d418a870280eb3e743518107020a0bcc00386d900ea02f4094839b001207741308567146901d617986a3020e041436d9187246e04a47c3828a808b1c0c8a888f2800f1b6c00382f3008a0ebc4f68acf1c1a0e4406a40458db6290436d86d9000e02d456781d100ea1cdc02240d5863a035476a410785e61f1a082c0c721460d2a003c2250db6001c07fc3af05e60c7a003c2f3000d01d64f68bb314820744086829d175d00ce0198074809f072c32e804e80c30184036800c81eb13cc13f40f39c4637bc0bc8d6c81c736dc0c38d2a81bf037c14040c7843a031a055c0e306ca02aa002c005023503ae5048e4a800b001409840e9800a235a071c00507950186002806081c300140ce40df800a26aa066c0051495030e0028a42818300144cc40b9800a283a05ac005177502be0028980815b001448840ab800a252a053c00513290296002899c81470014510409f800a2ba204dc00517e102660028a36812b00145db4093800a2dd2046c00514a5021e0028b12810700145e7407d800a2f92039c00513f101c60688fda80db00141bf40698586009a033c58505e615bc868907b0db645ec03384d500d2207487b4067a2f6469426a406385e6489a02ec2f31c45015e0028382809705540894047800a017201bc00520e900be382802e806707bc81284070ada01f200ec2f3002f0014052400f9c3e36b40b58d0e800f0a9c0994005800a154c003800f02da05240e8400f800a04a40fe85510aa6001c007807122f6000429987e30092011c4b6895312fa261460a82c8801f003c00282f320e61a54094866b03fa15442a980070042027c44a9097182a005c2be830b0252058c4bb801d0b0a0d6a00ec1290002233c4684017863a0b64774400f800a04a40fe85510aa6103c00786410d7e43cc86f801f0aa60f4401180070aa23ffc00e801712ed007609480010fc64a8c0a188dc802f001c2a9800501d6157c01086bf05e6190409481fd0dce1614004923d02de44b48588125003a06f405381670245003e002812903fa103c0038005025207f460a855301d6154400b82f3001e15f41858089075225542f48342801f001400385530aa20074299804912ea07fc007401d8252001c0008a9d12ee0b648a880fe802f25b40198b28801f03ac4b68953179a076c42a400783a2001400782f3002e15f40038551025200745c58a49056e34fc54783950f5900765c59091056e34fc54783850f59005e007800505e6058c0948021022207f400e400f800a0bcc003812d02820c22003c00505e6001c2a88129001e04b4061905906160a9c08e800b002e36ba007c129000e0bcc95f40078aa600142ac81fd05e6003c003857d004207440b18111003b3b8c0b7800b006e1cc2003c00f02c60bcc08e800702aa037c6bd400f8ab2154400281fd05e604b482c830b054e0474010800f0c823d9435f80b9003a02b4025904f00a305bc423404b85e60014096800f0ab2154435f830b0c823d9405c811d20b20a9c00380b50d7a042c02580510235012e0aa8d78801f15642a882f3000a04b482c830b023a0084153800703fa003c02587e906e201462ac8551000a0bcc096830b016a2b8482c84c503fa1b8c0aa855f0ac63f94069882d02da2af2025c2f3025a0a9c2f6800b11ca005e085826a801f0014179855920b204ea003c55101861544003800505e60332003c55115f6051c2ac80050e0a0bcc093855f027900162a98051001e00140258551002e0bcc03182d9001a24ac02b82cf1d02273c0038ed680c7014418e40579b3a49cc1fb80071b49012e028811c801f015c2a8800f00a2012c061896f02aa011457d836300cd00162a8800f00960d34002806312de05540338afa80c70144002834d002e1544361800f0096131402b892b12920e3415a80631291015e0258051001e19c4022400580ae255402b804b0aa2030c1bc800f00a20bcc002800b0ce2064202bc04b0aa2030c0078051011a0de4007801700ae01442a8892b01860de41f0806d105e20f47a1890e80db154402580c3001e15946be400f8096005c0288551001e2f82031c0830655015e0c789fe80a30bcc2a88553061a0304028820100ae018c4e88b1515fa2bbc1b3809a80c7012c179830d0aa61544060805100ae08041c5806d048e018c4f2406d85e60c342a985510182014402b89d9028e2d12031c4c50bd2018a028c2f30aa2012c0608553061a01b402884c5203e02544a3406d80960bcc2a880c102524b1a033c5651056184c1934057929a256402b897080970bcc02585510182019c03681d105e6))) (q (q (ReplayFast.packedGroup 6 0x3ca007c001002a068431c807b00020024940801b000200540d080d9032e016c03c800f0fce18e408b821b0b1600841b881231b5e37bc0768ee703e2034401485331e4636bc21192b700e2023c26c82250049003e000802300ce014c8a880910036005400080311bd6003c0bc86391ad1008e01182f31e4900c6004917b00b2068409f82e2804700040a6819701b245ec00480430b1a469c176801b002a013407983b5192a028400e8057055d006e02e800105e600ec00d806722a2038a00dc2f3000200248bd80152202011409f840322a243dc0728023003603ec7078031006a010436e816e808b00ec17980e280770bcc0008009002a068406c805f0c721f9c0cb812f029a0084022804f00a24a0401d40519b6e013c707830107720a147034045800218e400a81a1001201148688053250201440e8403b9c42002c6db8ce91c1e38746bd8507007611240f880b080a7001c01e404f8e123852018ce1d00c2002a00acf7f0dd61ba400a8cb9019e314a00ac001002a060c0c0817d1872017c6054015800231240c4818b185e017c600400180021bac37483b510090006000858300620054050801f00620054050801d009100c6018808b003d00c6027801d00de000405080890a2e015c0188348809f0684045801f010602340e7845b012603ac036805303f6032c116804f0159014e476827b01b6014c0b8408da2220002041c08b003e06840598031011a020a049c063003d023600f80b3006202348a0833501d6024c13d80cb010d024e06e80c500a60ee2046d071039d022e179845101420002044c69d034d020e031834880df0bcc2284063803a015a018c61d0c4e031c10e810f093d00760448063010600740378031063a06241798dde803b0864041806300620c74044808b00be02340c1801d1bed0236031808900dd022e045808d1c7e062c697408d82be4a9c87b408b8ab2025c0c581891a410226031831d0062020c2ac80890a4a022c31c80650489022e03180890a4a0c7401880830ab2124c95482f310cd0226031808912560e140418007011624fc05291dd03a1022e2b280af049e24da044c063063a00c437582f30112390c588802d0342219a044c063063a00c4041855900ca04dc6a981871bbd020e1798063063a00c40948ee680ff01fc1d1406586721bac0d0806480c70bcc1ba80630106402c072814508d5020e1ba806302520042031c3750112298c3758129019606841458063010502261ba82bb04323e8c53180e702ca04a4041c28b23363254235406f85e600c4181406991ea048c0c4851503a1018e037904a80c31c340e8402d827e00b2026cf0502fe35b2024c08700c5011e1fc850f1bda0b9201bc29b1dc6002a018c031006b00dc8b182d901ee34fa018c007003f0bcc0304013858201a2003c007008a020c1d781d1008e00c400f873910fe004a00fc049122e001c0e88035067e28c4179801e806301240e882f300620c2450e83751a86284a023c049019a012404c8917000e074417980a30ac600d40aa88330f020ccc061801f808e019c00f404985e602240e8825d009a07440248f9d000102260e8825d000e41ec033856f003f007c044845121460a2a044c6eb0a22069c0dd86b1063a390c69f88b5006e0bc416c4087955203a2009c0390025020e179907280fb02ec25d84c880eb0b3469e406d834203ac0b4863903420d345a182f305f901960b280ca80a70bcc02940259e2a009423a404b9e0a35b40c28dee806300e4006401d810a134a00bc34d002e027c564893f0202452443a801d156601945ea401d813e2b241ba8005003a08dc570401d813e24fc8a4887f0ee622043ed8375000a092c511801d061e087431e82bb069a0e141dd80e102a205cc08182d3035208d4305803117a9007604f8005069a0f2414d8ae0802f266c1a6809b002e2e7c8a4819510e9005e04d8375002e001200cc15517a9005e04d8101072208dc0e84005921e01b400e89f702aa0014374803900960bcc006801700ae45ac00380ff045245ec033822120e600640948585039a2dfc0d182e4809727dc0aa8039229212cc43a87d520860f142a382f3001a005c8b580ff00ce034a00ec039003a28441cc804b1716270c1e089f480971594025401d800a270c01c8a110da227dc2b28fb90e15001603a801d01fe153c1798039054e001400540758a7a007a036c3911385018e02b800c80a7001c839403980720dac1b4890e80730dac01c836500a624ac031806d0aca266a036c36b12fd018e4bf810d00c621d486e898680c738341c28a6302a23a344cd403986ca014c1b5892b06aa1f2c1a6800701fe01b4179812900721c8475a829f01123e741f4405386d600f6060803d0652266a01ec03d05e63d3c4bb893b024200744a4805303a201d403181b522a205bc6f882e9182901d60e88961023e25fa01ec03d133625241aa8917129208443308749127501b6374822901161b6c00f820923c606ca029c92b05e601b4055800c807b0ec401e404f85e600e2022c2f3063e00f6022803d05e612a424b8107009e2b82022c2f3008a001c0948724808b041c1798497007a01145198b5d15e207fc1d081291e09011608382f3092e12a401e8053088a01145138a3f06f620cc39c88830525011608382f3092e12a401e8663016e01141d0815d1ab2) (ReplayFast.packedGroup 4 0x584042800a800b000487c80a90009004e00186eb0026000409b8019067200fc1454019800204dc077801380023ffc00c801b24920214009801f214a0194024401f8032018a00dc00102be006c87c800a8037006400d801d1dc5006e0088048803300040af82bb0032002c19c8eb480330aec114800102be1bac010924901b21f9c042821d08d60b4c0e490f906ea451488285d100d2074200ac1d1002a00f400e809c802b00f4003899a801f011c1728de70a0e3c72005c04b121635640c38de48013007c00e82f300910016000816302a20e648b58f05006e1594039400382c60006000801b000a05f40c182f30006017c6f2801b000a05f4000800903a20bcc0108003002a068402f863901b2065c02d88a922f64a04029807f001e035c01985f480070bcc00d800502fa06046938001027e065c064917b001201640728c950b0a0084179801b000a05f40c08019000601dc6b58d1b00163374163806b084600ac09c80551aa61d740f8905c8033007c0048a9d003a015c0438d2323f6351c64a802d037e345c03a892a801f09f40178018800b0004007813f192a45ec004805900f60004007813f01ca0dc401181d10536007400280ac804700f4000800f192a45ec09f800900b201ea007c00f003600042c58def02f63c12007c00f05e6)) (q (ReplayFast.packedGroup 2 0x1c7ff8dcf01e20d7401380850516002c3c4814501ca0ce41dc801124be45ec5ea800d002e03d401784091a22003c2a78ae2802f14f42678b0a801b01f40404005800a002664a8012800b0014001803906ce007405c4005800a001c00140058012003400183750032002400280168033004c08a800121f2) (ReplayFast.packedGroup 0 0x1503a20bcc09480090026001400180010dd6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28815 : (runProg 6 (evenMask 217) (s28815,get4 s28815 0) p28815).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h16 h32 h46 h60 h64 h78 h91 h96 h109 h110 h112 h120 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u79 := (R u15 Z705 15)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s28815 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3683,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1010 68),Z5182,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1789,Z6040,Z1789,Z1789⟩,⟨(R u53 Z2726 53),(R Z7304 u16 16),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3879,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1167,(R (R Z5379 u60 60) u124 124),Z1167,Z1167⟩,⟨Z1995,(R Z6398 u64 64),Z1995,Z1995⟩,⟨(R u57 Z2916 57),(R Z7521 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z436,(R Z4756 u78 78),Z436,Z436⟩,⟨Z1349,(R Z5555 u120 120),Z1349,Z1349⟩,⟨Z2189,(R Z6828 u64 64),Z2189,Z2189⟩,⟨(R u110 Z3204 110),(R Z7786 u64 64),(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨(R u15 Z720 15),(R (R Z4881 u78 78) u109 109),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5758 u60 60) u124 124),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u112 (R u110 Z2491 110) 112),(R Z7071 u16 16),(R u112 (R u110 Z2491 110) 112),(R u112 (R u110 Z2491 110) 112)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3726,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1067 117),(R Z5220 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1834 4),Z6130,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2748 117),(R Z7391 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z251,(R Z4130 u91 91),Z251,Z251⟩,⟨Z1209,(R Z5414 u120 120),Z1209,Z1209⟩,⟨Z2025,Z6482,Z2025,Z2025⟩,⟨(R u121 Z2937 121),(R Z7632 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4789 u78 78),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z5660 u60 60) u124 124),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2233,Z6906,Z2233,Z2233⟩,⟨Z3258,Z7834,Z3258,Z3258⟩⟩,⟨⟨(R u65 Z843 65),Z5061,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u15 Z1567 15),Z5788,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2573,(R Z7136 u64 64),Z2573,Z2573⟩,Z3538⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3783,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1110,(R (R Z5282 u60 60) u124 124),Z1110,Z1110⟩,⟨(R u53 Z1877 53),Z6222,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2784 117),(R Z7441 u16 16),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4314 u91 91),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u121 Z1279 121),(R (R (R Z5461 u60 60) u91 91) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2083,Z6634,Z2083,Z2083⟩,⟨(R u121 Z2978 121),(R Z7672 u64 64),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4814 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1485,Z5701,Z1485,Z1485⟩,⟨(R u112 Z2275 112),(R Z6970 u64 64),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3352⟩,⟨⟨Z913,(R (R Z5098 u91 91) u120 120),Z913,Z913⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5823 u109 109),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2613,(R Z7195 u16 16),Z2613,Z2613⟩,Z3585⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3829,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1134,(R (R (R Z5324 u60 60) u91 91) u124 124),Z1134,Z1134⟩,⟨(R u110 Z1955 110),(R Z6314 u16 16),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u53 Z2821 53),(R Z7468 u16 16),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4587,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1326,(R (R (R (R Z5503 u60 60) u91 91) u120 120) u124 124),Z1326,Z1326⟩,⟨Z2152,Z6734,Z2152,Z2152⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7722 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z4856 u60 60) u78 78) u124 124),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u32 Z1511 32),Z5723,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2415,(R Z7015 u64 64),Z2415,Z2415⟩,Z3422⟩,⟨⟨Z970,(R Z5153 u120 120),Z970,Z970⟩,⟨Z1729,(R (R Z5861 u60 60) u124 124),Z1729,Z1729⟩,⟨Z2670,(R Z7256 u64 64),Z2670,Z2670⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3690,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1016 68),(R (R (R Z5187 u60 60) u120 120) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1813,Z6066,Z1813,Z1813⟩,⟨(R u53 Z2732 53),Z7333,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3883,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1177,(R (R Z5387 u60 60) u124 124),Z1177,Z1177⟩,⟨Z2004,Z6414,Z2004,Z2004⟩,⟨(R u57 Z2921 57),Z7567,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z453,(R (R Z4760 u78 78) u109 109),Z453,Z453⟩,⟨Z1364,(R Z5565 u109 109),Z1364,Z1364⟩,⟨Z2198,(R Z6847 u64 64),Z2198,Z2198⟩,⟨(R Z3233 u64 64),Z7797,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u15 Z724 15),(R Z4893 u78 78),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u32 Z1555 32),(R (R Z5764 u109 109) u120 120),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u112 (R u110 Z2495 110) 112),(R Z7077 u16 16),(R u112 (R u110 Z2495 110) 112),(R u112 (R u110 Z2495 110) 112)⟩,Z3493⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3733,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1082,Z5233,Z1082,Z1082⟩,⟨(R u68 Z1848 68),Z6158,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2752 117),(R Z7400 u16 16),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z275 u78 78),Z4206,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R Z1231 u120 120),(R Z5421 u91 91),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2029,Z6494,Z2029,Z2029⟩,⟨(R u121 Z2942 121),Z7641,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4795 u78 78) u120 120),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1450,(R (R Z5669 u60 60) u124 124),Z1450,Z1450⟩,⟨Z2237,(R Z6917 u16 16),Z2237,Z2237⟩,⟨Z3263,(R Z7852 u64 64),Z3263,Z3263⟩⟩,⟨⟨Z864,(R (R Z5070 u60 60) u124 124),Z864,Z864⟩,⟨Z1571,(R Z5794 u109 109),Z1571,Z1571⟩,⟨Z2585,Z7160,Z2585,Z2585⟩,Z3550⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3789,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1116,(R (R (R Z5289 u60 60) u109 109) u124 124),Z1116,Z1116⟩,⟨(R u117 Z1903 117),Z6260,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2788 117),(R Z7447 u16 16),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z334,(R (R (R Z4357 u60 60) u91 91) u124 124),Z334,Z334⟩,⟨Z1299,(R Z5472 u91 91),Z1299,Z1299⟩,⟨(R u57 Z2097 57),Z6654,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2982 121),(R Z7687 u64 64),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4823 u60 60) u78 78) u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1498,(R (R Z5706 u60 60) u124 124),Z1498,Z1498⟩,⟨(R Z2319 u46 46),Z6983,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3359⟩,⟨⟨Z917,(R Z5107 u109 109),Z917,Z917⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R Z5828 u109 109) u120 120),(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨Z2639,(R Z7200 u16 16),Z2639,Z2639⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3837,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1150,(R (R Z5337 u60 60) u124 124),Z1150,Z1150⟩,⟨Z1962,(R Z6326 u16 16),Z1962,Z1962⟩,⟨(R u117 Z2845 117),(R Z7476 u16 16),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z387,(R (R (R Z4638 u60 60) u109 109) u124 124),Z387,Z387⟩,⟨Z1334,(R Z5508 u91 91),Z1334,Z1334⟩,⟨Z2166,(R Z6778 u64 64),Z2166,Z2166⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7732 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4862 u78 78),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u32 Z1515 32),(R Z5731 u109 109),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u15 Z2420 15),Z7028,(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3430⟩,⟨⟨(R u4 Z980 4),Z5159,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1744,(R (R Z5867 u60 60) u124 124),Z1744,Z1744⟩,⟨(R Z2690 u60 60),(R Z7282 u64 64),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3707,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1038 53),(R (R Z5191 u60 60) u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1817,Z6094,Z1817,Z1817⟩,⟨(R u117 Z2738 117),(R Z7361 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z228,(R Z3987 u78 78),Z228,Z228⟩,⟨Z1181,(R Z5396 u109 109),Z1181,Z1181⟩,⟨Z2010,(R Z6446 u64 64),Z2010,Z2010⟩,⟨(R u57 Z2928 57),(R Z7577 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z464,(R Z4766 u78 78),Z464,Z464⟩,⟨(R u32 Z1395 32),(R (R (R Z5581 u60 60) u120 120) u124 124),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2219,(R Z6882 u64 64),Z2219,Z2219⟩,⟨Z3242,Z7810,Z3242,Z3242⟩⟩,⟨⟨(R (R u15 Z729 15) u16 16),(R Z4897 u78 78),(R (R u15 Z729 15) u16 16),(R (R u15 Z729 15) u16 16)⟩,⟨(R u32 (R u15 Z1559 15) 32),(R (R Z5776 u60 60) u124 124),(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨Z2507,(R Z7094 u64 64),Z2507,Z2507⟩,Z3505⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3739,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1095,Z5259,Z1095,Z1095⟩,⟨(R u68 Z1857 68),(R Z6174 u16 16),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2756 53),(R Z7425 u16 16),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z281,Z4275,Z281,Z281⟩,⟨Z1235,(R Z5429 u91 91),Z1235,Z1235⟩,⟨(R Z2052 u48 48),Z6558,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2946,Z7645,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4801 u78 78) u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1472,(R (R Z5677 u60 60) u124 124),Z1472,Z1472⟩,⟨Z2241,(R Z6936 u16 16),Z2241,Z2241⟩,Z3323⟩,⟨⟨Z885,(R Z5080 u109 109),Z885,Z885⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R Z5807 u120 120),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨Z2601,(R Z7172 u64 64),Z2601,Z2601⟩,Z3568⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3799,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1123,(R (R (R Z5307 u60 60) u120 120) u124 124),Z1123,Z1123⟩,⟨(R Z1919 u109 109),Z6282,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2807 53),(R Z7456 u16 16),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4410 u60 60) u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1310,(R Z5480 u91 91),Z1310,Z1310⟩,⟨(R u121 Z2117 121),Z6678,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3012 57),(R Z7696 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z599,(R (R Z4841 u78 78) u109 109),Z599,Z599⟩,⟨(R u32 Z1502 32),(R (R Z5714 u60 60) u124 124),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u112 (R u110 Z2386 110) 112),Z6990,(R u112 (R u110 Z2386 110) 112),(R u112 (R u110 Z2386 110) 112)⟩,Z3382⟩,⟨⟨Z941,Z5114,Z941,Z941⟩,⟨(R u65 Z1692 65),(R (R Z5834 u109 109) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2648,Z7229,Z2648,Z2648⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3866,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1155,(R Z5359 u120 120),Z1155,Z1155⟩,⟨(R u110 Z1967 110),(R Z6342 u16 16),(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨Z2865,(R (R Z7482 u16 16) u64 64),Z2865,Z2865⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4709 u60 60) u120 120) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1338,(R Z5538 u120 120),Z1338,Z1338⟩,⟨(R u110 Z2174 110),(R Z6783 u16 16),(R u110 Z2174 110),(R u110 Z2174 110)⟩,⟨(R Z3180 u64 64),Z7756,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z669,(R Z4867 u78 78),Z669,Z669⟩,⟨Z1519,(R (R Z5744 u60 60) u124 124),Z1519,Z1519⟩,⟨(R u112 Z2435 112),(R Z7038 u16 16),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3455⟩,⟨⟨(R u4 Z987 4),Z5164,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1761,(R (R Z5872 u60 60) u124 124),Z1761,Z1761⟩,⟨(R Z2715 u120 120),(R Z7292 u64 64),(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3719,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1058 117),Z5206,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1827 4),Z6114,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2742 117),Z7380,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z244,(R (R (R Z4038 u60 60) u78 78) u124 124),Z244,Z244⟩,⟨(R u32 Z1191 32),(R Z5408 u120 120),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2021,Z6455,Z2021,Z2021⟩,⟨(R u121 Z2932 121),(R Z7596 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4782 u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1418 u60 60),(R (R Z5585 u60 60) u124 124),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2225,Z6898,Z2225,Z2225⟩,⟨Z3247,Z7824,Z3247,Z3247⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4901 u60 60) u78 78) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 (R u15 Z1563 15) 32),(R (R (R Z5783 u60 60) u120 120) u124 124),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7119,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3531⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3775,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1101,(R Z5269 u109 109),Z1101,Z1101⟩,⟨(R u68 Z1863 68),Z6200,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2760 53),(R Z7431 u16 16),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z304,(R (R Z4304 u60 60) u124 124),Z304,Z304⟩,⟨(R u57 Z1250 57),(R (R Z5446 u91 91) u109 109),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u112 Z2061 112),Z6592,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 Z2954 57),Z7650,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4809 u78 78) u91 91) u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1476,(R Z5686 u109 109),Z1476,Z1476⟩,⟨(R (R Z2267 u48 48) u60 60),(R Z6944 u16 16),(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,Z3337⟩,⟨⟨Z901,Z5087,Z901,Z901⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R Z5813 u120 120),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨Z2607,(R Z7190 u16 16),Z2607,Z2607⟩,Z3575⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3809,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1127,(R (R Z5311 u60 60) u124 124),Z1127,Z1127⟩,⟨(R Z1945 u46 46),(R Z6298 u16 16),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2817 53),(R Z7462 u16 16),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4558 u109 109),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1315,(R (R Z5487 u91 91) u109 109),Z1315,Z1315⟩,⟨Z2136,(R Z6710 u64 64),Z2136,Z2136⟩,⟨(R u121 Z3036 121),Z7712,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z612 15),(R Z4848 u78 78),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1506,Z5719,Z1506,Z1506⟩,⟨Z2401,(R Z7008 u64 64),Z2401,Z2401⟩,Z3413⟩,⟨⟨Z966,Z5137,Z966,Z966⟩,⟨Z1706,(R (R Z5854 u60 60) u124 124),Z1706,Z1706⟩,⟨Z2661,Z7243,Z2661,Z2661⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3875,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1162,(R (R Z5370 u60 60) u124 124),Z1162,Z1162⟩,⟨Z1977,Z6358,Z1977,Z1977⟩,⟨(R Z2881 u64 64),Z7499,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4732,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1343,(R Z5547 u120 120),Z1343,Z1343⟩,⟨(R u110 Z2179 110),(R Z6790 u16 16),(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨(R u110 Z3196 110),(R Z7767 u64 64),(R u110 Z3196 110),(R u110 Z3196 110)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4874 u78 78),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1535,(R (R Z5751 u60 60) u124 124),Z1535,Z1535⟩,⟨(R u112 (R u110 Z2483 110) 112),Z7056,(R u112 (R u110 Z2483 110) 112),(R u112 (R u110 Z2483 110) 112)⟩,Z3462⟩,⟨⟨(R u68 Z1002 68),(R Z5170 u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1765,Z6006,Z1765,Z1765⟩,⟨(R u53 Z2721 53),(R Z7297 u16 16),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3684,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1012 68),(R Z5183 u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1790,(R Z6042 u16 16),Z1790,Z1790⟩,⟨(R u53 Z2728 53),(R Z7305 u16 16),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3880,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1169,Z5381,Z1169,Z1169⟩,⟨Z1998,Z6402,Z1998,Z1998⟩,⟨(R u57 Z2917 57),Z7528,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z440,(R Z4757 u78 78),Z440,Z440⟩,⟨Z1351,(R (R Z5556 u60 60) u124 124),Z1351,Z1351⟩,⟨Z2194,Z6830,Z2194,Z2194⟩,⟨Z3206,(R Z7790 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u15 Z721 15),(R (R Z4882 u78 78) u109 109),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5759,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u112 (R u110 Z2492 110) 112),(R Z7072 u16 16),(R u112 (R u110 Z2492 110) 112),(R u112 (R u110 Z2492 110) 112)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3727,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1069 117),(R Z5221 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1836 4),Z6142,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2749 117),(R Z7396 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z254,(R (R Z4178 u60 60) u124 124),Z254,Z254⟩,⟨Z1211,(R (R Z5415 u60 60) u124 124),Z1211,Z1211⟩,⟨Z2026,Z6486,Z2026,Z2026⟩,⟨(R u121 Z2938 121),Z7633,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z517,(R Z4790 u78 78),Z517,Z517⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z5662,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2234,Z6907,Z2234,Z2234⟩,⟨Z3259,(R Z7841 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u65 Z845 65),Z5063,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1568,(R Z5790 u109 109),Z1568,Z1568⟩,⟨Z2576,(R Z7144 u64 64),Z2576,Z2576⟩,Z3539⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3784,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1113,Z5283,Z1113,Z1113⟩,⟨(R u53 Z1879 53),(R Z6230 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2785 117),(R (R Z7443 u16 16) u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z330,(R Z4330 u91 91),Z330,Z330⟩,⟨(R u121 Z1280 121),(R Z5462 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2086 57),Z6642,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2979 121),(R Z7677 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4816 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1487,(R (R (R Z5702 u60 60) u120 120) u124 124),Z1487,Z1487⟩,⟨(R Z2292 u124 124),Z6972,(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3353⟩,⟨⟨Z914,(R (R (R Z5099 u60 60) u91 91) u124 124),Z914,Z914⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R Z5824 u109 109) u120 120),(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨Z2623,(R Z7196 u16 16),Z2623,Z2623⟩,Z3586⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3830,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1135,(R Z5325 u91 91),Z1135,Z1135⟩,⟨Z1957,(R Z6316 u16 16),Z1957,Z1957⟩,⟨(R u53 Z2822 53),(R Z7471 u16 16),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4604,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1328,(R (R Z5505 u91 91) u120 120),Z1328,Z1328⟩,⟨(R Z2157 u46 46),(R Z6749 u16 16),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7724,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z4857 u78 78),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u32 Z1512 32),Z5724,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u15 Z2416 15),Z7017,(R u15 Z2416 15),(R u15 Z2416 15)⟩,Z3424⟩,⟨⟨(R u4 Z973 4),(R (R Z5154 u60 60) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1734,(R (R (R Z5863 u60 60) u120 120) u124 124),Z1734,Z1734⟩,⟨Z2672,Z7262,Z2672,Z2672⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3691,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1023,(R Z5188 u120 120),Z1023,Z1023⟩,⟨Z1814,Z6068,Z1814,Z1814⟩,⟨(R u53 Z2735 53),(R Z7342 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3884,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1178,(R Z5392 u109 109),Z1178,Z1178⟩,⟨Z2007,Z6418,Z2007,Z2007⟩,⟨(R u57 Z2922 57),Z7568,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z459,(R Z4763 u78 78),Z459,Z459⟩,⟨Z1366,(R Z5573 u120 120),Z1366,Z1366⟩,⟨Z2207,(R Z6855 u64 64),Z2207,Z2207⟩,⟨(R Z3234 u64 64),Z7800,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u15 Z725 15),(R (R Z4894 u78 78) u120 120),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u32 (R u15 Z1556 15) 32),(R (R (R Z5765 u60 60) u109 109) u124 124),(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R u112 (R u110 Z2496 110) 112),(R Z7079 u16 16),(R u112 (R u110 Z2496 110) 112),(R u112 (R u110 Z2496 110) 112)⟩,Z3495⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3735,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1088,Z5234,Z1088,Z1088⟩,⟨(R u68 Z1851 68),Z6162,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2753,(R Z7413 u16 16),Z2753,Z2753⟩⟩,⟨⟨(R Z276 u78 78),Z4214,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5422 u91 91),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2030,Z6498,Z2030,Z2030⟩,⟨(R u121 Z2943 121),(R Z7642 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R (R Z4796 u60 60) u78 78) u124 124),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1469,Z5671,Z1469,Z1469⟩,⟨Z2238,(R Z6931 u64 64),Z2238,Z2238⟩,(R u112 Z3293 112)⟩,⟨⟨Z873,Z5071,Z873,Z873⟩,⟨(R u15 Z1572 15),(R Z5795 u109 109),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2598,(R Z7162 u64 64),Z2598,Z2598⟩,Z3563⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3791,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1118,(R Z5290 u109 109),Z1118,Z1118⟩,⟨(R u117 Z1907 117),Z6266,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2789 117),(R Z7450 u16 16),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4358 u60 60) u91 91) u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1300,(R (R Z5473 u91 91) u109 109),Z1300,Z1300⟩,⟨(R u57 Z2100 57),Z6662,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2999,Z7688,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z589 68),(R Z4824 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1499,Z5708,Z1499,Z1499⟩,⟨(R Z2320 u46 46),Z6985,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3373⟩,⟨⟨Z935,(R Z5111 u120 120),Z935,Z935⟩,⟨(R u1 Z1663 1),(R (R (R Z5829 u60 60) u109 109) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2645,(R (R Z7201 u16 16) u64 64),Z2645,Z2645⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3841,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1151,Z5338,Z1151,Z1151⟩,⟨Z1963,(R Z6330 u16 16),Z1963,Z1963⟩,⟨(R u117 Z2846 117),(R Z7477 u16 16),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4639 u60 60) u109 109) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1335,(R Z5528 u120 120),Z1335,Z1335⟩,⟨(R u110 Z2167 110),(R Z6780 u16 16),(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7740 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z657,(R Z4863 u78 78),Z657,Z657⟩,⟨(R u32 Z1516 32),(R Z5739 u120 120),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u15 Z2421 15),(R Z7030 u64 64),(R u15 Z2421 15),(R u15 Z2421 15)⟩,Z3441⟩,⟨⟨(R u4 Z982 4),(R Z5161 u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1749,(R (R (R Z5869 u60 60) u120 120) u124 124),Z1749,Z1749⟩,⟨(R Z2692 u60 60),Z7284,(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3710,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1041 53),(R Z5200 u109 109),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1818,(R Z6098 u64 64),Z1818,Z1818⟩,⟨(R u117 Z2739 117),Z7367,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z237,(R Z4014 u78 78),Z237,Z237⟩,⟨Z1182,(R Z5404 u120 120),Z1182,Z1182⟩,⟨Z2012,Z6450,Z2012,Z2012⟩,⟨(R u57 Z2929 57),Z7579,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z469,(R Z4767 u78 78),Z469,Z469⟩,⟨Z1396,(R Z5582 u120 120),Z1396,Z1396⟩,⟨Z2220,(R Z6883 u64 64),Z2220,Z2220⟩,⟨Z3243,(R Z7811 u64 64),Z3243,Z3243⟩⟩,⟨⟨(R (R u15 Z730 15) u16 16),(R (R (R (R Z4898 u60 60) u78 78) u120 120) u124 124),(R (R u15 Z730 15) u16 16),(R (R u15 Z730 15) u16 16)⟩,⟨(R u32 Z1560 32),Z5778,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7108,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3527⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3741,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1097,(R Z5264 u120 120),Z1097,Z1097⟩,⟨(R u68 Z1859 68),Z6182,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2757 53),(R Z7426 u16 16),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u15 Z289 15),(R Z4282 u109 109),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u57 Z1239 57),(R Z5430 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2053,Z6562,Z2053,Z2053⟩,⟨(R u57 Z2951 57),Z7646,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4803 u78 78) u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1473,Z5679,Z1473,Z1473⟩,⟨Z2242,(R Z6937 u16 16),Z2242,Z2242⟩,Z3327⟩,⟨⟨Z887,(R Z5084 u120 120),Z887,Z887⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5808 u60 60) u124 124),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2602,(R Z7173 u16 16),Z2602,Z2602⟩,Z3570⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3801,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1124,(R Z5308 u120 120),Z1124,Z1124⟩,⟨Z1924,Z6284,Z1924,Z1924⟩,⟨(R u53 Z2808 53),(R Z7458 u16 16),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4502 u60 60) u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1311,(R (R Z5482 u91 91) u109 109),Z1311,Z1311⟩,⟨(R u121 Z2119 121),(R Z6686 u64 64),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3013 57),Z7702,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z602 15),(R (R Z4845 u78 78) u120 120),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨(R u32 Z1503 32),Z5715,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u112 (R u110 Z2388 110) 112),(R Z6991 u64 64),(R u112 (R u110 Z2388 110) 112),(R u112 (R u110 Z2388 110) 112)⟩,Z3384⟩,⟨⟨Z942,(R Z5130 u109 109),Z942,Z942⟩,⟨(R u65 Z1698 65),(R (R (R Z5835 u60 60) u109 109) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2649,(R Z7237 u64 64),Z2649,Z2649⟩,Z3614⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3868,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1157,(R (R Z5360 u60 60) u124 124),Z1157,Z1157⟩,⟨(R u110 Z1968 110),(R (R Z6346 u16 16) u64 64),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨Z2869,(R Z7486 u16 16),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4711 u60 60) u120 120) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1339,(R (R Z5539 u60 60) u124 124),Z1339,Z1339⟩,⟨(R u110 Z2175 110),(R Z6784 u16 16),(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7758 u64 64),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R (R Z4868 u78 78) u109 109),(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨Z1520,(R (R (R Z5747 u60 60) u120 120) u124 124),Z1520,Z1520⟩,⟨Z2444,Z7042,Z2444,Z2444⟩,Z3456⟩,⟨⟨(R u4 Z989 4),(R Z5167 u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1762,Z5947,Z1762,Z1762⟩,⟨(R Z2716 u124 124),(R Z7294 u16 16),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3721,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1062 117),(R Z5212 u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1828 4),Z6118,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2744 117),Z7385,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z248,(R Z4047 u78 78),Z248,Z248⟩,⟨(R u32 Z1197 32),(R (R Z5409 u60 60) u124 124),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2022,Z6456,Z2022,Z2022⟩,⟨(R u121 Z2933 121),(R Z7604 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4784 u78 78) u91 91),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5586,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2226,(R Z6900 u64 64),Z2226,Z2226⟩,⟨Z3255,Z7825,Z3255,Z3255⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4902 u60 60) u78 78) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1564,(R Z5785 u120 120),Z1564,Z1564⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7126,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3533⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3778,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1102,(R (R Z5274 u60 60) u124 124),Z1102,Z1102⟩,⟨(R u68 Z1864 68),Z6206,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2761 53),(R (R Z7433 u16 16) u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z317,Z4306,Z317,Z317⟩,⟨(R u121 Z1268 121),(R (R (R Z5451 u60 60) u91 91) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u112 Z2065 112),Z6594,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u57 Z2955 57),(R Z7651 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R (R Z4810 u60 60) u78 78) u91 91) u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1479,(R (R Z5695 u60 60) u124 124),Z1479,Z1479⟩,⟨(R (R Z2268 u48 48) u60 60),(R (R Z6945 u16 16) u64 64),(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,Z3339⟩,⟨⟨Z905,(R Z5090 u91 91),Z905,Z905⟩,⟨(R u32 Z1611 32),(R (R Z5814 u60 60) u124 124),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2608,(R Z7191 u16 16),Z2608,Z2608⟩,Z3577⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3823,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1128,(R Z5313 u91 91),Z1128,Z1128⟩,⟨(R Z1948 u46 46),(R Z6302 u16 16),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2818 53),(R Z7463 u16 16),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4566,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1319,(R (R (R Z5496 u60 60) u91 91) u124 124),Z1319,Z1319⟩,⟨Z2140,(R Z6716 u16 16),Z2140,Z2140⟩,⟨(R u121 Z3037 121),Z7713,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z614 15),(R Z4849 u78 78),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1508,Z5720,Z1508,Z1508⟩,⟨Z2412,Z7009,Z2412,Z2412⟩,Z3415⟩,⟨⟨(R Z967 u91 91),(R Z5144 u120 120),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1712,(R (R (R Z5857 u60 60) u120 120) u124 124),Z1712,Z1712⟩,⟨Z2665,Z7245,Z2665,Z2665⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3876,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1163,Z5373,Z1163,Z1163⟩,⟨Z1982,Z6362,Z1982,Z1982⟩,⟨Z2882,Z7502,Z2882,Z2882⟩⟩,⟨⟨(R u65 Z428 65),(R Z4752 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1344,(R (R Z5548 u60 60) u124 124),Z1344,Z1344⟩,⟨(R u110 Z2180 110),(R (R Z6792 u16 16) u64 64),(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R u110 Z3198 110),(R Z7768 u64 64),(R u110 Z3198 110),(R u110 Z3198 110)⟩⟩,⟨⟨(R u15 Z717 15),(R Z4875 u78 78),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1544,Z5752,Z1544,Z1544⟩,⟨(R u112 (R u110 Z2484 110) 112),(R Z7067 u64 64),(R u112 (R u110 Z2484 110) 112),(R u112 (R u110 Z2484 110) 112)⟩,Z3463⟩,⟨⟨(R u68 Z1004 68),(R Z5171 u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1776,Z6010,Z1776,Z1776⟩,⟨(R u53 Z2722 53),(R Z7298 u16 16),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3686,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1013 68),(R (R Z5184 u60 60) u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1799,Z6050,Z1799,Z1799⟩,⟨(R u53 Z2729 53),(R (R Z7306 u16 16) u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3881,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1172,(R Z5382 u109 109),Z1172,Z1172⟩,⟨Z2001,Z6406,Z2001,Z2001⟩,⟨(R u57 Z2918 57),(R Z7530 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z446,(R Z4758 u78 78),Z446,Z446⟩,⟨Z1358,(R (R Z5562 u109 109) u120 120),Z1358,Z1358⟩,⟨Z2195,Z6831,Z2195,Z2195⟩,⟨Z3211,(R Z7795 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z4890 u78 78) u120 120),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1553,Z5760,Z1553,Z1553⟩,⟨(R u112 (R u110 Z2493 110) 112),(R Z7073 u16 16),(R u112 (R u110 Z2493 110) 112),(R u112 (R u110 Z2493 110) 112)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3729,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1076,(R Z5231 u120 120),Z1076,Z1076⟩,⟨(R u4 Z1837 4),Z6146,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2750 117),(R Z7397 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z264,(R Z4194 u91 91),Z264,Z264⟩,⟨(R Z1229 u96 96),(R (R Z5416 u60 60) u124 124),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2027,(R Z6490 u64 64),Z2027,Z2027⟩,⟨(R u121 Z2939 121),Z7634,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z4791 u78 78) u109 109),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5664 u109 109),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2235,Z6914,Z2235,Z2235⟩,⟨Z3260,(R Z7847 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u65 Z849 65),Z5064,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u15 Z1569 15),(R (R Z5792 u109 109) u120 120),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2581,(R Z7151 u64 64),Z2581,Z2581⟩,Z3540⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3786,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1114,(R Z5287 u109 109),Z1114,Z1114⟩,⟨(R u53 Z1885 53),(R Z6234 u16 16),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2786 117),(R Z7444 u16 16),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z332 u79 79),(R (R Z4338 u91 91) u109 109),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R Z1282 u91 91),(R (R Z5465 u91 91) u109 109),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u57 Z2089 57),Z6646,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2980 121),(R Z7681 u64 64),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4818 u78 78) u109 109),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1495,(R Z5704 u120 120),Z1495,Z1495⟩,⟨(R Z2316 u46 46),(R Z6981 u64 64),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3355⟩,⟨⟨Z915,(R Z5101 u91 91),Z915,Z915⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R (R Z5825 u60 60) u109 109) u124 124),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨Z2634,(R Z7197 u16 16),Z2634,Z2634⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3833,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1137,(R Z5326 u91 91),Z1137,Z1137⟩,⟨(R u110 Z1959 110),(R Z6318 u16 16),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u117 Z2843 117),(R (R Z7473 u16 16) u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4610 u60 60) u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1330,(R (R (R Z5506 u60 60) u91 91) u124 124),Z1330,Z1330⟩,⟨(R Z2161 u46 46),(R Z6763 u64 64),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7726 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z4858 u78 78),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u32 Z1513 32),(R (R Z5728 u109 109) u120 120),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u15 Z2417 15),(R Z7021 u64 64),(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3427⟩,⟨⟨(R u4 Z976 4),Z5156,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1736,(R Z5864 u120 120),Z1736,Z1736⟩,⟨Z2678,(R Z7264 u64 64),Z2678,Z2678⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3692,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u53 Z1027 53),(R Z5189 u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1815,Z6078,Z1815,Z1815⟩,⟨(R u53 Z2736 53),Z7344,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3885,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1179,(R (R Z5393 u109 109) u120 120),Z1179,Z1179⟩,⟨Z2008,Z6430,Z2008,Z2008⟩,⟨(R u57 Z2926 57),Z7569,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z461,(R (R Z4764 u78 78) u120 120),Z461,Z461⟩,⟨Z1367,(R (R Z5574 u60 60) u124 124),Z1367,Z1367⟩,⟨Z2212,(R Z6873 u64 64),Z2212,Z2212⟩,⟨(R Z3235 u64 64),(R Z7802 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R u15 Z726 15) u16 16),(R (R (R Z4895 u60 60) u78 78) u124 124),(R (R u15 Z726 15) u16 16),(R (R u15 Z726 15) u16 16)⟩,⟨(R u32 Z1557 32),(R Z5767 u109 109),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u112 Z2499 112),(R (R Z7081 u16 16) u64 64),(R u112 Z2499 112),(R u112 Z2499 112)⟩,Z3496⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3737,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1090,(R Z5254 u120 120),Z1090,Z1090⟩,⟨(R u68 Z1853 68),(R Z6166 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2754 53),(R Z7423 u16 16),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4242 u60 60) u124 124),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5423 u91 91) u109 109),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2033,Z6526,Z2033,Z2033⟩,⟨(R u121 Z2944 121),Z7643,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4797 u78 78),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1470,(R Z5672 u109 109),Z1470,Z1470⟩,⟨Z2239,(R Z6934 u16 16),Z2239,Z2239⟩,(R (R (R Z3312 u96 96) u120 120) u124 124)⟩,⟨⟨Z879,Z5072,Z879,Z879⟩,⟨(R u15 Z1573 15),(R Z5803 u120 120),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2599,Z7164,Z2599,Z2599⟩,Z3564⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3792,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1119,(R (R Z5300 u60 60) u124 124),Z1119,Z1119⟩,⟨(R u117 Z1909 117),Z6270,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2805 u120 120),(R (R Z7452 u16 16) u64 64),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z4359 u60 60) u91 91) u124 124),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1302,(R Z5476 u91 91),Z1302,Z1302⟩,⟨(R u57 Z2102 57),Z6666,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3010 57),Z7689,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4825 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1500,(R Z5709 u109 109),Z1500,Z1500⟩,⟨Z2321,Z6986,Z2321,Z2321⟩,Z3375⟩,⟨⟨Z938,(R (R Z5112 u60 60) u124 124),Z938,Z938⟩,⟨Z1680,(R (R (R (R Z5832 u60 60) u109 109) u120 120) u124 124),Z1680,Z1680⟩,⟨Z2646,(R Z7226 u64 64),Z2646,Z2646⟩,Z3595⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3854,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1153,Z5339,Z1153,Z1153⟩,⟨(R u110 Z1964 110),(R Z6338 u16 16),(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨(R u117 Z2847 117),(R (R Z7478 u16 16) u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4682 u60 60) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1336,(R (R Z5529 u60 60) u124 124),Z1336,Z1336⟩,⟨(R u110 Z2169 110),(R Z6781 u16 16),(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨Z3158,(R Z7747 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z658,(R (R Z4864 u78 78) u120 120),Z658,Z658⟩,⟨Z1517,(R (R Z5740 u60 60) u124 124),Z1517,Z1517⟩,⟨(R u112 Z2432 112),(R Z7035 u64 64),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3451⟩,⟨⟨(R u4 Z984 4),(R (R Z5162 u60 60) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1755,(R (R (R Z5870 u60 60) u120 120) u124 124),Z1755,Z1755⟩,⟨(R (R Z2713 u120 120) u124 124),(R Z7286 u64 64),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3713,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1043 53),(R Z5204 u120 120),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1822 4),(R Z6100 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2740 117),(R Z7369 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z242,(R (R Z4033 u78 78) u120 120),Z242,Z242⟩,⟨(R u32 Z1184 32),(R (R Z5405 u60 60) u124 124),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2016,Z6453,Z2016,Z2016⟩,⟨(R u121 Z2930 121),Z7586,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z476,(R (R Z4780 u78 78) u120 120),Z476,Z476⟩,⟨(R u32 Z1399 32),(R Z5583 u120 120),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2223,(R Z6886 u16 16),Z2223,Z2223⟩,⟨Z3244,(R Z7816 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4899 u78 78) u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u32 (R u15 Z1561 15) 32),(R (R Z5780 u60 60) u124 124),(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7117 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3528⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3756,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1098,(R (R Z5265 u60 60) u124 124),Z1098,Z1098⟩,⟨(R u68 Z1860 68),Z6194,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2758 53),(R Z7428 u16 16),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u15 Z290 15),(R (R Z4302 u60 60) u124 124),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R u57 Z1242 57),(R Z5443 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2055 u48 48),(R Z6566 u64 64),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2952 57),Z7647,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4804 u78 78) u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1474,(R (R Z5683 u109 109) u120 120),Z1474,Z1474⟩,⟨(R Z2264 u48 48),(R Z6940 u16 16),(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3331⟩,⟨⟨Z888,(R (R Z5085 u60 60) u124 124),Z888,Z888⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z5811 u60 60) u120 120) u124 124),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2605,Z7185,Z2605,Z2605⟩,Z3572⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3803,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1125,(R Z5309 u120 120),Z1125,Z1125⟩,⟨Z1928,(R Z6290 u64 64),Z1928,Z1928⟩,⟨(R u53 Z2809 53),(R Z7459 u16 16),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4542 u60 60) u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1313,(R (R Z5483 u91 91) u109 109),Z1313,Z1313⟩,⟨(R u121 Z2123 121),Z6702,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3014 57),(R Z7704 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z603 15),(R (R (R Z4846 u60 60) u78 78) u124 124),(R u15 Z603 15),(R u15 Z603 15)⟩,⟨(R u32 Z1504 32),Z5716,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u110 Z2391 110),(R Z7000 u64 64),(R u110 Z2391 110),(R u110 Z2391 110)⟩,Z3385⟩,⟨⟨Z956,(R Z5134 u120 120),Z956,Z956⟩,⟨(R u65 Z1700 65),(R (R (R Z5836 u60 60) u109 109) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2659,Z7239,Z2659,Z2659⟩,Z3615⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3873,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1158,Z5362,Z1158,Z1158⟩,⟨(R u110 Z1970 110),Z6350,(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨Z2878,(R (R Z7487 u16 16) u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4722 u60 60) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1340,Z5542,Z1340,Z1340⟩,⟨Z2177,(R Z6787 u16 16),Z2177,Z2177⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7762 u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z676 u16 16) u46 46),(R (R Z4872 u78 78) u120 120),(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨Z1531,(R Z5748 u120 120),Z1531,Z1531⟩,⟨(R u112 (R u110 Z2481 110) 112),(R Z7052 u64 64),(R u112 (R u110 Z2481 110) 112),(R u112 (R u110 Z2481 110) 112)⟩,Z3458⟩,⟨⟨(R u4 Z990 4),(R (R Z5168 u109 109) u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1763,(R Z5970 u16 16),Z1763,Z1763⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z7295 u16 16),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3722,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1064 117),(R (R Z5214 u91 91) u109 109),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1831 4),Z6122,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2745 117),(R Z7387 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z249,(R Z4048 u78 78),Z249,Z249⟩,⟨(R u32 Z1202 32),Z5410,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2023,Z6458,Z2023,Z2023⟩,⟨(R u121 Z2934 121),(R Z7626 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4785 u78 78),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),Z5654,(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2230,(R Z6902 u16 16),Z2230,Z2230⟩,⟨Z3256,(R Z7826 u64 64),Z3256,Z3256⟩⟩,⟨⟨(R u1 Z819 1),(R Z4903 u78 78),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u15 Z1565 15),(R (R Z5786 u60 60) u124 124),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7127 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3534⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3780,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1103,(R Z5277 u109 109),Z1103,Z1103⟩,⟨Z1871,Z6210,Z1871,Z1871⟩,⟨(R u53 Z2762 53),(R Z7434 u16 16),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z323,Z4309,Z323,Z323⟩,⟨(R u121 Z1270 121),(R Z5453 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u112 Z2071 112),(R Z6626 u64 64),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 Z2956 57),(R Z7659 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4811 u78 78) u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1481,Z5697,Z1481,Z1481⟩,⟨(R u112 Z2269 112),Z6949,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3341⟩,⟨⟨Z908,(R Z5092 u91 91),Z908,Z908⟩,⟨(R u32 Z1617 32),(R (R Z5815 u60 60) u124 124),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2610,(R Z7192 u16 16),Z2610,Z2610⟩,Z3579⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3826,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1129,(R Z5317 u91 91),Z1129,Z1129⟩,⟨(R Z1949 u46 46),(R Z6306 u16 16),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2819 53),(R Z7465 u16 16),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4578 u60 60) u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1320,(R (R (R Z5500 u60 60) u91 91) u124 124),Z1320,Z1320⟩,⟨Z2145,(R Z6730 u64 64),Z2145,Z2145⟩,⟨(R u121 Z3039 121),Z7715,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z4851 u78 78) u109 109),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1509,(R Z5721 u120 120),Z1509,Z1509⟩,⟨Z2413,Z7010,Z2413,Z2413⟩,Z3417⟩,⟨⟨(R Z968 u91 91),(R (R Z5145 u60 60) u124 124),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1718,(R Z5859 u120 120),Z1718,Z1718⟩,⟨Z2666,Z7246,Z2666,Z2666⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3877,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1164,(R Z5374 u109 109),Z1164,Z1164⟩,⟨Z1984,Z6390,Z1984,Z1984⟩,⟨(R Z2883 u64 64),(R Z7511 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4753 u78 78) u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1347,Z5550,Z1347,Z1347⟩,⟨Z2182,Z6819,Z2182,Z2182⟩,⟨(R u110 Z3200 110),(R Z7775 u64 64),(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩,⟨⟨(R u15 Z718 15),(R (R (R Z4879 u78 78) u109 109) u120 120),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5753 u109 109),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u112 Z2489 112),(R Z7069 u16 16),(R u112 Z2489 112),(R u112 Z2489 112)⟩,Z3464⟩,⟨⟨(R u68 Z1006 68),(R Z5179 u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1782,Z6018,Z1782,Z1782⟩,⟨(R u53 Z2724 53),(R Z7301 u16 16),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3688,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1015 68),Z5186,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1808,Z6054,Z1808,Z1808⟩,⟨(R u53 Z2731 53),(R Z7331 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3882,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1176,(R Z5386 u120 120),Z1176,Z1176⟩,⟨Z2003,Z6410,Z2003,Z2003⟩,⟨(R u57 Z2920 57),(R Z7565 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z452,(R Z4759 u78 78),Z452,Z452⟩,⟨Z1363,(R (R (R Z5563 u60 60) u109 109) u124 124),Z1363,Z1363⟩,⟨Z2196,(R Z6838 u64 64),Z2196,Z2196⟩,⟨(R Z3232 u64 64),(R Z7796 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u15 Z723 15),(R (R (R Z4891 u60 60) u78 78) u124 124),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u32 Z1554 32),(R Z5762 u109 109),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u112 (R u110 Z2494 110) 112),(R Z7076 u16 16),(R u112 (R u110 Z2494 110) 112),(R u112 (R u110 Z2494 110) 112)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3732,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1081,(R (R Z5232 u60 60) u124 124),Z1081,Z1081⟩,⟨(R u4 Z1838 4),Z6150,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2751 117),(R Z7399 u16 16),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z270,Z4198,Z270,Z270⟩,⟨(R (R Z1230 u96 96) u120 120),Z5417,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2028,(R Z6492 u64 64),Z2028,Z2028⟩,⟨(R u121 Z2940 121),Z7635,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4793 u78 78),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1447,(R Z5668 u120 120),Z1447,Z1447⟩,⟨Z2236,(R Z6916 u64 64),Z2236,Z2236⟩,⟨Z3261,(R Z7848 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u65 Z851 65),(R Z5065 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u15 Z1570 15),(R (R (R Z5793 u60 60) u109 109) u124 124),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2582,Z7155,Z2582,Z2582⟩,Z3543⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3787,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1115,(R (R Z5288 u109 109) u120 120),Z1115,Z1115⟩,⟨(R u117 Z1900 117),(R Z6236 u16 16),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2787 117),(R Z7445 u16 16),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4350 u91 91),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1288,(R (R (R Z5470 u60 60) u91 91) u124 124),Z1288,Z1288⟩,⟨(R u57 Z2095 57),(R Z6650 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2981 121),(R Z7686 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4822 u78 78) u120 120),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1497,(R (R Z5705 u60 60) u124 124),Z1497,Z1497⟩,⟨(R Z2318 u46 46),Z6982,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3357⟩,⟨⟨Z916,Z5105,Z916,Z916⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R Z5827 u109 109),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨Z2635,(R Z7199 u16 16),Z2635,Z2635⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3835,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1146,(R Z5332 u109 109),Z1146,Z1146⟩,⟨(R u110 Z1961 110),(R Z6322 u16 16),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u117 Z2844 117),(R Z7474 u16 16),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z378 68),(R (R (R Z4637 u60 60) u109 109) u124 124),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1331,(R (R (R Z5507 u60 60) u91 91) u124 124),Z1331,Z1331⟩,⟨(R u110 Z2163 110),(R Z6764 u16 16),(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7731 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4859 u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u32 Z1514 32),(R (R (R Z5729 u60 60) u109 109) u124 124),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u15 Z2419 15),(R Z7026 u64 64),(R u15 Z2419 15),(R u15 Z2419 15)⟩,Z3428⟩,⟨⟨(R u4 Z978 4),(R Z5157 u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1738,(R (R Z5866 u60 60) u124 124),Z1738,Z1738⟩,⟨Z2679,(R Z7277 u64 64),Z2679,Z2679⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3696,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u53 Z1032 53),(R (R Z5190 u60 60) u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1816,Z6090,Z1816,Z1816⟩,⟨(R u117 Z2737 117),(R Z7352 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z225,Z3886,Z225,Z225⟩,⟨Z1180,(R (R (R Z5394 u60 60) u109 109) u124 124),Z1180,Z1180⟩,⟨Z2009,Z6442,Z2009,Z2009⟩,⟨(R u57 Z2927 57),Z7576,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z462,(R (R (R Z4765 u60 60) u78 78) u124 124),Z462,Z462⟩,⟨Z1394,(R (R Z5578 u60 60) u124 124),Z1394,Z1394⟩,⟨Z2215,Z6875,Z2215,Z2215⟩,⟨Z3237,Z7805,Z3237,Z3237⟩⟩,⟨⟨(R (R u15 Z728 15) u16 16),(R Z4896 u78 78),(R (R u15 Z728 15) u16 16),(R (R u15 Z728 15) u16 16)⟩,⟨(R u32 Z1558 32),(R Z5775 u120 120),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u112 Z2505 112),Z7085,(R u112 Z2505 112),(R u112 Z2505 112)⟩,Z3498⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3738,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1093,(R (R Z5255 u60 60) u124 124),Z1093,Z1093⟩,⟨(R u68 Z1854 68),Z6172,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2755 53),(R Z7424 u16 16),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z280 u78 78),Z4258,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R (R Z5428 u60 60) u91 91) u124 124),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2034,Z6550,Z2034,Z2034⟩,⟨(R u121 Z2945 121),Z7644,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z546,(R Z4798 u78 78),Z546,Z546⟩,⟨Z1471,(R Z5676 u120 120),Z1471,Z1471⟩,⟨Z2240,(R Z6935 u16 16),Z2240,Z2240⟩,Z3317⟩,⟨⟨Z882,Z5076,Z882,Z882⟩,⟨Z1594,(R (R Z5804 u60 60) u124 124),Z1594,Z1594⟩,⟨Z2600,(R Z7171 u64 64),Z2600,Z2600⟩,Z3566⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3797,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1122,(R (R Z5304 u60 60) u124 124),Z1122,Z1122⟩,⟨(R u117 Z1913 117),Z6274,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2806,(R Z7455 u16 16),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z341 4),Z4382,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1305,(R (R (R Z5478 u60 60) u91 91) u124 124),Z1305,Z1305⟩,⟨(R u121 Z2112 121),(R Z6670 u64 64),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3011 57),Z7692,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4839 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1501 32),(R Z5713 u120 120),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u112 (R u110 Z2385 110) 112),Z6989,(R u112 (R u110 Z2385 110) 112),(R u112 (R u110 Z2385 110) 112)⟩,Z3376⟩,⟨⟨Z940,Z5113,Z940,Z940⟩,⟨(R u65 Z1689 65),(R (R Z5833 u109 109) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2647,Z7228,Z2647,Z2647⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3861,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1154,(R Z5355 u109 109),Z1154,Z1154⟩,⟨(R u110 Z1965 110),(R Z6340 u16 16),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u117 Z2848 117),(R Z7481 u16 16),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4683 u60 60) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1337,Z5531,Z1337,Z1337⟩,⟨(R u110 Z2173 110),(R Z6782 u16 16),(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7753 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z660,(R (R (R Z4865 u60 60) u78 78) u124 124),Z660,Z660⟩,⟨Z1518,(R Z5743 u120 120),Z1518,Z1518⟩,⟨(R u112 Z2433 112),(R Z7036 u64 64),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3454⟩,⟨⟨(R u4 Z986 4),Z5163,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1760,(R Z5871 u120 120),Z1760,Z1760⟩,⟨(R (R Z2714 u120 120) u124 124),(R Z7291 u64 64),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3718,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1053 117),(R (R Z5205 u60 60) u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1825 4),(R Z6110 u16 16),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2741 117),(R Z7376 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z243,(R (R Z4035 u78 78) u120 120),Z243,Z243⟩,⟨Z1186,Z5407,Z1186,Z1186⟩,⟨Z2018,Z6454,Z2018,Z2018⟩,⟨(R u121 Z2931 121),(R Z7587 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z487 u78 78),(R (R (R Z4781 u60 60) u78 78) u124 124),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u32 Z1400 32),(R (R Z5584 u60 60) u124 124),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2224,Z6891,Z2224,Z2224⟩,⟨Z3246,(R Z7817 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R Z4900 u78 78) u120 120),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u32 Z1562 32),Z5782,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7118,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3530⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3763,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1100,Z5266,Z1100,Z1100⟩,⟨(R u68 Z1862 68),Z6198,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2759 53),(R Z7429 u16 16),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u15 Z301 15),(R (R Z4303 u60 60) u124 124),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u57 Z1248 57),(R Z5445 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u112 Z2058 112),(R Z6568 u64 64),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 Z2953 57),Z7649,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4805 u78 78) u91 91) u109 109),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1475,(R (R (R Z5684 u60 60) u109 109) u124 124),Z1475,Z1475⟩,⟨(R Z2266 u60 60),(R Z6943 u16 16),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3333⟩,⟨⟨Z897,Z5086,Z897,Z897⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5812 u120 120),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2606,(R Z7187 u64 64),Z2606,Z2606⟩,Z3574⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3806,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1126,(R (R Z5310 u60 60) u124 124),Z1126,Z1126⟩,⟨Z1937,(R Z6294 u16 16),Z1937,Z1937⟩,⟨(R u53 Z2810 53),(R (R Z7460 u16 16) u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4554,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1314,(R (R (R (R Z5485 u60 60) u91 91) u109 109) u124 124),Z1314,Z1314⟩,⟨(R u121 Z2125 121),(R Z6706 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3015 57),(R Z7711 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z609,(R Z4847 u78 78),Z609,Z609⟩,⟨Z1505,(R Z5717 u109 109),Z1505,Z1505⟩,⟨(R u110 (R (R Z2399 u78 78) u109 109) 110),Z7006,(R u110 (R (R Z2399 u78 78) u109 109) 110),(R u110 (R (R Z2399 u78 78) u109 109) 110)⟩,Z3412⟩,⟨⟨(R Z964 u91 91),(R (R Z5135 u60 60) u124 124),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u65 Z1703 65),(R Z5837 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2660,Z7241,Z2660,Z2660⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3874,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1161,(R Z5369 u120 120),Z1161,Z1161⟩,⟨Z1973,Z6354,Z1973,Z1973⟩,⟨(R Z2880 u64 64),(R (R Z7488 u16 16) u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4726 u60 60) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1342,(R Z5543 u109 109),Z1342,Z1342⟩,⟨Z2178,(R Z6788 u16 16),Z2178,Z2178⟩,⟨(R Z3183 u46 46),Z7766,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R (R Z678 u16 16) u46 46),(R (R (R Z4873 u60 60) u78 78) u124 124),(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨Z1533,(R (R Z5750 u60 60) u124 124),Z1533,Z1533⟩,⟨(R u112 (R u110 Z2482 110) 112),(R Z7053 u16 16),(R u112 (R u110 Z2482 110) 112),(R u112 (R u110 Z2482 110) 112)⟩,Z3460⟩,⟨⟨(R u68 Z999 68),(R (R (R Z5169 u60 60) u109 109) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1764,Z6002,Z1764,Z1764⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z7296 u16 16),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3725,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1065 117),(R (R (R Z5219 u60 60) u91 91) u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1833 4),Z6126,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2747 117),Z7389,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z250,Z4122,Z250,Z250⟩,⟨Z1205,(R (R (R Z5412 u60 60) u120 120) u124 124),Z1205,Z1205⟩,⟨Z2024,Z6470,Z2024,Z2024⟩,⟨(R u121 Z2936 121),(R Z7631 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z493,(R Z4787 u78 78),Z493,Z493⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5659 u120 120),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2232,Z6904,Z2232,Z2232⟩,⟨Z3257,(R Z7831 u64 64),Z3257,Z3257⟩⟩,⟨⟨(R u65 Z840 65),Z5057,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1566,(R (R Z5787 u60 60) u124 124),Z1566,Z1566⟩,⟨Z2560,Z7134,Z2560,Z2560⟩,Z3536⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3782,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1108,(R Z5281 u120 120),Z1108,Z1108⟩,⟨(R u53 Z1874 53),Z6214,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2763 53),(R Z7435 u16 16),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z328 u79 79),Z4311,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u121 Z1271 121),(R (R Z5456 u91 91) u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2079 u120 120),Z6630,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2977 121),(R Z7666 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4812 u78 78) u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1484,(R (R Z5699 u60 60) u124 124),Z1484,Z1484⟩,⟨Z2270,(R Z6958 u64 64),Z2270,Z2270⟩,Z3351⟩,⟨⟨Z911,(R (R Z5094 u91 91) u109 109),Z911,Z911⟩,⟨(R u32 (R Z1627 u16 16) 32),Z5816,(R u32 (R Z1627 u16 16) 32),(R u32 (R Z1627 u16 16) 32)⟩,⟨Z2611,(R Z7193 u16 16),Z2611,Z2611⟩,Z3582⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3827,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1130,(R (R Z5319 u91 91) u109 109),Z1130,Z1130⟩,⟨(R u110 Z1952 110),(R Z6310 u16 16),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u53 Z2820 53),(R (R Z7467 u16 16) u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4579 u60 60) u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1325,(R Z5501 u91 91),Z1325,Z1325⟩,⟨Z2151,(R Z6733 u16 16),Z2151,Z2151⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7720,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z624,(R (R Z4855 u78 78) u120 120),Z624,Z624⟩,⟨Z1510,(R (R Z5722 u60 60) u124 124),Z1510,Z1510⟩,⟨(R u15 Z2414 15),Z7013,(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3420⟩,⟨⟨(R Z969 u91 91),(R Z5149 u109 109),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1724,(R (R Z5860 u60 60) u124 124),Z1724,Z1724⟩,⟨Z2667,(R Z7247 u64 64),Z2667,Z2667⟩,Z3625⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3878,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1166,(R Z5378 u120 120),Z1166,Z1166⟩,⟨Z1986,Z6394,Z1986,Z1986⟩,⟨(R u57 Z2914 57),Z7514,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4754 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1348,(R Z5551 u109 109),Z1348,Z1348⟩,⟨Z2186,Z6821,Z2186,Z2186⟩,⟨(R u110 Z3203 110),(R Z7781 u64 64),(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩,⟨⟨(R u15 Z719 15),(R (R (R (R Z4880 u60 60) u78 78) u109 109) u124 124),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5757 u120 120),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u112 Z2490 112),(R Z7070 u16 16),(R u112 Z2490 112),(R u112 Z2490 112)⟩,Z3465⟩,⟨⟨(R u68 Z1008 68),(R (R Z5180 u60 60) u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1787,(R Z6026 u64 64),Z1787,Z1787⟩,⟨(R u53 Z2725 53),(R Z7302 u16 16),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3682⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28815 ok28815)

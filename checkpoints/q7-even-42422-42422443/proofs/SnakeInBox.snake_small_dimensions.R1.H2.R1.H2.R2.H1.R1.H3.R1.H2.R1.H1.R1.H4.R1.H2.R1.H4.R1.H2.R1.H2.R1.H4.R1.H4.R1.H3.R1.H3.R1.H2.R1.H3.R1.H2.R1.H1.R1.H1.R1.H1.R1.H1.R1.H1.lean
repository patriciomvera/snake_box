import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s34621 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359091) (lf 7674584209669826576410) (lf 90117)) (node (lf 3825606697) (lf 102265185402938) (lf 1153043564893814872) (lf 3825606697)) (node (lf 44535523106831) (lf 17046683748) (lf 44535523106831) (lf 44535523106831)) (node (lf 679987) (lf 1044925282898968588) (lf 679987) (lf 679987))) (node (node (lf 1646737) (lf 360455) (lf 990899676335603744) (lf 1646737)) (node (lf 1466419) (lf 14630469676) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 1022425976996937748) (lf 48934106488855) (lf 48934106488855)) (node (lf 1024123) (lf 1153011674090078222) (lf 1024123) (lf 1024123))) (node (node (lf 14161240211) (lf 1080963975053443126) (lf 7969840207837843128358) (lf 14161240211)) (node (lf 94905178124558541550665770) (lf 1135007169977434164) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1810651) (lf 1022435873675477028) (lf 1810651) (lf 1810651)) (node (lf 3244303) (lf 6125057704176870785044) (lf 3244303) (lf 3244303))) (node (node (lf 12684845197) (lf 1089638) (lf 936852081955291196) (lf 12684845197)) (node (lf 963880284776317062) (lf 9298122885732774887482) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1859787) (lf 114355853721662) (lf 1859787) (lf 1859787)) (node (lf 3277119) (lf 828744798566613014) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597573) (lf 3416479) (lf 1153042461221421082) (lf 1597573)) (node (lf 3959775243) (lf 16912728188) (lf 3959775243) (lf 3959775243)) (node (lf 132505178579145) (lf 1135039055815114854) (lf 132505178579145) (lf 132505178579145)) (node (lf 1728691) (lf 1044938477038698508) (lf 1728691) (lf 1728691))) (node (node (lf 10403045515) (lf 819750798753185838) (lf 747687702258040868) (lf 10403045515)) (node (lf 64324987297813) (lf 95662746533934) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804653068487) (lf 1022425977131155478) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445872513900345000124) (lf 846754799432466446) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 118209782161559) (lf 1080966174076698682) (lf 1153022671488221232) (lf 118209782161559)) (node (lf 68723570810925) (lf 1144031961552699444) (lf 68723570810925) (lf 68723570810925)) (node (lf 122610245099679) (lf 140752723427366) (lf 122610245099679) (lf 122610245099679)) (node (lf 3162395) (lf 8117360107336654782484) (lf 3162395) (lf 3162395))) (node (node (lf 122606218043535) (lf 138547391594596) (lf 8191291220809935880252) (lf 122606218043535)) (node (lf 15638012101) (lf 13690847308) (lf 15638012101) (lf 15638012101)) (node (lf 7315497005) (lf 1022439174492110918) (lf 7315497005) (lf 7315497005)) (node (lf 3440975) (lf 6936723451720333836310) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1155205) (lf 10604306484) (lf 127554489204768) (lf 1155205)) (node (lf 34637904994343) (lf 5234917420) (lf 34637904994343) (lf 34637904994343)) (node (lf 14698602707) (lf 1022425976460066828) (lf 14698602707) (lf 14698602707)) (node (lf 8121147447) (lf 1044957168736649228) (lf 8121147447) (lf 8121147447))) (node (node (lf 1215997189164187654) (lf 1135002772669693998) (lf 7969840206738331500580) (lf 1215997189164187654)) (node (lf 100617327796375) (lf 112161863598126) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711885015) (lf 1022435873004388378) (lf 16711885015) (lf 16711885015)) (node (lf 1148555360443678942) (lf 8191291195521168441358) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 5972893717) (lf 117656804573262) (lf 8191291214212866113584) (lf 5972893717)) (node (lf 12617973936) (lf 1135043453861691444) (lf 12617973936) (lf 12617973936)) (node (lf 13134604257418382426148) (lf 140754334122032) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3440941) (lf 936830091722735636) (lf 3440941) (lf 3440941))) (node (node (lf 11476983971) (lf 102265185058860) (lf 140751447654462) (lf 11476983971)) (node (lf 14698504331) (lf 1135026961187029070) (lf 14698504331) (lf 14698504331)) (node (lf 17114734831) (lf 138004280361054) (lf 17114734831) (lf 17114734831)) (node (lf 3391835) (lf 1044936278686498838) (lf 3391835) (lf 3391835)))) (node (node (node (lf 598021) (lf 139648581017726) (lf 140749836845088) (lf 598021)) (node (lf 1071953480082833550) (lf 1116994970222805036) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14832672917) (lf 1022435872199081998) (lf 14832672917) (lf 14832672917)) (node (lf 1693419988130136120) (lf 7305586271203111387150) (lf 1693419988130136120) (lf 1693419988130136120))) (node (node (lf 14027202705) (lf 136348368306228) (lf 1044956070835617828) (lf 14027202705)) (node (lf 11511025036863824265240) (lf 9298140893534214635566) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 104576584825608357357895706) (lf 124809468690464) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3514795) (lf 1153003977911222292) (lf 3514795) (lf 3514795))) (node (node (lf 10671579283) (lf 14362386518) (lf 999900278654746680) (lf 10671579283)) (node (lf 13490495683) (lf 131953610063926) (lf 13490495683) (lf 13490495683)) (node (lf 893003) (lf 1022424880169648188) (lf 893003) (lf 893003)) (node (lf 3408183) (lf 1153035863748902932) (lf 3408183) (lf 3408183))) (node (node (lf 88859811084653856798556166) (lf 11678236718) (lf 8117504250012521594950) (lf 88859811084653856798556166)) (node (lf 114912724082829) (lf 138552827412566) (lf 114912724082829) (lf 114912724082829)) (node (lf 141303419314353) (lf 6789077436038792790028) (lf 141303419314353) (lf 141303419314353)) (node (lf 3408231) (lf 7674737329858134196246) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 155655) (lf 3506547) (lf 7674674281662374150170) (lf 155655)) (node (lf 15637749927) (lf 13691502668) (lf 15637749927) (lf 15637749927)) (node (lf 52232104501263) (lf 17046683750) (lf 52232104501263) (lf 52232104501263)) (node (lf 2007267) (lf 7674638245168773726220) (lf 2007267) (lf 2007267))) (node (node (lf 7379454317793767374980) (lf 6845464583) (lf 127556636950560) (lf 7379454317793767374980)) (node (lf 3959873587) (lf 835628) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151174) (lf 127558583746580) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2072827) (lf 8117315068041846112270) (lf 2072827) (lf 2072827))) (node (node (lf 10182836929063844724740) (lf 1144014369836744758) (lf 990883183661137958) (lf 10182836929063844724740)) (node (lf 94905178124557991190806554) (lf 1080966172666970164) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16980353229) (lf 140754334023716) (lf 16980353229) (lf 16980353229)) (node (lf 3178773) (lf 7674584206371291693076) (lf 3178773) (lf 3178773))) (node (node (lf 14832279693) (lf 16644087928) (lf 127555965796412) (lf 14832279693)) (node (lf 4899528773) (lf 12483067962) (lf 4899528773) (lf 4899528773)) (node (lf 1663147) (lf 17181925438) (lf 1663147) (lf 1663147)) (node (lf 3195205) (lf 972859988789952534) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597575) (lf 3539325) (lf 828752495148040224) (lf 1597575)) (node (lf 12550758563) (lf 139648580960356) (lf 12550758563) (lf 12550758563)) (node (lf 1080978823225868432) (lf 1022395190134030348) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8121131109) (lf 140746884104204) (lf 8121131109) (lf 8121131109))) (node (node (lf 13624369291) (lf 95666571952174) (lf 6936768495413189017636) (lf 13624369291)) (node (lf 1499191) (lf 95664222928942) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571270) (lf 127558583762966) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14093884496544902529118) (lf 1044938477172916238) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 6715326495144419672198) (lf 1144016568860000314) (lf 8191201142220318539824) (lf 6715326495144419672198)) (node (lf 2072765) (lf 819252) (lf 2072765) (lf 2072765)) (node (lf 122610177982622) (lf 1022420481317765168) (lf 122610177982622) (lf 122610177982622)) (node (lf 3244321) (lf 828743699457835028) (lf 3244321) (lf 3244321))) (node (node (lf 122056462254222) (lf 138547525812326) (lf 8191327249606954909756) (lf 122056462254222)) (node (lf 8560262142083443769540) (lf 13691043916) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 138554573168844) (lf 1022438075651555408) (lf 138554573168844) (lf 138554573168844)) (node (lf 3211601) (lf 1153012774138593302) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1105927) (lf 10604306510) (lf 936845484885409824) (lf 1105927)) (node (lf 34637770711055) (lf 138546787024940) (lf 34637770711055) (lf 34637770711055)) (node (lf 14832836819) (lf 127558583681036) (lf 14832836819) (lf 14832836819)) (node (lf 7986798679) (lf 666610812324053006) (lf 7986798679) (lf 7986798679))) (node (node (lf 96217938927759) (lf 102263507337268) (lf 1153024869706203172) (lf 96217938927759)) (node (lf 1107986675685277846) (lf 95664223141934) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 16711885001) (lf 124805575901216) (lf 16711885001) (lf 16711885001)) (node (lf 17249067249) (lf 1153042460416114702) (lf 17249067249) (lf 17249067249))) (node (node (lf 10268893333) (lf 1105998) (lf 1153042462697816112) (lf 10268893333)) (node (lf 140750106329264) (lf 9297996782744185028662) (lf 140750106329264) (lf 140750106329264)) (node (lf 108203214782563297027211302) (lf 1022424879901212728) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3440943) (lf 140747420975124) (lf 3440943) (lf 3440943))) (node (node (lf 55528894308389) (lf 119857371365420) (lf 17181769790) (lf 55528894308389)) (node (lf 51132727140427) (lf 16643981390) (lf 51132727140427) (lf 51132727140427)) (node (lf 1657386792662171728) (lf 6936615359831718608908) (lf 1657386792662171728) (lf 1657386792662171728)) (node (lf 3195229) (lf 7305757412386998288406) (lf 3195229) (lf 3195229)))) (node (node (node (lf 9740205152083657146372) (lf 8925904940) (lf 936852081955274784) (lf 9740205152083657146372)) (node (lf 62125695688745) (lf 112157031759916) (lf 62125695688745) (lf 62125695688745)) (node (lf 990910679371776148) (lf 140754333843470) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 136905641238713) (lf 7674539167076483022862) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1812111379) (lf 837769595174993974) (lf 792724798043455526) (lf 1812111379)) (node (lf 12416639129) (lf 136351119769646) (lf 12416639129) (lf 12416639129)) (node (lf 122610245066907) (lf 1022408385884373028) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227913) (lf 1044919785877618708) (lf 3227913) (lf 3227913))) (node (node (lf 12550627475) (lf 117656670486614) (lf 1044943977549709368) (lf 12550627475)) (node (lf 1630279) (lf 1135007169977810998) (lf 1630279) (lf 1630279)) (node (lf 811083) (lf 972880880249536572) (lf 811083) (lf 811083)) (node (lf 3178809) (lf 1044957169273520148) (lf 3178809) (lf 3178809))) (node (node (lf 100617059360931) (lf 102265185058868) (lf 1153040265150922822) (lf 100617059360931)) (node (lf 114912724033677) (lf 14630551642) (lf 114912724033677) (lf 114912724033677)) (node (lf 9445818464107210014896) (lf 1044919785340747788) (lf 9445818464107210014896) (lf 9445818464107210014896)) (node (lf 3359083) (lf 1044956069896093718) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 286731) (lf 3408249) (lf 8117414153830718210074) (lf 286731)) (node (lf 12416589993) (lf 138549069316174) (lf 12416589993) (lf 12416589993)) (node (lf 1712209) (lf 138555109113976) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 8191183108030599725068) (lf 2023651) (lf 2023651))) (node (node (lf 5033271307) (lf 136348368306220) (lf 127557308121120) (lf 5033271307)) (node (lf 12550824099) (lf 17046683692) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881991) (lf 124804636344342) (lf 122610110881991) (lf 122610110881991)) (node (lf 2072701) (lf 7674638246268285353998) (lf 2072701) (lf 2072701))) (node (node (lf 1253525) (lf 102263641718842) (lf 8117504232420335550502) (lf 1253525)) (node (lf 1126003273486450842) (lf 13690830900) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1826911) (lf 124805710331942) (lf 1826911) (lf 1826911)) (node (lf 3293461) (lf 6789149498030877360148) (lf 3293461) (lf 3293461))) (node (node (lf 120956615032972) (lf 16912449543) (lf 8191237177614407335996) (lf 120956615032972)) (node (lf 5973286981) (lf 138550948364346) (lf 5973286981) (lf 5973286981)) (node (lf 8389533805) (lf 1022438074846249028) (lf 8389533805) (lf 8389533805)) (node (lf 3342661) (lf 140747554947094) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1335443) (lf 3441023) (lf 999889283538255904) (lf 1335443)) (node (lf 26941055082509) (lf 963865983540641836) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 124803965255692) (lf 1728595) (lf 1728595)) (node (lf 7852564533) (lf 1153029266142167052) (lf 7852564533) (lf 7852564533))) (node (node (lf 1207006482449645572) (lf 11677319175) (lf 1044931881579446308) (lf 1207006482449645572)) (node (lf 31339772698647) (lf 100067235512366) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061472918) (lf 1022413882771505178) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 115457101795695841518534718) (lf 999877188910563342) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 7896026205551422750854) (lf 13690830855) (lf 140749300023344) (lf 7896026205551422750854)) (node (lf 69823216672815) (lf 16912449588) (lf 69823216672815) (lf 69823216672815)) (node (lf 827491) (lf 1022431476434206768) (lf 827491) (lf 827491)) (node (lf 3195173) (lf 1044936278552281108) (lf 3195173) (lf 3195173))) (node (node (lf 2359329) (lf 1144046255673950320) (lf 1044956072446230588) (lf 2359329)) (node (lf 6107537483) (lf 139651667968076) (lf 6107537483) (lf 6107537483)) (node (lf 7584211023) (lf 140751448006736) (lf 7584211023) (lf 7584211023)) (node (lf 3424599) (lf 1044931880639922198) (lf 3424599) (lf 3424599)))) (node (node (node (lf 581639) (lf 1294343) (lf 140749299908640) (lf 581639)) (node (lf 97318524510351) (lf 963870381587218476) (lf 97318524510351) (lf 97318524510351)) (node (lf 14161584277) (lf 1022399588314824718) (lf 14161584277) (lf 14161584277)) (node (lf 16712130775) (lf 8191020979543525720078) (lf 16712130775) (lf 16712130775))) (node (node (lf 783705509597364358) (lf 119855693643828) (lf 7674728330355460833316) (lf 783705509597364358)) (node (lf 1515577) (lf 1144009971320078382) (lf 1515577) (lf 1515577)) (node (lf 52233044189211) (lf 103360737280032) (lf 52233044189211) (lf 52233044189211)) (node (lf 17249018097) (lf 675621310113693716) (lf 17249018097) (lf 17249018097))) (node (node (lf 14563877013) (lf 131950321729614) (lf 7305757431078695960632) (lf 14563877013)) (node (lf 13624713411) (lf 100062403870774) (lf 13624713411) (lf 13624713411)) (node (lf 136355549880488) (lf 1022438074040942648) (lf 136355549880488) (lf 136355549880488)) (node (lf 3244337) (lf 1044942875622146068) (lf 3244337) (lf 3244337))) (node (node (lf 92370051022980) (lf 138549069316140) (lf 8191291225207982391364) (lf 92370051022980)) (node (lf 51132727140421) (lf 119861129461846) (lf 51132727140421) (lf 51132727140421)) (node (lf 1657386792527724592) (lf 6493920523659648335884) (lf 1657386792527724592) (lf 1657386792527724592)) (node (lf 3514795) (lf 8191201127926667378710) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1384583) (lf 102263507337260) (lf 127555965780000) (lf 1384583)) (node (lf 1369155862660481064) (lf 639020) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 1098999269854576788) (lf 1022407285298987028) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 136904835801273) (lf 846754799298019342) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10134659219) (lf 963870384741597238) (lf 6936804525309719674918) (lf 10134659219)) (node (lf 16711622825) (lf 1135002771931299886) (lf 16711622825) (lf 16711622825)) (node (lf 9224362949183415074970) (lf 846766896543399972) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178765) (lf 828743699054985236) (lf 3178765) (lf 3178765))) (node (node (lf 14698373275) (lf 14630838362) (lf 1044953873154506808) (lf 14698373275)) (node (lf 56630687948871) (lf 9372080996614564446262) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941731) (lf 999902478013808700) (lf 1941731) (lf 1941731)) (node (lf 3309881) (lf 6051225692985136201750) (lf 3309881) (lf 3309881))) (node (node (lf 819750800968704134) (lf 138549069316148) (lf 8117540284307098763344) (lf 819750800968704134)) (node (lf 130305886822541) (lf 138553095848026) (lf 130305886822541) (lf 130305886822541)) (node (lf 9445818463007429755056) (lf 127552744325132) (lf 9445818463007429755056) (lf 9445818463007429755056)) (node (lf 3506539) (lf 792718200034033690) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 140747823628314) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 1294436) (lf 1400875) (lf 1400875)) (node (lf 1513254010252525640) (lf 1135039055815114852) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 2056403) (lf 7305757406889440149516) (lf 2056403) (lf 2056403))) (node (node (lf 9597722763) (lf 138547525812268) (lf 127558247759904) (lf 9597722763)) (node (lf 33538930286629) (lf 1135039055815114796) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804250415255) (lf 1022418280549646358) (lf 135804250415255) (lf 135804250415255)) (node (lf 114852565098911132447113276) (lf 7674674275065304383502) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10256777027746147745798) (lf 12483354682) (lf 140753058971686) (lf 10256777027746147745798)) (node (lf 1548349) (lf 138546787237940) (lf 1548349) (lf 1548349)) (node (lf 69825364418639) (lf 1022431475763118118) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227927) (lf 1044926382947483668) (lf 3227927) (lf 3227927))) (node (node (lf 120958896734348) (lf 17046757502) (lf 8117459208518689669180) (lf 120958896734348)) (node (lf 14564270279) (lf 1135009369001066554) (lf 14564270279) (lf 14564270279)) (node (lf 7315693645) (lf 140754334285892) (lf 7315693645) (lf 7315693645)) (node (lf 3342663) (lf 6936714444521079078934) (lf 3342663) (lf 3342663)))) (node (node (node (lf 106501) (lf 10604290092) (lf 846767993437601824) (lf 106501)) (node (lf 90673421238057828838834188) (lf 1135002771930857516) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1761491) (lf 1022418279878557708) (lf 1761491) (lf 1761491)) (node (lf 2023543) (lf 1044949472155140108) (lf 2023543) (lf 2023543))) (node (node (lf 13758472331) (lf 95666437931054) (lf 7674674287159932289060) (lf 13758472331)) (node (lf 101717107957927) (lf 837765193437495342) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549287205854838808) (lf 124804905025562) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 9445881521099734106334) (lf 8117459183229922230286) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 3825410071) (lf 1080976069681348684) (lf 7674737344151785357360) (lf 3825410071)) (node (lf 12685090993) (lf 139646433263668) (lf 12685090993) (lf 12685090993)) (node (lf 1859779) (lf 127558583975984) (lf 1859779) (lf 1859779)) (node (lf 3211559) (lf 7969840197942238478356) (lf 3211559) (lf 3211559))) (node (node (lf 2617548835) (lf 1144052852877934716) (lf 140753059151932) (lf 2617548835)) (node (lf 13758980291) (lf 117654455763022) (lf 13758980291) (lf 13758980291)) (node (lf 7449927727) (lf 140754334449752) (lf 7449927727) (lf 7449927727)) (node (lf 3211609) (lf 7674674279463350894614) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1630343) (lf 131951999623280) (lf 936849882931986464) (lf 1630343)) (node (lf 792729753094504590) (lf 963872580610506796) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 16443449541) (lf 1022424877082640398) (lf 16443449541) (lf 16443449541)) (node (lf 16577650871) (lf 6051207674188580175886) (lf 16577650871) (lf 16577650871))) (node (node (lf 11879456911) (lf 1105972) (lf 8191291207615796346916) (lf 11879456911)) (node (lf 66524279136297) (lf 9298122879135705120814) (lf 66524279136297) (lf 66524279136297)) (node (lf 52232909840411) (lf 124807857881120) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227907) (lf 675621312126959636) (lf 3227907) (lf 3227907))) (node (node (lf 1270046982567772170) (lf 139646903238734) (lf 8191201146618365050936) (lf 1270046982567772170)) (node (lf 1613893) (lf 119858981978166) (lf 1613893) (lf 1613893)) (node (lf 1117024664621220008) (lf 140754334187576) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3424565) (lf 1153030366190682132) (lf 3424565) (lf 3424565))) (node (node (lf 1368103) (lf 837765198806204462) (lf 1153040265016705092) (lf 1368103)) (node (lf 51132458639373) (lf 14362116182) (lf 51132458639373) (lf 51132458639373)) (node (lf 132507057856689) (lf 1044916486805815308) (lf 132507057856689) (lf 132507057856689)) (node (lf 3457381) (lf 127553415659542) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1384581) (lf 117656670355500) (lf 15569764384) (lf 1384581)) (node (lf 132503030849681) (lf 139646433083436) (lf 132503030849681) (lf 132503030849681)) (node (lf 48934106587159) (lf 846758100450377748) (lf 48934106587159) (lf 48934106587159)) (node (lf 9187586568371679461560) (lf 738668408375377934) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10403111059) (lf 12214919222) (lf 1153022670817132582) (lf 10403111059)) (node (lf 34638710399003) (lf 9298276001523035996206) (lf 34638710399003) (lf 34638710399003)) (node (lf 191321265094732) (lf 1022424878559035428) (lf 191321265094732) (lf 191321265094732)) (node (lf 3293453) (lf 972858889278324756) (lf 3293453) (lf 3293453))) (node (node (lf 8043618172539877081226) (lf 1144034161046044762) (lf 1153043562746331192) (lf 8043618172539877081226)) (node (lf 98531217821735768159698950) (lf 1080966172667134010) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1958115) (lf 140750105632828) (lf 1958115) (lf 1958115)) (node (lf 3473723) (lf 1044919786011836438) (lf 3473723) (lf 3473723))) (node (node (lf 3288670247) (lf 12215107638) (lf 1153042464845299792) (lf 3288670247)) (node (lf 8707854109071898132620) (lf 835684) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974947) (lf 7231862344203410636812) (lf 974947) (lf 974947)) (node (lf 3408241) (lf 127553683849242) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 155653) (lf 3391859) (lf 1044925283838492698) (lf 155653)) (node (lf 11342766245) (lf 1116994972773449786) (lf 1044957174105358428) (lf 11342766245)) (node (lf 52232238784527) (lf 16107044966) (lf 52232238784527) (lf 52232238784527)) (node (lf 111830139851395718072385586) (lf 1153011673955860492) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1384601) (lf 1105964) (lf 999906875724562464) (lf 1384601)) (node (lf 3691421747) (lf 1080983764853276716) (lf 3691421747) (lf 3691421747)) (node (lf 52232641470487) (lf 1022431474555158548) (lf 52232641470487) (lf 52232641470487)) (node (lf 1040507) (lf 6936723447322287325198) (lf 1040507) (lf 1040507))) (node (node (lf 7748434236364146507923) (lf 1080963975187660854) (lf 8191201136722760400934) (lf 7748434236364146507923)) (node (lf 94905178124558541550665754) (lf 102259816349748) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053766861) (lf 1022438072698765348) (lf 139103053766861) (lf 139103053766861)) (node (lf 3260687) (lf 6493992585651732906004) (lf 3260687) (lf 3260687))) (node (node (lf 14832328845) (lf 1106022) (lf 972880879511126076) (lf 14832328845)) (node (lf 117661167575174) (lf 119859250413626) (lf 117661167575174) (lf 117661167575174)) (node (lf 1859755) (lf 124809065988158) (lf 1859755) (lf 1859755)) (node (lf 3350935) (lf 846759197344530454) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1138823) (lf 3441021) (lf 140753058873370) (lf 1138823)) (node (lf 11745452195) (lf 17046945918) (lf 11745452195) (lf 11745452195)) (node (lf 132505178579089) (lf 1144052852273938534) (lf 132505178579089) (lf 132505178579089)) (node (lf 9224480056518695862450) (lf 1153024868095590412) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11476787339) (lf 837765197128482862) (lf 7305658340891777351716) (lf 11476787339)) (node (lf 93091568025198314593337380) (lf 963865983540690990) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122609976533143) (lf 1022431474689376278) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445872513899808129212) (lf 7674692289463813898254) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 100615985488019) (lf 1116994971095728186) (lf 846773491130138672) (lf 100615985488019)) (node (lf 1548475) (lf 14630469684) (lf 1548475) (lf 1548475)) (node (lf 140202699612319) (lf 140754334040102) (lf 140202699612319) (lf 140202699612319)) (node (lf 3244315) (lf 8191147083631627206676) (lf 3244315) (lf 3244315))) (node (node (lf 87421510402190) (lf 139646903238756) (lf 1044949475376365628) (lf 87421510402190)) (node (lf 14564335817) (lf 117661435084876) (lf 14564335817) (lf 14564335817)) (node (lf 16980517101) (lf 127558584156230) (lf 16980517101) (lf 16980517101)) (node (lf 3457359) (lf 7305658333195195957270) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1220741) (lf 100066162434102) (lf 140748628738080) (lf 1220741)) (node (lf 26941189316623) (lf 426028) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134467) (lf 1022431474018287628) (lf 14430134467) (lf 14430134467)) (node (lf 8523800679) (lf 1153043559793541132) (lf 8523800679) (lf 8523800679))) (node (node (lf 1216014781350232070) (lf 1144009971790233646) (lf 8117414159328276348964) (lf 1216014781350232070)) (node (lf 135801968320663) (lf 9298077843139431333934) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564384921) (lf 127558583795738) (lf 14564384921) (lf 14564384921)) (node (lf 17249067261) (lf 1044949472289357838) (lf 17249067261) (lf 17249067261))) (node (node (lf 3825475609) (lf 119855693643854) (lf 1044949474571059248) (lf 3825475609)) (node (lf 17181409464) (lf 1144050653250650164) (lf 17181409464) (lf 17181409464)) (node (lf 107598678076771388835266596) (lf 846777891659677752) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457325) (lf 990873288056487956) (lf 3457325) (lf 3457325))) (node (node (lf 12013854883) (lf 112160789856300) (lf 140751984590910) (lf 12013854883)) (node (lf 981896882577490058) (lf 819278) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16175194287) (lf 140754334498910) (lf 16175194287) (lf 16175194287)) (node (lf 3440987) (lf 1153022669743390742) (lf 3440987) (lf 3440987)))) (node (node (node (lf 335897) (lf 139648581034110) (lf 103358254252064) (lf 335897)) (node (lf 1071952929991475342) (lf 1135009369000722476) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16443482261) (lf 1022438071222370318) (lf 16443482261) (lf 16443482261)) (node (lf 136905775456441) (lf 7674521152677973508110) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 936845489248256140) (lf 138547391594548) (lf 1153043561404153892) (lf 936845489248256140)) (node (lf 11511308765289750265880) (lf 11677761582) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 104576584816600607743361050) (lf 15571116064) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3383707) (lf 6493947549655459119124) (lf 3383707) (lf 3383707))) (node (node (lf 10671579275) (lf 14362001415) (lf 127555697360952) (lf 10671579275)) (node (lf 13758931139) (lf 136351656640566) (lf 13758931139) (lf 13758931139)) (node (lf 892971) (lf 891816086956720188) (lf 892971) (lf 892971)) (node (lf 3424567) (lf 8191345242015231868948) (lf 3424567) (lf 3424567))) (node (node (lf 88859811120682653817520134) (lf 95668115636270) (lf 1044949476047454278) (lf 88859811120682653817520134)) (node (lf 112713566560397) (lf 139652339056726) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789224625) (lf 6936651388628737638412) (lf 132506789224625) (lf 132506789224625)) (node (lf 3424615) (lf 1153030366324899862) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 286727) (lf 3539315) (lf 1044936278954934298) (lf 286727)) (node (lf 11879653541) (lf 1080976071359070284) (lf 11879653541) (lf 11879653541)) (node (lf 61029271330831) (lf 136355548954736) (lf 61029271330831) (lf 61029271330831)) (node (lf 2007251) (lf 7969786150348663422988) (lf 2007251) (lf 2007251))) (node (node (lf 1138699) (lf 131950321729580) (lf 140750776483872) (lf 1138699)) (node (lf 12550856883) (lf 16107044908) (lf 12550856883) (lf 12550856883)) (node (lf 103367511432038389123694614) (lf 140752723279892) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2089211) (lf 1044926382544830478) (lf 2089211) (lf 2089211))) (node (node (lf 1243022086067363844) (lf 1144014369970962486) (lf 127554489401382) (lf 1243022086067363844)) (node (lf 103916399648923) (lf 1135009369000722484) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810637) (lf 1022413883576811558) (lf 1810637) (lf 1810637)) (node (lf 3195157) (lf 1044925283435839508) (lf 3195157) (lf 3195157))) (node (node (lf 14832607381) (lf 16644104312) (lf 140750105329724) (lf 14832607381)) (node (lf 5436416071) (lf 12483084346) (lf 5436416071) (lf 5436416071)) (node (lf 9224444023323630321834) (lf 1022425980218163268) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3227973) (lf 990874387567869974) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1204363) (lf 3359103) (lf 846766893925957664) (lf 1204363)) (node (lf 12550758539) (lf 819750793317302316) (lf 12550758539) (lf 12550758539)) (node (lf 131955422757008) (lf 1022398488668962828) (lf 131955422757008) (lf 131955422757008)) (node (lf 8121131061) (lf 7305793435686459179020) (lf 8121131061) (lf 8121131061))) (node (node (lf 7453250302387237781643) (lf 963865986829303854) (lf 792723698531827748) (lf 7453250302387237781643)) (node (lf 31339772796967) (lf 95664357146670) (lf 31339772796967) (lf 31339772796967)) (node (lf 8191327264458147414166) (lf 140754333909014) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 14093884496544902529086) (lf 1153024868229808142) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 7895918115861830975622) (lf 112159246368844) (lf 1044938479454617648) (lf 7895918115861830975622)) (node (lf 34638576148527) (lf 835636) (lf 34638576148527) (lf 34638576148527)) (node (lf 1144036915530088606) (lf 1022424879364341808) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3277089) (lf 7305739396888977145876) (lf 3277089) (lf 3277089))) (node (node (lf 122056462221454) (lf 139646903238758) (lf 1044953873422942268) (lf 122056462221454)) (node (lf 1663051) (lf 131955086458956) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 127558584238160) (lf 1957999) (lf 1957999)) (node (lf 3244369) (lf 6789194535126662774806) (lf 3244369) (lf 3244369)))) (node (node (node (lf 122887) (lf 117658348478550) (lf 990888681219162144) (lf 122887)) (node (lf 91277957943850287122169894) (lf 139646432870444) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14564352197) (lf 140752723214348) (lf 14564352197) (lf 14564352197)) (node (lf 7986798647) (lf 6493920524759159963662) (lf 7986798647) (lf 7986798647))) (node (node (lf 96217938911371) (lf 112159112134708) (lf 936838887815757860) (lf 96217938911371)) (node (lf 9076626847213796245654) (lf 95664357359662) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711884953) (lf 124805710135328) (lf 16711884953) (lf 16711884953)) (node (lf 141304224751857) (lf 1153043559927758862) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 12416393367) (lf 8926298190) (lf 1153043562209460272) (lf 12416393367)) (node (lf 1597507) (lf 112162400469046) (lf 1597507) (lf 1597507)) (node (lf 136905372803273) (lf 1022425979412856888) (lf 136905372803273) (lf 136905372803273)) (node (lf 3457327) (lf 7305793440084505690132) (lf 3457327) (lf 3457327))) (node (node (lf 55528894341157) (lf 1294380) (lf 8117459212916736180292) (lf 55528894341157)) (node (lf 51132458688581) (lf 16912449614) (lf 51132458688581) (lf 51132458688581)) (node (lf 1657386792662171696) (lf 7674485122781442850828) (lf 1657386792662171696) (lf 1657386792662171696)) (node (lf 3162463) (lf 7674692293861860409366) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1106053) (lf 3490021383) (lf 972880879511109664) (lf 1106053)) (node (lf 62125695672361) (lf 1080976068271767596) (lf 62125695672361) (lf 62125695672361)) (node (lf 1098999269854691476) (lf 1022399588717477908) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 141303956185305) (lf 1153006176531857422) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 3422724115) (lf 918834388467810358) (lf 8117360117232259432486) (lf 3422724115)) (node (lf 16711622839) (lf 138550143057966) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029675210) (lf 747687706351681572) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260681) (lf 1153006176934510612) (lf 3260681) (lf 3260681))) (node (node (lf 14698111123) (lf 1135024762902249558) (lf 8191291218610912624696) (lf 14698111123)) (node (lf 47834058006599) (lf 1135007169977827382) (lf 47834058006599) (lf 47834058006599)) (node (lf 614443) (lf 1022435875286089788) (lf 614443) (lf 614443)) (node (lf 3211577) (lf 1153043560330412052) (lf 3211577) (lf 3211577))) (node (node (lf 6715398561535624495238) (lf 119857371365428) (lf 1153042464174211142) (lf 6715398561535624495238)) (node (lf 121510062301325) (lf 14630568026) (lf 121510062301325) (lf 121510062301325)) (node (lf 8892402629997261095088) (lf 738667307118886924) (lf 8892402629997261095088) (lf 8892402629997261095088)) (node (lf 3391851) (lf 1044957169407737878) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 548875) (lf 3424633) (lf 8191201130125690634266) (lf 548875)) (node (lf 15637815465) (lf 14362591318) (lf 15637815465) (lf 15637815465)) (node (lf 62127843434573) (lf 139654620758136) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023635) (lf 1044936278015410188) (lf 2023635) (lf 2023635))) (node (node (lf 1812062219) (lf 136347495268359) (lf 140751447654432) (lf 1812062219)) (node (lf 12550824083) (lf 139646433263660) (lf 12550824083) (lf 12550824083)) (node (lf 135804653084887) (lf 1022407285433204758) (lf 135804653084887) (lf 135804653084887)) (node (lf 14020088513050675347548) (lf 8117360104038119899150) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1237015) (lf 963872583899070522) (lf 1044949473899970598) (lf 1237015)) (node (lf 1126003273486385306) (lf 112156897542196) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 52232909938767) (lf 137999849865254) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326229) (lf 747678906165018644) (lf 3326229) (lf 3326229))) (node (node (lf 120958896783508) (lf 16912539772) (lf 1044942878306500668) (lf 120958896783508)) (node (lf 5973352521) (lf 139650460008506) (lf 5973352521) (lf 5973352521)) (node (lf 7584194637) (lf 1022439174357893188) (lf 7584194637) (lf 7584194637)) (node (lf 3162439) (lf 6125057705276382412822) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597587) (lf 3473791) (lf 127554354970656) (lf 1597587)) (node (lf 33538393350157) (lf 11677319212) (lf 33538393350157) (lf 33538393350157)) (node (lf 6107619411) (lf 1022407284762116108) (lf 6107619411) (lf 6107619411)) (node (lf 16980582645) (lf 8117459182130410602508) (lf 16980582645) (lf 16980582645))) (node (node (lf 9887797121270128132100) (lf 11678048302) (lf 1153018272636338212) (lf 9887797121270128132100)) (node (lf 34638307581975) (lf 8855256906177794457646) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798001593970114710) (lf 1022418280818081818) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304358953199) (lf 127552878788622) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1253401) (lf 13691314252) (lf 7674728336952530599984) (lf 1253401)) (node (lf 1432213954964701238) (lf 17046683700) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 843875) (lf 936845487771353136) (lf 843875) (lf 843875)) (node (lf 3260709) (lf 1153022669609173012) (lf 3260709) (lf 3260709))) (node (node (lf 19327623192) (lf 1144052852273938437) (lf 1153042463503122492) (lf 19327623192)) (node (lf 5167996939) (lf 1135019264605716556) (lf 5167996939) (lf 5167996939)) (node (lf 7584210991) (lf 140754334384208) (lf 7584210991) (lf 7584210991)) (node (lf 3473751) (lf 1153018271696814102) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1171591) (lf 1294471) (lf 846777889042399264) (lf 1171591)) (node (lf 97318524477583) (lf 12214255660) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832836805) (lf 124804099473422) (lf 14832836805) (lf 14832836805)) (node (lf 16712130743) (lf 1044916486940033038) (lf 16712130743) (lf 16712130743))) (node (node (lf 783713206245908614) (lf 425989) (lf 8117450188125295378468) (lf 783713206245908614)) (node (lf 31339772813353) (lf 8043744282121173909550) (lf 31339772813353) (lf 31339772813353)) (node (lf 51133398278171) (lf 124807186710560) (lf 51133398278171) (lf 51133398278171)) (node (lf 1157564759124410608) (lf 6124994653782087483412) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 14564139161) (lf 131950455947342) (lf 7674692312553558081592) (lf 14564139161)) (node (lf 13624729795) (lf 1080963973643878454) (lf 13624729795) (lf 13624729795)) (node (lf 131957033337000) (lf 1130524465097834552) (lf 131957033337000) (lf 131957033337000)) (node (lf 3260721) (lf 1153029266679037972) (lf 3260721) (lf 3260721))) (node (node (lf 92370051022980) (lf 139648580960300) (lf 1044949475913236548) (lf 92370051022980)) (node (lf 44535388872717) (lf 981902373222563926) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192074417) (lf 7231790286609372577804) (lf 132507192074417) (lf 132507192074417)) (node (lf 3375461) (lf 1044938477709787158) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1646727) (lf 112159112134700) (lf 140750105313312) (lf 1646727)) (node (lf 11879702697) (lf 131948912164908) (lf 11879702697) (lf 11879702697)) (node (lf 1761367) (lf 1022408384810631188) (lf 1761367) (lf 1761367)) (node (lf 9445854497302812360920) (lf 882783596853854222) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10403094675) (lf 981884783251111990) (lf 828753595062485030) (lf 10403094675)) (node (lf 16711622809) (lf 1144009971320258606) (lf 16711622809) (lf 16711622809)) (node (lf 9224371956382669815962) (lf 1022420480512458788) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195149) (lf 846758097832902676) (lf 3195149) (lf 3195149))) (node (node (lf 102815008776339) (lf 119855693725786) (lf 8191345261806441168952) (lf 102815008776339)) (node (lf 98530627489893313900199942) (lf 112162668904506) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2056429) (lf 1130525564877914172) (lf 2056429) (lf 2056429)) (node (lf 3359035) (lf 6493947550754970746902) (lf 3359035) (lf 3359035))) (node (node (lf 819750800901554310) (lf 139648580960308) (lf 1044953874765119568) (lf 819750800901554310)) (node (lf 8707854109071898132676) (lf 139652607492186) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974965) (lf 140746883858444) (lf 974965) (lf 974965)) (node (lf 3539307) (lf 846761396367786010) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 1044942876024799258) (lf 1138821)) (node (lf 3154485291) (lf 1294438) (lf 3154485291) (lf 3154485291)) (node (lf 12396716465226540220488) (lf 1144046255204073572) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 2056371) (lf 7674692288364302270476) (lf 2056371) (lf 2056371))) (node (node (lf 10403029131) (lf 139646903238700) (lf 140752387293216) (lf 10403029131)) (node (lf 33538930286613) (lf 1135043453861691436) (lf 33538930286613) (lf 33538930286613)) (node (lf 122609976631495) (lf 846759199962005526) (lf 122609976631495) (lf 122609976631495)) (node (lf 141304224522429) (lf 8191183109130111352846) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10256777044238889312262) (lf 102263507681338) (lf 6936804530807277813808) (lf 10256777044238889312262)) (node (lf 33539064504365) (lf 139646433083444) (lf 33539064504365) (lf 33539064504365)) (node (lf 1576312102422495310) (lf 1022435873809694758) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3277079) (lf 6789194534027151147028) (lf 3277079) (lf 3277079))) (node (node (lf 87421577519247) (lf 8926314596) (lf 8191246184813662093372) (lf 87421577519247)) (node (lf 15638012103) (lf 1144016568390025274) (lf 15638012103) (lf 15638012103)) (node (lf 7315693613) (lf 1022431477910601798) (lf 7315693613) (lf 7315693613)) (node (lf 3457357) (lf 7674584207470803320854) (lf 3457357) (lf 3457357)))) (node (node (node (lf 172037) (lf 10604306476) (lf 91263626166304) (lf 172037)) (node (lf 1433647) (lf 1144009971319816236) (lf 1433647) (lf 1433647)) (node (lf 1794259) (lf 846753702403866636) (lf 1794259) (lf 1794259)) (node (lf 8523817079) (lf 1153035863212032012) (lf 8523817079) (lf 8523817079))) (node (node (lf 13758505101) (lf 1080959577006932014) (lf 1044936279626022948) (lf 13758505101)) (node (lf 101717107957911) (lf 102266258800686) (lf 101717107957911) (lf 101717107957911)) (node (lf 12691900403601495359512) (lf 1022424877887946778) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1153061709118619886) (lf 1044943974731137038) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 5972893719) (lf 1135019265209892940) (lf 1044943977012838448) (lf 5972893719)) (node (lf 17248526521) (lf 138546787434548) (lf 17248526521) (lf 17248526521)) (node (lf 1859747) (lf 140749300326448) (lf 1859747) (lf 1859747)) (node (lf 3227943) (lf 8191201126827155750932) (lf 3227943) (lf 3227943))) (node (node (lf 11208532131) (lf 95668115193900) (lf 140750642249790) (lf 11208532131)) (node (lf 14698520779) (lf 1135024762163740750) (lf 14698520779) (lf 14698520779)) (node (lf 8523735119) (lf 127558584336476) (lf 8523735119) (lf 8523735119)) (node (lf 3227993) (lf 7969822184643240591382) (lf 3227993) (lf 3227993)))) (node (node (node (lf 57349) (lf 131951999639664) (lf 972878680487821344) (lf 57349)) (node (lf 1071953480082866342) (lf 12482723884) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 14564237461) (lf 1022425976594284558) (lf 14564237461) (lf 14564237461)) (node (lf 2039929) (lf 6124994650483552600078) (lf 2039929) (lf 2039929))) (node (node (lf 14026940559) (lf 8926298164) (lf 1044949473765752868) (lf 14026940559)) (node (lf 66524279136281) (lf 119858445107246) (lf 66524279136281) (lf 66524279136281)) (node (lf 50033349713947) (lf 124808529051680) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260675) (lf 7674521155976508391444) (lf 3260675) (lf 3260675))) (node (node (lf 1270064574753816586) (lf 139647037456462) (lf 1044938479991488568) (lf 1270064574753816586)) (node (lf 55530505183301) (lf 8855419040162426601526) (lf 55530505183301) (lf 55530505183301)) (node (lf 909421) (lf 103360737296444) (lf 909421) (lf 909421)) (node (lf 3473717) (lf 8117504222524730900500) (lf 3473717) (lf 3473717))) (node (node (lf 30239724216359) (lf 95668115456046) (lf 8191345268403510935620) (lf 30239724216359)) (node (lf 59929625468941) (lf 14362132566) (lf 59929625468941) (lf 59929625468941)) (node (lf 141303419347121) (lf 1153002877862707212) (lf 141303419347121) (lf 141303419347121)) (node (lf 3506533) (lf 140747555192854) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1646725) (lf 119855693643820) (lf 17180377120) (lf 1646725)) (node (lf 16174686377) (lf 14362001452) (lf 16174686377) (lf 16174686377)) (node (lf 52232775721031) (lf 1022420479438716948) (lf 52232775721031) (lf 52232775721031)) (node (lf 9445854497302006923448) (lf 7674584203072756809742) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 12013723795) (lf 100064484425782) (lf 846767993571999782) (lf 12013723795)) (node (lf 34638576115755) (lf 9372080992216517935150) (lf 34638576115755) (lf 34638576115755)) (node (lf 191323345494092) (lf 1022425978070679588) (lf 191323345494092) (lf 191323345494092)) (node (lf 3326221) (lf 999880487445200916) (lf 3326221) (lf 3326221))) (node (node (lf 10403094669) (lf 819205) (lf 140753059119160) (lf 10403094669)) (node (lf 118210990497987) (lf 1135009369000886330) (lf 118210990497987) (lf 118210990497987)) (node (lf 2056431) (lf 140750105829436) (lf 2056431) (lf 2056431)) (node (lf 3522875) (lf 1153006177068728342) (lf 3522875) (lf 3522875))) (node (node (lf 3825541159) (lf 100066162147382) (lf 1044957173300052048) (lf 3825541159)) (node (lf 8707854107422429315212) (lf 16107044964) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974931) (lf 7674584201973245181964) (lf 974931) (lf 974931)) (node (lf 3441009) (lf 140747823382554) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 548869) (lf 3424627) (lf 1044931880908357658) (lf 548869)) (node (lf 11879653543) (lf 1135009371282964538) (lf 140753059414108) (lf 11879653543)) (node (lf 52232104534087) (lf 16643981414) (lf 52232104534087) (lf 52232104534087)) (node (lf 2023669) (lf 747674508118507532) (lf 2023669) (lf 2023669))) (node (node (lf 1646745) (lf 8926298156) (lf 127556502716448) (lf 1646745)) (node (lf 3959857203) (lf 1135026961187029036) (lf 3959857203) (lf 3959857203)) (node (lf 52232641372183) (lf 1022435872601735188) (lf 52232641372183) (lf 52232641372183)) (node (lf 1007707) (lf 7305658328797149446158) (lf 1007707) (lf 1007707))) (node (node (lf 1220629) (lf 1135007170581987382) (lf 1153024869840420902) (lf 1220629)) (node (lf 94905178124558541550600218) (lf 12482723892) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14832853197) (lf 127558583877668) (lf 14832853197) (lf 14832853197)) (node (lf 3293455) (lf 738671706910261268) (lf 3293455) (lf 3293455))) (node (node (lf 14832607387) (lf 16107217008) (lf 990895278289043516) (lf 14832607387)) (node (lf 117661100425350) (lf 8855419042361449857082) (lf 117661100425350) (lf 117661100425350)) (node (lf 2056395) (lf 15571116094) (lf 2056395) (lf 2056395)) (node (lf 3547567) (lf 82467533094934) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204359) (lf 3473789) (lf 747687700647411744) (lf 1204359)) (node (lf 12550791339) (lf 131951999451236) (lf 12550791339) (lf 12550791339)) (node (lf 131955422757064) (lf 9372063014101892137072) (lf 131955422757064) (lf 131955422757064)) (node (lf 2007157) (lf 936825693676224524) (lf 2007157) (lf 2007157))) (node (node (lf 13624270987) (lf 918829990421299246) (lf 1153012775078117412) (lf 13624270987)) (node (lf 93091568025198314593337364) (lf 981880382318608430) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804653068439) (lf 1022435872735952918) (lf 135804653068439) (lf 135804653068439)) (node (lf 9335178535360133824700) (lf 7969840194643703595022) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 118208171532435) (lf 1135009369605242938) (lf 7674692308155511570480) (lf 118208171532435)) (node (lf 16980091067) (lf 1080983764853276724) (lf 16980091067) (lf 16980091067)) (node (lf 140202699579551) (lf 1022418282294476848) (lf 140202699579551) (lf 140202699579551)) (node (lf 3178785) (lf 1044931880505704468) (lf 3178785) (lf 3178785))) (node (node (lf 999886538786652302) (lf 139647037456484) (lf 1153035866433257532) (lf 999886538786652302)) (node (lf 15638077641) (lf 119860458373196) (lf 15638077641) (lf 15638077641)) (node (lf 16175177933) (lf 140754334302278) (lf 16175177933) (lf 16175177933)) (node (lf 3490127) (lf 7674593214670058078230) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1351813) (lf 102265185689658) (lf 828759092217905184) (lf 1351813)) (node (lf 34637904994319) (lf 6711312428) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698569923) (lf 1022435872064864268) (lf 14698569923) (lf 14698569923)) (node (lf 8523800663) (lf 140753058758668) (lf 8523800663) (lf 8523800663))) (node (node (lf 1216014783430647814) (lf 1144009971924451374) (lf 8191201135623248773156) (lf 1216014783430647814)) (node (lf 828762948696850582) (lf 963865983540903982) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 136903762043081) (lf 140752723329050) (lf 136903762043081) (lf 136903762043081)) (node (lf 141304358969585) (lf 1153035863346249742) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 5972959257) (lf 119855827861582) (lf 1153035865627951152) (lf 5972959257)) (node (lf 17181409456) (lf 1144052852273938484) (lf 17181409456) (lf 17181409456)) (node (lf 13208400242012121219142) (lf 1022420481854636088) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3522861) (lf 999880487445446676) (lf 3522861) (lf 3522861))) (node (node (lf 12013887651) (lf 10603839532) (lf 140752253059134) (lf 12013887651)) (node (lf 1679437) (lf 835662) (lf 1679437) (lf 1679437)) (node (lf 17114718383) (lf 17181769955) (lf 17114718383) (lf 17114718383)) (node (lf 3473755) (lf 846759197478977558) (lf 3473755) (lf 3473755)))) (node (node (node (lf 598041) (lf 95666437472300) (lf 882808885621522464) (lf 598041)) (node (lf 1450033) (lf 1144016568389681196) (lf 1450033) (lf 1450033)) (node (lf 16443285653) (lf 127558583697422) (lf 16443285653) (lf 16443285653)) (node (lf 136905775325369) (lf 1044917586451677198) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1204243) (lf 138547525812276) (lf 140753058955300) (lf 1204243)) (node (lf 11511308765289616048152) (lf 11677777966) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 104576584825607806998102042) (lf 17181728800) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3178761) (lf 6789095454835348815892) (lf 3178761) (lf 3178761))) (node (node (lf 12550660251) (lf 14362402902) (lf 140749836894264) (lf 12550660251)) (node (lf 13758963909) (lf 138550679928886) (lf 13758963909) (lf 13758963909)) (node (lf 909387) (lf 936852083230507068) (lf 909387) (lf 909387)) (node (lf 3473719) (lf 1044956069761875988) (lf 3473719) (lf 3473719))) (node (node (lf 88859811120685952352403462) (lf 95668115652654) (lf 1153035867104346182) (lf 88859811120685952352403462)) (node (lf 121510062301381) (lf 1135024762163871830) (lf 121510062301381) (lf 121510062301381)) (node (lf 141303419117745) (lf 1044917586317459468) (lf 141303419117745) (lf 141303419117745)) (node (lf 3457383) (lf 1044949472826228758) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 548871) (lf 3252619) (lf 846761396502233114) (lf 548871)) (node (lf 12416524453) (lf 119857371365454) (lf 12416524453) (lf 12416524453)) (node (lf 100949364644900102929465414) (lf 138554572243056) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2007219) (lf 1044931879968833548) (lf 2007219) (lf 2007219))) (node (node (lf 1006739467) (lf 131948911886343) (lf 990906273405468704) (lf 1006739467)) (node (lf 12282388643) (lf 16643981356) (lf 12282388643) (lf 12282388643)) (node (lf 122610110882003) (lf 140754333892628) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056411) (lf 1153012773601722382) (lf 2056411) (lf 2056411))) (node (node (lf 10268876947) (lf 918836587491065914) (lf 140748628934694) (lf 10268876947)) (node (lf 102816351084699) (lf 1144016568389681204) (lf 102816351084699) (lf 102816351084699)) (node (lf 2072797) (lf 846767996055027750) (lf 2072797) (lf 2072797)) (node (lf 3227925) (lf 1153011674492731412) (lf 3227925) (lf 3227925))) (node (node (lf 14832607373) (lf 16912449541) (lf 7969876248729490063420) (lf 14832607373)) (node (lf 5973286983) (lf 131953878499386) (lf 5973286983) (lf 5973286983)) (node (lf 1941613) (lf 1022431477776384068) (lf 1941613) (lf 1941613)) (node (lf 3260741) (lf 999881586956828694) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1335435) (lf 3383707) (lf 882795691481792544) (lf 1335435)) (node (lf 837765199679471754) (lf 837765192095219756) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 131955422724240) (lf 1022399588180606988) (lf 131955422724240) (lf 131955422724240)) (node (lf 8389566565) (lf 8117450174931155845132) (lf 8389566565) (lf 8389566565))) (node (node (lf 1155085) (lf 981880385204600878) (lf 7674638258362913259556) (lf 1155085)) (node (lf 34638441930791) (lf 1144009971319865390) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798002144061571222) (lf 124804904779802) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 14093884496544902398014) (lf 936826793187852302) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 7896026202252887867526) (lf 963882479369502796) (lf 1153024870511509552) (lf 7896026202252887867526)) (node (lf 69823216705591) (lf 16107044916) (lf 69823216705591) (lf 69823216705591)) (node (lf 139652943790238) (lf 1022425978875985968) (lf 139652943790238) (lf 139652943790238)) (node (lf 3293473) (lf 7674674278363839266836) (lf 3293473) (lf 3293473))) (node (node (lf 19327623192) (lf 139647037456486) (lf 1153040264479834172) (lf 19327623192)) (node (lf 5302231115) (lf 136353133035596) (lf 5302231115) (lf 5302231115)) (node (lf 7584211047) (lf 140751447810128) (lf 7584211047) (lf 7584211047)) (node (lf 3260753) (lf 6936768487716607623190) (lf 3260753) (lf 3260753)))) (node (node (node (lf 188423) (lf 1294341) (lf 999895880608120864) (lf 188423)) (node (lf 91277957943849737030778894) (lf 837769590141796396) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14564352149) (lf 140754333827084) (lf 14564352149) (lf 14564352149)) (node (lf 7986667575) (lf 6789068429939049660430) (lf 7986667575) (lf 7986667575))) (node (node (lf 6420178585566483398790) (lf 8926117940) (lf 999889283538468900) (lf 6420178585566483398790)) (node (lf 1107986675685179542) (lf 1080959575597367342) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1117012018962432152) (lf 124806381305888) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 17249050873) (lf 140753058775054) (lf 17249050873) (lf 17249050873))) (node (node (lf 14563877015) (lf 8926314574) (lf 140753059053616) (lf 14563877015)) (node (lf 4765294659) (lf 8855355989767643299894) (lf 4765294659) (lf 4765294659)) (node (lf 136905372803241) (lf 1022431476971077688) (lf 136905372803241) (lf 136905372803241)) (node (lf 3178801) (lf 7674728321559367811092) (lf 3178801) (lf 3178801))) (node (node (lf 88253503491431971867082756) (lf 10604019756) (lf 1044943978355015748) (lf 88253503491431971867082756)) (node (lf 42336231399437) (lf 17046683726) (lf 42336231399437) (lf 42336231399437)) (node (lf 13577312605488510795824) (lf 1152999579327774732) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3277151) (lf 7969840199041750106134) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1187975) (lf 9060122668) (lf 990895278289027104) (lf 1187975)) (node (lf 1369121227842879528) (lf 1117004865827602476) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1098997070428668052) (lf 1022401787740766228) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 141303956185273) (lf 792711602964267022) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1812127763) (lf 100064484245558) (lf 1044931881713664038) (lf 1812127763)) (node (lf 136901614297257) (lf 139649654702126) (lf 136901614297257) (lf 136901614297257)) (node (lf 9224371956933029675162) (lf 1022413883442593828) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293449) (lf 738671705165398036) (lf 3293449) (lf 3293449))) (node (node (lf 12550627467) (lf 1144031962022789206) (lf 1044949475107930168) (lf 12550627467)) (node (lf 56630151028807) (lf 1144014369366786102) (lf 56630151028807) (lf 56630151028807)) (node (lf 109412288176133264657432618) (lf 990895278759051324) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3227961) (lf 140753058824212) (lf 3227961) (lf 3227961))) (node (node (lf 783718705347707014) (lf 1294388) (lf 1153043563685855302) (lf 783718705347707014)) (node (lf 130306155323533) (lf 131956025983066) (lf 130306155323533) (lf 130306155323533)) (node (lf 9445818464107209818288) (lf 846753699786391564) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 3441003) (lf 1153043560464629782) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 286739) (lf 3449251) (lf 1153024869035114522) (lf 286739)) (node (lf 15637881001) (lf 14631026778) (lf 15637881001) (lf 15637881001)) (node (lf 62127843434569) (lf 139654889193596) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023603) (lf 846753699920838668) (lf 2023603) (lf 2023603))) (node (node (lf 2885804043) (lf 138547391594540) (lf 127558113525792) (lf 2885804043)) (node (lf 837769598262853778) (lf 138546787434540) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 122610110881943) (lf 1022408384944848918) (lf 122610110881943) (lf 122610110881943)) (node (lf 14020088513050675347516) (lf 1044931880103051278) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 47832446984211) (lf 12483338298) (lf 1153035864956862502) (lf 47832446984211)) (node (lf 9224218816401005428890) (lf 119852807864372) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825364451415) (lf 1022424878693253158) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162391) (lf 7674593213570546450452) (lf 3162391) (lf 3162391))) (node (node (lf 120958896783500) (lf 17046741118) (lf 1153029269363392572) (lf 120958896783500)) (node (lf 13490512069) (lf 1080966172667314234) (lf 13490512069) (lf 13490512069)) (node (lf 7584194605) (lf 127558584139844) (lf 7584194605) (lf 7584194605)) (node (lf 3211591) (lf 6493992586751244533782) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597603) (lf 3506559) (lf 140748494503968) (lf 1597603)) (node (lf 33538124849165) (lf 1080959575597105196) (lf 33538124849165) (lf 33538124849165)) (node (lf 5839151123) (lf 1022408384273760268) (lf 5839151123) (lf 5839151123)) (node (lf 2040053) (lf 1044943974596919308) (lf 2040053) (lf 2040053))) (node (node (lf 1207006484530044932) (lf 95666437914670) (lf 6936804524210208047140) (lf 1207006484530044932)) (node (lf 93696104730989123407855654) (lf 9297978763947629002798) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777753) (lf 846761398985261082) (lf 1777753) (lf 1777753)) (node (lf 141304358953183) (lf 140747018321934) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1677910037) (lf 112159112331340) (lf 1044942877501194288) (lf 1677910037)) (node (lf 1432213954964701230) (lf 136347495727156) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 811075) (lf 1022435874480783408) (lf 811075) (lf 811075)) (node (lf 3309861) (lf 846758097967349780) (lf 3309861) (lf 3309861))) (node (node (lf 19327623192) (lf 1144052852743716988) (lf 1044957171957874748) (lf 19327623192)) (node (lf 6107553867) (lf 9372026965513663807564) (lf 6107553867) (lf 6107553867)) (node (lf 8523735143) (lf 1022439175700070488) (lf 8523735143) (lf 8523735143)) (node (lf 3490135) (lf 6936804516513626652694) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1237127) (lf 10604290148) (lf 101159230963744) (lf 1237127)) (node (lf 131403519221903) (lf 1135007169977434156) (lf 131403519221903) (lf 131403519221903)) (node (lf 16443482329) (lf 1022408384407977998) (lf 16443482329) (lf 16443482329)) (node (lf 17114783959) (lf 1153002877996924942) (lf 17114783959) (lf 17114783959))) (node (node (lf 783713206178758790) (lf 1089588) (lf 1044942876695887908) (lf 783713206178758790)) (node (lf 31339772813337) (lf 963865984480493614) (lf 31339772813337) (lf 31339772813337)) (node (lf 51133398212635) (lf 15234220064) (lf 51133398212635) (lf 51133398212635)) (node (lf 3162371) (lf 6493929535256949604372) (lf 3162371) (lf 3162371))) (node (node (lf 972878684850667668) (lf 136348502523982) (lf 7969840217733447778360) (lf 972878684850667668)) (node (lf 14161600707) (lf 117659958689846) (lf 14161600707) (lf 14161600707)) (node (lf 136355079848104) (lf 127558584041528) (lf 136355079848104) (lf 136355079848104)) (node (lf 3309873) (lf 7674737328758622568468) (lf 3309873) (lf 3309873))) (node (node (lf 11074289796) (lf 95668115243054) (lf 1153035866970128452) (lf 11074289796)) (node (lf 51132727140365) (lf 8855419057754612645974) (lf 51132727140365) (lf 51132727140365)) (node (lf 141303419363505) (lf 7674512144379207122956) (lf 141303419363505) (lf 141303419363505)) (node (lf 3391845) (lf 1153024868766679062) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1187973) (lf 8926117932) (lf 114354578505760) (lf 1187973)) (node (lf 11879702673) (lf 136347495546924) (lf 11879702673) (lf 11879702673)) (node (lf 52232775721043) (lf 1022413882368851988) (lf 52232775721043) (lf 52232775721043)) (node (lf 9445854497302812360888) (lf 127552878542862) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12013707411) (lf 12214902838) (lf 7674674288259443916838) (lf 12013707411)) (node (lf 1116994424628641944) (lf 1080959575597563950) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1810525) (lf 124805576114212) (lf 1810525) (lf 1810525)) (node (lf 3244301) (lf 891794094777696276) (lf 3244301) (lf 3244301))) (node (node (lf 102815008776331) (lf 119855693742170) (lf 1044956072177795128) (lf 102815008776331)) (node (lf 98531217785703672605851654) (lf 8855355991966666555450) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941707) (lf 127555966099516) (lf 1941707) (lf 1941707)) (node (lf 3391803) (lf 6789095455934860443670) (lf 3391803) (lf 3391803))) (node (node (lf 1384489) (lf 837769596852715574) (lf 8191345275000580702288) (lf 1384489)) (node (lf 8117504253868195217548) (lf 9372026973210245202010) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 958547) (lf 6125057699778824273932) (lf 958547) (lf 958547)) (node (lf 3285391) (lf 882790193923620890) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 1044949473094664218) (lf 1204357)) (node (lf 3959791659) (lf 16107421808) (lf 3959791659) (lf 3959791659)) (node (lf 1513271052884099144) (lf 1144052852273938532) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 1859795) (lf 7969840193544191967244) (lf 1859795) (lf 1859795))) (node (node (lf 11476770955) (lf 95666437521454) (lf 17181769760) (lf 11476770955)) (node (lf 31339638464533) (lf 1144050653250650156) (lf 31339638464533) (lf 31339638464533)) (node (lf 122609976631447) (lf 1022420479572934678) (lf 122609976631447) (lf 122609976631447)) (node (lf 9445872513900345131228) (lf 1044936278149627918) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 100615985504407) (lf 102263641899066) (lf 7674674293757002055728) (lf 100615985504407)) (node (lf 68723570860085) (lf 14362001460) (lf 68723570860085) (lf 68723570860085)) (node (lf 1576329145188302926) (lf 1022438072832983078) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 3293463) (lf 792714902438805524) (lf 3293463) (lf 3293463))) (node (node (lf 122606218076311) (lf 131950321729636) (lf 1044943977818144828) (lf 122606218076311)) (node (lf 14027399365) (lf 9298276008120105762874) (lf 14027399365) (lf 14027399365)) (node (lf 8389501005) (lf 1022435875957178438) (lf 8389501005) (lf 8389501005)) (node (lf 3490125) (lf 8117306065240637866006) (lf 3490125) (lf 3490125)))) (node (node (node (lf 303109) (lf 95668115193861) (lf 891803990382395424) (lf 303109)) (node (lf 26941189349415) (lf 100059182432300) (lf 26941189349415) (lf 26941189349415)) (node (lf 1728707) (lf 1022420478901846028) (lf 1728707) (lf 1728707)) (node (lf 8121147495) (lf 8191345237617185357836) (lf 8121147495) (lf 8121147495))) (node (node (lf 918813498284261508) (lf 1116988374025961518) (lf 846766894060372004) (lf 918813498284261508)) (node (lf 101717107859607) (lf 9297996778346138517550) (lf 101717107859607) (lf 101717107859607)) (node (lf 1549304248486395928) (lf 1022425977399590938) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 1153061709118619870) (lf 1153030365788028942) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 2214797333) (lf 1144026464464650316) (lf 1153030368069730352) (lf 2214797333)) (node (lf 17248526513) (lf 139646433280052) (lf 17248526513) (lf 17248526513)) (node (lf 59930162274341) (lf 140752723509296) (lf 59930162274341) (lf 59930162274341)) (node (lf 3260711) (lf 1044938477575569428) (lf 3260711) (lf 3260711))) (node (node (lf 11476967587) (lf 10603626540) (lf 140750776483902) (lf 11476967587)) (node (lf 13758980235) (lf 14630469710) (lf 13758980235) (lf 13758980235)) (node (lf 8523735087) (lf 140752723869788) (lf 8523735087) (lf 8523735087)) (node (lf 3277145) (lf 8117396137233185439766) (lf 3277145) (lf 3277145)))) (node (node (node (lf 204807) (lf 136350046134392) (lf 999900278654697504) (lf 204807)) (node (lf 8781442908838841073806) (lf 102261292744748) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16443449493) (lf 936826794463068174) (lf 16443449493) (lf 16443449493)) (node (lf 1693419988264583256) (lf 6789077437138304417806) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 11879456909) (lf 8926314548) (lf 1153035864822644772) (lf 11879456909)) (node (lf 66524279119913) (lf 981880382990008366) (lf 66524279119913) (lf 66524279119913)) (node (lf 104576584825608357357961290) (lf 124809065988128) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3416479) (lf 8117243013746342936596) (lf 3416479) (lf 3416479))) (node (node (lf 1270064576834265106) (lf 981902375437156438) (lf 1153024871048380472) (lf 1270064576834265106)) (node (lf 11953832472922519257092) (lf 12214632502) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 893027) (lf 124807186726972) (lf 893027) (lf 893027)) (node (lf 3522869) (lf 8191291198819703324692) (lf 3522869) (lf 3522869))) (node (node (lf 56628540203047) (lf 963865988372807726) (lf 1153042464039993412) (lf 56628540203047)) (node (lf 100344827939109294114947140) (lf 131955757547606) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057660081) (lf 6051207673089068548108) (lf 132507057660081) (lf 132507057660081)) (node (lf 3539301) (lf 1044942875756363798) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1253521) (lf 360453) (lf 891820483057057824) (lf 1253521)) (node (lf 16174686353) (lf 117654589980716) (lf 16174686353) (lf 16174686353)) (node (lf 65427317923927) (lf 124804502372372) (lf 65427317923927) (lf 65427317923927)) (node (lf 9445854496202495295672) (lf 8191093037137563779086) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14161207443) (lf 100064484442166) (lf 7305757421183091310630) (lf 14161207443)) (node (lf 34638576050203) (lf 837769590141796404) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853197) (lf 936838889090973732) (lf 14832853197) (lf 14832853197)) (node (lf 3162383) (lf 127553281196052) (lf 3162383) (lf 3162383))) (node (node (lf 12684845205) (lf 1089636) (lf 882808885621538876) (lf 12684845205)) (node (lf 963880284776317062) (lf 117660227125306) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1958091) (lf 140754334220348) (lf 1958091) (lf 1958091)) (node (lf 3162431) (lf 747680004065984534) (lf 3162431) (lf 3162431))) (node (node (lf 3288670245) (lf 1144014371514466358) (lf 1153043564356943952) (lf 3288670245)) (node (lf 8707854109071898083468) (lf 16643981412) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974899) (lf 7969732107153134878732) (lf 974899) (lf 974899)) (node (lf 3457393) (lf 6789140494130157486106) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 90119) (lf 3473779) (lf 1153018271965249562) (lf 90119)) (node (lf 12416524455) (lf 1144016570537721914) (lf 140753059430494) (lf 12416524455)) (node (lf 43435743043599) (lf 16912449638) (lf 43435743043599) (lf 43435743043599)) (node (lf 2056437) (lf 6789194529629104635916) (lf 2056437) (lf 2056437))) (node (node (lf 1646761) (lf 8926314540) (lf 936857579513495584) (lf 1646761)) (node (lf 3557187603) (lf 819244) (lf 3557187603) (lf 3557187603)) (node (lf 65427317907479) (lf 1022439171136667668) (lf 65427317907479) (lf 65427317907479)) (node (lf 1007675) (lf 7674593210272011567118) (lf 1007675) (lf 1007675))) (node (node (lf 1243006692703223812) (lf 1135007170716205110) (lf 936839987327385638) (lf 1243006692703223812)) (node (lf 94905178115550791936065562) (lf 102261292744756) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 16980353243) (lf 140752723410980) (lf 16980353243) (lf 16980353243)) (node (lf 3326223) (lf 7231862348601457147924) (lf 3326223) (lf 3326223))) (node (node (lf 12684796045) (lf 16107233392) (lf 999902477678002236) (lf 12684796045)) (node (lf 1646665) (lf 9298140900131284402234) (lf 1646665) (lf 1646665)) (node (lf 2056363) (lf 17181728830) (lf 2056363) (lf 2056363)) (node (lf 3178821) (lf 936831191234117654) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335431) (lf 3506557) (lf 792723697592205344) (lf 1335431)) (node (lf 11745452171) (lf 138549069316196) (lf 11745452171) (lf 11745452171)) (node (lf 114912656949392) (lf 138001326563388) (lf 114912656949392) (lf 114912656949392)) (node (lf 8389599349) (lf 999876089398935564) (lf 8389599349) (lf 8389599349))) (node (node (lf 11476885643) (lf 95666437734446) (lf 6789194542823244169252) (lf 11476885643)) (node (lf 93091568025196665124454420) (lf 11677368366) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804116066455) (lf 1022439171270885398) (lf 135804116066455) (lf 135804116066455)) (node (lf 2089087) (lf 8117414147233648443406) (lf 2089087) (lf 2089087))) (node (node (lf 118209782210711) (lf 1135009369739460666) (lf 7969840213335401267248) (lf 118209782210711)) (node (lf 16980091067) (lf 1135026961187029044) (lf 16980091067) (lf 16980091067)) (node (lf 139652943790294) (lf 846773493613166640) (lf 139652943790294) (lf 139652943790294)) (node (lf 3211553) (lf 1153018271562596372) (lf 3211553) (lf 3211553))) (node (node (lf 122056462254230) (lf 138547391594598) (lf 8117540273311982485564) (lf 122056462254230)) (node (lf 15638143177) (lf 13691027532) (lf 15638143177) (lf 15638143177)) (node (lf 16980484301) (lf 1022435876628267088) (lf 16980484301) (lf 16980484301)) (node (lf 3178833) (lf 1044926383081701398) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1613957) (lf 10604290126) (lf 846773490995822624) (lf 1613957)) (node (lf 34637770743823) (lf 131948911951916) (lf 34637770743823) (lf 34637770743823)) (node (lf 14698569875) (lf 1022438071088152588) (lf 14698569875) (lf 14698569875)) (node (lf 8523800631) (lf 5534689832924518449166) (lf 8523800631) (lf 8523800631))) (node (node (lf 96216999387275) (lf 100064484048948) (lf 1044938478649311268) (lf 96216999387275)) (node (lf 1107986675685277862) (lf 11677581358) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 136903762043033) (lf 140754333941786) (lf 136903762043033) (lf 136903762043033)) (node (lf 17249067257) (lf 1153040261392826382) (lf 17249067257) (lf 17249067257))) (node (node (lf 5973155865) (lf 1089614) (lf 1153040263674527792) (lf 5973155865)) (node (lf 17181376688) (lf 102266795671606) (lf 17181376688) (lf 17181376688)) (node (lf 13208400242012121219110) (lf 124806918291512) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3408175) (lf 127553281441812) (lf 3408175) (lf 3408175))) (node (node (lf 8338730055520019054755) (lf 117658348077100) (lf 140752387293246) (lf 8338730055520019054755)) (node (lf 44535388921925) (lf 16107044942) (lf 44535388921925) (lf 44535388921925)) (node (lf 1974385) (lf 17181925608) (lf 1974385) (lf 1974385)) (node (lf 3490139) (lf 7231970436092025864214) (lf 3490139) (lf 3490139)))) (node (node (node (lf 598057) (lf 95666571690028) (lf 891816085010481184) (lf 598057)) (node (lf 62125695688749) (lf 13690830892) (lf 62125695688749) (lf 62125695688749)) (node (lf 1098999269854691524) (lf 140752723230734) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 136905641238745) (lf 1153003977508569102) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1543675923) (lf 139646903238708) (lf 6936768496512700645414) (lf 1543675923)) (node (lf 12416639145) (lf 131953073193006) (lf 12416639145) (lf 12416639145)) (node (lf 122610379350171) (lf 17181925408) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211529) (lf 7674539170375017906196) (lf 3211529) (lf 3211529))) (node (node (lf 14698143899) (lf 117656670470230) (lf 1044942878038065208) (lf 14698143899)) (node (lf 918844288368394372) (lf 139650191573046) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 909355) (lf 1022431477239513148) (lf 909355) (lf 909355)) (node (lf 3522871) (lf 1153042460818767892) (lf 3522871) (lf 3522871))) (node (node (lf 96218610196643) (lf 1144009973467955246) (lf 1044953874094030918) (lf 96218610196643)) (node (lf 130306155323589) (lf 9372081014206750490710) (lf 130306155323589) (lf 130306155323589)) (node (lf 9445818464107210014928) (lf 1153003977374351372) (lf 9445818464107210014928) (lf 9445818464107210014928)) (node (lf 3506535) (lf 1153035863883120662) (lf 3506535) (lf 3506535))))) (node (node (node (node (lf 155659) (lf 3375481) (lf 7231970438291049119770) (lf 155659)) (node (lf 15637749925) (lf 1294414) (lf 15637749925) (lf 15637749925)) (node (lf 100949364644899552838074382) (lf 139654083887216) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2056439) (lf 1153018271025725452) (lf 2056439) (lf 2056439))) (node (node (lf 1812045835) (lf 131950455947308) (lf 999913472794427424) (lf 1812045835)) (node (lf 12282388627) (lf 16912449580) (lf 12282388627) (lf 12282388627)) (node (lf 119311441748119) (lf 1022401787874983958) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056379) (lf 6936768483318561112078) (lf 2056379) (lf 2056379))) (node (node (lf 1220755) (lf 102263507501114) (lf 1153030367398641702) (lf 1220755)) (node (lf 1126003273486450858) (lf 112155421147188) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 16980353229) (lf 1022420480646676518) (lf 16980353229) (lf 16980353229)) (node (lf 3277077) (lf 6494001592850987663380) (lf 3277077) (lf 3277077))) (node (node (lf 103364428988556) (lf 16912523388) (lf 8117450201319434911804) (lf 103364428988556)) (node (lf 5436416069) (lf 136351925076026) (lf 5436416069) (lf 5436416069)) (node (lf 7584194661) (lf 1022435875822960708) (lf 7584194661) (lf 7584194661)) (node (lf 3293509) (lf 127553415413782) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1597579) (lf 3408255) (lf 936838887815544864) (lf 1597579)) (node (lf 33538393350181) (lf 918829986595848236) (lf 33538393350181) (lf 33538393350181)) (node (lf 1080978823225868432) (lf 1022401787203895308) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8389566517) (lf 8191237151226128269324) (lf 8389566517) (lf 8389566517))) (node (node (lf 1206988890263601156) (lf 11678031918) (lf 7969786163542802956324) (lf 1206988890263601156)) (node (lf 34638441930775) (lf 7896026214343152943150) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076770979996205891734) (lf 1022407285701640218) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 14093884496544365527102) (lf 990869989521604622) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 7896026205551489900678) (lf 13691297868) (lf 990888681219276848) (lf 7896026205551489900678)) (node (lf 69823216705583) (lf 16643981364) (lf 69823216705583) (lf 69823216705583)) (node (lf 139652943757470) (lf 936845486160740400) (lf 139652943757470) (lf 139652943757470)) (node (lf 3326241) (lf 7969822183543728963604) (lf 3326241) (lf 3326241))) (node (node (lf 19327623192) (lf 1135039056419192944) (lf 8191345264005464424508) (lf 19327623192)) (node (lf 5167996995) (lf 138552156323916) (lf 5167996995) (lf 5167996995)) (node (lf 8523751535) (lf 140752723771472) (lf 8523751535) (lf 8523751535)) (node (lf 3342673) (lf 7231916392896497319958) (lf 3342673) (lf 3342673)))) (node (node (node (lf 319495) (lf 1294469) (lf 127555160375328) (lf 319495)) (node (lf 97318524510375) (lf 918834384642424876) (lf 97318524510375) (lf 97318524510375)) (node (lf 14832787605) (lf 1022398488803180558) (lf 14832787605) (lf 14832787605)) (node (lf 17114800375) (lf 7231790287708884205582) (lf 17114800375) (lf 17114800375))) (node (node (lf 711647915559436422) (lf 9060335668) (lf 140748494716964) (lf 711647915559436422)) (node (lf 1107986125593821334) (lf 1135002771931119662) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1794139) (lf 124806918242336) (lf 1794139) (lf 1794139)) (node (lf 17249050865) (lf 5682272796012252938260) (lf 17249050865) (lf 17249050865))) (node (node (lf 12416393365) (lf 9060532302) (lf 846777889176649784) (lf 12416393365)) (node (lf 13356277955) (lf 12214452278) (lf 13356277955) (lf 13356277955)) (node (lf 136355549880520) (lf 1022435875017654328) (lf 136355549880520) (lf 136355549880520)) (node (lf 3211569) (lf 8117450179329202356244) (lf 3211569) (lf 3211569))) (node (node (lf 88255274414891845003001860) (lf 10604036140) (lf 1153030369411907652) (lf 88255274414891845003001860)) (node (lf 51132458688525) (lf 1144052852273938510) (lf 51132458688525) (lf 51132458688525)) (node (lf 1657386792661942320) (lf 6051198665889813790732) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 3318163) (lf 8117414151631694954518) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1253511) (lf 100064484048940) (lf 999902477677985824) (lf 1253511)) (node (lf 1369155862660497448) (lf 1135019264605519916) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 1098999269451923604) (lf 124804502126612) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 141303956054201) (lf 828740400520101902) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 3422773267) (lf 100064618463286) (lf 1153018272770555942) (lf 3422773267)) (node (lf 136901614297241) (lf 95664357539886) (lf 136901614297241) (lf 136901614297241)) (node (lf 9224371956933029609626) (lf 1022418281489170468) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326217) (lf 792714901499150356) (lf 3326217) (lf 3326217))) (node (node (lf 14698111115) (lf 14630821978) (lf 1153035866164822072) (lf 14698111115)) (node (lf 56630687899719) (lf 9372026953419035902006) (lf 56630687899719) (lf 56630687899719)) (node (lf 1958125) (lf 1022438074309378108) (lf 1958125) (lf 1958125)) (node (lf 3277113) (lf 693636808134836246) (lf 3277113) (lf 3277113))) (node (node (lf 819747502366670982) (lf 10604019764) (lf 140753059233862) (lf 819747502366670982)) (node (lf 121509793800333) (lf 136354072559706) (lf 121509793800333) (lf 121509793800333)) (node (lf 9445818464106941382832) (lf 936825693675978764) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 3457387) (lf 140753058840598) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 548883) (lf 3473785) (lf 127553684095002) (lf 548883)) (node (lf 8560118009301034123428) (lf 1080983767940464730) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 62127843418185) (lf 139646433280100) (lf 62127843418185) (lf 62127843418185)) (node (lf 2056419) (lf 7231970430594467725324) (lf 2056419) (lf 2056419))) (node (node (lf 2885902347) (lf 138546786959367) (lf 140752253059104) (lf 2885902347)) (node (lf 31339638579237) (lf 139646433280044) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311441649815) (lf 1022413882503069718) (lf 119311441649815) (lf 119311441649815)) (node (lf 14020088513050138345532) (lf 1153018271159943182) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10256632912558071889926) (lf 12482723847) (lf 1153043561538371622) (lf 10256632912558071889926)) (node (lf 1126002723126591642) (lf 639028) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 69825364451407) (lf 1022425978204897318) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211543) (lf 8117315071340380995604) (lf 3211543) (lf 3211543))) (node (node (lf 990895282450497676) (lf 17046683655) (lf 7969885255928744820796) (lf 990895282450497676)) (node (lf 14027399367) (lf 1116994970223149114) (lf 14027399367) (lf 14027399367)) (node (lf 8389501029) (lf 140752723673156) (lf 8389501029) (lf 8389501029)) (node (lf 3260743) (lf 6789140491931134230550) (lf 3260743) (lf 3260743)))) (node (node (node (lf 7158066364012550996100) (lf 3539327) (lf 828753594659684384) (lf 7158066364012550996100)) (node (lf 90673421238059478307651620) (lf 1116988373152940076) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107586627) (lf 1022413881831981068) (lf 6107586627) (lf 6107586627)) (node (lf 2072821) (lf 8191291194421656813580) (lf 2072821) (lf 2072821))) (node (node (lf 9731940491) (lf 95666572132398) (lf 828752495550857252) (lf 9731940491)) (node (lf 93696104730989123407855638) (lf 9371765740242601426990) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526426882121) (lf 1022420479841370138) (lf 66526426882121) (lf 66526426882121)) (node (lf 141304358887647) (lf 1153029266276384782) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 2214797335) (lf 112159112347724) (lf 1153029268558086192) (lf 2214797335)) (node (lf 1432213954964668462) (lf 138546787418164) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 811043) (lf 1022438073504071728) (lf 811043) (lf 811043)) (node (lf 3162407) (lf 7674692292762348781588) (lf 3162407) (lf 3162407))) (node (node (lf 1335331) (lf 1144052852273938439) (lf 1153043563014766652) (lf 1335331)) (node (lf 6107521091) (lf 14362001486) (lf 6107521091) (lf 6107521091)) (node (lf 7449927759) (lf 127558584303704) (lf 7449927759) (lf 7449927759)) (node (lf 3178841) (lf 7305739397988488773654) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1368199) (lf 10604306534) (lf 891813885987192864) (lf 1368199)) (node (lf 96218744414351) (lf 1144014369366392876) (lf 96218744414351) (lf 96218744414351)) (node (lf 14832836757) (lf 846754801915494414) (lf 14832836757) (lf 14832836757)) (node (lf 17114783927) (lf 675618011578810382) (lf 17114783927) (lf 17114783927))) (node (node (lf 9731956877) (lf 425991) (lf 1044943976207532068) (lf 9731956877)) (node (lf 66524279136309) (lf 963865984614711342) (lf 66524279136309) (lf 66524279136309)) (node (lf 52232909905947) (lf 124807723647008) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195139) (lf 6789077440436839301140) (lf 3195139) (lf 3195139))) (node (node (lf 1269787) (lf 138547525812302) (lf 8117414170323392626744) (lf 1269787)) (node (lf 8338874188302428700867) (lf 963870382661222454) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1117024664621220008) (lf 140752723574840) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3375413) (lf 1044943975133790228) (lf 3375413) (lf 3375413))) (node (node (lf 11275640964) (lf 819750800296689710) (lf 1044953873959813188) (lf 11275640964)) (node (lf 59929625468997) (lf 9298140915524447191126) (lf 59929625468997) (lf 59929625468997)) (node (lf 132507191877809) (lf 8191020978444014092300) (lf 132507191877809) (lf 132507191877809)) (node (lf 3424613) (lf 936831191234363414) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1253509) (lf 9060335660) (lf 122052099424288) (lf 1253509)) (node (lf 16174686383) (lf 138546787237932) (lf 16174686383) (lf 16174686383)) (node (lf 48934106587207) (lf 1022418280415428628) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445854497302812229816) (lf 140747018076174) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14161191059) (lf 12214255623) (lf 1044936279760240678) (lf 14161191059)) (node (lf 1531963) (lf 1135002771931316270) (lf 1531963) (lf 1531963)) (node (lf 68725718605901) (lf 137999715647524) (lf 68725718605901) (lf 68725718605901)) (node (lf 3260685) (lf 936830091722489876) (lf 3260685) (lf 3260685))) (node (node (lf 120409073901723) (lf 1080983766396960858) (lf 1044957171689439288) (lf 120409073901723)) (node (lf 98531217821732469624815622) (lf 12482887738) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941675) (lf 127558584074300) (lf 1941675) (lf 1941675)) (node (lf 3440955) (lf 7674539171474529533974) (lf 3440955) (lf 3440955))) (node (node (lf 2751782949) (lf 981884784928833590) (lf 1044956073788407888) (lf 2751782949)) (node (lf 8707800064226900869260) (lf 9372081016405773746266) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958515) (lf 6789140486433576091660) (lf 958515) (lf 958515)) (node (lf 3375473) (lf 936833390257373210) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 1153035864151556122) (lf 1335429)) (node (lf 3959808043) (lf 16644292728) (lf 3959808043) (lf 3959808043)) (node (lf 1513271052884082760) (lf 1117024657037197414) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 1859763) (lf 8117414146134136815628) (lf 1859763) (lf 1859763))) (node (node (lf 13624254603) (lf 819750798618968110) (lf 6936723459416915230756) (lf 13624254603)) (node (lf 33538661720085) (lf 1144052852273938476) (lf 33538661720085) (lf 33538661720085)) (node (lf 118211661586583) (lf 1022424877619511318) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445872513900345131196) (lf 1153022669206519822) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 118208171548823) (lf 102263507697722) (lf 1044936280431329328) (lf 118208171548823)) (node (lf 68723570860077) (lf 1135024762163740724) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202699612375) (lf 127558583894054) (lf 140202699612375) (lf 140202699612375)) (node (lf 3326231) (lf 7674638249566820237332) (lf 3326231) (lf 3326231))) (node (node (lf 122606218076303) (lf 136348368306276) (lf 1153030368875036732) (lf 122606218076303)) (node (lf 14564270277) (lf 9372080998813587701818) (lf 14564270277) (lf 14564270277)) (node (lf 8389500973) (lf 1022438074980466758) (lf 8389500973) (lf 8389500973)) (node (lf 3408207) (lf 1044925283570057238) (lf 3408207) (lf 3408207)))) (node (node (node (lf 565253) (lf 95668115922990) (lf 936839987327189024) (lf 565253)) (node (lf 26941189349391) (lf 112155286732844) (lf 26941189349391) (lf 26941189349391)) (node (lf 1728659) (lf 1022424876948422668) (lf 1728659) (lf 1728659)) (node (lf 8121147479) (lf 1153042460281896972) (lf 8121147479) (lf 8121147479))) (node (node (lf 1171471) (lf 1135002772535476270) (lf 7674692301558441803812) (lf 1171471)) (node (lf 135802102669463) (lf 9371783754641110941742) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564384969) (lf 1022431474957811738) (lf 14564384969) (lf 14564384969)) (node (lf 1153061709118554334) (lf 8117504219226196017166) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 3825410069) (lf 117656670355534) (lf 8117504237917893689392) (lf 3825410069)) (node (lf 17248493745) (lf 1135039055815114804) (lf 17248493745) (lf 17248493745)) (node (lf 13134604257418382426180) (lf 140749300523056) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3309863) (lf 1153024868632461332) (lf 3309863) (lf 3309863))) (node (node (lf 12013838499) (lf 100066161770540) (lf 127557308121150) (lf 12013838499)) (node (lf 14698504387) (lf 1080983764853276750) (lf 14698504387) (lf 14698504387)) (node (lf 7449731119) (lf 127558584352862) (lf 7449731119) (lf 7449731119)) (node (lf 3359067) (lf 8191183113528157863958) (lf 3359067) (lf 3359067)))) (node (node (node (lf 335877) (lf 138549069389948) (lf 127555697311776) (lf 335877)) (node (lf 1071953480082866318) (lf 1080966172666970156) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 16443482309) (lf 1022431474152505358) (lf 16443482309) (lf 16443482309)) (node (lf 1693419988264583224) (lf 6936651389728249266190) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 14026940557) (lf 131950321729588) (lf 8191345250811324891172) (lf 14026940557)) (node (lf 66524279119897) (lf 8855419035764380090414) (lf 66524279119897) (lf 66524279119897)) (node (lf 104576584825608357357961242) (lf 124809334456352) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3482023) (lf 1044917586854330388) (lf 3482023) (lf 3482023))) (node (node (lf 1270064576834265098) (lf 14362001413) (lf 936849882932035640) (lf 1270064576834265098)) (node (lf 11953940559313576148996) (lf 12214648886) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1007725) (lf 882808887701962812) (lf 1007725) (lf 1007725)) (node (lf 3359031) (lf 1044949472692011028) (lf 3359031) (lf 3359031))) (node (node (lf 88858040197222780681601030) (lf 981880386882322478) (lf 140753059217476) (lf 88858040197222780681601030)) (node (lf 100344827939109294114947084) (lf 136353804124246) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 141303419314385) (lf 6493929530858903093260) (lf 141303419314385) (lf 141303419314385)) (node (lf 3359079) (lf 1153029266813255702) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1384593) (lf 1089580) (lf 936856480001851424) (lf 1384593)) (node (lf 1080961229026295952) (lf 1144031961552699436) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 52232775720983) (lf 1022424877485293588) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056315) (lf 1044925283033186318) (lf 2056315) (lf 2056315))) (node (node (lf 12013756563) (lf 100064618659894) (lf 7674692302657953431590) (lf 12013756563)) (node (lf 32439015923739) (lf 12214255668) (lf 32439015923739) (lf 32439015923739)) (node (lf 16980353243) (lf 1022431475628900388) (lf 16980353243) (lf 16980353243)) (node (lf 3211535) (lf 140747420729364) (lf 3211535) (lf 3211535))) (node (node (lf 14832328853) (lf 1106020) (lf 891816085010497596) (lf 14832328853)) (node (lf 109964519030918) (lf 9150548933142830039098) (lf 109964519030918) (lf 109964519030918)) (node (lf 1958059) (lf 124807723647038) (lf 1958059) (lf 1958059)) (node (lf 3244351) (lf 792716001010778134) (lf 3244351) (lf 3244351))) (node (node (lf 3825541157) (lf 12483543098) (lf 140753059315792) (lf 3825541157)) (node (lf 52232238784583) (lf 16912449636) (lf 52232238784583) (lf 52232238784583)) (node (lf 811091) (lf 8191093036038052151308) (lf 811091) (lf 811091)) (node (lf 3482023) (lf 6936714446720102334490) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p34621 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ee699786070c1e22dc33a854b0cee01bc263814d19561a3434585270706370c6d28bb9090a2f4a997c68b18014cb62938dc29773145428b8bb8a647132c13e8d8992fa25fc044472d8eaa06d43e7872c923b1cc437348b7a646152c10a8b690b0e15ec19c82f305d636242f68d412656495c45b8d2304b6090445a48b78d160bcc4d2868f249a4c8448e832f116d4cae346868b08462f0c6008ba7246a2fa2375c6eb020e1fd4387528580d24a143de5325a64a1ba2994c393028a12f420f93278f764c9640687aaa64715ec19c85e8a643161c2bd926301124c7e0298262934b268c4d28088a63b0ce433a531b81b602225b4c68b183a1a3c5cc8b691b114c660a9808896d30cb41978b6915e24c5e175931584ee0d1a5ddc51717754c4e13e827b011111c6344850d242111a6234860b08e14c461aa834f08cd4a3e34684ff251d48ae344863724551ec640a87b08aa310ec2a847eb8b62104c2b687eb08194c3e3e887a4a43b16bc28a864524394c360708088a6171e143bd47e58ffe1f9294bc56d252e1de2949c687065a4a4a355c82b0ee61a0c35585fd06014c26921881ca60f15cc2b79208a5af1b0c96b52998a664a62982c32325c54c0e32185b50d514c062c0861d09e14bfe1b88544a5fb1834148846706c600da97dc0d9019d4be62d186cf0d3d4aee1d08088a41f0eec21d84fd09e14836347920d062a483c148829325751c8640c8720a5ef06bc1c692f58e564bce9428068a41b1a3c2c4822904564832978c7290edb20343b652ef86464b72976c20f0aad4a5614592948fd71fac410879e8ee31f3c3b852eb8b5e1aa2974c5c30bd91fbe3f7856ca5cf170435c52b98caa1ae240fc68f0c420a4414992b909e51b7636e881ea5cb104c2e652a58d0a0ec42ce92a48dc71b8c40e8694a5c71a3c1128312a5c308942c552df8d1e08942e286c10c2a0c5a96ec16525954b6e306862108d54b6634782250b8a0c3c30a86c08f7f20b43df46af8d061aba96bc3270d1e4b5631b850d0d414b4e2dd86aea47f1a3c91f52d18b821afa356c6470d591dbe034876f05c94b3e31b846aa59b0b441328340a5971a3c1458310a59310f421f8036a58f1a3c36044b18cb2049c16744ab8962184c25552c58b7a1a0c32383310d554b0e20392c18d06190c2da86aa8a9314cc2a452bf8a7607b290ed21d0d514af637187e90ad91f1e2b6881d105a1fa2370c6e10f8d48d62ce84f70beb145c34185f50d26207437187bf105648d22fac517076a16ec34185f30bea1aa421584dc8f8320843e052bb87824ae61df803687730ef41dc8036885710ac3e052b7a53a20c295ac5390a7600da959c4410a4213ca958c6450a321aa2957c8250f371ffc3cd52ad90661aa2955c5cb2553207c41087f8a54f484c3fb52a5905e1b743e0882b0dc6207427b86930bea1372951c5af0e8f1a0c35546df8cb2049c1644407a51620aa126c5330eea1de436e86df0e8e1f843f7824d0a92101c2b652a185160c8c94a529f8e924a7640a87e2a537086c133824aa437486c2b6529986e215223d9c7e50ffe1eca944c6b12512092a94bc7ff0fdd4a562bf857b061d4a4e1448300a523110432c8521024e12ca354c6830d514a3e31b869ca51b1efc945c82d10391d2e3ff874aa5131d2c3ff8832a50f194c17586788edf1dbc942c7f50dd54a0e147862301fa0b22940c34f06fd49fe023809f07c602f20e8c0450406074293ec70b24f7206c393415f888213b20aec15f001e057207bc0f701ea188a93cc6150c4212a293bc48d0926188a93ad04f0402417a939c043029e0222938c39b094107460dd81d0a4df0c7c1815087a10a0e3c848507da0fa0e2c1c4907ea0fb421c1c7907ca4db33641c58cdaa4d742241c49084a4d30e541cb83f2a4cf41040fb9032a4cb07e482044a180ae1282931c057040e0222779c17b03023bca92dc3bb0b1500060fe8011000208bc0e6925b04d912860f780350701126e250849b0c4549861cb842ca4bf01641cd8088a4bb0e9433685df0aad496e3a7873190361cc292ac05724a949661018057037607ba92bc057040e49560f7801f0111494e02b820503e11e4e40c8792a4a31a2c327924f8b8a1aea926c2f105e60222925c3a5011115762ae85630c060c04924c805102a1dda3cec79d0ada1b843f852478ca21314254524588821a3427983bf06fd490e4168772a4171a0c1448647061248cc355442b8dba20ba212c425010210aa8bed20b09e538568be8e1507a64602920c683065e16f410f86af24660c12914c5310c62166c914523f86220c4c30685770d4948f638c880d0e0148ee32c8622a473099411b5237824e069a91ac6830b760ed435485fb09b948be34485a707761a9430584f0a44f18bc2cf83210d290c0e341922f0dc6207418187750dba20bc35686af0be6156c34a4303860617dc9135233905e48c64108774a45f1a0c3b9882b060617f4356522d850a0c02915c50d0d3948a60e58542a44f0c142b18694a44b1a3c911c323061d48861d08556a43f1a0c3df87c10dc61b7440e882f0d26156c354521d8ada20bc90dc8210fd54866313859d0d29485e1448306a42b0a2c14881eea42720b441552118c6e1a9241ac6e11069483e278862106294836278920b888a111c01b52098cae1b022a8c4ff09d5153e2a780870aa1) (ReplayFast.packedGroup 6 0x236c46e85bd04360cc429881dd21423814118854721e74a7c12550e980d601e400f81eb00860104022934b116a266c19881dd214243ec7028f1304620a74874833921e54d2e2cf81cb050618bc323806b00f2007c0f58045268a4d2c15182ad21494d2e29886810086011c3ae87851052202c34c860309ea10c431a846ea13f011446188e7134626ac0e5909ea693219444d88870662077419190faa68f23ec463889f10de165c0e5821b06424d1c9a482369cf342841218e78a693227c0358079003e07ac0229345048242929a3c6810e8a1e144149226a68b0114867509f83ba0c8c84f53438c5a4d062cb933f8d021a5299ec653051607b46dc533b8c9e49ea99cc5310fa6150299ac75b26671ffc3a1522d843e48b2945c1cb2191137e219851509bd1aae34a928b0d551e8e3ff87a2a583145435446e38dc61dca675c2950c45269e343821f06560c0249dc837258116664d389a10a6216642e188950b3609dc92889b50c8616d44718631039615043e987d9105a1ffc3ef875b0a8e07641a2834704b60c6416882eb044a0a8c99a8924920b0a8c401c7d90ffe1d6a2ccc06b003e01e445f81ed2666238c4d385b9008e26842988043008a18c499c89050c9607741418ceb0a8e1f7c3f0882d10421f4c40185410c061664218893b0c6a142c237533993420bac1a386310a62099444a859b043615043eb88150e8208dc18c8342a66f1f5c40a8740a667238c4d081cb1129201640a8431100949269248602a65b07dc68f4ab5956a01a2992c069156a02d293dc5c10d7536e617582c69b330bac1a34c4d887614042374b698b8609dc2f448b785d6194c33a47e38fc620543d0487585160b1a13cc2790082011c6e388b716d21a2c2c28d990bc636e41fd84f5131e21d4626889a90eb165c3468c4d10ea17d443d4db980ea109a626c041008a3132684c7ff0fb131366a08d09046231326ccc2790082011c2c283f7125e01040238db31b320f4c62646fd8096206437e80c29b4b1cac0d94d598b6a1512374c80d0dd201a2691c7af035e1e0c3974bcfa64a01a248ec069123a073230cc7d7102a208a263c14b011109e66e382790c3215ec2f68b690d1a1a2c307860704fa4c4c92684c70ced26e62488497035525063db871590321c5230cc05300b226e43388bcf12821862655c8211006180a4a0cdb31b4a100463446198c32015402c860f095e25046dc84811b492f3e02a8caa9373015c02a861b0c1e0b2c47c8cab13720ac46ac49b980ae348a2c3c4010902250213ccdc716d209e42c3486d863a0c7c43645878c1e181c4dc86770bc6161c92646eb8dd601a2455c1af0e172f3c38c45879b72350430c860f0b0e15ec02a805300ae01646558c691a4609746d284af04861204455467f90361c2a13ccb69116e371c13c89b90bc6196c03680df01b619fa6e1c4f7176133de18e8a5a9773292c55ec31d14c92a161c884bc8cff18b42cb85310cfe35046dc8ce7189a31a40a28039011a012c5428693104a1ffc3ec85410a7e07f4118839100d202bc55acbc10dcd2a166dc81450c32181c27a8467250236941c68be7097929de39481b493731304346868b120d249e0738118898f131c483c5271133370c3458899118323045e6851317c5230628a8517176d2266346868b0ec32fcc5de851917a109e613c8761068d1d9e0a681288de706b493d86f28ec315ec13c85ed16d21d8417587670b0e15ec44c825f01b6493244cc68b0d1e22644608b9f11cb0cc455e48c1865a0cac57d48998d161a3c3bacb49156a2dc23b3c68b0c36183c347805500ae26e449382cf065a241a3b0cdc70ce2153445b8b6905d6075c3b088990eea23923b0c1d70a621a2c33f86190c1e1d9c1c18a770ec2044c5428775168a230459d4a85952a230454f4a778d1a1a2c5dc8775150a2a7c28b8a7697731a343458b45164e145c58c47678c32183c99681130ec214442548bb88ec30b44345867f0d1e4ccc3b38775168a2cec32187608eeb072c67b47678d1e2c2c0e58d088ec34cd410e868b0cfe2d9415b87610ece20843c28775106e0c0418d8b450b6a1ac299ac28505122c02999ca63152a295454f8647051216d435882b710621d8e40a8762a65b1a3434586190c1e4cb2998c631265f2054402c8050c054cb62578bb926591eee40687baa6431c94944c8190df92f9e0d787bb179f20343944bb98d1a1a2c5dd8bf7179e144c5f342799b8e2da43078607251219dc17982789183190c2da84af095a14441b486b1256e151213cc54d0c1e181c33b88c104f24c82460c60f0c0e19dc997868f05d64c4c929892713522304483832f17714cbe34589b905e64c4a944d2890d163052991c32b16e11ece32484890f6615125ebc7a91783206c3794bbb978214545dd4bc197ae14645e052898d1a2fc46e3867116d2301c99184c7029a2f8428a86430b6a1a3c5c882650cfe186c3078277151e2bac10e832f251207640ee82cb16c94c8e4c993129a270cb455ac32f15692f4e18f831d10d12ee60ee8d1296d3183c2bd86070a96179c52ec3a30ce522de45b868f17fe35f45b48a5d160d2da618e8b37063e291252ec32114b922de303860f116e19d45b4857b17722f4c2f6860f0c0e19dc33a854d0a964c8a995c6f310361c5a5e9c54b0a9a2f4a6c4c04d0e2e04625e9d32b1b11)) (q (ReplayFast.packedGroup 6 0x42601d81088183012c06040c38096030a062c04b0189078602781e083c7013c0f141df809e077a0f2c04f03c9042e01d810a820f00ec08347df8d0e485a1bac05106e90dde028837686e701441b9437980a20de23eac8210fa91f4641687ec8f5b20b43ef40198fea00623c6c7f50f191cf63fa873c8e671fd439946f78fea1bda3a9c7f50ea51c0e3fa87028f2f1fd43d6478b8fea1e5a36cc80d0db11e16406878a8e77203439d4719901a1c62386c80d0e191d763c2875c8e8b1e143a247b58fa21ed23f7c7ff0fdd1f5e3ff87fc8f9f20544094759902a1d623c8c8150fad1e0e3c187908f5f1e0c3d747998f061e623aac7cf0ea91cfe3e7873e8e6b1f3c39a46d790361b5a3e4c81b0f911e2640d87888dab206436a47cb90321f2a3bec8190ef91cde40c87368c07202430147f1900e180a3f6c8010c0515b63f9856c8ddf1fc42b646ed8fda15b2034c6ef00d11b9e37680688dcb1b9c03446db8dca01a200cc6db00311b6636c80188daf1b5c00c52d38b5a151e2998546a5a31a0c96943018d0e0c02184c68706110c1e34383068d271a0434946998d021a6234bc6810d2d486634092188d631a0c35844e18d0a1382272c68509c9137634284dc89c71a1427145418a6215022a1c5310a850d4e02c83528ebf014c3af48f38a7223ca3b3c0550ecd4b0e345933aa4f71a2c93d52bf80a64bea13cc68904f14ae634592d0a5671a2497c52b18d164b9a94fc68b257148463449210a5031a2496a527180b24a0292ec5bb2561494634692b282bf1a340af524f841249c2917c21524b9489e345924e83d7015c0f541ed80ae07b20f7c05703dd07ce02b81f2870b01641c2437f80b20dfa1bec05906f90e0e02c83828d7b1a2c35e46bb8d161aea35fc68b0d7d1ae634586b88d831a2c36052098d1648220f8c05703e113be34684ee89db1a3427643178d1e0c5a279c68d09e513ae34684ea89e31a3427845518d1a1542281c503245d1a8634486a0838f14ec0e343578a720d5a068c05301a1035602980d482570154095412d80aa04b2098c055026104be02a812e81a7014c06940cd80a60332067c053019d02f602080bc8253015409441d7808a075a0e9c04503a5075602281d486cf011c1b3430f8d1e0c3a188c68f06210c4e3478312862b1a3c18a52238d02489a352c6890d491a8e34486a28d3f1a2434f469d8d121a72405c0531015266e340899a92771a0449d520f8d1a483a90ac68d260143a602b92bea19f1b1c928505d846608bc701503186e247ba36ac6d500313bee052858a87030e0429c83550c453bd631181031c93160c2c080ab25692fde019802b07852f960cc8193013602f241ac5b50a8d1e9641a87a49017036c3af435386a60dfa3afc0a5019d0ade14186830c62072c151875d0eae1e14416883710161d7c358860309060ada4cdc6850d0e2e1a4bcc59b039608da49dc6850d062fda494c635099619da177c6430c8a2f92176c2ef05d9247e32884ad0c1619da484c6510c6a130433b467d887211b233dc67b0c0a19f2479c399073e0d5a474c14d029619da415c6350876188a3f4c695006203e40f682ce85db0bb404447d9a0623bec14e905c8ee73bdc72484011de91a5602a8057059d166631a84c90ce501ae13c807900d6166434a9215267a1dca3bdc77b0f0a24ea371c6810dc51dce13c807900d61a5490a92510b32488c2cf92c30ee6246c46d88fb1336268c10e862f065a4a7a3b9c07500f201dc03d925500d609dc2e1921524a2096c10c85890fb21fa43b988c7065a433a3b9c62d0a62167c34081cb050a43a42a09339065a1f5c41688fd102a1dcc400864310460c1c301869902ae134c21884f509e223ca3f4c62d0a62167c340890911ce26ac141864b0396150499c87d7105a20543b988011046485c301869902ae134c21884f509e225e23ecc62d0a62167c34088c9123e24a447481cb0c8616d414185412672243c3ec882d0ffe1f7c3f4882b0eb635642a3856d0546101415686b0a5874c5c34a50cf8b3e1a0431690cf043a43a447388dd253f16d435550e9843a072c14290e8a19f011486788c8a44709e403c806b0d2a09dc90a92510b3221a44438871113618bc6cc886f065a4b0c9a08884a42b09dc2e1822504b64854911523990de219419588709c0b14cc2dc864b268d1a5613c85991c0a4cf499d8695113a236c46488e70b2e18b484fc21f0e85228e3298db88d2b09e499d85991c0a4cf4317909f0b3e1a5445a891b1346086c3a1c32f253d1a562cc82791c0a4cf484f933b03961a543a188a311860cb49a24743a6924d2a34ac2790b32381499e909f03961d0c44f88a305d6087434a4743839616642cf827926764cf410d934b0e860cbc48482eb247214c43178741102a1f5c2a047438436072c47482eb0d2b167c31786810d2a20943ff8743247348e41a3534b808a433e0e590cea6930cac1988928a13f219499d8e05213e21c4197889aa68f07742a3533d97a623241908870a53f16f4355c6810d5543a61808773105a4ce284fce050c5e1a044328871110a48b42cb86e29c0b01ac03c801f267a07ac022804126764d1c84f90e90642227447388dd0662077485082351c0943a6021804510ca226c434888706620774850829f1e25427e0358079003e07ac02080452692427c32390e9113a) (ReplayFast.packedGroup 6 0x4b0632292c0a94f194c9e454a585321502a51c5092421528619293c6a7931a3c9e44837a61620dc3a3549fa8f61502a4ec26d015e2f043a7549ba8f61972a4cc65d26c61512a4bc7470ace0c02a4ac65f29271f3c3fd529f8b824a7aa48c1cb0fe234242a0548f8fde1fc2a46c20f03ad522e14187d0a9130e841b347a386e2497428c88330f4610323d9c3710f65521e10e8300a90b09942e55483837607aaa3cd479106552063ea87f8a7e74fcc418547f8a8251ec32f547d88721332a3dc7d5102151e63eb85caa8ef18bc18e933ea8eb4a9c354547388824dfa0e6c29d039951c6096946f81fa03ec311546d802e003c20080c306e61e663cc8706a8d7515436d5469829a125c095546781ce04221fec56f0afa0fda1fac3fd0aea0fd2691cd230831519614882290629518e084946185c2517e3b88710a8bb0e241a6810728560d72a2dc02d0179516600380b0a8af052c10382bd05e9515638a8116a8a700e436d54518072013407386eaa89f15dc2c483f8a89b019c031944b97ce12e2a24c671288f0e9c2aa471f8f321c7a37dc35d0f061beaa22c5572887020c266544181c210baa1fc07d099950f61f5842ea877037c2165439822e00540ef54378c6a193c33a543588761404a19c16709d950c61cd8382a6730eec99c542f8c0a184c235542d8ade15f41fc542b8f061c4aa14c08700fe10b2955c59125550fb61f083ed0b150b360ff803d009a04e497942c5859a18541625427842a0e9c3388558a84b112c22c8622a847099c4e549f789a227daa10c7e50fe14fd606b93f4a83f03fc311541d80660df239ac0e7020d1be60328067039a1cd438886f92837042400780aea81f01940088015281d506624b882aa82f0afc15d8622a82b0b0431154138e6a1be2a08c6f5015d503e05786f7020d503607481068f9b1c0c3e6540b89460df2a02c29d2809502638b867f020d501e00780b08e13039c08387090e2a1ffaa02c06500ce073c08594038e6a1c42391c08d0e4550065e086fe8e47030ca0086fe82b703b40ad81190e321c8aa00cbc101614ffe04c80d7019d0b2e30f861105954ff63a393fba4660c02955d2ab0d254fe610681d2a7ef194c16352bb808e4aea9fac09901794fce3e7865ea7e314545f453ef8c3214fa9f6c0ed022d4fae0fc81f721594fa604980c29e0f00ec01f803d1e0d4f9e1c98daa979f07dc5e753e58c2a4f8e31084aca7c30e5441553df8f9e20c29eec1b903994f6e644829f1a094f66285846aa4771a3c145923aa7af042433f8716a7ab16f435853d385ae0a929e8c32525954f3e1918311062618542bf86ba8def1bdc38753b185164ec29e6c0f902554ec611293b126954f2e2bf8316a7930a2c31153c785160c3a9e2c1cb0c6215029e1c2eb06460d0a9e0c31d10014efe2de86aea77b195c91353bb8c7a4cba9dcc28d03d94ede0e582a2a76b18d41758676a7670ed42df840ea763061418b539f8c5e167c9cf53af8b3a2eaa9d6c317030a0c3a9d5c6c72753193c35e53a7813200da9d2c5c50d81307e3258641183d3096323864118494e561449394a68b16749a253a3829204a29d0d2b71c094e7e1908698a73b14cc325932ea6b701ec9ad482d8b7e20b29cdc22b06254e663e8881ca5eb4bd40d65397869e11b29cac28316114e4e0a6812ea723081c0f8538f83ba43ea9c6c08106cd4e2e1b38468a71310e423544e1a51a13829c3c36308cd4d3e9a786c0a70b0cf412d53838cfe1b929c0c21d050a0c1a9bfc3bb0a0a13c25e7cbcf08354df62cb862d0d25487e28786a481ab028c06a4561a43e13742b085650d26101c354537b86521a8a9bcc43b08cd4dde203933ea6eb06fc0e9537382e20c8c906537181b6097a9b7c5a90b15089e21c8466818f089c063825ea6db424c9b5d08b080239da9b4c7c109b94d9e1ae878300d14d9632e93638f5a203a9adc651098a021c04280810c6a10e42cc925f07424d6a9b0ccab105d180e3708602a6bf0284066535d8c6a132433b535b88da12bc0788128a6b31b744085357829604a29aac2150aa54d4e314865ea6a308542ab534f8afe0c4a9a6c25f04c2088c0f7534b844a0c3a9a4d34509c14d1e05080d48eab1b9c3aa826ea68b4a3434c534186524a0299ec6d70dfd4cee05080ce84eb09d41398088a67313f4992c43b09d51afe2e286bea62f167434953018caa489a97fc62725fb167427b929b251a1a4a97dc285265d4be628785a70d454b9e24884cca5ab169c287869ca53710cc27b924587621372916c20b03ad48761098552a42f0ed426e520b81f204a28bec6e70eaa09c26dcc3290d3d35662cb86988613087c18449278416074a3d0c2130aad12263d087b1091120d606c80d2905b086c3f7482b869e0df215bc645056d208614992fc849b16fc126481b80724c9240cc68324391fae1d687ea8fd30a3c3f447b38a661eca2afc68d22f915762af855c902b192497f481380b24912406c32d241520262998834900f1a3441548018d0e48b23ffc04d124d1ff62998d588feb0a2c6dc44df8d06137a3f9c5b325351ab634186ac8fdb0e8c21343058d0e0c1229fc5310a7d15162998544839f00f40e741cd807a07321aec03f06b90d7e01f835e816700e405940af807202ba058c039016102d601c80b48233013408c411b809a046a08bc04d022d))) (q (q (ReplayFast.packedGroup 6 0x3bee06c80d12a963beab0ac0db2c27067c99d5611807e1e14374800d06b9583e06c935ea81f1bccaea46f9a81e1be2b06c29d02151bf6392800f0df9582e5e095d4ac130f64391541f81b60342925c0df283d02a6109924a814f02a4053858aac0f0f940cc5605806a074ab01c0db084d58062d2858aabff0e3c1e8878d8f1a0d72afec65524f51b1636292b0abf705b40b492b487bb0eb41ee55f98c16184c33b55f78a72187430884a92beb0e5c1bf543f801e045a130c081287d0966130857f04b157ce29985ad257957c65078525176d57be145934aabdb163c29f55eb81fa504c27855e98882147c27555e78c1a0b22af2c5a50426178c95d83f2abc71644a3b55e18c4e52e2aefc5230d7950260739408abbb0e3c1a683ff2b1d1cd609a8734abb7128c09555d98d9249eaa0fc3e901790406080941eabaf0f54aeac08d016156ae1a695aaaba70ffcad555d18372077aae7c03f071e4bcaae6c6f30161572e1cc8088aad7024cab555c9826e55faae3c5c70849571601995bcab87036c06755c1811e56caadfc42306cd56f624b837c8f1b1e3425c55bb82a619c417a479586ee1e541af55b987360dfaadbc39706f956d61cd837c8f9b0fa4213451d8806134406187cd0a3956ce1e980b0ab63023c05855af827a564aad6c3d12abd56ae1c58372ab53134450a55a7826e56964558118ab47085404455a18a0254be21d84f0a81304d4a04952eab3f0234061559dab125652acdd46f0255566633f9594a5871b14961559787320df2acac7270369564e0739548ab230f441ae556583365592ac7c48506e556265e087892b11563632b86bcab0f0b9cac34863887613b2430c86310c20222ac5d417025956261ec835d002602c2ac3c01d004a0222ac2c01b00460222ac1c38b07fe1062ab9c19d2ae5517ea2f810aab030f64058557f809a4bd21a8c35106cd55f665587e10a9155ee028834d26cd55e610a8554aaef2e9c5f484f717fd55d609e940c813f027404f858aaae71254ab25571807606d439387290cfe1ba40048106aadf100c061556d84920302ab5c40101851bae01d86eaaad300ec0a083930dd5559e31b86a0aacb05349e65563887212caab0c3a3085d557e1c4834d06e60d743cac7890f290956313933e84a3094412a858aa8bb03a4a2e5413833a4f329eec48102310f8606f83e1013e02f2059c0b328264f72aaec0e9053a0422aadc083010a155aa96c1fb2a5955660a6849502551b9e37387718ee20b8224ec13701da22ac08b40fd893a03f4095555781f21d9aaaac383070a0204aa9c02f01a1554621c84c10c6a11b2aa7c1350e1100163c592f3000a0dcaaa6c42d084e16941fd554b814609440685549835e49f4083524b81c2492aaa3c25303da00b40685545807e0e44979554381260302aa0c481195154fe2a087d50fc154f605092b48597015402b82caaa77015407c92b502c604a2a8ed51d19de351414f8c76aa730e1ca1e952aaa6f31bc0a08cdcaa6b0f4c05a5533853604fc0845531826a54be0738116aa5b0ab4170552b9b2a0e3c6d5532da65a3412a94c29f27b9549e2f0854e990b051409e8c84aa4b1c3c083552381ae02640665521811e02baa8fc53b124d5476a8e8c7b053231c2a8ec29b053a33ca48ec1b91239546ea8d86e4a8371ba437286f50cfe506aa8dc67f0215546601d803f18fd3156027804b18a9545e04c80d0aa2b524c2e555139a7207e468f5511809e347aa7bc39929ed543e38d8118aa1b1fbc3bc8306928304644a084b8aa174a240605509811e1bcc05755078a764fe2a82d2430ead32ce6598caf053a31b2a81c13702315406028804d194153fe308861d0a720dfc25754fd8c22187c29d82c903dd53ee29d94f9841e074aa7bc53909220df2a7acbc1015d53ce1f294f1873a0d9aa77cd0519120a746aa54ed8a4a53ae1d194e9a87e10b2a73c39d01be0fa4217477b865e1dec400543d81be50f2a72c0df084d538e2a585e694bb184430483a514b9538639b86da9b6b14645074da1999e332414e8c6e994f36846da8481194d537e04280830aa553761d294db8bc65366070842ca9ab05bc0b58036a50b16bc31d874698d314545be4381809a0e047334c67a50a12e2253c56f0aee097a250c78b0f790e060278e8d00a23af402a84a105860b0415e83811212129a1c0c04f1d1a014475e83810c6a129e766820929b10e060288ebd18d20e041cd8ecc8943013c74680511d7a31a463394d503de00c40e194db094e128409654db80a23af4a6a86351d9a53661cd8554a9af053424b812ca9ab013c74682091d991e363c687bc894f127c2538622a82b06cc393867f02111286042808306fa12841aa82c32829534e10381eea9a31eec25c54cf8376074a96ac63725a953361488229061d532e314853ea96f193ca5b54c981c20d12a63c3430bca0d022afc177103e05dc2af8316903f188440f455f8b1208a4115855ea98b10cc27254c3a49a02242a6867aa983191c3a354bf877613aaa5ec20d03ad4d1623683ef08d54a6e94d84f7268952ee2cf94b9a6ee1aa22f8c325256517be2f8856f0bdd20562998814a51b1a4c9469216a96f1b1c35d54b58d264d6432e54b38a8a19741b484b5095152c601881eaa95f147c36054ad829604baa55c7ad103952a641287d70b91207e27983c1103d) (ReplayFast.packedGroup 6 0x4ddaba0d3ff2c2a0fe2b9fc3a5084d5cf610f9714a937526ca655667864e599ab41c3ad2d055cee10481f0ae730774b53455f8a46157ab9bc5bb0d51137e31d92ea8857137c21592c0ae6b16bc96057338a9e3712b98c58f04ce4f1499bd33712f15cbe132972d85a20d1ab95c1cb278a5ca640182a6aa0b0a1410e81cb060e541415352e984ee4ba29fec32f0b7a087c9fe572784ce51e214bc541052e197ab92c51717415c8e2ca859314cd524631d86830a625242b90c6830a6616d4a4746a38b461b3c351571f860e5c7692187d2ae3752bc2be95e8ae3320bc9189486ae2f1c940d957158b7e0eb495e56ad876a5ab2b89c6572e2314a435e570f84ee0962b86c28b06464d2ab85c70b0235101628294be85f716d429987e505f61fbc20287fcae1316ecb83c59f2bc15c1608981a2ae07545c0d457018dba488a279c16f078213cab49c5332d25599619196648a9316d42a44743863e08742cf8742adff145450956fd82e25bee19192caadf3087c18352cdad3e4b342e55399850a4e64a3b56f78b1e1fbab7ac1930332026c0bc5547840a551ab79c20504fd5bc632b95d8addf2ebc5e5841318195baeb758b10addb196422081270a4212b2b48c28d2d215b9e0b396e6add72cb42098b16add3195431156e78a42057ab72c5330b6e1f1ab71c4eb030a13cab70c413176d5b7e2e294af8caa52bab2dc1492cb55b762de9376adb7209c98b56d3864e4b726dacdb5142558ee2de96d2a92f1ddc4189496901358ec9b18808adb3108c93156d78356069cb6ac0a101a15b4e2dd8ac6ada306140c083f8ad9f0ed441656cd9446285428b8a0ead97145c5bb4443895a12ac221837ea5c31a2c2e292e0ad93149435e56c782ca14a2b62c6570d754b1e32a8525258d48de2929236a7af039c09a93d6a917074c14682ce8f3b1904a4543dd8f3a0f726c4c6d7026a3622b61c6550b8a5b0629286c0ad7f195425456bd824e14940d55697875a5a5ab5dcded20d20f4c83256b98a6616dc1da87eead6f4fd40c753bb8a664eea3aec75d10515ad638687aaa5a71924969447d88fa4cbab59c60b09e15ac60a192f4ad5f0eb43f756ad8b7e1fba5a8c5b116a11cf60ef873d0e355aae2d685ca87bf0ec41ef4bd797ae1062b54c1bb03d95a9e2d6863d0a8d5a960619321a64206bab51c08f2b994f5e9eb8116ad4303a4a0ac13d28295a7e31e865ea7970a2c9e59208acc3192429983b50a260dc4b3086eead1b14ccb46569d8a661924a474ceb806600d4675569b88260f72747c4031d1d5a6608e8154ad2f14cc2db87eead2b110431156938b6e4af2b48c28f006d51fe2d896908bfb16540e5947f0a8217f4482569188261722b47d4cb290352042e4568d8c924cbaa8ac58f2a2a5952b45c5c524112ece2c9858f17655a260198178ad0f04040bc525b8b4a496ab42c0dd01795a0e2d087eead030ed427252e58b624b92b3fc3e307e2162aa3fc58f28fd59f62c794cb2902172ab3dc56f0afa0fcab3cc35907e559de2d985caaceb066406e8be4ace7081c0f656718f5a1fdab37c14d025559b602a8053035559ae12d92bf04c559a693c87670965599e0b28312accb05941885663a78e15fc904536982ca4da2b30c7b509154da614583168ecb089418b474ba58210cc28a9369105d092e10f828903ba0ad4125874b0ec9597e68487d70a8208bc2e5565d829604aab2dc0f1025513be2cb862d0a81111e22294d509da13bc22383c1006d111622283bf09d513861d884f709c24df2b2cc58f1a121f5ca6583d10b91595e9f99284a1e707748798e04aa1b1a1ca8654798b5e163ca3c9284ac5b20742b3962cacab18c4b265349876213dc9a456538d461a842b786050d755256a4a85caa8f7166c318964d28f64f12a9fc58f2a7e38129efc3312c9a4f7c94256518642086c133922312f2593e3a28828a6ef4ddc3a353c1a8ee4c249e05487850a0c6ca43564d85ae190432f42b78a620adab10c2132c4155f6299957caae304f4ab854c38da2530a410c621104158be2c8962e8f1b0e443c6564b83fe1dc2b24c145289555ee1c4957a816707dc059400580a20012b23c13d2a91518e09f94628fd7164c3f548378c8e20daad3c0ed2b4d1476049851cabc318ecaf05645826e06ba634cc691705514609b9450ac87050c0d647a38b761e8aa24c215289151161d39444ac830e742135631851258c2a60c5af298158760a5961cac1b04fcb06555d827e55729eec13b27b954a60fb9528ac7f04dca84554781b2551ab1ec13d020d07360ff81ccac7718f49a953b58ca64ed2b12c14d2c4958e6107961eac6f083c91055bb842a56eab1ac20903dd532e2c794ca902b16dc40a540b872e502a9d7c591275d202632188088fff04d43ff47fd8c861ff23fac6530fe9542e137874daa161d32a41c2032905552e06c954a8703012c1c0551781ae545aa51c5a7294509e62b98278ac670e549384837865a20dc9495631843a0cb4180562fa6ee5302362c64f0d8958b69218300ac570ca495945638ab6158c9fe562982ca4b8a98cc2112631589e1b3802f0179589624c812cac470e5c1c15621a626155ab0fc3a10aa9587615f82f50ca204b2228c45108ca188a99dc19b2675586e23d961b0943128425c561b88f60ffc1b95619810e02140f580310259585e026813b0dd1)) (q (ReplayFast.packedGroup 6 0xc1c0ab9694b02716bc15a8b8f065a191c3a396cf905e1b74b67580f863e58c2a60c32d29815bb615a8b8f2d9f578c5975695ad2a2f7c409d6ed252214844095695a4ba2f229cec21d15194a663619340a143164499f47f38bee0c1a3edc7db151a2ff49e28b2e8ec716ec5e4474997de4a445ef455f856a2e3c36195e318210ad6546855f2d2a0c8c971946525962ba45b182b518264b5c6088b2f06424a6215ad69506460ad43068310856b5a5419192cb16c62cbc14192e315d230140ee86470abe1d243b182b505a22cbcb4a832325c62ba49658b63180a0774a3281f30abe43ec14c90a1124e0d023a4d69506464b8c57492cb16c630140ee946503e6157c54687490fe6302c87d92b3064230429c7c21505e90a461488229062d4a6660281f3271d262e0e58cf48acb484c3df84330a2a1594960481f8b6e4a622afcb2f143e603c608862f2cca0a041458b63103e304c2af92231519157e4c589890abe2fbc5468c110b3e1a0441288232d9e4e74602481facca603c5e4828b16c6191c608862f151a0c842cf898b131216ec40f85bb05162d8c3238c110c5e2a34190859f17de145ca5c481f82ee207c28894b88ac314543228560ad9f10cc5ef85ff2d862ba4b678bc8b0230824162580fa5ae304cc078ae906622d8c9778a1eb01f0894b338a1eb01b138cc05c3b517915da604d8036ad2b059450f562d8d1a5a522b1c5632ed258b499f5809863a2cba3e8c2890d021f4440e933e8db318bc597405d8e1a1b6402e8108ae7b14c4b9e87f728fd526631f83710b6e5262c03c0df24c1601618c95eeafdf14c4bf7573d8d0e5cf2c01d80307e552ce31e94b2b00706341fb58018bce17a40708426afff16241f957fd8802419abfdc1670a5d4d669ac825490270e6440957f9a4264b123b8c32f28f11c763b8871cacb359643a557ef8b3620b255cc5bb0b7a2ae2978c1432fdd1abe97882e0880f101c3574567863e159ab3cc4f52cf15fde2cd87eea4931a0c144924925255e36298831f2f1a20949a157f58b5e1aba946c59725195fce3238566afe317642c557ef85c25fb63b68a76afd7170c13b85eaa96b18f42c894b4a9571644b5394ab0d255fa61d194d8afcf04e437357e58b76145c35453f38c764fcc26f4ad18b6216cc56857e38c6a19dabf0c57508e15f7e3669340afbb130429457db814e5a1abecc02b02555f5e07c97d5814205e2be9c6c90a595f462008fe6af9f0fa423455a3874a568abe6c64525d55f2e0b3920ea5fb144c97e57c98c761aa2be3c32929451016220852108094ac636492b0a457168c367922aaf8b071414a57c388a60ff2a1cc439098212b248ec1f712391c6638c873b28715f0604680c0af7f04bc094865128dd5ef6319869c8e1706bc3859530af770e7c023805301b24c62bdcc825262d5d969cf832103965d9441156db8dc25b6abdbc4330a26485a277c4ef0c324df2bdac359020a11babd9cab52a411de63eb8778800725040018c66af3b0c7cbce933eaf63039c37557af87621fba92dc68d24b551b61c5946caef31914bbc45498c8615225d9c59117654f162cd93c4af5b06fc9fc546b809e51aa482c59b278a072c48257ab8b4a17a2bd4d6d701b206aaba6c2892e9a269a94bc21f252e269abd3c12d00560342bd2c3a52c055e8e19589e6abcb16942f395e50bd95e8618d8a9eaf3f1b2495c43dd875a0f72bced309134d5e6e1958aacaf331a2c32a8623096649e40a6946f02515b2632a96c8934f0a244d352e58b264b92221c4ab072e110a2a8c5510aea4842b73c5072dcd5e5e30c8692af2b0d3c1b3578f8b5e1722bc5c50110c55e0eaf18a8e928304ec4a0564d84ce2bc241bc15703292016402964d063a20dc521577f82ce064a0ddc1bb29f15abe2ce96ae900b20145478805065a19045e585bb0e8e20bc9189782906f0c7cb2648058d0e0a243208837065a4a1441888331a1218dc28688052efe2a1a402c7cf10095dfe19688372e322ca4314832d250a20bc91888330b5e1654bc54837906e4a04367832d17f62a2cbc7977eaf2715f41fd57918d0e16f410f87eeaf1f18a414482d70396521c18d97650eed20162988629100a5e2216dc2db05b24bd226dc5ff09b65e36343821d0b2a1fbabc5d65f2c615e26a65978706b212d423357878c521972bc2c39f08dd5e0ea438b30af030d64237577f965a5df631b92b2a92f1404b73483786325934a4b83290632292410e977d106d15962b284e4ac9b19043138566a92f18ac18c8641065a0a24a4b87cf2c995df62dd8b18aef7168c3678b68aeef0874bbb57798b761464358456785120cb42b1933f0ace5da2bbbc5af106d5dd603f807d05e9508629994211c095dce13b8344aee3058c06581a8aedf02e40b18194aedb02e41de83f8a59b16b4966574b80fa5d2abb5c14902595da62b193768acf20742b3924325255d9e39281b086030c049848698ac5f16bcb1757658eb20a8a963c3130afe4b1abb1c5910d255d860e5953eaebf0c844f656c782e25b1abaec21124e5487e2d3921eaeb701f413f57598b5e16ec5e3575780aa014c0d15755808e01041fd5753a42649745de56538d86594ab8cd71925095d460e590b6ae9f141cba4574d83ba1ddc3b182b4ae97047cb6b574986521a8aba3c41316ed5d162e18b6904b208249a657438642) (q (ReplayFast.packedGroup 6 0x4a1e59c85710c120baca83854f1a0a4a1c5a28a4b28c635dc34f822f067e34e2943c2eb0a9e4a1ca31c33b1b894a1e175854f2a0e341459c85830ae218249e38d7727b62d0c34f86a5067e05fc6c28d39198608bc17c8a64968730740e58a9e9673303c2c1928705d6153c59c8b43278e35dc18e832114c92d0e94382eb0a9e0cecc0d4b398a9e0b442c88b39167a2d0c31685ad2e665a7c19d88171aee597c525528785520b2c943980d303a3554644982129de34140ff946301ca03a495a8cc302c627cac10c53b03a9607602294ef11cd6036c0e980cb03f0a74a31581d8a9e4a1c30e85390c1219ac23693d92911606e30488b72e654a1e16586110c3e4a1c2a797553026603433598192cb60b1c923d7550a9e010c088861d0c1208242a9925f2576491c23385010a596066021810f256a04442c0861d0b06187c30488a302c6082487492bb0196119c0c480aab01b153c30f969d11454a1e348980d00860b2c08792b50c124a1c22b845b2e9a36ec36c8dc39b862fca36cc5810ae21b62c0bc20f2d015d3629d85392e9960560d09558af2f5e5c29f58138c22187c164580d8da65ccab72c3592dc9602e06b8088b013051497a4c4b9a0e34f41188c4aaff3341c6ab829d19155f2610490e8aeab020403f8552ae9f14e4adc574da9aa4852b98c17d021e061c724566188665982b7bc2850c6208740e58979266a0a8ab76c61d0c125b9e1cf846aadcb119c0c5846cad9f003cb1e56b38cee0e9c90e553d81f254f29b2c63d0c524d942a3569d8c2218242a782090cee5a061d38552acd331946c282491a3d58a61d1842cabe7086cb9855cb874a155298dc13d0359152625684af0a220da42a452b787464c6a2a4d303256e1522ae2c1650516049c3b28075003603440d1558b898219caa60c59d0c4e52a498b454d8a96153404454bf9d8a10248f254b58c4e52d29fdd1fd23da100476553a3888252fa362c06f00e61b14266865508724cf234ec6cf0d394e761628294a6f716ecbe441cf87325714a6b4015821200540e7533d80aa0164259495192a6254401b52fb8c2a59a2947d33d018549460b39250876f0edc27248078ca6201a91bc08d2d49487e0a880f1092a113422e958aa42f0f54201872298270ac40f14c1181e24e8a605c0592b9530161ab926107e52ff62c485772ea92fbebba834097bf0c8c31083109793052ca094bada73a20ca5c7c50b03312d8e3dd84bc8bf317e43f74ae9863e08741978a8d8b7a17da2ffc7bf0bfe485a50fc3232c511fae108827e8fa3167cba1474989ee4c5a126c1dd043e0932066c0cd26be4e6a281c4332d010c06142862f0601103e05f840e856b0ad45f787eb143e0ad45f78501056a2fbc28187491821140e15a8bef0fa22eb419485030fd7059c50f47d1856a2fbc3e886c32e9e304c6058a1f2dce2f7c5e483ad08261e8c60247d18fa2287a3edc64b2e991f4615a8bef02ce15a460885010e93218c29182fa8ddb521c2d3d2332ef115a6283928f065215d4b5986a089ab04dc97a42b589aa3044194856917be10e426a8c110c6e169c6098689056a2e3c34394a325662eb460583b10b5e164c2868471151a15c410e8bfd0a621d8c2b686ed10661d143c894c116c619643118b2f051a0c6c31881cb03aa430c11c83d90a8515a654684d5182215a49158c0a8ad30ad45c7821d0b4e304c2d792c11062191421984d518220ad45c7868706521d242b483b1175a487c597862525f51d262d38c130b5e4b0441982b5171e1a1c3b18bfc8b4f2f2426a8c110e92169c5d683b117fa14c415a8b8f151a08742d18c0b0b1a1a1c2d8921b0ff21f445ef8a1f2d862ba413392e48fa31d2426a8c1117fa14c42d38bad056a2e3c3438a8d043a168c60585130fd60dc460247638a625bda3a4cbc909aa3044361874917be5b2450f474989aa30443ed86e12f6e13d49bd47478d8636e236cc0b907f5157e29885970f8e4d0a26ac4d5056a2e3c54686d91816167c18f821d180a602c15a8b8f0d0e57cc40e869689ab2a3436c8c0b0b3e0ad45c7821d0abe135460282b5171e1a1caf9881d27f5157e15a8b8f0abe2d8c1448a8d0b3e0c7c10e8307261620a49fd455f951a167c15a8b8f063e087459782850c5e157c371c6e3060d157e5468747165e18bc15a8b8f050a0bec36c8c0b0b3e087434384d509a6287c5e485b10abe14945ef969d1809157e15a8b8f0d0e56342af96e518091d1e17d859f056a2e3c18f821d0fb61b843a38157143e2f24bdb923717bd1d1e3ed86e1056a2e3c3a383070c02603236cc2fb2de22d8c36485c10b3e0ad45c7831f0d7657f431c8c0517be1b6429984330fa11d1e98588290d2d0f7e2ce84f707bd0bee17d859f15190bee15a8b8f30120bea355d7f910390bee3558c0b18260ad45c78763180a1d1c32182b5171e0cbc57485c304ee287c1968b63104a20743f2921324860bec10c825b03b22f242a497e524ba0da43a442fb856a2e3c19682faad2b20949cecd0927891d8e609876318260ad45c7939d0bed4fee15a8b8f0e8f51dc59746ab98265a5454645f78d561d1c2fb93faad2b0ad45c796cf056a2e3c18f821d0b5e1644b4a87478e8e17cc3555695b0260ad45c7831f0b225bb4412881d2486301415a8b8f043a0bee5e493030c860ad45c78a1f16c61a1cbf282fb17de) (ReplayFast.packedGroup 6 0xaf41549531193d2ab6027804d1a2a0af464f4a97870e597ca954a93a5125f0253fc2130bc2154a53cc08d0a7255bc0618d8d081257d46c54a2983f60ac40ef49d382c64ad24dbc53b047609240f98d148e5b050c396826c9317355468282991aed23162bc858304be5f223b2c5790ae22a4c3b297c90bd1207e02197308ecb1d942b88b6925d20824ae5476584ee1b441a3853f85d6242a16ac53b0a7e262c68889d303aa231411d881f066a1df43928a29136e2ab40f780790eca2c345cd8a65152e0b540e581ad199126de462823b136e0c64bd04a29903e23144e98d1113162ce42bc85830c3e076415982ad04c62a5c64c819b062d207e46289b71a22262c59c853f05ee2af440f81d9055a35149c2931e903f26dc17b8abd118a60f44e9853f0af2160c29d8539155a07bc6ae8c1b010e01e412f80cb006e0dfc5148b391316344429f853b03aa361c4db8b43118a60f429c853b0a7e0bdc55e8aad03de01e44e985790b06306c12f80cb006e344430e861f02c22bcc08181251812192c60093430396209453c8a7f0fca207a579c8c5307a14e429d853f03de01e44e985790b06306c12f80cb021e00da556c8c5167214fc68793851a3d231629d81d51a22262c29f81f3118a33a457982f7065660d4b1548c58a760754688898b16720ab46778aad0a7e23144e98d111316160c30f982b03ba0c5c4d5979a95e72c6c29d853f03e60754688898b19d20c8cb158af30396299258dc53b0a7e07cc4db8d110b06187c1878abd29e6343a579cb9b06562bca514c9d31a22262c59c8b3d163635546d182af06e232a40928b2093a7262c688922514522ce429f89f3140e5e8cc1c89d30396361a912c5830c3e4892556d83515594e162bc85831aba4e14b59583d8af2160cc1dc05300ae098ac1cc5790b064964a8f825ab06f08c4a4e4db98b964aa485049b78c1215c44db8db8ad6715e42c18d5d04b609dc6c2854e952f29945cd8b390a76075454b8b0ca63f35541568d1e9b0f33bc68282ad1aba33a24dbc53b03aa34444c58b390a7e1b3c366854f1aaa0ab468f8c1b065226da688c53f16cd262e29f8b671a22262c19e8d869b0b184430496b30ce9306e29d820503dd1d963b280570af2160c98f87658c3e1d9260bc0430a7614e405080f3006d2afe2c885971835262e6c2898b0a7e357460b498b931628ec5798d1106462afcb8e8aacb06b2bcc0e58a3a9abb14ecb1a4d119a223572c19d3210181608e99095429a23262c68897a18b06187c55e934b30460c5255ecabd173e5e845a24d118ae2182434f86cf0d9a153c6c24c178af2160c12d4a97839633ba4c5c53b0a7e08ec0f9898b03ba34424c5cc170a762cf454b81d5131560c62c1861f067a0c3ac15c32b29e72e2c0ee8abe9673187ca79833b0b060c3c2bc833f0a7e242c12d8b391a3e35dc69c8d8504822afc55b88c305f20acc6618ca9029654eaa79cb391b89092e32585b90656092a9f3d3e71b6d534e1c68db6935b14e4a79490b8a76534a3b2d79b0ec9231648589ad03ba2312bcdc17302ea4ad2923c5830c3e491ab15d79b16192ce62bc962b0b0614fc29d821503de096c5b38c01167219b4168861f0ae2182419c8b330d3e0c3c54882830c62305455e8904ac5714fc29d821503de53ec29f8c0918022bb45b38b3303ba60ac6744b398a7e08542aa808505e914fe59c853f0c1258aac17c74504715c769e2971d290d60b61d3965eb0530854ae5565f84261552525cccd045e334a29fc53f1496085459c858305d6572cc1493c72cbe2af4a83982919e63004599982b83962a42c14c5790ae20ce419d85ecacbf14fc5a295070b064f1cb2f4a4b8a7e2ce4525982b177260a46bb582b8a7e2ce42c18bb91aee4f1c55e4a4b8a7e2ce45258bb98af215c419c833b0bd1292e29f85830c3e35dca838d05149605ec18a8abd16862d1255ecbb906420c7c5864a4b8a7e541c6828d770b06312411a8a9f14964f1c55e5829aa0e4f6c5a25827842a587a9a2d34506cd609661e8d6107a6359a6e1cdc31829608e46188c52bf560766248ca92c7e330ac0dcc31199a08c46645359a6b2197ac0cc2431995603610481ec995f32bc6588231185d5a7641192229a07081487449b7ad3a34e24d9c08100fe155229fc53f166626cc91188251a124f1460049b396662ce468198210c22187c4d989b7168634146778cc9153a050c163834725ea082436883870aa9340e308861f3019311e69b8d030462311ab72cd2519de08c461c4a9d83fe08046764a938a762a4a29fca4b153e18bcc0c8b390c22187c29d82c70a7e0d1c549c27b04ee07b229fca930b2e2a5c18c861d0c121b449a18a9d104a208c31e8d090f9e197429f84b52dc9351e0c5846699eb33d46a3829d18f9606659c86110c3e0d04c06c27b04ee4a1ab4ecd551a0a35dc14c822f149556fe30886090cf2177c33b55bd87d20d9aa31c5392b794a1e87482c685db011c29c839d2b7e0bb2923d5fb06292ce6943853b28c6491c6aa8b3903aa341414c83291aed2ce6943924728c62ce4308861f058e07445a18d04a48f4a1c308861f248e0b1ab2fcb9f16862a7c18d8cf2a48f4a1cc09975529be153c165861d0c125a74104866b257611b4baa854f3032491cb2d5463a8c60ca459c8b44a9df34141188c48a8c72ce45a2857108e1))))) (q (q (q (ReplayFast.packedGroup 6 0x2924c0e94ef1a71292604c833d032929166db95411b45250602985390a761abc023810f006e0264045891d010e0214b19894103423044b2d84730a76074c30881090c3e0b1c59e81ed047636dc69c8c491a0a5134c1b49418c22187430f84a92cb604b4bb89286923b011c30e85710a7218241b3846b2eda043c95a471183e6085a2c3c2af281112ee0768940821b177c216410999ca12ec357861d0c12314c67183a1021a29fc2c38109135a345423545878cda609a084c6af19ca12ec629810d18de333c67183a10c3a182408485550aa619ac3658b0d08d6161c27a871129f63322388c29d149231fc5224109999e33341008cdb18de04fc01d853907420d9c02980470b0215c429d8209041e332c6648da1009e247466e845307f2026401b80e502121c3c38892f32c9649b41589463192124760278c6f007612d41c98b0d0b0e2472086c53919c60e841b38053008e16042b8853b08b6118466e8cd919b60fe41c980d7013200dc07280f1021a324495d94fb027607d410a82091992333c665803d056251aa66cc53919c6116c66e83a106ce0f1464f85df2c6648bca6d8c310aa63364667858703ea01441c681471035358630e860908d5352602980470b0215c429c839f08a6054c1b3980b07f134ae10a92729a2b327c1ce94db0b0e30c429c8367078a116c5a18c6f199e04fc05a86f50e1a042ca7d8da08b0f14eca7c981a89771abc25d858699af163cb4748c59b5610046d144bbac663364200840919b6338429c839d06ce0f1464f8c312baa1bd438689ad0c3a182425d8c6f08d6064439a9573192112ee3dd8c9f186200e41ce804708b633741c688c519221204b0b813b03ea12ec32d855519c5231608781110e7602fc29d80551c9254ec0ea82a91992338ca6d88c5199a332c0fe82432ba1161e35785872c6633624e9c16113a5161e357858719ad344609a97b08e0b1cfc3824cf989a212140ad4cd78a72336c1ce8c9f06ce30c41e2872299770af448545878d5e161c66f8ce3160714e41d0850b06cd290618f86988b0f0e2c3578cbb0b0d284614f8a0d96062c6418f8a40928b187429c86092dce0d9a2c3ccad0b0e30c404683d517ae02c22c3c4f5008e15c430481810d4a161c4ab8d1102c228422c3cc3f192205ec63784110a7614e4672858729aa251427b87352d6a10622c3c07300e2161c671866b0aa925164a28d1102c2283265dc53919760f141b383a119c532ee1c584190f4e329e944956a993f14e41ce95bc98ff18b42cb979698b3329c62c847b08fe328262ccd9d090a329261fc05501f234425cdc66b0a9d2c3630e85390c120e849a2458799b6337402a8059107632442c38cd8955b50040574a798732518a4dbc4812b4d1db6b0587268d5f2ab463f8a790d5e11cc3b68d8f136e128c6c5838d173605fc0c581891976358466b8c3f028a2c34a9094d10de92e6e3b688a0936f1db44db483b8c22187402a8059095d1db63b6807100e61abc26085551b291db666b8aad18fe010c08792b50d5e29e424a8c9f08e61db4ad38cba8edb2ab463f817d02f6058c6b08c3f161a272a357caad18fe1abcb2d8c9f0eda010c5cd974d242a05f40bd8d61187e2c3441d4b9b94f21abc2944af397d62ea427b8c06936f327c3b688a18c3a1824233476d955a31fc0bf8cbb1a56335a357ca79155a31fc02185810c3a160c29d86090eda01540a480f1282604b40d092b519ae0aa40558189030e358423381d519f2228415e8d490286590c0ff82990d5d2286308861f058e51246ca476d993e22843b68cba91432ab463f80430c22187c0798c1702c64ad462c8d7f00ae1a54c1e8d15136e0acc450476d94f22ab463f80430c3a14ec29c860919ae04dc6958af3030e35843b68d8d035e043c233872529ee4a246c5956b18b22da602993a68edb127409b8aad18fe588c6c581af2b4e1ca4240876d1b1e4c7c32d8b691a9219c46ca4b69855204dc1588b9b1a2a0b9492c829919f12bce66b8d2b02ae30fc0ca94f3093a2bcca858d4895e72da4579550b855e35faa79d63f187d34ae09b8aad18fe062c0c48d611a5630fa9c2c5e528814d7e122950aa63f0544912c3a30999365e07892b49b2703c4c0a4d91834212ba6a2c5df0a9d29e62c08d451b26364453c8cbb09a21874275853b03aa33e45f48b2303962a0253ccaad18fe29e40bd8c3e94f32ab463f8c1718b2364c66b8a7925125d9a6a2caad18fe35146c7817f0316062465d8d6119ae30fc0a28d2a982f014c60b4d878a7256da6a2caad08ae31fa695d509161b08d41198b0c9a2314ec29c80412ed12cf6102825321d12ab666b8aad1a9204fc59e81ac973707d41008d951a56178c1d28552967b2ab46a48b3919f253ec6ca4b398e4e19fcb064aad955a36549178d9695e70ce46954aad80762bcc5568d15167a34ac66b813d1afe07e402782410eaa2ce46cb4b698a7608c49fc8cf8967b335c5568d15009e2bcc01d813d2a3e33e458dc1f725e92ab65798aad1b192bce1c38b3c955b2bcc48582bd193e04d455682a900764bcc38d953095e7081c874823b15e61c6c3818b1b1a56094c62c80c50802362cba78d94963707f458d4af395e6242a5a1c2150ce2572a59ecd8d072654ac6c786712af12ce62e38d950cda153a590c19b26bd2c6ea838cf8961b33e4a8f8d2a95e7) (ReplayFast.packedGroup 6 0x2a4e05a8cfb2c1a352a524c7290e5f042498d80b58d5e58cc35780c708a6116c4a283c50212320405a8c830716292420f87af0e5e06c2524c6af018e116c2e38c8b1736322205ac1090e161abc063845b18ea114c4a283c50a76327c6158c89168631dc0a181b50e4e2f0405a823129f231c2378ca930de11c2e35780c708a6116c4a2839f0b0215c438583f929b632246358a49021131ae35780c7073e15c4229845b128a160438583f929b60f14084804718921bdcaea8cc318ca014ca9e8a7fab5e32a2524c13d0de51bdeaba86f72b611c2e38581810d5e327c063845308b625141e2810914fe320c6368a49189e31ac38392890f5e1c940d78065083258cc2008c8098d71abc063845b2ad658cc6404a498a76249c35780c708b629fc6388c9f19061c2c0c08a49073e0424023861d0c3e014c04c8b3d2f764ad46398c770206013c0fb814328c63204628c38b25e929fe3578109008e29fc0298099256a0394b234a7f8e1606043578c9f021229fc64b8b0d191e1abc06380dd008e0e7c3858181029a02241098cc2961b03a4b234a7f821204f402a805918d656bc35780c708a6116c4a283c502123284628838b14fd1c2e06e853b124e1abc64f80c7073e011c3858b0d2f764c6402a805918d6325c6508c5119263274200829f119d325ead7810898d70424ad78ca2982f0e2c9794b0d8d5e031c3858109027a14ec493845b2a3a26da581c727036126deacc810a8e171abc063845b0a76249c52480dd193e0e7c084804719061c2c02a814d28c64c640448c8118ee07d4028838b2d611c2e08486af018e116c29d892718e231ac38598132a3a31dc60d81ff18e60ac4978470b821204dc35780c708b6327c641845301ba25141e2839f008e5eec98c805919020e2c58640c7818e1abc581870a935b14eca8989272659242e91e95308e1726dc4d68c171912541c0318109265a242c15482bd0e1632a2630c0d92c25310668b8cbb2a0130b601c92f4982f305c4d64c2981d21baa60bc1f50a7635540ff81d31a0926b608486af018e26b49f384612ae232225e7c051190126de3578461018d25fe0fe82011a0a541c6aa4941842a4aea48ec5790b0614ec10381ed24c603849b84883890212e2176c0551b2d0b2e318972a818f042435780470c3a14e430480c707420d9c2358111078a53ec1658c9f02f602ec6b0891d0aaa154c92f805500a6012402b865b0b8e32941768da71a0236746308d1b071600f42008bce85db4ca465f8d9b136e328a165c0c70c3a14e435794fb0c1211ac087811107420d9c08485810ae20fe46bf94db128230a469a8ced028a0b2c6ae8c1703ee342a165d4fb0d5e0e842b8853906ce16041fc94db19da0b2c176897f11b2072c4414c178742536c69a80471aba30b468594ff192e013c9f08c171a590b2e35783a10a720d9c084810f078a011c29d82cb006e022cae64c299282042406386af074215c429c83670b020fe430e860908d6043c1e28111008e14ec6148055185a00dc04580b117821c9c1768d4f03690bb61d0935505da609a614c6af008e031c1d0853906ce1874304846b022253ec2b8858107f232f44a081091afe0f14a7f8ca527c231046808231185132f6a6d81f5153a07f40fc855319de5b646744c41aa0230a41188c93182e33ea614c6f30169250606386af074215c429c83670b020fe44a08c44982f0e3458749418d5e0e84a6d8c3729f630cc0fe8d7f0212051435796331882014497b40c78212031c0a28db6818f1abc0238941193e1874304846b0222043c6148c2d018e305c29c86af008e01541ce8367078a327c0848e4901b658cc0448d8d03ea363c0e88d7f25ea014465e96a31881363e308861f058e541c6bf8d1725e930b602a953b025204b472481a12bed031e3578941073a1874304846b021e14e429d80471852015401b808b06ce0f140888c9f021202fc724953b03aa031c61696331b1930b66bf804b1892575437a86f10dd24a240a28d4f057a360cab68d1a818f01542bc81f519b2022407080c69853250429d8c2903aa0424357839d29fe4f846c68ca52a02327c62486af193e35fc29c839d06ce0f1404695d50dea1bc4374928919b208ec0604c2992821874304846b022230a260bcc1718c930a63578c9f073a1874304846b29fe4f846c68c2918ca042401c86af073a53fc9f09501008e014c06d808903ea363a614cc29188a30b46208c17090212ec6174d8f994a4bd26c6d4d31b4532960a2813719492c3e2408c669283042458786af1ac234549f3894118ca36dc6828d390096051401e81fd25e925064a08d8b867e371268bc051009e345a587c9411b8a014c35780470c3a1824235810f182e4ad419d8099032925063578d611a2a2c3c4a08dc49ac3021c038891c9a2b14ec0e94b0f98ca04246a793e71a2a330c0848d4f1ac22c3c0be898a9a9f051458ac1431a9d2c3e6b093e70d5e011c2c085710a723454661817d02f60fe41b38073072a5d34afd88c50ae218243528b0f141a2c6458a84f71add35fe01e80391865345602581090d5e608c0d7823b0e4a1cac944963319b24bcc01e8cff2ad633ea66cc1f521d24cb2586cc4f1902320c53fc4011a45292601d803d18e125063578053123a5bb460b86af00a6247402381090a7614e408780371282026429d808703a6)) (q (ReplayFast.packedGroup 6 0x250c3a188251192342499987ef0642072c91485f7879a08e227ec509113a219445a836fad2a488a010c02110fd0ade10f8a8c85470c7c2fb40218b3e142427e8647004222ec46f83310b7a18bcba1402180f2142400f82a903d61a4403b8043008200740108045008e01ec15186d100d6169445288cb126a24dcaa883310b7a0c840e581dd025a24b41be8df51f263c0415b90a305a60dbca2890248547142448682b511aa488c14182d70642208c40e875924260a8c96281cb116913f63fa890d11aa24bc911881d2426167c15a884724ba4dec4b0851112ba13f49d148478642167c28488a70b7a1d0caf0890f108e324a486c6270c5e23823fac84b130a1a44284801f00f21b4403585a511d622943a1890d03da1fd24a5c323278d23c61418cfa910f049c16245678c8e159a439c041008e21cc44583f508225e3a365c5af0b9518969cf8619245114263658d1b131e18942848884909718bc46a46258a1218949a183192bde2f4c438462580f201dc03a807b1096189440e92132606221a284c509008e010caa8807900ee01d403d884b0c4a23c4981896924ba2532478c82f0dba488c46d859f0c5a4d0cc0289428d971b2c4be48ed809a34423a5c94b12cd1b2e47688f5008e142402195510c4a258447884f526fa263c3658d01125e25bc1d8874b0b6a2602478c0470a12010caa88d2d105e23c2696c0470086142431a846f0862189432385310d0634b44c7862d19560a0c46a4d2da4621f0402380430a1218d4237843b12de1894aa8867d08620104365892f076213940ab819706320c9c43f96311229346ebef850891db23b428480470086554440e921311e3189464986250c8e1aa498185bb129923b628480470086554440e92130c4a23c492e88ec991f16bc2c894b897fb191c9244943a4464cfc18f88c8927f0ec427b874a8cfb1a9c49f89428a13142433e892e92db01040238e4523be0f4c8ff467d8cfa25bc4be82b5128e1894680898f0c7625b49bd8c8f292e213a4b6c6290086011c418882f0f9e1b7432e937d096a13d4234467d92fa0ad431486250c76133c33e84b512ba251c9bd88310f9e197233ec625128e010c023846909ea0ec42dd92350e96263c4b086370cf9211e42395c511d914263128d2d0b860ad4284898f12da251c43f85bb09fa346c5fe860924b623544ae83212bc113f627a84fd0bea25ba696c07b00ea0104023850b192d342e313829f053a4d62284c0770086011c03d86370a12342a68dc0770086011c03d8d0b88d251f42374d018876010c02386371a15189631289948d9701d4020804700f6142496a83f50d9610b267dc5312661262603b8043008e01ec3028cfa8c4b433c4c486250c26340428893a49a0334044c786270086011c03b90cf00f6189421c84cd08d213d468d8d2c8c4b189486780770086011c03d846d099a5b0c42746259a3634044c790cf00ee010c023807b0c0a189442796c3274a1334288846909ea34b64b0896f128e25f4219928c9a37433c02180471a3614042344d1b80ee01ecb6f84cc9a1713fc2374c4d8086011c62646978b221a5a680d0cf00ee010c023807b0c6e1b0c9138cfb8c261954266846c99db16749a44cbda0520a7c8294cbb8c4211ba651c6050c2611ba650c1431e5d327e11a8868992f10b41fa496d8b2e167c4424861811a2ab4be0484b909602244b6895d109602240108861192e0dfc9484c9792da212c0448c93928e323e28c896092db212c04485112d1626524aec96f0a2e251a4a5c9a50a32252a4acd3c506364cda4a1c95d0a32250a49fc93f0a2a256249fc96d0a2e24fa4acc51312b12186425884f0111212e288968b1096014c02a81ab10c1320602b80530b1215f4131484b80a601542888c810356212c28c88489903016402b80550a2219642598621059d2f5eaea840117ad017606c96f280b708241cd8552801b0e54bca400b80b600340058009000e0a7c02e941098e7036c1cb955306fd07360e694032ab931c605e819098db113422e862298d70a7479e4c3f8c9650825b4c5af0b2e18ec97588332bc24fcc68494a4968702d41ac861d0c1211ba549c0b506b21874304846c94ff010429d853916d11cf6308861d0e7a12ba450c0b506b2228239ec39729fd1c2e1cc837e8d5f14e4afa4109869a0dca063c73d022d02d608486af0e16327c05a813d152629fc0639594928b177c5cd40c782121abc063845b08a602d409e8945078a19fc397810b18720a74a7d8c3294ff042435780c708b6114c3858c9f016a04f44a283c514fd2a4e08486af018e116c229870b193e02d409e8945078a2d0c53fcc4914935654397cbc10cfe5b3c058470b8e161abc063845308b625142c0857107f21cbc5248dab1a7229fc1008d54949315c439786af018e114c22d89450b020fe45248c3f14ff29fc028838b152530fe38580c70d5e15e42c1853b03ea544c6a4825f03d92a4e08480b5027a30a46888cc3187e32a253fc0b50d5e031c1cf81091b46518c53f4a499b561cbe06386af0e5e19c4c13472f8d5e031c1cf8a490a9e154c26081f5041e4f843978109016a04f40da95710e4e0e2c33f8a928e5f02d46a68cff16721cba524c109016a04f401d870b0d5e031c1cf85790ae217b433596390aaa07d410496331a2e292438686e915260e2c6a6960d19fd) (q (ReplayFast.packedGroup 6 0x1d403d801d085a10ac020804707ea263c27a85b10a124aac457826710fd08f64a385f7047a00743a48075003a142403c827f00f60f14214801b01a201041508267048e08c42718dca8543168410d8075003a142403c827f0b7e0eb403d83c5085223542158043008a34cc78f90ad1a5e0a8414f921b2d061fe441285cd267e26ba11ec01d0856222c11e88948e93104c4c244e3808238241228e24848f007421589af11aa18bc34085bf00ea01ec1e28429003614240688041008a011c67e90d11cf637ec1ec9317104a5abc12390ca847f164c122824725ca5c543fb423d8826164c03a807b003a0f1421488d50086011402386810c5e08f499f8693047e0f64868829f1e9908fe0218041008a375414f8dfa847b104c2c985bf00ea01ec00e83c50852006c28480d1003e01e4412881d0fae173411f8c5d2e2a08f40f68e86847f104c2c98245047e3604b8a43018c5e5d8a03bc32b278101ae21984e28043195c43a401d8856008403b807500f201ec00e87710da201ac2d2830105525bc43fa89b51136269449e868104360f2c2dc89aa86031dc400e87490c6a1b44215806b06320c8c626898f0a1216942c6887f115e10ac4cd821b060223ec47e881911d50c06497821b0856266c41c83cb0b722e2c18089749073246c4b98301865613dc18047f58042142446196f1113d007603c80770042239cb7887f505ea231c284801f03d61b2444e801d2bfa237409681dd00f201ec2aa8fa721ee0abc88547f580421fd23a4c0210ee21d243fad2c311cd1d2621586d100d615bc01087490fea52dc4da47f580420c843fa48198b720f2a3a4c42b0da201ac2b780210e921fd6a5b889a8e9301e421586d100d615bc010807700ea01ec3a494b713491d2602287488ee31d2c4c495d88e9700844ca442ba53210aa366c58f2e7919f631893b6885700844d193410d9a1b3c4d88509118601e403d855911ce10ac44d456d8ada456c14f8f308857142403a804500f2099c0e5827f21610bee14f90ac8043008421582fb11221b343fa928085f717dc33e82fb0e960084215877103960ad436688468e97237c133886885f719f4010842b00ea142403c827f0082011417d88e110d21b348598e0f046a1d2a17dc0750cfa142403c827f08560084021804505f6224436690b31e4e0a7414f9121225a0bac192923922610bee2fb867d004210ac3b880750a1201e413f8045039642cc36687f521520c6c49182fb10b91fd619480208ee301d4284807904fe01144ce8885133e236c13386cd216620e43a5c329225910ae010867d0bee142403b80750082011403c865b08560aa417a827f0fea0c943a5899d110a236c13382d72236429c11a8e068e9719f42fb86290e961dc413393df10d11dc603c80770cb60aa417a8041008a237c44581cb05ae42d41198df68e9719f42fb92c510621f3c198863b28f2237c16b9352885710ac010874b064a01e433e807b0cb6156431d85f70b7a142403a827f0ee2206447d96d310a920e60218041046a0a7c6e8481980820114314858f21625254706912b0532327a3b8c67d0ee110ae3a5867d08561dc648088592da60082215c0210e9619f42fb85bd04ce221443785310b1e52849e8821902ae20e4ae2817710f221ec215856510320ec427a87f710e51d2e03c867d00f6196c2ac863b0bee010c022884b0ee2099c442887110d218a4197874b2cae0a64427c29b1e15212e31d867d0bee248446f874b0636222a3b8c67d0bee142403a807904fe212c442877110e1212e03c867d00f6196c2ac85f71096246c46d832f2e31212e022947921620cbc0e588c88feb19f42fb8331100a24844389727123519f633e80218042263a3a4c6d1251519f63a4867d00821b3c3fa884b04620ca4711484b8cfa1d2436788478fea011419490c88feb0104022905c8e931d2418c977d0042238c0108749063219f418d892505f6217a3a4c02124561d244d0474b850a4ff23a4c0212456238c2fb867d043625e43a087438f224f1233ec021245622522fbc509115d15b614c8c6a89fb0c7415b42fb808601040b2818e856f0cbc15b4021804224bc28584fc804300842d786a70086011c2b682fb0c6a55444b0893f189a25ba2b6c509115e13f427a80210c4e5d8c40e9213250a4b1419788f5109e4bbc48a44fd8042171c34886a700ea01e403d84fd078a10bc2b686d30ab225b22b6c4fd0086011c01086352aa211bc21d867d0ada5f344b0456da54a25ba27ec92f0042171c03a8041008e01ec64b43cd828e319a1e5c3210b3a14c40e583cd24520f2c9cf8825266617dc3f743cb87960f64c17856c879b0c842ce87d30fba1e4495e8745104608e41e7939e8043212c010850909fa0f343a188ad246a229a3a1c043008214040b88323032d0f3643f884b09fa00842ce8043008e0f3446d83212446207490987430c7619144cf955112cd1d0e96288fb0b7a1a9c03b807500f201eca5c88552b8a1d2a1e6c21b0b7a00842ce86830a620f3419087f524361fbc4178825258a1d243a147f5875a23321e6c21b0b7a008434193430abe20941d68d090fea0f3491488cc8feb4d0c40e9213258a20949998021043616f4341855f0762167411c81cb0e872344b7e88c689fb00842ce84fd0fea21c43a1891a8feb2f4c84f47438a6216f42ce86830436) (ReplayFast.packedGroup 6 0x34d60e881d704e6096a52bc5792f3123066da8a228ec323043b04a3b94ae0cac51d4a2b865e0cb45154837815a20da2f8c6370be134ce317831d2fe534be85e914f053a3cd21dfc3bf078200da182c21f065e0c12696c3b109c9346e29194349a23188c2338359016911de31f929d0f9e4eec2a284770cb9324e64992d7166505ce14981730621342e79d829d218934068a99181055a43fa649d7df192533f62bb9666993f16cc95e4c938a1a324a64bcbef0179324e96b8a9119264b5c6004c93856a0c9464994a10aee4842649d3c51a12205c96b965516cd3176a4095ec97a33f9c1e98de68ac3324c62e8bd10ac210e4285850117622fcc5c98b330c5e0c74460929a992714342b08c1498bb1584310966514452f462b0843917c51d361c8835e8ac31d3428084390862142c27a8bd118ba2c8c2b08c6b8c5a2ca262ec62f0ac22e9498b975310392f465d18bd1246a2eda3a6c5010a1a1d323a8c28519f51d36285843108722f8462e84f50e9a20bc3e0875098bb14545f8475197e249145d7474da4ba2f2a136d78508d5077e26082b4800308bc0fe824504da00043a64011848207e4a4e826d00221d4439d81de989b03a4c0f488b911629da441c13b071a220a3c6c1450f1930a61d885af2582596441946fbab660f4c37d40c783f21c6438080c1001e00440634c17855e046a605c40301892f9699097c097a70cbc9ea4b39872e580a568c4910a4d103e1b4840e951b0bac1a14a419482145c6044a419482301c36185112b19290650d8511178a0ed490485ab2d162b949778b8b1656087c18e855f17f1274e36382b48dcf051c37349b584065aa24d8c09f017926be1d2842e9357550c38281de934b099cb3b49a38d0a5eba4d0c39d08511a669578698932b00fc4ca918e933f19c41a4499dae5248a24cac039007e00ec71681871e9d186615393350471150e2cb93430c3200f401f862d0a8521be01e804f29c221ba4c7c2452a8526260fc97b28e6754a414f87330e1e2342244c64906e216dc28983b508661224206491da3c20f4c719401b803624724c2c01b13a50bb600d82ec9303006c95b497d803654f24bac01b248d25ce00d974c8a9b006c2a6496f8036302a4b6c01b2d2125a600d9674888f006c223496780364c624b0c01b2c41257600d93728153006c05449598036530a13ac01b04e9253600d8be4928f006c77a49438036392249fc01b2625208600d8820927b006c90643b980360ee249cc01b259124de00d92b4926b006c931492f8036497a01bc01b006d022600d8088925b08cc1178dfa924b1874bc080b4924718b46ac49218d165ba248dc165258d24560f89391041219ea487c2612ac1101e20390a0921b006c1d1930c920b03645f748c98b362322480c5b72cc123f60288c168fe7167c3f9488b8566222a1e5c6810795157e340855e91f7188497d48f58b1e51fa475c6292931239e31797648597166c165474b88261d2a471c04b2b9d238610e895891bf0c6cb7b48dd8b3e290246dc055103d235631394aa8fb70cac3ed48b9863622e2468c13528cd202e2e2880a919b03a4a9941098712042202ec25300b9002e11a800a886f07dcae843b7886e0eda465c5af15a1225621c8894919318aca4848c7833e5d02461c6432e4117f631585fc917f16b487948bd8c62241245dc629293522e63189504916b1a14b56479d8c561e72457c03f2af522b61a795b6914f164cb4d48a5a64255ba020c3d32c221bd405880070026010244fc13501ce1214438950e8d571aac98b480b851a088c0f4880b04c5227631986a4913710e426087f4912b016402a84c11123194425747f3843a0c7c3f9933e839b06e40e6488b848207e438c4885892a4e4a43fc145036921ee0a580fd282e04a409784a528dd202eb45865703420b3a2e1c2332a41033e00d924c8147202c06980cf085a109c05185c32c0121e600d95a290eb0e7ca0c4873827e2ce40d648718e061e2c061801306e50b8609f829d05c121be0fe82412ba121a61a6838906bd219610381c3052a4c140f5485f871e00fc0a186e490bb0d34ac848598cb2184c30293e107060e6423348558ca619e2425c659095212bc093852c908f020403f8556907318fc2d883710fc715143f1840c90330b149dc82c88feb18d4235477187464e123aec38f23991d2e1d685b108191d261228243221117de7498e8904823aba284c6510c6a562a277c13f1851138e911875d05060b5c33e44c7826e050c72e442b87220d72150c13b0231091e0bd8ff2847b006c0449319042619d203dc17d034501e682c8e6f0802415a03ac01b00aa131a023c4010189011615795308087006cb3a8344808300fc1e9838f26cd007e9849218803b011c766401b847a235421585090086011412382a1003a006c45f88a51172164402088bd0c7a3db468590e48037007400f80790a12091c0f680470035007600e807900f6154a023d1c904924462020c74b003a010200dc01b00ea14240688eb3003e01e428481ed003601d406888d5008601147458e7f1ca6090414f829d1d2a3aa419c8e9c808301d4020804700f652dc21683fc854300744ce807500f610b41504247803a01d403d842d048e2674150c047008208f400e893907ea13d421589af11aa13bc0e5888a848f1d2c36382b5047a24bc46a862b128e)))) (q (q (ReplayFast.packedGroup 6 0x1047d7539da2ee0e2c844539b814e00da86acd6103aa14ec3114fdda1aa3f7401e95c8a73307d4a6790eca70b0e3c89a537383fe42c29b8c38f25e94d6649b8622a6a700fc97a534983fa42ea9a2d08711da3e1a9a0c68b0c464b842c581c527393e8e028804f1f45396e027804b1cb54cde99b8f999f32417a99bc4112633421c8bb4f9d871e0f44b088a7683930f445888ba7039242ea700c06700c607fc87090d52b3a38027ccc1ff20653e5e02693189e17015c10280889de70a74ad78fc09ddb0f543974e7f9f323e5c14f8fb4997b32f414d829d2055397602592f49cb33cc40ff8f0a9c27105c20a8e530e4637626eecef31de20a647764ab5956a10546ee829d1c2648dc74e4ddd9c0248dc73f4ab5956a3774ac98fc09bbb07fc16994091f3d2ad601d88ed1bba0a747de8e5d1bc2575c0258ab49bbb23b401d8ddd1cb23e741ea804b0e5e1b927ccc29b053a3e6295ac1f5256a43ca99ac47327c14cc64db8f1ea1b34364257532991da4c4c98cc04b1cad3c666da8f471ca6092478c53138076546a650c1411941295e52b86c0a61b0e9c3358556a6134c244db8f6ca6133bfc7c89043253641ea982d22710694bee046956ea5e30e3c37d52d7827e04f409a8f80a593350469e8622a58f04e402052c585f244c2708c0531c214b068038e0f2b8244da95bd58501794ad602b8088a55f050c0204a29837228a294dc2b328112ade4f38ab6a523452c23f8fb2a51b104c715528ba3fe0e2c8f752879d2e1c8c7074f5d89a213e27adc93908de040c82e4f559ef63f9c733956b1fc533e67aa8ee71eb633e47ae5285826e2f92791c143026e3b5a790c05301ae0222725cee31e423c7c725851d1e454a0e345812f0256195c941520da74a545a5cbc39d24191fce2c885cd0ff248c436e934321422a1c31387f3172d49c682789b71e4949b67f88ee32b5e3dca2e8d04f1e4a2c3480245cf874e13322adc5d10ab6173a6dcc5910c4e36e2931d0511e4e2c34803520d81be483292fc3a124e116162b9858507f129d69a1862d27dd28e6536841314e90b9610082e4946f365c5374a2f947228dc6da94c1145d0b9609f945f05c936d62e38db5158149361f49488a49716a44d851cba39637941188f9ea3cf0e2c8f35249805604b21aac49106a9491e17c8d8ca4733d7cad78fe49dbf052c76f5235833e5f5276fc2bd0259222e77e8edf1e32222c7a34f43826e222a78bcedf1e163d447ab813703fa22ba730c04b1cc12ab66ec8f0b1ca648d41188aad2b3d391e72398231d9d3b7676e8f4311163c5a1bed0331f1e37c40fe82310df223b21aad3e106fa0d5423752359ca602346ec522f9eda456c7f7520dab0a492a8f0c0f90259477e2858424a3bb0914c1951d582865fb4a9649b7827a26da42fc67f10bd4736156918ea3973794a908f78a31f04fca30810aa2ef3bf44768f8ea2d7372c599515b899a11ccaa7512b8732125c88dc14d0999442e1ff955ea04338fc8ee9021011e0d3437d51098ae216041fb503d80a2013c81e50eda1da44240fc90f6a213447c876c1fb040243b2879d04103f6417a85bc29b053e42da86fd42b10d1391e72f81871c8d43660ce84a8a1a3094c10281ea8e3b04d4157871d0089432e9cd8036a17b0a4c47d50b5850a0c6c470972f1179031e12180c69c572f145bb8ac70fb62d3a48ec4111c5624748e54e2b87aa0f4471550a9aa5e5f72375c13f0dd5227e204889e9c6342a485a8e3f07a238c285ac3d307aa4772854d1d51c760f648fc50a79d2e100489e50a3a7f6100c1ff8ebca13f0e3c0204c9f843e327a82ec363006d415e08f81548f6716dc3d9401f803e0c1a829c05327ea02641dc8357006d1fae06e87eaa05316b4a5950258b5a11da151c21d05453e4e40e92431f263004c07880517fe3faebef82b49f273e4c18f929917fd3e4e40e924310461a1c4d38a1915c65b0c8678bd9056a10cc94c8bff0c4e5a345fc4f63876a16c42af4f4fa6862a1c9118b2895d3167c5744f4da7424b124c0c0531301199633294249e770e2cac741bd837a074a79ac393097505060a08145028e3bc200ac13f053a0052797c03b28353c06b0294888f9b037c1ce87cc821b0e940864ef581b6014c0a988789d6703e4b2e4eaf8d024e62749c0832eb537ee552852313a928b60168dfa945728ac5164e8b838607ba744cfeb055e45da73dcfed055e45e2737ce4914b537466e88a809bf357e42364a65850a37e2516ca2d14c93926529832b146538ce1c984bc9c2303640444db79b6e288a6ffcdd71bfe384414e8f5d07aa3d8a708d17307aa45aa6ffd0d907aa437a6ebcdd71c220a746ff4e2d81b20d1a712c0551c0f015c1624dfb80560a526fcc283168d37de02b8209011130fe1418c3e9553099c5544df590665fd26b0c1bf03a924b64968d60959716cc2d885ad1595374628a8a7a9b972c8c28a8b1c9b6f5bfc50a4db595ce104c5634d97882629c2401c67d100648a26cac081010e09fa6c7c651287136365c68d7fae8e2dca6b0d0bf0462386a6aec2311c3935665af832d1811353e76297c11c7528ee2bb856f307528b65168331149928ae5158a3a9a9700fc01e80391bf135266a48b9316ce0cac5764d499a922aec1988b469a930cbc1968ab093cf0cb44f349fd865e0cac4fe4861848a21823b6c76d2635) (ReplayFast.packedGroup 6 0x544226845d031223b494c80b70d8e171c06e81a71cca02e4b1493ff078a069c06e88630d4e171c72d8117038a0c4c28e89eb1b2a3e3416649eb8d163aea166c23b2d1609cc4b78f7913d660cc0d680930e5640247bb82cd200127ae74c8ead1cd23afc7318ec1055e27da28ec6a713d604dc0a184c71eea3efc28e8fbc93d71a2c2e389eb1b2a3aee2668f0b0caa0b1472bd56319d60dfa4f5c5c70a9e12d411d93a52d1609cc31c896f1ef206b439387891d9e0d74009834d30663aea0e2c5772ffd045e0d38863038a045c8469059211e3fdc817906909a20a644f541179f2e045c72b4e5b81ba082c0e881bd04fe1714b354117871e00fc1e285c70a9e3e547d181391cb64d9c38d8017022e0abc83c4fa38b8e153c82f4f958b8e153c7cc4e658b8e39927c6c13702863ee27c5c65710313df60ff90da9ef30e1c54b979909993dbe6bf8db5143228243668a0e9e9f024cb524c7f9432288412b8c7e9e37040c49b4ee98b8e153c6bf8f3d1dd20be47a34f0f91da064c2e386c72532142c732834099d714e46754f038b8e153c6bf90711ff20be483c4edda84636d2732d685005e399425f865506fe558a732c0dd0b52399473fcd951d261332732c68b0b8a4e9430889b091db02dc36386a70b8e061c0c68ca30d824e942b7857d11da33e61d1943a91db069c9ff818d030e328c19e85c7300639fc79181ad0e4e19fc67c8473087212fcab1846f06fe183401a82c90a9e07540f98fab11da080a67cc18d067a069c9ff81871f2a3c8c2e38261288a02f4017808b070a3994ac98a09141e104c67c4e7f8b8e153c4634e6d9e4639fc7364ed58cae483265ec18102f632f273fcf171ce74c6c393867f0e6a55d47bc4e6da26a44ec792945d2009395e7c58f8d1ede147472b4e5b8272573c166902c91c7238c7294e478e6a39fa6eec04d1cb528a67f88e6d2096147482648c7a10e49d48bb4257807e4dc2127c04d1f4507168418e73210241fc28e8ff4816f1a2c1ac845b08a6112c1cf8459016a02dc05d80b907c60fc480b86b50d6e188cb3f81c51efa08b41278153126a0cfc19d8259118e064a127c0b701720d6405a868b202e1adcb3f845908961ad431181c508b6114c7be822d047635841408ddd06c60fc41f183c50d8e3c8c1278341063206049078e4700a6095c4b6803701ca0d0418c8f23056a06c439287270e6e19fc3e4810714523b7427d8f4f0c4e20944118d090eb2532c59493d316b928a67878f1b1e0628a476a4e478476096402b81a3006e06b407287250e4e1c5433f81071c8e04642398528849f1a2c311833d049e4d0407f8192a04f591c4458f24a02f0e7c22586c7202e054c77184cca02f02dc1f883e306b202d41cf844b0d8e1a2c25a85c71dc61334041901701764ffc0d381810682094413f501786b206ac76d4f738b8a5a2c9a64ddd816e02e41ac80b508b20e7c225845308b61b1c3458ddd0d6a1adc311967f1efa3dcc0a9833b099a064cb8d85252d0d3dce05b80b90d160d6405a84590896377435a86230d6e59fc22d8d6106c60fa405d839f0d8e3dcc0e2839f08a6116c2e3808300de156401b80ff03260cf47bfd275204d3df6191830d03253dce2e384cd1efe12442a7939c9bbb112c77180b7073e116c36384b50b8e133404181530ab237727b8c2ad1ef9377604181d707e20f8c05d83591bba0d0493a8181204d3b6e15a8a130c7e3b3a6eec0b50d16171c13f93a504a218e40d58ece997b32f46ee4ecf856a22ec50c48edaaea26dc7ba829d1ee1080e78c8eda816f0d6405a84590896114c363868b0406099482280b704c21954476818102025c6c1a08ee32eea14949e481789cff39fc08548ed8d8e4114130847311da080c9fa85c708a6116c0c9833b108e3c8c7d58e659cca06b4393867f1ee6003c04981071d9d3eae7d580e701da3ba27d5d5a51e4704f47914f73835a60cc39382450cfe405caba8ed89e3b04dcb8581ac9dc71954b1984b284074fd42e388ed06b202d422c844b08a6116c363868b0406037405b82610caa3b8c0c981012e360d04bba93c92d7a05e2771c6c70b8e23b410180dd00fa0e7c22d818106763b8c76a8b0d1ee53b8e8ad8ee31e3a0abc78d4f959c962c349364203a7ea539c1ac80b508b20e7c225845308b602f44a6927f28b600ac04d952f06760cf419192650986248495b829503ea0aa416282031dc63eac76a8f95189a3dca771d15b093a3b8a932c1a30d4e133409981ad0e4e19fc2948e4b2aea49b2777c29d231d23b62e388ed0d8e153a476c8ed1dde07f493281d120654e769ce90909ddf171ca739045073e116c363800d1ddd4ad62b786c0a08b0e7cb1350279dfa417c7c790331ff241e41578c4c9ddf01f49ce8f8722b63bda476c6c70b8e3bbc4764f7f83ea155c95a4eef83ea3bbc910904e9ddf114c22d833d12d123b622d86c70b8e539c9e08eef1efe412482788ed2c6e105c8138b11053a0a7c822833b208d4f06229845b01ba4f029e8cf871dee41a48178733207d4f0619e894ca7730284ae14fafac223ebc9c2539983fa08049cc90baa76f02340d698330e4e099ca7a53a7a4ea4e9c09c905ea74f23b402685c700824e1421293a19dee115c8465385807e1ba437a83d92b02004c9b34faf8dea51626efd3851e4a23b47d78ddea6e74e649b94faf91da)) (q (ReplayFast.packedGroup 6 0x373a081d03320be413c77e829d06f9007e94c8c0502ae171c363854f016e32f41a0817d0646040c506816302c2007c4fb8ca307ea0b249d296d700fe07c446390ed24723c8c6da8d7f1bbe099c724401facda171c2a7810316861a9c25a844b073e3b8c13093e1099a020c099801f078a0d8ca27942d006e48243608615038e07c411d8117035a1c94395877d0f2e0cdc91c85c70a9e3a24ac190d722d221cc7ab41178b8e153c08b401fa7c20d641a083190b8e153c345836706a216a401a96d70b8a4e94b45858b0c7207bc10c811724720ad48138d7f2dd622ec1438ba7003e2ffa731c02f2d1132f62e386c7180a153c05b84b504ca0cf40cc845b07ea2ecc69a81ab02ca036402e96d704764e9431c8cbd056a06c439287371c9e289c86d84372225393e2e38d7f2dd618ac32e881710221f5c36e96ab2bc6301a65ec5c70a9e3e5465e4d358b8e153c51089cb13da28640e58321218d32f68438d4b20f241c48198f8f20be0a6402682af2fcd30160d39299141b286451089cb06de27b23aed087210a37c49d38f8e83cf3e3497a4117a4ea4e72081d0791e8e56bc7ec40b78d8e045c35a8103016e054c10682f503a2522a05bc6c7022e040c0a989fb0b8e0cec19f86b5016e1a2c3ae83c50172509c0f38057040e0bd415c8a0d08ba11340879358941b0aa45068773059b3c5c79241e78b8e040c3ae86c7022e02dc2858cf9038a0cfc35b86b52532096ca8b81e702f60b324fdc39925cd079e12d815313ee0b3c17a8087099a14940f34773936e50247e9829f1f3d1d762e386c7022e040c0a9833f0d6e4a643458773040e0bd415494270b5227ec1308473295e1d74292817b0306283478e843f1fd1283677e94091f1d1d7634581170d6e040c19f8773040e171c94c86c702a60bd415c85a913f609849fa833b0eba097c2c1927708aa11740c949fba7ea02f44d8809d0fd3097c8744773a7ea040c19d833f022e1ad494c80b70d8e09643ae817b030625344fb82cf2ee91d769fa82cd8346079e0f38a188207045c0818773059915661c5875c859b0b340998083010a045c05b81030d6e1b1c0c0834101ba171c216818102f6060c2e3834101ba09fc4b483c5038a098c0e88f070ab21fa40d687270cfe391c72c8f5f124a0e3c7a849efa2ea07fc8704925835a1ca497a96110096393a3f4c5c703a215640bd90871f3245da166c11702060b343b9c19f27fd0b363638117020606041a086b5016e05ec0c189f705920b342e382651cfe14944fd42cd8b8e1b1c08b8cf9020606041a080dd0d6a02dc0bd818313ee0b2435b9299269609cc4b4896f261a0f140e28d3504c63c1c92a8387059a3c8c0d687270e521cac33f8e471cb23d7cb0888fd1e950b360c0817b197a3e548388a0d0ee64b5c99441038206545c05b8117059a0d040c3818d02061ad44fb82c925320d040d1832313de079e4f089ed144259444e54103822e0b341a0818d030e1adc05b86c70d16171c3f480d7020602140418133085a0d049fa818d0d6e071412d85c7068207442ac818d030e3dfc7398f651cb23d7c7ce8f508207045c16683410b8e1a2c36380b70d6e061c0c687e927ea035c4fb8cf9038a34d412d89250c16040c0f3896f261a0d049fa83c5030e30120f3c08703ce13342489052924b0b3408b86b7016e0d040c685c70d161b1c0c387e927ea33e40e2825b1a6a0f1406b809900a627dc4928f5b24ee079c2e7896f180b39b47bf47e993ee0964253825f00ae160c2c4809d044624e4081803706ae12441308c0513610b362e380dd2c52045c94c86c70fd21174226810f059a545c34586b514fe188c140833d04ca12d4971825327ea0b149078e630b1e3992513ca2722be3f5c15891069ccb0ad47318e650c7a5aaca4997869ccb2a2459588e11715398e5438bff16522fa45ae8b891f26488a513ca271f720ab47d24a27855e0acc87a4a01855e0acc81b42cd8fd205440c480dd04ca045c35b80b70d8e171c0d182cd241e07147318d951e160b144fdcacb1cc927be5438a2713de278c4fd8a010b2a01da732c2b513da27e4a8a8a189cc7098c78584bf0a510b3608b81a30d6e4a642e38cbb0599396e157849c887f282421f8a148fd30cf40c9850b27ea171c94c81170d6e0cf40c9850b1976068c3f44cbb81ba1a2cc18924a8fd3064c28592990b8e0b3616680dd0d1609ccb42809d04c653f492544eb874e1e8208bc0b70d8e171c08b817b0306060404d8ca3274a27dc65d8cf90d8215bc2bf857d2a2e0c3c1f981ab040613ac0bc8e5705ce1fa272bd775129932ee05b811702f6060c65181810b8e0d0436080dd0ade15f4b1483f312d127de3068cba93d700c40bc443f89ee2882101c43f08765bd208bc0b70d8e171c08b833f0676069c67c93ff13d6142c10192cb06265dd404e80bc8407112422a84570a3a171ca13868b0d9a0aa432b92090af2188c15c97ad13ee395c72d849d04063f2c7cd829f136d396e77394091eed0bee8928f1f05f64cc272bd3d1209240bc117906893ef069c7b746cd8892115436649eb832627ac0e2831311da59ec90449eb8d1627ac96583132eea15dc2bf8583136127ae28e81a7059923b6226845d0d9b054c34582f5010e133432a8e568a3b09641038f72822f23b408b8340859b28244ff89e1141e1b3450c41179e1e) (q (ReplayFast.packedGroup 6 0xad20e4c01f0d8e010425f86552ac60dfc01a81d48083010404381d682070e9c97640cd8d164352053c03b007e00e46e94041899a020c0eb401f816e1b1c34585c7003e1ad435b804102a60cfc05383a3084a133428584730872509c216942901b65dd419d82a9033211741be80cd1e3a3ec47e98de51f3e3f647d382350021033673a9071209e41e48198df1046a2182053c6c70082007c35b86b5016e1a2c2e380a702061434280850b08ae115419d9427031e16a4066819f2c264d1cbba82a927625f6c3b98c88819b1b1c0818453003e01040a989fb0b8e1ad435b942703ce02dc22b833b031e112422a850b0a1a029c19f80e3061a24d4266824f0eba0334ac384c68207029c05b86c70082054c19f801f13f61adc35a85c702060fd4a1381c903320654087929907ce12fc292851f019a584c9a392352bde5dd2066c1e7067e1ad40718935049e1d7426382e7059e0a2cac280cc898f352c17a81f509aa3f921f3c44d08ba054c13084cd2c260c360a9808705ea1a2c186837d8572188c2c187e8861b054c04382f50552171ca1382d1096a0b3c12c828b1021072619d8040814f1b1c020801f0d6a1a2c2e380a708ae11542248453284e373c69a862302f3081c15c8e8a814f1b1c0208153067e007c35b86b5016e1a2c2e3810307ea0cec0cc819508ba11340879299284e373c2d48623014e05e425f80cd27920c34bba925704b639b20bcc68b0c46054c2e3942704c2133404382f5057239b4b0982588207116c72e40418b8e0104081962901c20d02081c041003e02dc363810308b6115c0a8819502f20d044fd85c70a9e079c63081c883cf15648f1838923a507261fa8d4b03ce07247be916c839327bc70081c922cd079e1be888b03cd0df61be81370286131c8b38fbd1f6e3784200960886fb55fc1be92f482f302dc00f810308b6115c363815113f6171c83e83e70a9e3e540bc43e7a0fe42346f790591f0e0f9c65e44eb8d9a35fc17d831b063a28da1f3d05903fe40ba081c041003e02dc36385c7068213ac0c781990a16114c1a081030a1a0f9c24882612c26231a1f3cf2306821a2c2e388c7033e0364b07875f04a616a41278251152e547499682cda6263222081c5c709d64cdc77e8f952689010600f80b70d8e171c19e8041084a0f14285854f1176238c081845b02fa4c7c7248473059a0f9c6ef81ac87cf1c9439387151782472ca81800f01da02c46f442cda10a42546f88f8f20be49ac09c8fae8207171c363801f008210942a788bb078a0c8c19e86b70d6a02dc1f381031e460b321bec0511cc10b360d6837d05990f9e285819116860e8c345845907ce0404053842d019a0982471c5c70d8e0104212854f078a0cf405b962901b6413c88f8e0d1d2a050ca0748bb8922098493040418d8e171c2a780408ef34b5c76881391de11d7629284731412104caf845cb8d9a35fc6da828504ce087c6cb8a3914de18ac37143559b2e293a17dc6cd1afe36d414285b3043e172c3bc830680830cf400f80b706aa0bec28584570eba377c14388e3273201041cc849107050bee1aa80b7067a007c36383f50eba377c17d815102fa27ec724804122da40748df8e5b1fc901066a585591fba0104ae48de4911701440268fe085f70cf405b801f06aa0fd43ae8d4b0d8e06444718ddf05f6124413096130d9a2ad460246cd8b8e5baa1aac323067a007c35b86b5016e1b1c345835908b6114c225839f08b202d40c881030c4604046ef86cd014e0d5406684cd010601bc45d82fb078a0d8c4b68e8b035a222c1bec37d0e4d22ee22d833d050d1b36345839f003e0cf405b845b0206377c22981910d6a11641ac80b50202112c311811706461b1c14388e30d9a130c28f80cd246a008c071808911da07d420a957111751b3613084cd0106584c08188e31bbe129c7c58e8b0d9a222a1aac459073e114c22d835491db238c55686cd956a26da17dc1031bbe045c14388e305f608049a442fb9b4a171c47e96eb1eae3bcc86b4179a10a37c47c792c720bd0336292851f02f1007e05b86c70b8e007c0a98e65284e0cec94c833f11da13d42858457031e1b340b2966325b25dd417a93912ac203340fa8d35159631fc17d892d145e46fc12082451d0d31fe6ee8f19027a31fa366c44908aa171ca1382d10d1612d436682a90cae5a2c90485791ce534d6933931891db06640ca88ed02ca34d2476c44d08ba171ca1382d10d1612d447682a90cae5a2c904856f0afa15e41fd8e738c46109415c88118cc246fc8a18e39222624b400846619766171c6bf8db5056a5bac3158661102e20443eb86dd134a5e0a736c5c7084a4244734cdb520f2413c12090409ccb116c2298e5d86760662724c5c70a9e384a723c359016a0d449b74e13a732447c9cc93729bbf04dc0a18fc09b9f171c2a78ce2997b04e41ec8fae980b396470988bb9cba394a00fc0b70d8e171c2a78c05003e13d4285845708a606141a0877111763c8c47181ad0e4e19fc7238e591ea2427c6ec48e3a2da3d7c43990da918f3c8c0d687270e5619fc7238e591ebe238c7a848bba66e41d482c8f870b0e4e8200fc5c7016e007cbf48c05068205f445d8ca30d8215bc2be83fb084922ee2e386c7003e0e8c2258ee329d10df633f872f0e6a3792143d27102c3447c858829d1e49045e01d803d0072) (ReplayFast.packedGroup 6 0x394a000cefd209e40cc83c90711cea0a7c00040a7806e24e41ab402d803e00b424a80a70d8e06fa053c01f029a00b424a86c704c255cc053965b2ab203f4294802b0a024dfc63840a7805a007c0a68495020602dc1a086c7099a0e8c1c389fb0d6a204434581a1014e11742268457021e061c46d8e490c465dac6a583f505520b0412c80411cda4bd40a182951b6a458c88f82451d39029e016801f0342053424a8103016e1b1c26683a3070e27ec94c95730d6a1adc408868b1e0e048c1e2850b038a097c05382a9025a5864072804121da0ad437592f505b604f479840a78ba2029c93a8e59040207f45868ffc814f3c1c05395710199029e77e80a720bd048e1a0814d099a0e8c04382610206171c0f38455089206340f78123269a5862091c05502460b044a1862283df0d04191831909aa096478c8e69161a085a0f3cb432496064205bc01f005a125419e9573016e04a6b2d85290a02064a05bc01f029a00b424a8103067a1b1c26683a3253255cc35a86b710221a2c2e381a1016e115c08781952ed604a40e2976f1b2a0bb413182c118d904a624a814d099a0e8c1308129058231b46d5898b0d9904a62e382c70c3e492a05bc02d0a46007c0a6849502060cf413286c7099a0e8c94c95730d6e12d42e38193031e13d42858cbb025202dc28f85cb104a1f5c2ad41298d9a3ba4781856d161a400a081c66b0b9d033649281431e61029e8198c4d1ff100b600f81290d8e06fc21c8499005a1174066402d83de007c09486c7037e12649d284bf087244ac94c868b096a171c360810303a215bc2be855921aa07540eb842508aa00b403f81f50416079c38c80bd01a20c8c05380411cda0a1c97a813d02863cb20f7c01f02521b1c0df849908721a2c22c90d4837f0534266808703a2074c01881bf025a195c16341038cd6040a0e1c13d2c8e06bc00787252512450c06091bf0482444a0dcc5c70a9d05860dc8243135504a636385c70a9e0584363801f029a1a2c25a85c703de1174226845722560bec25f84992e361b042b7857d0b5615e42e285590c4610940e19299176604a48b691bf23ee444c2e482ad0ff60ad421f9577253a1f3c3149029024e2d7a094d2990d82171408781f302520fe40bd920d03510fe694c8bb30b8e10940f384731a960fe427583411c920c8c14344eb84ca0cf40ca891b02ae13aa1fcd0851be2426484a908907b2442a0f9c1271419070e16081c303e50bee00f86c7225607bc0878457089a11740b0814d00aa1a2c25a84cd025604b498f83870552195cb459209260e15fc2be857907e64da41ab862312da0b040b181a91daa352c0ca9299067a39247368287052b45b48df90db2226450c0a1886e850f19840a192f500a2247449841ef8b8e0bec285842505f6171c363850d003e44ac22a850b0a0205840a6868b050e184435986550cae5894266826125064784018802b01ca2fdc04381a903de034411d85a9136209447248711052a0fe4a0a8f411e5a475478a4295852a1dfc80e8b0d1e123cb46ea82310e591c460f387110dd62c347a88f31255e3762375cefd207a1bac82f47119ff2406c6f492af20150a1e17d850b050e1c422e5d76326fa189c59a428785f61b1c9d284b5050e1fcc3f442878a1a142c27a833d050e172a14dd27d2ae90a1e6da828704ce365c51c8a6f296a29a205bc29b016e3cdc14e90be8ebb365c53342fb82c2171c65186c10ade15f417d83a30ab2109217dc2fb02c2328c360857d0ade0fcc388c6cd09ab45b486d909110e63d7a17dd29902c2328c36085c50afa15bc363801f0d4e171c26a84bf0ab210942e5871906320cf419187111b1a055c1428191241a06a417d471992d20d02388c3190646085a2e5d16d21b60a747af44d5a532328c36085c50b5615f42b789f7029a133413083a307e6253419184d50322483405e81a92fb11356130894d06322ecc0a684b502ae478416381d909aa085c2e444d58ff61fe494e92310dba072426a8285060e087c5788af926ca2bda0b0d29902c10fe677b903f20b2473483a41618b8e1b1c2a78160852b1c6477b42179766172c2754161941a007c1cf845308b605340b081650322064c0d493cb05224b7c19e87111e410586506801f0d8e0d6405a8459073e112c229845b029a0154345884f0932049c49081252d861b04675829515964ad42be81c306ce05841a08265042d0a6e05b829b05323c2210bc2170fe60ad4b3e8b28842f1fa483889b71e7905865658319067a085c04480bb07f2064420881570eba1dcc0b0484f803e2046363839f22351fce2b6884f21751fa62b690c68eff3c7c88e829d21590bee5d98edd0efe055c17d477f9dba1dfc5148b0d1c951dfe6da8d7f043e1b34183930b1052072451047738ebe1dcc2c7863118b91dceb268a868ebf1644a5481c88ebb1d742c887f314ea2aa4543475d9682335c59b4719a0b20a7481745598a160fec1f980bb0859147e58c8b3b164e122458f44d597164b4c5c044c7959e2b6457b848915c1072631790a0816f42e4796829f22a50106028804f00963a1200fc01f0d16072435a804108ba113486a40418392010422484550d16007c35a90d480831b1c05b801f039206640c8832300820754292851f07cf00b44f5437da1e60c3482c8a2720ea3e1c81f833702721c643bf430d9c9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x365c534832b117d2186000864f0c6a19d42cc80f70d7615bc0cf85232f7a066419c920501c617dc067484fae221aec273942c902341847c882b120851fe60c3834483d70d143f58342838307040f5425193e226f418f89e881ef03dc90782510a511fa698f83f188b60fd2152d81918a5094607b850b0b8e0a94a7682fb0002094422d967b07ea5b140c383e386aa0d0a128c50b0d162d0c330839f099a06440a6815307c60fc40d1951704a20d1a330d67b19461aea152c0f70002171c264850b0cc21dfc21687e908b60a941fa47f3826e050c7e147e98b8e03dc28580010cc2064a3bfc0bb0329198628584cb099218d4327877f085a198422d818707e919862858b430a16489c34586bb0ade15f4a1698032eda545ca1283632eae19840d1477f8a16193c05d819108b61de635d875d8ade5e4a38ec29d0e391cb615982b122c91a867ed8fa9055a3f0a0e4c2eb0e9103de0e4800101ee115c22a84490a021a8417d85290d16063c1a1815305ea4ef4b6295170af2505c0d146a181ee140422b81c9000213240c78529054b5d5c1a2834301ba259a07bc1c9032605442e380f7121e00042e782a507f247fa319c43f24090a9607b82fb0392064c0a8819500021a2c1a182f5277a5b14a8b85790e5903de07b864f00020a922fbc933132613dc4b840f78c9e000435d85790392489c26586350d1606540c9951701ee068c546812c8ad318cc35041c98bee07243ae437d887e47e4186d02123d507262fb856904ca05442e381c9121e000435384b504c20bec2e783390652043c9e7827f176608ec91393bd0c7258940d1954706fa0c34513901d093a3f923b7d09d20461dbc3b9cbc116051dbe7228e312b6115a62fb85690ebb00042e381c9121e115c22d81871c6228222b4c0010b8e072448785f702a2173c81182fb213a15a46c993cf068e0bd4154849d0e323f9a3a4d3bd1f1515a62fb800103920bec2b4868b068e1cb690f81a28e331b3412f8d7f216a1d72359c07300de13322fbc1c90002171ca2287108a3b4d441a342a58d765c442be952e83931474000818b0392193c0c582a508b6193cb888187089a18d40a8864f0d161aec2fb857f0afa15e40f38d9318da0d5c35945f7899218d40a89757047a01ea0e4c5c7084a193c00081c9054b54bc2be86ba83930a9400091f92fbe072421f42a587f20726bef851d089a18d408783190bee1a2c32780010e32188c291864f00020a042e38425244e041425a91451b320d1c16888650ce2446439684c702c218bc152875910460722396c241237d1c662bc86ba8bef0004366864f244e0c646cc93cf068e35fc168928d04be42d453345698b8e5a046e2423d81b208f228ec0010a3a14a42b4843b0b8e132431a868b0a0242a423785890afa391a28ec0010c9e132c26485f70e32014c04482f10a391c6600085f70c9e1aec2bc84cb099218d43459757034608f46cc94708bef193c00086bb0af2132c31a868b0b8e17dca3881a31c5a56ec388d09d0dd7408c5868f6c8bef18d4baa88b68a3b132c26486352eae08f41a34295852a17dc28e912e8d675d5c0d180ab0cc351bc4b6812c838f071c22a844908a6442431141c79686071a063c139018d026e04d80bc8ba3156c0c491088b9751bc9e4812c8adb06a40d380d1029a49222adc5710b020fca1fdc5710b020fea1dcc3b920ba029a28fd4cd02e6432a28ec24921d513ae30f861d1e351356078976a882b18fc320863d16ad0fe65048413141d031e15880c6879705348f0435582a60bd20f9c14d03e50bee043944285b7084c70842958e9217da143c1430edd097e5e18413174d085e50d8a191426283c47582b483e71a2c09593930cae51ba0f7cf230ef1079e1cc8382838f50941fa41c3843a54320dfc58f0c52527cbc3416195562a945508489154504be7da914f056643c2094c35516ba2d941e58b4a8247112c675836682075a2c7c540cd93820c744e8402d95360c74530401fa26644fc89c8e912282048c70440018b8e007c016866f067e0004ab986b5092a509c19d8129029a1254266808705ea0aec154839f07460e1cab9912b28ae1a2c0d082590082033422b921f0ae21604a83932d07e6040c67f8d31197e34640b08c5e820759a46da40cd84b2064c28584550892188ca8395191b9e4cb497a813d1e32320a000c02d003e171c066942700010336337912b029a033419d8c11025e555c0c984390932115452b40cd8d160aec32b92090afe15f42bc8c6d019a0cec0c984550892505a066c2bb01f23acc21c892108aa57a419d894b2de90006016866f003e053419f868b00020cec06681a902065dd417a8087099a1264b61891b0d8248340688579031e28b463641038d160aec32b92091daa15e4636818e819b4a640b2819b02c652f428e814d01f2515c89582d1096a171c066977505ea589404394290d8215bc2be85590cc202f4081845723a63b0c8fd91e323ee38e4091c4092c11040e86d8ec323f6478c8d18f5f08122842066c055057648242bf857d038e029a000c02d003e19bca2b912b029a0cfc34585c706b2116c229844b073e116405a84cd282e0cec17a94292532064c48d81f5041a395c0cd83c500023b0c84881c31ebd02de09e92f4800300040d8872b0f2e02dc1c584151eae435c508919c816f55c420c8f690806) (ReplayFast.packedGroup 6 0x61c19d832911c65d5cb6484bf08b613a41fa8e310ede56ec69582a9024e032446388cb14ce2c441338db50ebe2b0a274c72f11c5038e45d85c7097e13049a888bb01c60cec3979205213a13a40c086ea8e5f171c45b44e99eda42747228b0d2636408c393819b0e5e0f5427440e3897e22ec0a9833b113e238c4dc83810302038c437893511b624b484e8f6d2516446401d813d03f24bd2496c5c7284d227e2e388bb0676509c26085c7113e26e44969563024e5dd4b14492d898212fc0a98495245d24960d5966d01f200da437d1c51c7e3d9c84b91491d9204f4437491da7461092487c05100963ae2476d51711c5236e46d914507aa383a475c6552d81238e0d1849503511c767b090dd22de470438e8fe68fd73dac3f5917891bf189c85048dba28a429c94348c79f663c7482848bb91160d1a45bc0db2c51228e1578f1c911713042e380011115227e24984990355222e19486d290df02348ee42f185e221ba391c7231d99161e77f90611f22161c83d486f9cee1c8c6f94861a0a2213e5868f268def0f1472283f50dee116c7b647eb853a438a3bccf61238245bc2c38fe68a8352042a047119ba22a42332c66523ea38f41e991da8d9b2f649f88c008d734a8c95386ca8ccb199471783d11c6d19961ea83d923a117362b7857704b5154e0e89375058d13f6a5193f4879308bc1198dea861705846e19577061614c41e4837d2f220cbc6fa4429841607449ba88a2877f0efca97437d970613dc5c8430b975e2c4427e8b72842f51d42e641238b1e165454340f793e626f44f889e915d22752021d58d09a9007e2e38001008603dc2a980f7042e007c091804300021afcac6951709aa1ae200fc12308ae116c07b8001008612d42e386650d7e007c2a7933907ea1044185914c803f4a64000804301ee171c00f83a3085201fc3bc401f8002010c35f81230cca115c22d80f703ce05442e394451c8a098426680d3070e0df41fc801f02fa4694718823313850df6431837c8ccb048c07b800100861afcac684d50d990c2e18582670cc91ae60bd81a483e704dc9db412383e6048c00080432b1a1afc9c983cb2e05199633289da8617271c4e789c50912272210bc4b5042d0bee85194bf27f507ce02180010d160bec091830b272659bc32b80fb0d7215e40f98579284a11543ae466593be279424489dc8247171c07b80010a9e048a17dc04300020c2c17d958d2725154e35f8e7e85f7171c17d800100861afc07b8e7e85f703dc2e39445061603dc00086650a021c4417d9713030a154a332c00100861afc0f3830b01ee171c0c89347121e19923f4d5af1e4d1de6ac68355068d1c6684e8b0d204519961fc8664898f2f447ef430b8002010cac686bf01ee171c185871907965b5c0d5807f098d1c6600080432b1a069c0a6812d01ca3db4b23909c8d9b0984b6b4665a5163f9c7b091e523fa227c7624661a3260f4c710456983fe07ec852455987fe3cea237c13d026e3b82094c13d02863cca07bc04300024ea2021c0f7008605ec09480f7008605fc23787e88a3b0e8c1fa446f81ee010c0bf812908b6193c00087788253147423780010086195c094815105f60bd41a1451d808603dc0be85c70252000413082fb244e09fc1a2446f81ee05f40214129825219c4264804301ee00042e3817d0d9904a600080f7008605fc327845d0cea05f42b482d10b8e1aec2e284252d8e0d1413282eb025247fa021c0f70a3a060c0214123a13a3fbcad78f6c808714742e38cf90086048c000846f096a19841ac8eda8aa70d541a4446f8a3a010c07b80010b8e53b40918661073e13340a9846e8a3b010c2e3854f01ee14740cf8123078a010cab980012c264d1c03f93bd06aa39140f7909d14923db228ec0430b8e153c02181230a16171ca75800102460f141fa93e1251647fc7228ecd17ae47ba263c3551c59048e09185c7008603dc48795730b8e0004a22909d098e13a67b095af1fcd131e000871886170e9c3d0851c85e337cc84b83d52125048e07b8171024614a203bd28b25e9010e2e38043074650ec02183a30b8e01dca14855283e32f04ac0416195d62b6c27b8ac080ef0584000864f0c6a19d417888b72fbe433c16880f700860e8cab9868b0b8e5c4435d81f1099e13a42738579084a10b4a6c875d0c4653241ac828106320c2c3f5807704ce37ec40189e280ef27344e889bb137a27044df858f00ed0586000864f0c6a19d417888b72fbe433c16880f7008658541d184112ae61a2c25a85c70a461094a6c86bb068a19940f8856f0afa0c64140855906b2131c3f5826702c2200c5778add1592122456a47eba2623ecc877929b1e4d131e543858f003a29d426346658af218d4332862308921d72366d21d069111be0c083428087010c33883a70002171c90e834683d760443a4412382ca03da021c043219e193c00086350cea03dc00085c703021fac1a240438086193c07b8001109e193c31a80f70d16010c29484e709d211bc00088b70b325b1c09140438c9e03dc00085c7244e1aec02186cd030207aa366d7c32859010e07b86cd030603dc36680010302010a366c0f70c9e000435d8579244e55cc34586350cea0b4443084490c465eb40b2818525020d1417881c904ca07c409491a521ba3d8414f930882532b2c6da8d7f04be1b3410f88df0252)) (q (ReplayFast.packedGroup 6 0x26fe118902a89d313a460749bd8c6a4de2211c54d0ce510862118421011126ee6348b929373272c50797091441124e2498b9093173d148b0829d219925a62ba857d0bd9247657d9323173d040e2928127020523ee6008b89100a2d72249c49318291d263a482c5040a0d1a471cc0f171a20145b0469d8b461a72451c0b507b20f44621483590621d644198d0903961f8e91497b5054d028e06d80a286fb0df45b943e787ce398c07c939a8de3305459986f115211dee2cf85868ef32e4452d970916ed1c762dd95e08def0e9c1d185ea8de3189c2cf82850b0f087437145858746580a28ec39f0a3913ce05a83891b45124e4028b64891b1b1cb6444418d06190c9b09302880b209410e969687eb48cc5e9424d849a269a0f9c1f315d50ef62cb8a86839b2e141968b5a80f730e46178c2b1866073461a4011802201ec19e85c706723614b99407b865201ea185c6f12ba908f6029823c85e30ef406840c98b5a2d4203dc011067a0ce42028e2d00f64afc41a8273097e130cac2407b802223ec19c833d00f60c8c20293f507ea171c02e8e2d00a62ecc1788511092a12446308521058a12fc26182751c2203442468a2d0316117422d927701920c2c6d942f180220cf4191840507ea014c25f84c305b609d4bd4812705e1101603d8011067a0ce447d8473080a124c24a897d0881124e1fc916f212647044518fe688830fe48b79093238247f46d68ec51b62050c0d696cd0e4a1c9c22084f325122f04b428d4f1c7608feaea823f2b3d10165d9832300220cf419c831908e65b244dc88e3030205f42028511092a07bc26087790b0e0ad44df84e9082616bcaf08bca880b06ac17d8127179a29c45bb9777169d01ee25f807a87eb1954b64930480f701ec008805307ea124c41a43f580220ce419e807b064638b4029840507ea31843f196d70927130c13a43f5802223ec19c833d00f60c8c2e3805d00a60fd424a84910986142c13a8e112a2e0fc4246c1ef049e07d4109820b2516045c97a877a87eb38b402981a70932053409382752a2e0344516850b0b0a31b40c842f19a92472203dc4bf00221bdc249833d00f61aec9138491092a0f1419c88fb08e648b423782f10316061ca1642f18b8e3a4c0f783f501ba09fc78581f504261dec38e928b05e2348a1fac9bf07e911be2be856f2da10bc69b6846f2e2d01ee37b8491092a12341e28011067a0ce447d847300f614b4282937f030205f40f782f080f71bdc2488495078a004419e833911f611cc03d81a303de06040c282f1931606b4849936b05e11bde008833d12fa1bdc4b4891c92fb195435e496988820eecb71491d80220cf419c847303565b3484d91c71fda228c8bc46f780220cf447d84970dee0bec50746f780220cf424b81a903020f142e384c10a9e0bec37b48fb8b8e5fa40084723a0be41041569078898f0cac5c54011898e1c8c47d85c70022114c5cd8ce32a560cec05a803f0c2215e448e8495092254046ef8e1325e9247634d86c109821b4a45dc8bb0662276247dc4c71b8a00440c285c70022131ca6f83a72eaa37dcc0b9427031606346ab8d211a0e33146458c4b0399222e91e97c0898f00440c284c68e33201455844c791161c8c00884c70e32142c48e47238b8e477c00847198932004422a84c7098244ac24a843908ae1c8c6638ce7161a3232263c011031a131a237c46f25121c547aa81190ffe03b477544c78e320e9c00884c108ae270c26184c71dfe456c7c844c78022114c4e1871908ae11cc47d95bb11c60aa477a846f12d23c7426348fb8e3213044e185c70022114c26183a708ae26f421281ef08e626ec0d688fb0e4a1c544be83d31fbe456c7a949c38e32049cadd8346937f262c0d649bd878a26ee0f7847312d12696ad3900693171c943938715178225f4aea86331ccd25f66ed87ff1bcd25a61fa81ad0e4a1c9c38a8bc112d23b843198dda92d31ffc7bd95b11bcd247623983f911f73f9c84995a7203d22de3c983769023171ca1443f59dfe37cc7fd83f51f211dee77f90611f2240d4408829d27ad1c8ea37862311f60aec1a347199116004422b8f6d030a1c6237bc7231c8918ce39287270e2a2f04a03811887eb1ffc99595b0861b03b4a8141f3982a2e44598877b180d0046008888b0982171cb99415b9c622e82008c4c103720042064d1f923d60e2c1864011802210e444580c902b612540c084ed240a0fd4903415b8022130c25f84c11116061c917401182b610e444580c90022304422e83471b8e505a008c88b00224814722909d1eda04f40da87271dda47fa008c15b098603240c8920b0646130424a888b0b8e24741f382a9068e515c9fc801082b7222c0f980c908e60ca484e8fef026e056c0be863282b7391484e90230dee056a319d5931ed907ce2e388b7111645347f78e4503e642721fad5a9204500468a68e45239244641fa801082b718cc267909d026e408c047815a83e707cc76644078b5e101a496c13d246d2406342890091b704f465048cb8d0a5ae2463c28b217922ee19589e6913f04dc60b48658b2a269207ac0f510c9091e0c3824690df012ca2942e183fe0b823f1c19b2fad1dbe1078f008ebf014c4be40038276000a397c5b70fc51bae3158b6889d32f342098bb087eb43941188e4481c7529cbdf40c988e60c6445d80e302fa) (q (ReplayFast.packedGroup 6 0x26fc8234299a16e3c1414c8f289437091474149f793ee4552508ce7120c6092481c49fb8726319a4fbcf39053a430223ed1a909023f4223ac47508f908e60e5859b04711b3629386cc93d70874343969293d318c441a438583ce0e124efc47b090a3f322a0c58f0a8123c632688f0870b4c441c2482d8b3e20b249cc6351272529a220c533088127269b1969e938719141fa49bd9a2624724ddc1ab23c206a24dcc4d528e22566309846c8cbb189c32e493b829651c2466c63b0c8a2dfa1e6c24927650c16197830486db189c31e90a11b72209441187e50f9e5a9c2a2969f0cba07e41b683cc9173466c8cb847f1f910a5e3e7862b0b1e0a5c67d485597d62d647028ada905320a45bb42abad3e0aac23b4837ace2172233bc6150ced0b3eb3982ce905746b47ea847f236d1cbe1b8872e8c33184430c4829958e269c5a747fd8c8a4d0c2cb8825104652e43f287cf0ff9203e9a1933f0b3e2a1a3fec7fd08f61972400c62f1d5d1f063178c6a8ef315d41f9475382a227ea1fac32f07ea2002182c3052ef11a5e37088270d2d1d462898bc68de3342c8ac4305a4660c12366c761236d1ac61988b608d4735248e345758aea15f42f346618cc2468a27fc4ff13bd19e6bac95e08cd300ec9c188cc8cc70e6caad8df68c33182430f861d1a21161e1a794888acb02144f445518c12184433c4251819a094227ed465062608ac1dc405b858a016c42a4479874237da222c2772c1d0f8633486630c450f0606e89b0819b033418d83211409080e450820284df149c0d4420384de5f7c15a820307821544908858d0e221b34314844507c226ec8b58105043a0c6c14281cb117220dc30c420384de080c91f826f0406055c4ae92110b1a528cbef82b5192618ec3518a29105e1f0423c8a3e840709bc1e082030aca06542c384fd0351161ebef82b50d46528c5118a13142a286450e8c2914111596101826f2fbe0ad43518157294648442c6875107c2041452f84df105e1f0423cca5717b22fa451c8ba687c3528c4e192ce840709bc4ef826f2fbe1a8c0ab8167040509be1e0826f07c211164ae8db702ca4bbc0c984d5034d108649c9387006d0f8613783c112ba24ec1f092e32596064c26a81a71446284c50a89e113f2191421985bd06621ac44188a2113da0eec31782831ae24cba1f0c26f07820f840b283bb235d0f86137816502da257421f83e110424d2a1f0c26f02ca28845118a13139627b44f083bb0c8a167c31785bd29710eee510975f139509be1e0826f0776218c3b043bb878227c483791a9028a09bc0ca819303621ca43dd83bb0cb646a40888e33097a2a148d083872322037c4ac94e68777064c0ca901320de0eec0d8872b0f2e161c2e38445078a02e405d81a709aa06a4068977304ee10841f091a1070e107a222d3f503510eee0a28d712cb63f440768a211446284c4ff89cb13da06c43178479043a1c945fe945484df0eec0ab89f104de26ec8b58711050a0874183930b105211149118c14888b488c5dd426f93e20f0483781b10e521eec39387c9235205148d78445078a0eec49d815709f613e441586f113e235c4313826f17c62e4c5e68b33086618fc1da8285265e293a137c6270b8e06c4395875313e218ec3bc9241137209dc894834104de0b44a26865f0aca203a4dcc9f12c7628444fb482b878241bc8d481450b0e196c378ca85097a46441c3838d1056466a2c3c6d3236d11161dd83c10ec227c40ab91af235241bc0a281b10e521eec222842523421bc432d8e32888b06c4395875306fa370c4f885c7144e058413b912904de07e40fe910303a243121ddc167088a0f040ab89f1264a4ce41dd88c123423634b7596ef13920a149d7862f0b0d1bc636991b723fa3634b75831d2ddd11160ab83c1264a230499c844513721bc415a49b98afa15d436889bd06a253c4a7146f193e21bc44f889b887830f044f589df0a4d080e15a863704064de4082835914be286c26f88331a12532c50c4a5f971a2cb454588b917f5295e31485af09be4fcc41982d10fae52141a0475197c62e4c5f98b331762300431f843307621d44527c7c309c928fe5ee8bed175628e62198d2c94535d6435449c994ce365c54543e1939a0d021e0c5270a5e27ac1e08193241e13540ca93f503450f06293868d13d606540c9952f241e043c1df85750afa0f04146880707c226c4b428341145227242f54a379d260d02517c3410bb60d0a514c341068a0bac3694a2793e2490250dcb9315222ccc45c8c008de31bc45c94a118c761de43549241105e28ccb808aea93ef27c45988b051666290c553859f056d27ce59184f7162127c64f989f1064233da4f9cb31160a0c7c52149f1951e0c6c5c849ebaff6149a371c62f050a1b8a4f4c07d0859279e09d81471f0127960a181371f75276e4ed90c11aba449a210c193032a13540a4965b03520d0417382eb0da610849fa461b8c1e186c16449e381da4f72101c20308d50eee1dd842493bf5f84a9749dd94be0c8458449db93b6382c11a90ae93b708cc1178dfc93b32adc4ec49d582723e224e8cd952881273e0bd8468877b167c1de45df8bbe178c1a441c1840e07024e6c2e905ce02224e4c0812af1271e18e831f147d24f60bb893c938b06740ca47518d0e1d424e1c43d08d24e344a644f182ce13c24d7d755135d) (ReplayFast.packedGroup 6 0x5340728287098a049413a80f6850f0b546e5852719c2505464342318036154433580b506b254ac15282cd2a3e0b94a8e865b0a725544acb83c90da202d401f96eb0462353467f81ff050d154616686110c120a9433a94dd0aa2006c05a83590bd2115c26085d11b7a016405a896513062524499837107a2366a2f4c2cd2a3e0a942a882e52a3a2362275c0b9030613aa2a8c01b09960b343088609054a19d400d83a7127e36121fdc3f91acd0b363af80b506b20b342f4801b07f615443358e13078a1b641768139016a14e426088af2b2e368a2f4c75f16850fee00d86710ebe15c433785790bd20b3405a83590ab633e41fd485f91b61abca80475f8a160b36166875f0aa10b3629d81d50036154433582e5059a36ec40f8d39114635dc1198a66903f006c2608b4305ca15c444e817b27ea4854363826f087d0b362a882cd0ebf1b4421242cd8036115c00d80b506b214ec29c95512b2e0754166473d816a00fc39e42cd816a0d6400d85510cd619bc1728e132a5615c42bc85eb2a3a207c9fa818f19c61d7c34f95010599207e59382312dd61a7c9898c82846708bc1198c328aa33714172899f00350b9605a835905ca217c4508551067a154400d86110c12207c1d194dd01c2250c216481f8aa21844304931d00360b942a8885f030e05441d382db1b7a228c499881e931302d41c4838f1b35250e5dc86748aa30b9405a835910be2284172885f030e006c2a883a3016a0d642c0954d0b0a01b440f48db827214fa450c18707f5217e1728b428aa35f7c2a882e5016a0d642ad8b43030e228c18c8baf174e4d0c588969514cd15462a882e51b75154617280b506b2156c00d85790ae219ac2f69681041e2d0c6de81871146312c53342e58316184430482a50aa20b94a6e885e85cb154417286d123bd1cf634f92f485cb0a9430886090cea53ec1724551854a1cf430886090aa2217e19e86748e7b154429c801b054a1304acb8e1319c61cf40288da28e7b1a7c05a83592a564d4a34fc13d028631da2a8c01b0cd61a7c0c285508d3f15e42b8951f041e17b4b40466d9a92335463e8cf52d4232e22a8c2a5003619ac2a885390982565c1e480b519ca36bc6838c8b198a355c0ff885f2ab91546152801b0cd60b9632d86110c3a187c30492c91916355cbfc82e4854b006c338866f1b89006e30b8619152605fc450801b0aa20a94adf850b135d14fe9a980b487932c9c59e8d16854b160c30f8b9b062a2a4c00d8b1503125f7c4f88b408463336c6d096ea80372a4c5ad88a115261a7c0c49507003619b429f82eb04622c24152423181e208c2152c73d1606361c55a8b6c8463184430e805509aa30444a186af11b5006e549869f0312541c0c5814f016a00fc30886090ce62974a6e9355003634f42e382311a422be402783c9163621e407880db0d5e2c2455a92f505490f2602780b5007e015402c8b09156a4bd46568c3107922622152c2a50ea92c6e43c80db128508c605a803f1ad632dc58c8c3d19e634a468783910462013c4c4469f95262d6c30b86192fbe2a4ca838b810d3e19b40c58ce30b06187c18a89bd0a7e0cfc4f8951116322c7a34fc0b506b216042b88b8107ee541c5cd869f19b633246188cd307a608d4533469faa0e2e6c2b886090d3e160c30f8315137a02d401f853f13e2343c58c8cf3009e2c6a5cdc18b15252e065498617031218625bfc07300da109a5b6d32d016a00fc97a8ce296d302d4a909535197d2ad655a80b496b7185c0bf861896af068c1284b51816a00fc37292f51782336c65695c118612d0605a835919a6609461e96a3196d2cde66481f719952cd668381f71a412c7e05a803f036a4bd43938af9178230dc69895c119612c6666981451ad52a7658c8a9d03fa33ba584cca516112c5658f8b1519b92c9e028804b18b526f605a838f0722369a472cc852a6d1dd63ba89bd11c92c7e0a38145199d2c6654e8d249613337409d8c909607013c0268c9495f734640fb8cfe95f307f40fc8ce8885f01cc036842e95e3067c22242cf8af215c41674add8af215c456e85e895df01cc038855482732bbc667813919212bbe09b814319312b869af8c5295bb60a42f644a7894e5d1238dc71b05412a962e997f08d431a841578aa4859f125437b911a85930b3c1644ad583da0b12567d055056240ea396d10d0e5a3f6a564c085010e0bd2561c3eb29c92ade2aa85ee956b0e241c88d9c93cf0e4c8f349e5898605524eac9e713ca275482d43f987f22872556c011003d2566302895882eb147c0ba803694bf190452f4aab83fe4392554c03b007e3d4a552c2b321f12a361869014825f2a340978fc5056243ea550c4390c164e5c25542a5854a333248fc4c1123d2a6e1c68391239d2a3609782af055a3e82542c03f007a434a53ac60b271129be25c9327083929a676b8f1105663ca2530c439095d297e31e8b6c9437090450d48198cb2206204fca9308da181c04f4a4f829e4e3a305c6050c1612b2001c04d0005236e6c884a88cc7036c9304353824e06aa0a0c141149e47ca178c8470cc505061c98a5e827f236c0a0813e810358cc17883f701020d4a4f3c14513cd28fe32c8a3e85e30bc41fb413fa0b604fc0a18ef894bf0e3c8eb4a4f8722474a51fc12727c61b7a51cc2b516662bfc4028b04944f3dc47c049bf9bda)))) (q (q (ReplayFast.packedGroup 6 0x4946bb413980162d0c0a8801b305a153c07b83a700f637dcabc81f5041e043c09c88a3003602d415a8931174e299c58896e505be072c12b8cfe8273002c4b985790ae217b42c1818714fe25d412e86c905aa182400585710d4a02d44f8957706fa05840f98cf30a7a0ada024c02b00162d0c0a880491b7504964ba89f08093002c66f801b016a00fcc16854f01ee0e9c03d8d370b8e55e46fb81f5041e354468e8143009e04948be8755188e08eca8b8048824b002c05a8389071e367c3578da880f7006ca23406980a6016400580b506b2156c00d8aef1b5631941e888c5125500ae30b861900171434005806d00e6142c21385710af2006c0058aef00d200ac22b807b027217ac19f833d3062049209cc01b0da600044c3408780da01cc216407b80362bbc6e2402b8056002a034c01b00b20154308861d267a1acc62c89648057006c577805900aa20ec52289648017143403486110056006c2bc800b00f60982005c00b0312021a03dc5e5059d00ae286800b031625d409c802b010e006c6a2807a810f002c0bf818b12ea115c4f88b19168101ee005818b054900ae0c4800b8a1a00ac03d80690016071c3088579031e261404382092a3e338c34f86c119c6006c05a83590da6111413b85e51a06336454b8c550a7d0826005833f010f071c6e2407b8016547c03d833d050d01ee19c800a8057002c0c681830a76249c0e38d8b2a3a338c64496a11985002e1048087005660846718d391aee08cc6828c8918924f6c0fe800b027a1be4797402bb042082401580870af215c40c1807b0bd6037c1f587ed152501eea8e80b506b254e469c8d771a0a08c4117886a805701a40c1808712ea082403d801b0af215c417285eb01be0fac05e93f500561b3c0d48a930746054c4e6876716ae31ec8ad8c9c85cb01ec0348611003615e4360850d0da5021e104807b00d215e42b8869b05ca17ac0c6818505da021c6718a9d0d5e13cc2628a4307ee32ba043c5710af20824034807b0d360b942f58d15010e01fc285842685db0cec03d42e5803618442bc82cf8d821b4a104c2090682512454942098036153c03486110af2160c30f818529f62a4c1d394490aaa0824958832304b60b1c33640f7803626ca03dc0f700f6371400d82cf0a9d01ee6e280f7003660a4ae5820f031a5fe46258a4280d301ec03482610bca477a143cce51aae341c4398c8a84c353746e240698a1a01ec130897500d204e2092c069003602d41ac8a97050e063c6718a9329ee55cc1e498131836049439e4287aa3e006c05a8359152e060c54994f7079208c2138c02b2d0908c66bb8ce31aaa34146448cc30d3e07fc3344069803602d41ac8a97305a549c2a7965f0b8e0e6c1e487652a3e08c40c489f100d1098603d818b003615e42b881c7067a0a1a0e3c01b305a2a4a055c0e10746259a03dc50d00f6115c0e3834109ea01ec0e3818912ea05fc05582610d5e2ad405a803f2a0e31046718d3912fe35dc11991df0b8e09c48be874f028a2f0466085c31889098605a83590ba20d042b885790bd6541c6718d391aee25fc11982e504c205146608da7248e360a172c01b009e223444b888911aa224a055c01b0a9e02ac167d8290bbd02ae1a0801b0b0606240bf85812af20e6c62082cf04c22c2458c82ed0156068412842cf8a7653e416781fd13e234a2167c9f119e509864de8b50838f062c03dc50d00f504e64f88d7680f72a4c0e385710af204e42f586f70a1e01ec56182e5031d071e03d83412a0e2a4c287807b23be04e4130818f1a7235dc1198a8709ce055c00d86d30a22184430f8617038e000454c8a6b09c22a0a130ca93059e01ec54994f70036143c1a08c410da604e427980b5007e0fec24a94570a160004130951327ea02f404584eb016e3334570907889d731d463e935f189d0fee0c1897509d64fd45ab81a307f5143e09c8dc4859f0e8ca1e413980f62a4ca7b801b074e153c2aa9579059e07d410781392a0254741a4894513124c4c29f8c6e80f714ec0ea807b1526371419d94f709e6006c2bc8571153a338c28785eb059e217a287c01b0da62ab40c284f3165a131665983f78e7a2c345e7407b80362a4ca7b80b5007e184430e861f0c2e18241d3854f0aaa55e416781f5041e082409c8b03031a061428589470b0a26243728bc100f64bd4c0d42e589ce2614be942cd86422a1a152c01b0a9e2b742bc85710bbe17b2118c8e5046101a64de80b506b2609458c806880f72da403d42878bce5cca118c0b5007e339459a92f480d301a459b81b50e561e5c20f8afa80d302d401f806925ea1ebc20f8cda81ef006c2bc85710bda5cca05cd16b0e220c6c63440499a6e34741218c6280370a9400d85510cd602e402b812500aa04e4671805909e602d401f804925e902e600d8551059a03dc118801b12e6154433586c70172261429684c10ec236fa05cc0b905ca08c40ca40b9859a1544c188231016a0d642ad80b9003605441728571113a0a9430f80dd02f613042648f0b27ee4fd440f84d516ae35ba118c01b08ae02e2092cd5503f6347a07bc0e10bca58a205cc2e50aa215c405c889d0326006c4ba866b1aee261412840b98aa20b3400d80b90a161dc205ccb430462143c05a83590b0215c411883f7054a0b34a8f82e52a3a006c2a886c7306202e428284eb126e) (ReplayFast.packedGroup 6 0x13c97a470381463a5a37dc2bb057e0fda37ac72905ba2d8a357c18b06891a760bf89a48d37118489b45878fd241422aac38d090259221e7d1491c1e05140d787270b0e44dc39487bb0e4a4a242888d3f1a761554803866f2d4654248a283c507b60f3c1ce96031d2e608cacf85bf0436486c3cf840d071a220cb24869b1f6515562aa8fb32cb611cc25186af2279161e1c895888aab05140d787290f76220c89e9335028a383c0d787290f76220c89e8633078a161c8a6440b81d6451c0a2914b08163ecc23f8a130aaa12ac793817b1c1e5914b24863307220f148a68587226d102e8a380eb08163c9cb2d84732c920e441c6869c881703ac2058e970dea1be69ff8e0e8deb03ac8a4914708163a5c0a28a4907aa4ee48a2440b820a11a48a3914b028a06b4b238725001e4a2445280c3228a10241ce87cd227a383c1a78a49078a4e2a075c0eb03020d12075d149228e051470781af0e4a1c9c9448bc1081603ac8a586f51d2e0234acf958108121a7634e913681d7383c2059147028a45240d7872717821c9438a819d2c2a3ecc74b913101d602348909581113e44dc37bc47309024f8489e46f58e521eec0cd8fb3110611fc89e8633078a2ce2205d147028a45240d78727178245141c995d72c923a5c0cf819b252103ae1689147028a452470781af0e4e19fc5e0816502ae34ec1a2831902fa3c9cb1e810b149256bc00780eb07b60f3c1ec8fb3015e200c0ce819b22963a5c496840b03862e22371c67f0e691b660c18e0e8d6700d4a7c4349830a0d22357c05108ba05ec7078039289a4bda352c391071a44dc89e834f281511766a08145028604dc09e914722423ecc7938c112cb60afc15d845d091e098234fc215125d1a76b19913c8d3711ccb2d4689890212ea33ec1fb22f519de2d988372e7119d6280895c8cdf0f54b51466d8566242cab6466b89360652334c11113c9194674682b11ccd188e99f861f8c4e0ad215cc2b90ecd187618e88408c3324a49ae893e89c323a427046178d0220b2304c3210cf908de2cf85792c9e08da2f9c3912c910b7e16f89fa879b19241e644e5a5425b1217fc2ff09c917b6292825f056a5f7c2f68c1489d31a1c94b425f8a4a17cc12f84e916ce48ac6078b3305ae2a4418d85fd180113a631b84390d121964599850d06525f1c548869d0636300486a84e9084a072c85f425f8c7617cc28885d10c6e10e412f8b17050a1434538869d06362f0c41a8a2884bf17cc288937b10661f5c12f86370a1a5f1c34e8b11165223d4596425f850a14449bd88330fae17cc31b84390a1a0ca4be392110d3a163412f8a8b17f60c6c4f4425f94ae097cbc745f38ba214442f9863b0c122f2c58b831d14e2167ca5c85b5178918262f985110a42174417b89f10b764dec419882f0dba1822308c59328fd1826343880f17e22a3c5ff83b5043a14c4bfb45f38a4a17cc60a45fb8b6e14cc1da86870b3e08740e189eb291e207426988dc8be714942f6cb330bd3300418e93430bbf5a5454845d18c5218ac59445cb8b5a36e212bc285063618ac2d78645039623842fe88c9059606fc2a0820104ad170e194863725662eaa2d1c6c70a524ea22c5c3310c8e5b722aec6510c6a10e413043cd86e214cc3438433076a32acabe948f0f3e0f342ae44a78b465bc436182772ef64ba4bd284a68b071c0caa145818e0a5f022bcc59f267d15c62d892bc8ab71004438455582761c222a8d65b031d151613a83468a7f27644fe8a06805716f401540a18142507a23ec8b913be11f229ec4392d7d14ee324872e8a730e34b24400b80162a92287c00b127513ce00589b889d7002c49c43c180160f021f0c00b07c10f9e00583e689c3002cacd44dd801651c2262c00b0b95126e00589b088a3002c43d4445801659fa051c00b014510d6005941687f7002c49043f7801631b21f6c00b243d0fae00588068793002cb1642ed80164b82172c00b24b50b560058450859f002c77d41018016040215cc00b28dd0ade00594248557002c91d42a580160fb2151c00b09350a1e005858a84c3002c31140e3801610e434786351212363c0a580e284bb0d341bb4257886a55a2119c5770afe179a118c6270ff908be313831f19d905d6a668174841f18bc3168b1284132d344028b7483e727240e341c98c4e5d8c41187cf0d0216b415588d4838f18f42d68544827346042018ea0824b183433b40f7863a1b8a07ac63b14bd02d615c80f4816713dc95292eb0be60ec42fd96db09b901de1c08076811724940d4407b870e0d72034c6c7039100ae2cf82a2803718d46fc401583fe0052005c01b00562bbc671801b00562bbc02c805500da015c039800b016a36ec6548da300d204dc21383c5135a22ba024c8b70db500ae00580b506b200ac36c8937021e002c5a1402b809200ac00580b50a7614e45a1807b074602cc671810f006e022ca728c4907b202c437a8bc10f0a1c9c0da80b500ca04dc1ae8ca9069a29e46d140b380f603dcb9f407b8056002c5a181510092006c05a853b0a7204946718cdb305a03dc1d3807b1bee0e3c1e8957903ea083c6658ccf1992013c0878037011604e4618981b270a02cc16f8a6c8273061c5258a66824b002c5a180b506b214ec29c81392a5636ac08780370116049462486fb069a1c2c6d14125801615c430481870d4a)) (q (ReplayFast.packedGroup 6 0xf402a8e67026e016475e83811b9a08d43998e55017e116c5878ec6819b015c74681f7007a0154733813700b23af41c08389019a373411a881b0dca1ccc1ec8bc11caa3b24a90817f1cd5033602b8e8d03ee01bc036807100e64adc02a80591d7a399c09b83c5115d028e73b80a31d3e015c74680551cce0ce475a8f43008902fe1c4838d1d6e116c76340b583a63a02051c05700aa194447c805505a2381a03dc29f11a1018e0ca8463031d0116828804500c6451c0518e0f016a451405f807b09ea0f5450483f1033101ee8a48063228e01ec803817f1e4e02d48a280a31c1e011422e8453226e0f4c52440bf80f6401c0be8f27016a45140518e0f008a11740c2914907aa292205ac04500f6401c05a93b91d2d02d60518e0f00f6401c0319147008a117404680b51f6655cc07c9469229644f420496a4816b01ec80383dd00c6451c1d180a31c1e011422e8d41035e1c9c5e080bf1e4e02d4aea8702816b45240518e0f00c6451c1ec80b4817f028c022845d035e1c9c5e0807b200e018c8a383a31a8204140cc95af1f6655cc8a585a10e05028e02293ff00c6451c0228e97017e0334051914b08061024b669145227a0e8ca1d929f03cd033605f807b200e0604896817b1e4e018c8a3804502e205ac07583a329ca4be406689b681d73c9c0319147008a4514853946902bd02fe0228a0e814701ec803817b1e4e018c8a3957302bd01ee0319147008a1174427807b1d2e024c051914908b644dc05f81af030e1c9c0f88e0e817f028c022912d2ace0eea051c063228e115c427407b909e018c8a3845700f64514022845d229219bc37c407b80c6451c0228d410746028a031c34500c6011405f807b03160f3a03dcf2700f60ad4075815fab5e3eca075c0bf1c1e00e4031804508ba2144b238a49136e03a4803818522920f548a286a52c924bd423982dd1d66448205fc1870302498a03dc0bf00f6401c0c3884e817f01ec80380bf0316213a05fc063008a0f3c0c8407b896a01146a0818502fa3c9cad78fb3285e226c31a84e080c701140318473229611fc7d9965b096a213c8038eb30692102a031c29b096a0114509806300f6401c0c2834480f70114509845d115601ec7d9849f109e0114608818b02fe118c155912d200e4b144ff407b8d3a02fa031d14b008a4524205815f2b52401a022d05100c63a5c03d8fb3008a451c17c9145036e401c0cf80eb229611fc21b8b3907ca17cc89b4437808a451c03d8fb300c63a5c0db9007033e452c23f9051053714e489e41b780c63a5c17c914520a20a6c70781b7178201148a3807b1f6604dc07695b1078a2ce489e88ab27b90be614d81b7178201148a3807b1f660be480392c10dee3cd217cc045228e0e4c828807b1f66018c74b819f229611fcb24429b853611cc0318e97008a451c03d8fb308fe452ca8b823b2262067c8039051026e014c3f481af030e0624392912d04061df417c86a706690a6e828807b1f6604dc455807b1f6641443ff830d0e223c9a0dbd0510e4e01ec21b404580f63ecc0318e970e1606dc8a2898102a2054c793912105360114898429b8e2a1c9403d8fb32c8a41420dbc07b1f66161c828807b1f6604dc0318e97036e452c0cf845b035e1c9c5e087f9258106de14d81b7200d0a6e0a8905100f63ecc09b829b1c1e5a8c1e980b4853701ec7d980631d2e414438580d71e4225bc1cf913d226e1214aee871f061901ee0318e970e1606848a5829b1e4e052434d8981228a1abc8a486d901ae3c844b78387073e44f489b83ff069a0f4420c87ab0f0a01ea36cc0631d2e066c803829b1e4e1a6c82881490e1626048a286af2292383c1ea87732b611a6e14d8f2700c63a5c0cd900720a2451c0a286d9228a1c24707866f2d4645241e9869a8e13451c36c91450726018c74b81a120a20a6c7938053031259242398043030e080a36cc0631d2e06848a5905105363c9c0a480530e16036c0448387072e44f4336c47b2c910a6e82881b120a2018c74b819b0536401a1eec17f0fd102d622d913680c7018c80380b5036f05f41a240b580c6401c1ee8fb3033a452c05a90511e4e06dc3938bc1068a16860c281812292383c0469581125a44dc204870887bb414403190070e9e0d1205fc7ff1e4d02d6031900720a203ac0c18e0f011a02d48a59131033a3ecc8a3814502fe0614793912d01ce19b4c19941521de08ec14f89b5216502d68289147028a018c80380eb035a1c9494480b525f61b6205ad051228e05140d687290f761c9c5e087252512018c80380eb09ea34fc69d91450306383c04680b1015e2f94acf85a1043616fc20483dd227a0e441cb84b908e60e0a031c86100c6055c05f8d412262068c12490ef068e03c405a8edf0aba515a0dbd31b20a1018e828954300c63ecc09b932080c71d7c03190512a864a243928157017e06a40db80f120a23b7c24a887f228d1d7e828954325121c943af4063a0a2550c9448725036e550c031876505524a24392814f20a21c2c17a81ad026e05147d99147098213523b2d2890e4a41443afd31b1e4d10deb228fb2836f590c8904063a1de4144aa192890e4a06b4aa187010e7610dc859870b00c626ac0db81d28eab04dc9f6470bae5a1c2a3a7c17d0fd11cf6028803f07124bd2388c17b200d1c2e890821522991c2643a913c8e0b) (q (ReplayFast.packedGroup 6 0x742a641d5803a57920e9c01d12d9033e00e8446817b00744b340a9803a2582044c01d12b9021e00e80a880e7007495d4071803a09d2037c01d127d01b600e9272806f007401b4069803a022202cc01d019d015e02b8a01159d015e5138f84805352a412a40258b620db2011c5af042d0076012896500460aac4b8801d082225241da87a3130500960ea801d00da01cc2168029004a264c02c8057129101660ab8511004605c40b3884500b21874181405980460cbc0fb883e80af008c01280291326055c28886a70a5a07dc0b2805712320cbc459405780464b444179231123207dc011805724de01641408289096223e202cc30910cd0096bab802480ab0a0c2fd40298d9e00a2012c0230d4e0094a39852c8053007496a863706524acc2174023933200a4364802280a74414158915c8053266400e806d00e600a4afe842c8053260c00e841100da01cc4b2842d1292014c25a86c5091200a2029c05912ca260c4a4837100aa3f8c00e8649082247a423f91ed0e5e0ed4014c971004f148c051402596fe0072011c087003b074c00e80250046009c014805312a1007600e8053817a0b7c14f805300de01649b68137035a1c94944871505720acca1f956c803b02f400e80690a22014c037805512b621242d781f112225d5c0ab807111de389446782d105d6255431593f280e30cb44068fdb20f6088409b96a480d3016402982fb2cda212200ec949017a074c00e805900a60ae4037401d84ae01a402b805300e201cc11a8557003908d6327823503e2215c424884303ba0a7a12bc06904ae320451d82ec80d30164029807100e60964034865b0aae0a6c03791ef23fe1004454429b80e201cc034865b0aae0a6a034c2591166246419582b500aa01c403488f88537015c029801c84b3016403880731476489c30286550c9e155c3a382591352255c818896a84b301c403992270c9e155c32a805900a6015c12c826505360a9c5c5903112250a9e029805704b2489c327863904ca4ef415a82d310da16dc15342d391fe0a7c15982de854f189c6dc8903111e0a2442d85fb054e25da14dc953129e255448888770b5a0c7c6dc41d3817a0b4c17c831524f6195c14d81d311de22a41958910862b256c18a81f711510c56197884903e2244217cc0bd23820b4c17c8f4900b246f41c585c7062a1eac20e431580aa3f6c386873485f302f48e08059237a0e2c029806f00aa3f6c16985c7062a0be48dd845b2386120409d8a6e862b106c3d387a925122f049f495d5203205ec71442f987a20f4c8e281891c510b7e029806f00b2015416f42d3817a0b4a16fd7d11fc50b4e14f805300de016415c824903ee22ca15cd1c1080246f214fc05300de016402b910f0802445212bc1f1107d08d61458694817b08d44e9899903aa02f412b89870d221b4c14f82b9112a149a15cd7cb10a50a7e14f82ab90a60a9e0b39756853f144444a829f105e5f344b2429f8d2217dc36e830111b10a6e0f8884884af08d436882b4846b02f434881d500a6015432d82350da6095c2918525034605944c38591130625c44b289190a6618f4219880111b1095e3488a0c846b075442986c900a601540d1816702ca08d20fbc05700a65c3a05ec1f713261b0c19497c703aa01b4011850d08e2214c05e85772cce06540b382358a4e097c48c41f79fd6264a0f8c1652ead077e68d80a283ab59b442941d3ade21704029807104ee4d32006d42f08d2003425441bf8a6620020dbc1e7286219ca0b5c21f0799057e51e831f1601041e255860b2c66089a075c32909fd038e15d84ac819b0ae424c93928147283405189ff10a2213419497df25020ad436786c3143a288c4e58a190b5e18ec31489ed11c20c6c0e585fd04ae09ac0df82df0a8102feb4a9476816b433c15a40a393da272c06689f90506028c0b88323016a5f7c510862f0642167c0718a1d01d602fc363850926b64d5448440bf93da18bc05181711446191c2d780be81d728543428a130b4636dc29584330c9a288cbe68d7126c1038e4f697df144218bc0518171142a1a140b6815710a61b449618a1901c633b4504850b01d6284c21988f10f86140c50740eb8cb61a3c2ae81df1041038e28880e31b6d02d64e580cd13f227b415a80b50be22864510832109c502d606689f913da03ac05a8a1881d7287406689f913da0ad416b8a21064217f450c40cd93da028c0b6817110a60a2c191934b129627842bb822908e213ac510862f0642167c06696f1143a594450c40cd856a2884511863b0b7a02feb6694b8814727b40518a21064e11c450c857713960c5414589f9016b5f7ca3d82b4814727b44e583210b3e18bc0518a150d0a0c8c96592e328ca27e44f08283016a0ad450c81d50a62072c7ff80bf09ea134c066875b0fe20a9c32681051136284a066c531043622d450740bf83960a0c190862f10a24e7c31288e72186208c169850b0eb22824153835b09dd02d64e592cb13f251944f68a1514320b5c14183210d0a14c40e588e70c1207543ab8fff09a61e72051c8530ce901be03780a31d5501be0378e7680f7437c083406f804e01c405a80551cce04dc02c8ebd00ae3a340378071007a07dc0668eb701d602fc72a807b0e1e2e5c47e8ec4817f016475e80551cce05ec05f845b1cd61a2476340eb819a3adc02b8e8d03ee) (ReplayFast.packedGroup 6 0x1c6088c7919a200ec00c8d65002a349c1e685350a6635a41c980b71ac601241bb8d4308e652b205bc0190199001e00a8d27003235941e68007033606746688c571ab635c412293211815001e00a8d27079a32d40038d710342334462b8d5b2642263a003c0b71ac6006400380cd9ad233446b28393079a06cc39487bb266a12e205bc0191aca001c6b48393079a14d4b0d4007816e32d4003804e816f00646b280151a4e002429a957301f20f2c0cd8d7129ae356c2398c571ac60914ae98799008d001e01d8cd1073e053400c8d65079a02dc0038093011e315c61d8f2103ea4bd41c588751ac502de0748cd1007600241e685370a6a06bc39286d500a2012e0e78d628033334400c8d690012309c02584590199012e00c8d690096013e22d8c788097012c6b180191ad20f340d787270cfe1c943c9814d001214d429996472aea039465a812d2ae6066c2398d7118ae10241bc404b803235a424b88ac80930804028838d00924bcc239870f02620394b1e40498a6a14cc1c68048803335d466880151a4e002402580191a1a497c6b1804f016e07f492c8cf0809f00f402786b319e102de0288009079a14d429992f30db61cac3c9837708e6135498d8c78809f00e49268c3a803307e400c404b871a497c6b14019879a14dc2998d5b04820f740f0401599a20054004801909aa31e41e6804b078a0fa45248c3a809700540708d790bca268200cc015009e350c00c804b1ad100660a68018809f08440f2404b802a012c239804f016e0f3425c40b798f214dc298922d280a33c2027c3cd17cd012e0a48019810e35d200ac019002a11cc6b28d69072635a466883cd2895005600a8c570096002426a8c79007633446b280191ad20e4c1f38d43079a29dc1e684230dd1005600484d518f233446b280191ad20e4c1f38d43009e04c400a8072809f00ec004803121a2343402781fb016d01ce9f08d628033359400483cd0a6e14d40a6839f1aea084c16d807318ae03740258c3b007202340a5812d09aa039400c8c78829714d42398495092e35c46b192fb0f32574a00acd69034219b46b84009879a005468682e10296356c0048d5f03c607d40fc8d751a4e01cc06c80dd19a2315c61d82c184922f920f2c39d01c201d20f1c2a90a6e14cc00a8d0d03c61cdc39281e518f24c6c66841e58012357c17082bf0576309c16a400985c2356c0a580151a1a00246b482a90a6e14d4299853107220f5463c80f1058207e46ba8d2706be1e3c3c3873f0f2607941248c5705b60e6c6b1837708f611cc6b881a102550f560048d690722356c00a8d0d05520f3429b8533079e1e3c3c1873f0e26078c0f281f9047609246938c5701b22c841ea42e19a860aa429b8533002a34340fd81e30e6e1c94170440b879a06d2160c2a90a6e14cc00a8d0d03c61ce43c480091ad214d4298874c802b00246b485310a6a0b041618c27002a0b546af839106be0fc63c483e58e4e0b861e681ad19a1005615e8d43055231e400a876b1aea06ec1708cf0802b31e46a185310cfe1cc400a8420879f14d4298835e85c708141104009879e31e41548c270a6e14cc668800908b2112c21a8d430846463c14e8cf105c6078c68681bb1ae90b8e39b9766801333441e78c79055214dc29985311abe002415e840b1a1a0fc40f187390cfe1e24b1e886901ca51a46b14009879e31e46a184230012181430682c7055207447778cf08013357c00484230552309c29b853307ca05341e685310e721cdc3c4876910d20b8c6b1865b092e173c6ba442383f607fc686842183a233c2004ccd1079a14d4298800900ce0d7c20dc7892b290026247843d19a20f3c63c803b079a14d4298841b06be1e243c187132c7a0024372441b871e0e246b295b71ac5102e66883cf18f20aa429b8533057a356c68683f103c61ce439d867f0e0255d4b1e8cb5001e066cab68c5687e307e469383e7867e35e21f2c1e31a1a0b04161826087ab503465a43cf879e0f9466843cf879e350c61381fb07aa34321f2c2a9079a309c29b853307aa34340f183dd8e6e5c5a1eac2c105860fda1e7cc270df50f366138cd1027a05140a1813718f235a46a18c9b0df6334409b8c9b027a31e407881451ad2019429a85330a621354a6b847308b6358c3ca8d5e878710e425684b3097e0dfa1dfc6c7278500161ff800482eb05cc0ba43bb8d0a0ed42b84019803254921dccac912690db6115816d06250c9628680a3064a33f490840b587721b0c5c880b516fa1a441dc83c5219e1b24b6f82b516ee2e341be862706da5ee205ac0b50c4e028c5bb8d1b25fa2e0a080d6f50202064a1dcd0cf078a0ee435f85230776129c6c684250a9e47fa1dcc3bf07720ca4b2943b9877211cc28385290d7d0efe0ef83bb97060ad45c88b770c4e4bf41dcd30116f90db62c987d728fd0d6e364931486931814af3428787860a1a193c167102508de18f821d046d0c5618c95e0861318ac31d87d086070e4c8f142f984fa07c2176c14d04410b7e10f80f6803b007430c42d3803a19d215cc01d0a8905d600e81748157007405542ab803a13f2153c01d12790a7e00e975c853700742104283803a108a101c01d040509d600e83e684b300741df4257803a147a053c01d014d095600e83b8846b00744a04221803a243210bc01d10f107de00e8d2a83e3))))) (q (q (q (ReplayFast.packedGroup 6 0x115c8ca873d10b2467a009c0130685003e393867f0e4a4a24002805f20e6591caba800f202a030c0304013a0e6001400981af0e4e19fc39292891afa0af415d910523160fdc79f96472aea003c80a956d00c355947554013a0e635f40a1813d22ba3cfc15d83f6800b01848d69073028a11cc00291950722512a002c0052c66467a002d07300c246b40a2847300be0e3425c87b70f721e4c5e0810906e646540098005234a021c1e283e90162388a043c47300c246b41c6805f20e6051425c87b70f260dcc1a5810900cb4654a4491b8800b11cc02f8061235a0e34839814500a246dc25c87b70f2604248ca87bd0f2e0da493c8d7d000a10740fa85c723721574910406188e6017c8398497233e01848d28065027a3cfc22b845b236656b48ca406580c246940328497233e11cc04380a300be41cc0cd81af202a1c9439387930cfe56acaba919508b63cfa043c05f20e63aac4388da480c3018424b919f08e6017c839813d1e7e116c8ca81090f265d9a030c497233e11cc051814d00be41cc03081af23661c94229879302124652032c497233e12640a6847300a235f4032838b071246948ca845b08a60adc22c91b301f601843b388c7051a033c080406180be41cc02891b7035e1c9494487cb0a36134480a819b23163aac06282452372021c896405f80be3cfc839807b00c2028c02891b701f2066c0b38eab0d9a100cac692b9234a159409640618146047c239907300c246b404780732349023e8dc808706890186093805f1e7e41cc0308eab033601ea02fc051236e03c4051805f08ae46cc0478127092e01848cf8eab07fe066c8d2918b12fa4054431858509a20aac5ac8b83065a2fca047c0510086023a049c4350685017e051805100be049cac6808fa86a1b3202fd073235a01448db84d508e6017cb24919f072258cc8ca4073828a0e4ca25406180a246dc20481cf233d014603090731afa01448cf8343179240548c5808f00e63aac049813d07da3cfa049d8230492441415e81ce811f41cc0308343179240548c591ad028a06bc3929289011e3aac0499823131e55b411d912d220a084415e94b11dbd023e0d093ff0aa101ce1cc81a1283a5562028c0512ae640540398f3f01d2591c8394073aae640540a68d7d1b26462c75583ed012641cc8ae81431e9e60cc8ee8401049244b48d282e3220901460309073235a051402881492cb6504c0d0918b202a06bc755872530464a24122956b225a469404391b880a346b41c6907300a2018479f8073179201ee586901480e73cfc03991ac809745740ff804a80e741cc01d814525ea45748398145036a1bd44db404b80964322030d07308e612548d684a30a72467a02fc38d0cd9013e0c191b2809745740fd8049a20a06ec8dc4019a7c2467a00ac38d0722467c1a79194801b0d341c4835c801310e40064007800e326c0258c7901ce00246b480b705421c5c0038c9b00961b8c63c4009809600640048c57009e00546af96070b09002629a8537000e326c0258c7901ce0124026804f1876023436b87170dfe1b5402f8d6300320f3403087ff2a625f041b582a9047621bc0ed8d0d290633c400481ff1a4e02ac6a14061800e326c0258c7901ce0124026804f18760234063405f809e30ec0038c9b009631e40738049002a357c02685370a6a0d3cacb847300be315c0468d8880bf00546af834f009e30ec00c959708e6036cb2083c5000e326c1e686332c8a3342027c0151abe1f3400c404b802a357c22d8d69016e00546af800719360f340258d6324be35d2025c38d094201ea024c0151abe001c64d803b00be018463c845b1ad201240014019802a357c0258d69003200ec02740199aca334400a8d5f000e326c1e68535003235c40398c7901ce06bc39287930e2a1564066950280e700546af804b08b635a200cc019011e067c0514019811e315c08c8c79000e326c0738cd118ae359400a8d5f079a06bc39287930e2a540c23980730716006208cccd11aca0f340bd817f187635b437995d6811f35940038c9b196a03b40478c5701260462047ccd1000e326c65a80151abe046c0478c3b2b4e127423980731aca33441e682a9002a357c0258d69073e001c64d804d18a207d40048f211a4e545c0a98253025d046e0038c9b01da013429b85350dae0f92025c04b19a1046600a8d5f000e326c02683cd0a6e14d436b80c70e2e100408c80cda66a358a063c5370a6a4a3a05bc0151abe001c0248c9a809735941c980151abe001c0258c9a80f714d4299848106ed012eb24804988e612040394015802a33440038c9b009256bc63c40499aea0fc429a853106be019c1c783891aca358c66883a7079a012c62b80db07ba0122025c151010e349c1d380071936012c0fb8df71a86031c686404b8a6e14cc06f8c3b00963434121858103c1012e06f8c3b000e326c1e695b903ce00d42399635301a0aa411d888b023501260038c9b0a6e14cc0a881f71bee350c6098d0c803314d4299840106e900261008d432b7635d2003c0071abe002400acd69072233441e6841b079d00260a68009002a135463c812d01ca001c6af804b079a14c403d401599a2001c6af853308e6125c6b1838904ba1e4c392840a800f0f346688da5000e00646b280090a6a1e2c00a9393110a11cc24b8d712ba6358a00ac78b0012) (ReplayFast.packedGroup 6 0x2aa44bd80390ede3db201cc0f700762aa401c8ddb07de4b544c68543063203ea07bc03d007203dc701948d1c8903de4698187031203da07dc8d301ef0014ab3898d064221f2078c43907f503a63bb84d9060d039e2e3856481c7188407140dfad8a52dc56440dba2463eb415990e6819f05940ca40cd82fe080a04dc5a5073e0e9c3bc40938352028a039c4570146033419e86c9018e033c96e827d04ee09ec0a8896f044201bc1c3839f074e028c066833d067e175436485db018e48b403980930a3a0714172817b04dd024e049868d02ce19aa049d74901be024c04d81608127243c54289ef01b6024c07396b12129039e6a991730936271206fcabd1b86265448789ef01b7455cb58906c80e701cc0d140cf82a213544dd806580ca068a066c15104f6088403783a70aea028c066844d09e10336067815100de0e9c051800f018e03343b085272405033e13e815104f60884037839f074e15d40679749014609dc0078161018e026c066d6f10199026e3b085271b8606a40ab809b02ca19941be89f117460c145d040cfacf60752066c4d5034605f45648342818f130c25f806e818b003c3688346810f167c07b4061acb64f340c74059875a14ea025ca9b23b20e248f440338da2003c6cc401da78a2e2c3e987ad1c09003e961827d04ee1b44bef801d001e018402c8033078a021c297834301a606340c58505009636dc83b8eb11e8a1db471340878066169402c80610da2003c13b8279010e061428280c50cf6174c29382cf0351031613b8033010e01640c2850500c209f400e85270ad900ce368827d04f6003c01982f900f619ea061c12925e902e62b4867d21f1012e1a18323009628ac29f80b913ae2ba44fa40b98eea2472019c08501720184368827d003a09ec007827704f201ec00d867b024a05541b38351005e00cc01a800b045a599409840b98da209f413d800f00f619ec08882f8816f1a1c64f408198e60202057c38d0605024e35380b8811f1e4414b405b8692016a040d5170101023634784c4810f003c368834280b309f413d805900f71324265806880e75ea4032c1670a4d0166368827d001e19ec0f895f902221fd2007c6d104fa01642a5800f046615d4179833900ca533418783130c1a185431080ff050623cc033c16d006d019636883392fbe27c4002400f84fa01642a582f30672018400e86d104f209ec13b97df044217742eb839d04060b3c03282030c6a1664279895902fe068c2978251001d01962cc89590c2a05fc18840618da209f403080590a961422030c6d11211007617586d10ca6007202fc0610d22017c190831d1499018652a8b4906362c0202fc15f15f9014ea6695ef15a901468bc82ad222d013e73d91c6809b1a84396404b855222ec29f404994d2012478982b11db1012615782ad1da5010e14c8d2e807f1b1ca1b4019afd61b4a009c38b0ab500160028fd500063cfc07381352a9241ca001d073000611cc00991a50032465422d80732359006600991a5000641cc00780051faa04dc02491ad08ae12448d9919f002b0f441a680188027000c2399073001e010c0028fd5026e013406f8015232a00fc0248013235a054425f806903ea1b6c38a817b151900563e6804280270e441c491ad0922467a001c003235a115c8d9845b232a05448398043000a3f5409b81af02f61c9c39590150f121e5c00981f500ce00548cf885d234a037c1d18068802b019c0fa80051faa04dc1cc896f1e42037406f8eab008a4694c1183d104d2107a009d073000a3f5409b81af0e4a1c54021817b202a1d5400191ad08b6465439e8013233d000e0218049232a012c00183930f9a4692001c0051faa0054001404ba37201248ca804b029e07d42308043046a037402281fd219205ec3bf8f00809341cc02180051faa04dc1c88051225a0374029804922ba053c8dc869f042e467c8d28481069a12ecaff804f202901260ff81fb009101460288053800a3f548398137009a55146d2405183fa07e4024c0492191010e021817f008611848ca8e2300a20f4c8d28457235a0e440028fd5202a12ec23984812c46467a028c0431c4600147ea9073026e05fcb519014808741cc711800f0a2200147ea8137236601448d68195035e028c393819f17823aacaeb804280a3388c8d9845b232a0f64839800f000a3f5409b8195035e028c393819f178257547554043800a3f5483981371af6001c7559285011a06bc392872725122f0406195d5015e0eb42df83db04361bbc9878555081900661c7841b06b900562408018801f003c22d919508ae559c22691b720e600147ea801508e612142438483233e46cc0028fd5026e06bc39287270e2a2f04021817b1c465604009943e80871c9c3e487250e4246cc8db8007202a13b42688f5d16462fc40ae83d71001005683980051faa569c00a817b202900568d980051faa41cc09b8e232c8a0f643194013855200147ea91b9249e56ec029400f800a20ac8d69073000a3f5409b88ab061a40540bf817b2366388cb2286332c920f141ec801500c900166be8051000a003c009804309aa080c231844f0125004e79f9073001e46b40a2805f00263aac0d686fd2c8d004e8398f3f161a40540cd80a2801f0014839800f09aa0f2c03d8f3e801f41cc00982c3057e44148ae81fb028606c40078f3f08b6)) (q (ReplayFast.packedGroup 6 0x31c234942f001212a41b1836506fd022e04580a301d7066c00d408b867a0ce448f82b5014606ac191817d030a017453a82c50022238a038d33b2f15006e049818101d60cf419c8319064606140b1816702fa082c00d8761012604c4351811d08520c5c038401b8646024c0be81670302061410580eb067a0ce413b827302b626ec1e58085030e022c0e881bd04c61d8423792070f421dbc00d418793760214a6c408b830e02cc3b08dff011502ce114916b165a2ccc59180b31621061e11d83c50ec2061a0adc277064605f40b1816703020614105833d0672047415c807109924ed2098c09302ce04c408e8317061a022c1e289d11bfd04c66a48f45131626dc83b40eb812603e419e897d0d7e56340e98130811703ac6eb87d90ee65752038c11d03360674038911b244a44ac1cf851d05f6056a038c2c708d20744045807106360c32045cd9506c207a40454317ab1a003c13b827d00de0c5c16384690ec211e49034317873e147491287610cca0c5a105c19d041612fc23483650011082e19e8339033a25f408f806f00e2066c0ce830d03a606ac6ca8e9304160d4c6a491c71d6a38a48e2921729b24702105d1e104160c6e3b087ea858f50bc96d82c68417082c2148553099a50ba0e9d6c92f3e563474989ba836b2e2c0e9831b03690d361a681c286bb145c9bd4351863e1dea182c21d06090d3e2c88699114d0d3653384f715010d26bb7829a865f14a4afe852c86530af4402805e864b0ad415482d71a924592053c2b5014e0b8407d8b4715d22d9a12ec1112d3100ae12e8997110222c448b802b132e22c41978916862f2b045d18bb11622270c5b9430d84522a9c5828b3315d2290a021cd49008628e2183c2c300090c1619685a725250c0e093865906a6103c25942ad8b8e0ab217fc175005e53340b981652cca033c0c983130c1a5a140e2845b05350b9e0b29703019d0b265978321063609e215fc2f92bb10a56144828b863e17ea0b5c5b901fb0c74317828502d50356128800480435c3401040af93ce02bc8f9402189ca0c8ca6680d501fa0cfc010820503d90356145966501a903f64a5822b2df605a419194cd006e162494a920905165994345829506820ba415f845101fa576c22f8356857f533414582f905910a5619194cd05160be416483bf129608acb7d81690646533401b8589252a482414596652dfa55cc17f82e705d24fe4a2b80fd2bb60d5c910825500820afc1fc8425052a47c4846911127d620f40a280af25e90bfe191834085f3185417242f389aa0f2c235426d89aa11ac136911a85df494c02640d581aa4d1c18b42e5acca028a112c62f0c5a2c1a035c3b109ee1a5c03541a58baa0b3a0aec16702b900ee01d831282bf2fb43a88bdc81ab089406a41538d1e05940af81a480d30e9c0a98068807b1a3422885210a1d004e7508fc5230645fc0099180803300f400c42e3807a2bca02fc03d00bd094601e825085c300f424942cb807a5bba161c03d13e100b601e802c857f00f421f42bd807a2af215bc03d05dd0ac601e899a855b00f436942a1807a2ffa14ec03d18390a6601e8b6a852f00f45a4428f807a2bda146c03d15b10a0e01e8b7a84f300f45ce426b807a3032134c03d17e1097601e899084b300f45854253807a2e1a121c03d167d08b601e8b64845300f45984221807a301a10bc03d1829084e01e8b70842300f45c84201807a2f820ffc03d140907f601e8bae83f300f45e541f7807a2baa0f8c03d1845079601e8c1883c700f454f41e1807a30820edc03d1601075601e8b4483a700f459d41c3807a2a3a0ddc03d14c506d601e8a94836700f454c41ad807a16a20ccc03d1731004e240801328da1c6a0cbc3b5273e209440e85ff0c2d061e721830b1d9505ee0e58631133905be2b582fe820304045b9416183ba2e2a0afc14d09b9057628083eb051e0a3412c41518c861ae20a5c1672b4103a634385330c86230c220932f01d104f60938d8e826f05bc0e94135865a58c491986ac8253072c3c887590fc5046e0a1814522e103fe28b80fe823311a4a738198821319641e44101816a2aea043c21d010d00a62c8802881ef05f4a1740cd82a619c42e7408f82fa033201ec325011e00f49158b8c807b023c08486371fd60ca4be384710b864acc2c68bfb165a2a2c18d80a3007a2fb41d897590231023e28683290212528cb9185af0c6e03dc1548feb0c761a0c094808f174e2a1c594821d063618ac1428007014600f45f483b11346523ca86883309ae137a047d7230c7618a404788d714862c44469821d0202046c3c88d090ff6205c365978f2f0e197c13584170dcd046e2d7863b0d065e24a6588170fae1d8c1e3978e820310ec21c8b2318522c72047c63b0d06040453381350f221f3c08d808e826b1fec47a8a70825316bc2e38b051712296c31581cb1b1a150207bc1090d4e5f7c7f58325065228e407b850d11f60404a3d8b46823710c4bc44119843a0a14298862b0c761a0c0e1948f0fde135c9564109a532324c194850d172630045488b3302030874142831b278a040416587dd02ae04143a28197015a08e2080c285278a087418d971e81ff232c419930281f72a4407bc2b514a6201452d40eb9d36394414e8e7c814f2aec38c8aec807b059c075403b8b1208ac11480a6807300ec01e80f71e1a) (q (ReplayFast.packedGroup 6 0x57ac88781eb2e75020e1208249008a08f475e407d8b320e0a03dc07900ee193c35d85ab258601ec8e28649240a50c48f58371178e01f42a38241255618bc58b407b80f201dc32792c30a164ebc31a81b700f62f1c00f97e300fa38141758b4e80fb1f8436e8301162d01ee2128371102a47943f086dd0d2618bcb75407980f2193c91386bb0ade15f40fb8ae5158e20543f087d50dba4ea428883710fce4c3c3a58ac10b56164494e87fb0b921044571937d0c5a59e4af640798c9e489c9618ae680ef4ea429280a280e3142cb5b405783364d1a024c6d1001e0d1201ec3c1192d00e60b28323062608ac2c482572cca188430a860d057e287c01881a9034600e4251811f06ae142c2308361031e589c0378bee8073149c01e84d50a0a0d04b42818e806324140684023877a1a4a005c29d03c6072c0ea400980920c8c01c802304ee003c00580090a22099418c82b50c760c341fa81f715c600c45194049864600e40118009063214440078277157616f402b868300921484026827903760a0c129937b076a20ccbf78198809b01342cf8a5a80af2704501970703fd012613b8abb0b7a144400788cd0d5220cc999804904ee2aec2de8511001e2334354882f0dba0894407404984ee2aec13281bb04b2086c4bc81988047002c02482170016028c024802300120ad402b8be30bda01c202bc009001611cc29380a30092015c13283190c4e428441287d7179a5f2c9728bb080e30c8c5c940578016303a024c023009209ac18c80090a220ad431d862715165d64a5d40498012008c2888265063201242d78591009b578415a40498386165436587f72426137c15a402381460024288833d0672099401c80490b5e0c8c02680230982049436f81230d961fdc90986a90c8e2d745298297216a076a011c0090016028c01c8049009a144413285272f965c8c15b82cb0045013618c804d0f824282026c59104ca4aa436540498072002428880490366090c0f09303175a0792024c0390012144418c8b2d0c5e300c32185b5077a52e2020c1351a66291a01cc00b06462a445998b93042e099460080318c5a072c11b400b8016028a015c1611575002e19e96c900160afc19c835b2de2494c13d95d9001e00242918511056a0044015818503160634285803100ae07bc02481b10e4e19fc08587352aea0b5c7ba40318a22148c00882b5056218e42e08319034200c40f3814d2c4a0bb42e780e50bce163401c82d7154e2c1458b8b2b007e093201cce2b00f206c4b2387251dca39347958ca71e5900c615a92530b82013c9f080392c3e00c201fcaa706562c1201cc041027e17742ec81d7015e47243918ecd1c8a045c97a82c105b243da018c5e7073a6002015c00b001e576430986052de20cf4b64826d0012144419e96c90a460ce4005835b2de20afc177801196be2d641168aff16aa2d3c558816b168d002e19c800b219e365490e803e80170c8c19e96c90012148c18c8011056a1904005801f171a4e54038400b867a00e400882a900160e04b648339005601dc7498d9524a602a41c1804d213a02bc26a812d018600c449380b880ef0cf4b64802b00220ad401c82a900160e0419c922704e6013c9f092212516427403d8077018613543f9407b85b245ea015c0e1285253641ce827f009e489a008c33d0012148cb6485110672099418c80110e924ef4b62811d022636542d580a90d4e0ad484e91c903621c943be83370666087c0158c03178e2f741358bed01fa2cb2015cdb90386080413481f9044216544804011856a2d7c5b085cb0459002e0048523067a5b243538339034201743a4800b0476489c2e280cb219e013400887a1005501c66018bc704d62a2c5f686270bf5004602e804d0022007c5b04011aa960044027c6130c0a351c4ac402ba13a472419b801b8efa5d9a008c68b06c20d940d6828680170cf419c800903425b2402e80d92a2e3a4c6ca955504fe0b6ca6c824f03ea00fc26689d5015e3914616909c80130cf4004897d2f3e1afcac680a32f52074c74980d92f4d0026051833d0072013c13e801100de48b413b832300560e1c0288009067203ac00d954b01a22264bc580a50ec2002c8bc909b15565ac2027c01100120cf419c80a3009e006c06c805d00e200e403d83870ec245e484d9117028607ec382407b85b61d84903404f81460c8c19e83390356069c02e8157058a01345a3822d15fe021c5294011814600440a6805100fa020c004833d06720c8c0d581a700ba055c0b382c50ec201ec15a8a3901f60b84027862b14ca0d445a3405184ee5ea4051401180120cf419c80f5002209dc191830d00a2352412e80a280a3014412e88c1238d014619280a68023002419e8051238e23043b080112f150146051833d01ea00e415a813300120ce4191801104ba024cbc58a3900ba1d84028920122f2426c47b8b55096e0b7497a40f5867a0ce406294df0cf5023e1088217065a08b2008c009067203ac04781548013028c1918009067228fc19e82650632242415a82e11472299404588e30b960042045ca3901f60ad413b8d49014e48b447d82d72ea100461708627171603d46048d590ac50026004809301b20cf419c83190982004415a80c7097e130c1358c0f05723c2c313863b15ce2a2c05185bd0b3e221c35893768013022c0be81850872) (ReplayFast.packedGroup 6 0x4400980c704ee09f401f8c112596010c0ca95230126128c1d4927f2b4214b2021c5012d9a034c29680a4807f10e40c781930a161404b42849b013e183c2968395095100be0018011018e10e413d827d00de00fc03a8149068628bc2ea818f0326142cb42802f06ce027a01fc06f04f609f401f833f00da00dc001818f0326142cb42809d000a0c4c128403f8cd2004201bc0030022031c13b8037007e01bca8b80430222415a021c27b04fa01b40c7403f800600dcaa58313007e0cfc183403f800600dc008803f2a960c4c13b8013001e09ec40c808a807f00dc0088277001e049c5648343145e175401d868f059d00ee0078ac90022004c04540378006004400980c7001e068c0d4811f024e128c0378ac90686531c2f083a906c205d4045400384ee09f4b6a80110026010c19f800300760c1a001c27d04f6003c13b8011018e004c0018043067e013401b810700a203e4b0e807526ae0e6c0718233061e0c1a01bc17f0a0200fc18394cd02d205b401b837b00ea2a82028d74b06a60bd2026c5e30bba175c1cb980100da142cbe78b8e80870044021804ba92e028a021c011002609dc007803f0146004400980c7001e059451f808a807f0ad4288852d0076097c1618b9304222ae4026400384f6004421c80c70026000ca638043007600fa021c4ab095203e4b0e403f8022004c00194c70bca175c2ee85e3018e003c13d827d01aa10e429090d910961814564980100da4f62009c6c92bf9000e001801280770b4c0b2852c800709f413d800f0022031c00185e1067e03cc21c811100de0ea423283610076022ca6680668077212c09b8108800710e41a1806d1592212cb7e82c30005004e01d8011018e10e400990d914c214b42738011018e48b42348277001e09ec13e8171129a0d9403780750242010a009c03b0022031c13b8659094a50bc273852d02ca0b0c6a4801280770044063843904ee003c13d9279095612a407c86592c3a00ec0eb82e5008500ee13b800f182205fc173808a802309dc007827b04fa004425a803f01460184032804b2256446c1cf922d007601440b3956500e61d8402a894d00f60cfc0294055aae61d841e584b5089211546e0843500a70b0c02a830c80a3004400780a304f600fc02881930a0201c41374051802209dc22b806900e500ee0b281730075012e00880650146003c13d804b00fa014c01c82fe8097004413d800f007e012c154835500a2115c00782a904ee48b40214051814609dcbd4800f04f6004402582a906aa0d0c2ea8a2f014600fc13b85270d1a5dfc16780728097004413b804b08ae01cc0288af100d3545c0ca404b80220194051827704fa012c034833f017a01ec4a6807102c60342034c069009609dc1a18a2f0c360692034c01104f6003c01f8277014d019605594c680c309ec13e80690bc20d0a025c01104f6003c01f80a300ca06aa01fc6c92de20f8a008c277001e09ec13e8265010613d4285850100961b2493d979f057e5bc404383430c0a184c28882d100da01d423693e12c4e063c0ab8af1084e0ad4161801100f2004c715803f00ee0cac73781970421012e041800f009601bc03080a3010a00e2030c0610145029616180931ae609d204dc2c3230d0186025806f01061404030808585d20972030c52704ee0b0c6a48761230d012e041850b010a026c03080a9014a478402540a581060214052850b0136018419f922d0a024bbc057852704ee06a40bf876105861bc418640af815e09f413b80d0815f020c28580850136018405285d50bb61784280827702c6149c0d487611b820b3a054c5010a16060c9fa826e80c304ac13880608137026c02840a581061404052852700a1029605480a5001e0d0c564808504fa020c2b0850b015e08d42e985d908da181c24d818f00c2059418340af86860aec11993ad060d02a604185010bc61d842939206814b003c1a18ac9010605fc23183430ac2140405289070869029604d81a70145026e04185010a4d020e041811100de080c043c6c90b82037c1a14083a85e5764101407d801e09ec13e833f06aa01a40558233278d01ee285809a80f3040451981f715b608bc560407797062d641258bea805b0b24016405593ee55cc378404b89aa063a022c2f7065100b60168b2e803f4b0c03b801f17ba193c00f8077244e012c0228d990146577c013834505a20c64191805504ce294453e87db14b101561468ad7158a2b4c5518aaf14622aec325862f00a9012e00f8077001200141008b1d064229ea013c34300120d1a00fc0272586300c03b801f0c9e1aec03c857d0ade028caef804b0f8a1f5c4328a8880972f145f597b709ea0b8c31a97e30ce64d541b283a507e5009e03c92c3004e09ac0fc8815253a1fec43281c2804f01dc3278027286201f2013c68100f2020c013804b177a10cc58b862f187e4ed45a7404b8c9e01ec27a80832752144404386350ce6192403c92270d16196c1b88815237a47a43f387b5014a10c4310848b0276012c7ac94090552077448a910e809747a416a804b097a1eec39481af2115029610a863507c2119c3fa81790742053c8878241049201147088ebc804f009c9d440878c9e5f8a041c07b09ea01e403b864f0d7615f49d48511244e4b0c25a801f178e0dc43d991bd23de10cc33380cd074e2fb449480830a46)))) (q (q (ReplayFast.packedGroup 6 0x294c1988a90808b287c051403190220e9403c402d8cee131a015cb7316ee2df402c8b8a804f2fe45ec8815178500660cf807108ae118c088844f021e1184280850b09ea241400c802705a22b2452782f5053e580c49a81f5041a0d1401585730af61a2c156806880570d140a081a100764fd40188527145a0a8c127806d005a017c15e80450056029c5b98b8b15762024355819880db352c8c48a2b137e60244ed403b8d6a00ec1304027804e0d0400182ad0d161adc03682ce8033068400c834104ca000c02e82c3025e0ad40648db9045900664828ac9149e0a7cb018935068a173400c868b0d6a1adc13097c504b5018650f806081570594051402b900a00aa054c5ad0051029e313862b04b1029657f8b5516be0a148124055847e5f02010c5c7004100d62e38054805f171c01a4011802200ba01cc039005d0126024802e8027004c0174003800600ba050c5c70231027e062802e806700cc017409da58600ba04dc5c7300d024e55b802e811b171c331408b8b8e0bc202dc5c700b5021e4b4802e810b171c1654083aee600ba02ec5c700b901febd5802e80fb5bc4017407b8b8e539a03cc5c70aad01de368802e80eb170401740738b8e09fa037c6c9005d01b62e381ac80d317ac01740678bde00ba031c2bf0041015e030805706460122030c16500ae1a3cb3283232df60044148860d0c2a0a4c1b683130326033c2bb857f007a02ec1a482ab01a223b43a9815280af0c8c169816506260864010802f15da07dc56d8ae50b2203fc56340558afa15bc93496330eba50ecb3d40218146015c01040538b1e0542028c60102dd01362da823080834bbc051402f80a6028c0308525005e09ac24682b50c4e018cb61804d008229cc5a98b792f3a2b32020c26b056a189cb61804100a228d45598af51576307c14a405180c609ac5b08055267e207492189a7171901361358051009901960bf818b006d0186030806900ca303c1358b2d00ce488c545406780ce0102034c061056a028c977804104d6018c6078b2d171a51dc31d8067903a484cbf28bc680cb0ad431d8c2516dd01860298061181e130431a822709ea018c020826b0bea2f1a030c0530146303c260806108722cb402084cf04d62e346998b612c66212a030c061143e2b9a030c063165a303c135862f25de16f45b0864706624ddc1908a8a80a7014c051402185f2007c345802102ca287cb32832306261834310822b0062068c046850f146d014e02084cf04d62f742198053175613dc0308c0f0a2a49143708827262e18bc059406184d601040298bab09ee2f7421984cf02be4914370882704d6010427b9317003e187a029cbdd17f6014c0308b8d00ca2cb4b4a8a8a80cb018c1359477165901865fd8041086609ac340802116c22a2c59688f12d39014e5ee8041181e14540298a8b02ca2fec285826b143e59949778bdf15ce18341408b2d16c20cc49df832113d1014e607864504d62fec29880410866018c5c6880116590106051805317da010415a8061055209ac68d850102ce5e2c60788e3054e2f1c28885bb0629014e5f682d300a609ac2ce8a0b00822fb415a80610552082468d8bb480a7014c5f69339241e09ac2cb8041056a01840bb8523172a201455f405384d6165c512404180820b4c02940418146014c0b38055003e5e2c2888b8d181e0184020826a80ab0144135405380a601541354053803e2fd40298a17170a287c56f806104d62c943178a830b3e162a029c06517aa014c00f8bf5164a2efc3768a8280a70bdc03082a9039a0cac029406580962fb2030c06117d9018e135859717f501860518b6102ba0ad403096fd17190186030826b1a365f2c59693af181e0c7433c40618a2250d202bc525005f0c8c0b2802e80ab2c941908a82803f1b1c00f405395be433c5fa405193ba0c7418f8a46809b5b0c29296c9024e5af40d396d7014201fc01a833b0205010e2608548806b028c02180070caa1b042e285ab0afa25f401b891b24a20ac49d58439006a09941a082d1009a014c0008051095a026c02b813880a72b9c1358a8b17da086c2cf861f0af20ed43e340518872195436085c512fa000429e84ad28ae58cc02b803f14360ff46da404d8caa1b042e291812342013475196d5108e468a026c2b50812091457381f715ca187c0f94035a756010c32a86c10b8a25f401a96bd009a0cfc6ca92530f4201448c08ea31a0243fc1248ab080a33aa420191b4809b44947479128806b195436085c508e600dc02b96d52f523eb41e1807f208e3c7401a81ed01b5010e32a86c10b8a00dc0ab80a303f22b1c538891b0b3e2ddc16f8b16807f060c4e74037814600dc0d496c3034e049c01793ab2a2e018c078803b945a00c201bc0a3035200dc0388192806f4eac05181a9034e135476a819508ae018cbcf968b2aaa00bc345850b08c2113c21a82c3084a153c0a09071236a19848d1811b233a0ffc691402f85f24d3a008d2ef0071003e31d82b48007002413b827b0022031c001802f007e003c40c803727ca0c4401d4037801e0d0c2ea8011145e00dc0018013087209f4296868d26fe1404335400f807e0044063802f006e000c21c800f067e2b2432c84ad14c20e6c1cb832f0aea568201fc02f006e000c007803f067e2b2496580d4807f0d0c2f085d5145e531c01780370006) (ReplayFast.packedGroup 6 0x142c0179183230246140a2839309f2348cb2483b5080218fc21994c50916055cb82402f810a1b1c00380190146148c292801703621c9c3e48035004a188c40e92430e4a1df494486a7005e550c0608337066a02543ef4037810a1b1c00380190146148c292801703621c9c3e48035004a188c41187cf0c3e0ad441287d7259a1e6c5e087252512003401082b10a2200448c0805507be2faa012c0210d4e019c1e28024806b164c2c88024805f005c0d8872525121c9c5e08085000e008400c80a30a460ac402a87c9001a14943638511047616cc1228249005e386c89290ff01ba0814039402f856a02140088db90049005e00680190146149429186c7056a144400a8001010a39c483490630022005c2d98a11048a41c40458db920ce10040fc401180420f14209802300224bfc5de4017a0d60e4c1858ded005e1c1c94487af002e5ff420c402faa86011c7f9906727c200fa006c6c7002a000404286a71022039cae383c50a1602840068e7120c600bc1a0904705ea0914154830b066e37b43c08583048d00bea6e9070801b1b1cae3850b078a039c01080190146148c15885250d6e144400a8001010a001c0d887270e522f043c487c90f7600340a280250b22188c40e87bf005e3a9c27c8035032a37240ab94130162397c04894c50c6500be04286c70b22188c40e87bf2b8e142c1e280e700321adc28880072baa00bc27c8035032a055ca0983b71bc610ac4418e1727c2386201ac0850d8e1644311881d08220ad405495c70d160a9410c83bb178900beae38e1f017604348d8402580420ac415a81f904d20804114821109f610cc31f97b70c560a14301400da3063a94ae383c5000e1c94393928917821e2402a8e1d00f6026c8c6800d232d00663638037002a02140518167056a06ac00080190d8200942858035037202248da91ab233a11ec00d40258d8e00dc04280a302ce0ad40ab80210026008cae385932432189c01788251046006c3eb87cf00d64b345f5401982ae021401086050c26195c32a82f309aa006c27a850b12b2004c011835900d6189c1a78bbc802b00543638001010a028c0cf819b056a006400d847d004a4e94aaa4025a7c218141c2806512b1006e5db89630402257c0128bda803300040428655088600ba00ac085002a00640ca818f0a16118400995c71c2900660428015201a00048c19063006e028c0d08fc50d8e1adc475868b2a2e4fd42858193021e569c00d848122fe12749f081c5022200ea00ac019032a4fd400086c7006e1adc05188eb0032021434581952a2e064c087801b047604440d086a7078a00549f081c500760cdc3be87250362005c835403b80ba0aa401d405d86820174097403b867e0bd4103825a802f4f84392878703624194215834b2b6a41c200ac3c50002021434581952a2e064c087801b0476044404c86c70d4e09544058223088a005439287b703623e0c835888320cd00560ca80d70e2a1df419b803b002e3e0c7e58fcd1f8e3f240a28014802f0abc1598071002e45541dc9100802f005c9ee4071a2a20ee487e4017802e03b408a8ff30f1a403a01dd1991f9e40444f191a680370264ae3808d054a088c12a4019806e028c36382b5010a008428580130046486440e80710a16571c009808503121184b5d801b0d6a113c345846304c20a0428595c70312004c04284612d76490c2c981a10d8e001c01086a7003200ec154833706665be405b849d075e0ecc7e58de325e23f1a00cc23b066e0aa400c4001800202140024089800214f2042c021058501e655d821b14b5019e0118216805b10cca47402383be09a4011802d0402144c0fc402d8046080400983b1010a007c15a81f910720882011c02300ce00b40fb80850026007c299859303f20ad433b83ad052e02dc3fb8610805b021403380130b260a3c03c801f056a00b414c40798b66571c04280130b2607e41d681b51b022e2c274829880cf5b0c0514013802607f2011c0a30872195cb648525024e000425640138046007c009800300de01f41a397751592109c031c093042a019a009c0a30046346c011801f056a2e940098ba30c7e008c2c8806316e610cc58881bf1751004e01180a3003e018c5b985252d92004c15a89c70002237c29e882506d21f940e38ba880472ec4051802300f21a3c0b2804106460db418980490aee15fc01c803d0329008e04480ab03fa083c03c800b080e5fd441786dd004627cc190834c81130b4c03cc07916e6028c04480a7064e02ac15a8ba917422e9421c825f06ba16d41da87a5060502aeb928ba4814f2e8c0fe808916e60ad4588831d014e2e842dd95e10b3e299a053c5191741022603c80a303fa02240538ba3024e130421c889105d6016c01940a78c8a01e4051815d03fa2c443178033191e14545d24089938e2dca03ccb7303fa2d2c6998b1080db18bc18e8683244608742cf88250bf252e2034c3230091017e0ae80a280b3070c0fb82292be60a82007c00f2e6d0046b708ba28017028c97783230146002c00180ab068a01dc189822b0afe15dc18882930c1a533402280630d1e00440ca8089007a0d241558ad105cd002e02c8063008a028c02b805f042607c40ea829d001618c4a9f405f866208b202cc063008a028c02b80590f82017c6048b3316ce5d84600405f86622d74b288afe80b3)) (q (ReplayFast.packedGroup 6 0x7dc051804902ca599411481c306da0d041898d6103965dd40e090ab01a239e2007c00d001e0044582400f8002010400580450646028c02b8165062608640098267001e2d9c45f8c08801f011405180570026099c007800b000a59440298b2a8027000402280a300ae01045488a531e9a2a22007c0a3000a011402b8041045a08a40e18631039654fc11040078002001c5f9800d1706011456d85bd00822d64323800b000a09a42cb862d15025d0c591400d8002001c007800d04d22fcc6998b22801b00040028013042e18b40078289001a2a42009c013000a18b400785671a66290a009c00f04520cb4002971d0385003e0078001000a001c1348217038608742cd822101fe07e2007c00f0026001c59182f7000a0b0c521821d162e0ed42dd855e80270004599400f801e004c00a801714a5005618e800526865a5418e8007150200149a1881d2426028c00a82b506ba29c200ac03305d6194c53d8439024e130402d84ae802700042f4400f800200142cb800f017e2a42007c31d000a165c00385310c8a4d0c400881d08665d4a003c001002a006c10e82f700320b0c14280050c62001c007843b0a0218d409487410eee208c11c9381290e02b40ab808f0322483c491810500260f640bd401b8002005417b801905860014318800f03862a44bf98a5280330004007804b002a0bdc1618aff16662c745218305162d001e000800f002a0bdc51c8001001e001c00a82f701f6005e00b8004801f000400d804b001e085c10081c3003220c492e81f880331d0c002400f8002006c00a82f7003200cc16180050b2e188c2ef80050b2e005417b801900660b0c311881d2426028ca1a8511001e4c0c5e2401b8002005417b801900660b0c00282b500962ccc1148b1d009a2caa00cc001002a001402f8019166608a452185af2f1a028c1d5814a8033000400282ad002a006485a81c28033000400a828505ee0b0c00282b50c52163c02586870a62188c1b78823152229ec3e786eb0c7611d432e40178b2e02fa00ac0150a0210ec00b4015800200641698b93000a00540038597056a1444161871d16ed006616980192f96028a00cc0a3003201dc001814b286a525c0438511082200aa00cc001002a2d1c5c98647000a084431680a3286a0b0c2888c8e802b010400a8b04802f50cc051401580820046108800500130dbc52d40058012004402f80090082005c5c180a30012010400282a1002200cc2c880150c5e0b0c99f881d24265cd45be82eb024e1b7c443862103b2006c5c54017802e002400280150542004401980a30b5e0bac00c81270dbe221c31081d900362a245e28a41076a01b200dc009002200143298042803300141508009002200cc2c880150c5e0104161933f103a484cb9a8285248620942d78a7b17b608749c084db01d1005e00080050542002400880330b220054317804105864cfc40e924324262a049c08beb0146055c9818511034e049c3b0401581460044004801502ba2c8a00ac2a10012004401980050b2201045828a43043a2cac07f8b16800b00045998001001200440208b930146001400082a1001201045c98011006600545f995e310460a14317868117c610ccb468c08802b002402f801180023004543800900822e24594828505420ad431380a30d02488c1a88823103a484c5fc93bb2606144426b943517d1002600082a100120ad447d8c01001601145718a870b7a0c24594400d979a3024325828a801300045ae800918022ca415080691a662e22004c0010012300459482a10f820b34b17400980023004005832d1711001e00082b505a60b82002c5ed02790006000807d013a000403a800300de0d1cbba8ac9000a109cabc807e800b0004037800300c50006051801f0002148c15a802105621494042801b000a164430f8623104a208c3f280070b5a205423b8b17050a2dda002c63f0562070c1088229044207e41348595043a0a1431585330b5a0ed401640018002028c556801f000a021401080090352055c0b3818502fa060415882b5001a11a49d286c10d7a58cc19d853d00360044a16801300465c8c035921915022ef45f5840517050046b1980311c260052004c011274a184c302968b0012028c0008aad003e02140108d1b009e003415882b506b2069c26a93d9285e004c01184f5016a486430f8823069e006c05281c91789004600480010022563419d95552a2e007c00281b91c26007c04282b5002b17440dc81231596006c02c80290c7e188c41288231a121f943e780270cba197ca658147213e390423d8e348023028c004801f010a008468d82b50ba210541588123003601643118825104620743f287bf2486009c42a88290a623d8c2198513265e014403c400d830a03da004c0a300022ab400f80850042195447596c30ade16ac15a853d0872020400980232432187c41288230fca1f3ca59800795122fe41b78b2a800b0024000c085000a1b1c15a80190a2200540008085000e008405185230a4a0ac4006801703621c9439387210f9200d401286230c3e208c40e87bf005e3a847528ea3028a0e4c0088d232c92004c31f850b1d4e13e41da83bb0866531417e8097265e03bc0ac402f810a1b1c00380190146148c292801703621c9c3e48035004a188c40e87bf10461ec40068015056a144400080370026) (q (ReplayFast.packedGroup 2 0x340008b05008a000a000c0a300160034002800100c20022000c001056a00140058597000e003411d8003172616f416196cb2bc1000e051800f00061a3c020832302ca599401c817306da53341a083130c1a033cbba85770afe00f4068829b0556073c0d1400b801e000c00680050422010400580450646) (ReplayFast.packedGroup 1 0xf000201a40008003001e00cc0068abb168e2c14002801d14b5000e0078001006600345828a6500ee0014041809f0632296c16888bc8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34621 : (runProg 6 (evenMask 217) (s34621,get4 s34621 0) p34621).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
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
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h8 h15 h48 h52 h64 h78 h80 h86 h90 h95 h96 h103 h106 h112 h114 h115
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34621 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3833,Z7314,(R u1 Z4 1)⟩,⟨(R u4 Z987 4),(R (R Z4973 u15 15) u114 114),(R Z7847 u64 64),(R u4 Z987 4)⟩,⟨Z1984,(R (R (R Z5842 u48 48) u112 112) u114 114),Z1984,Z1984⟩,⟨(R u57 Z2928 57),(R Z6804 u52 52),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z170 68),(R (R (R Z4163 u48 48) u86 86) u112 112),(R Z7464 u80 80),(R u68 Z170 68)⟩,⟨Z1235,(R (R (R Z5165 u48 48) u86 86) u112 112),Z1235,Z1235⟩,⟨Z2198,Z6142,Z2198,Z2198⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6958 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4354,Z7592,(R u65 Z431 65)⟩,⟨Z1469,(R Z5325 u90 90),Z1469,Z1469⟩,⟨(R u106 (R u78 Z2381 78) 106),Z6382,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨Z3385,Z7082,Z3385,Z3385⟩⟩,⟨⟨(R u78 Z686 78),(R (R (R Z4654 u48 48) u112 112) u115 115),(R Z7735 u95 95),(R u78 Z686 78)⟩,⟨(R Z1815 u115 115),Z5557,(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R u117 Z2747 117),(R Z6577 u95 95),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3610,(R Z7191 u80 80),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3875,(R Z7394 u64 64),(R u65 Z23 65)⟩,⟨(R u53 Z1043 53),(R (R (R Z5040 u15 15) u48 48) u112 112),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2068,(R Z5864 u115 115),Z2068,Z2068⟩,⟨(R u121 Z2944 121),(R Z6846 u52 52),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z212 65),Z4196,(R Z7492 u95 95),(R u65 Z212 65)⟩,⟨Z1308,(R (R Z5197 u90 90) u103 103),Z1308,Z1308⟩,⟨Z2232,Z6206,Z2232,Z2232⟩,⟨Z3207,(R Z6992 u95 95),Z3207,Z3207⟩⟩,⟨⟨Z529,Z4406,(R Z7642 u64 64),Z529⟩,⟨Z1518,(R Z5389 u90 90),Z1518,Z1518⟩,⟨Z2440,(R Z6446 u64 64),Z2440,Z2440⟩,⟨Z3441,Z7114,Z3441,Z3441⟩⟩,⟨⟨Z749,(R Z4686 u114 114),Z7756,Z749⟩,⟨(R u68 Z1860 68),(R (R (R Z5656 u48 48) u103 103) u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2763 53),Z6642,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3683,Z7217,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4060 u15 15) u90 90),(R (R Z7421 u52 52) u80 80),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1134,(R (R (R Z5077 u86 86) u90 90) u103 103),Z1134,Z1134⟩,⟨(R u121 Z2121 121),Z6002,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3003 57),(R Z6881 u52 52),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R Z302 u8 8) u15 15),Z4248,Z7526,(R (R Z302 u8 8) u15 15)⟩,⟨Z1381,(R (R Z5251 u48 48) u112 112),Z1381,Z1381⟩,⟨(R u106 Z2271 106),Z6274,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3263 u95 95),Z7024,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4520 u103 103),Z7675,(R u4 Z561 4)⟩,⟨(R u96 (R (R Z1653 u80 80) u95 95) 96),(R Z5415 u90 90),(R u96 (R (R Z1653 u80 80) u95 95) 96),(R u96 (R (R Z1653 u80 80) u95 95) 96)⟩,⟨(R Z2582 u52 52),(R Z6492 u64 64),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3530,(R Z7139 u95 95),Z3530,Z3530⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4907 u15 15) u86 86),(R (R Z7786 u64 64) u95 95),(R u65 Z849 65)⟩,⟨(R u117 Z1917 117),(R Z5730 u103 103),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2834 117),(R Z6704 u52 52),(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3735,(R Z7246 u52 52),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z4118 u15 15),(R (R Z7443 u64 64) u80 80),(R u4 Z151 4)⟩,⟨(R Z1180 u95 95),(R Z5112 u86 86),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u106 Z2180 106),Z6082,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R (R Z3078 u52 52) u64 64),Z6910,(R (R Z3078 u52 52) u64 64),(R (R Z3078 u52 52) u64 64)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4302 u90 90),(R Z7562 u52 52),(R u68 Z379 68)⟩,⟨(R Z1415 u32 32),Z5290,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2319,(R Z6338 u80 80),Z2319,Z2319⟩,⟨Z3337,(R Z7052 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u78 Z626 78),(R (R Z4594 u48 48) u112 112),(R Z7702 u95 95),(R u78 Z626 78)⟩,⟨(R u106 Z1740 106),(R (R Z5490 u48 48) u112 112),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u53 Z2724 53),Z6538,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3574,(R Z7162 u64 64),Z3574,Z3574⟩⟩,⟨⟨Z940,(R (R (R Z4930 u15 15) u48 48) u112 112),Z7819,Z940⟩,⟨Z1954,(R (R Z5800 u48 48) u112 112),Z1954,Z1954⟩,⟨Z2903,Z6753,Z2903,Z2903⟩,⟨Z3786,Z7272,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3840,Z7347,(R u1 Z9 1)⟩,⟨(R u68 Z1006 68),(R (R (R Z4995 u15 15) u48 48) u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1995,(R (R (R Z5846 u48 48) u112 112) u115 115),Z1995,Z1995⟩,⟨(R u121 Z2932 121),Z6823,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4171 u86 86) u115 115),(R (R Z7472 u52 52) u80 80),(R u68 Z174 68)⟩,⟨(R u57 Z1248 57),(R (R (R (R Z5173 u48 48) u86 86) u112 112) u115 115),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2210,(R Z6162 u52 52),Z2210,Z2210⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6967,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z464 u42 42),Z4366,(R Z7601 u95 95),(R Z464 u42 42)⟩,⟨Z1473,(R Z5336 u90 90),Z1473,Z1473⟩,⟨(R u106 Z2391 106),(R Z6400 u64 64),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3412,Z7089,Z3412,Z3412⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z4662 u48 48) u112 112),(R (R Z7739 u52 52) u95 95),(R u78 Z696 78)⟩,⟨(R u4 Z1822 4),(R (R (R Z5566 u48 48) u112 112) u114 114),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2751 117),(R (R Z6600 u64 64) u95 95),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3633,(R Z7197 u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3879,(R Z7400 u80 80),(R u65 Z27 65)⟩,⟨(R u117 Z1067 117),(R (R Z5046 u15 15) u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2079 u103 103),Z5954,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u57 Z2948 57),(R (R Z6855 u64 64) u95 95),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4212 u103 103),Z7502,(R u65 Z219 65)⟩,⟨Z1341,(R (R Z5202 u90 90) u114 114),Z1341,Z1341⟩,⟨Z2236,(R Z6226 u52 52),Z2236,Z2236⟩,⟨(R Z3232 u64 64),(R Z6999 u52 52),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z540,Z4418,Z7649,Z540⟩,⟨(R u96 (R u78 Z1542 78) 96),(R (R (R (R Z5397 u48 48) u90 90) u112 112) u114 114),(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨(R (R Z2449 u103 103) u112 112),Z6454,(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,⟨Z3471,(R Z7119 u95 95),Z3471,Z3471⟩⟩,⟨⟨(R (R Z755 u80 80) u95 95),(R Z4704 u115 115),Z7760,(R (R Z755 u80 80) u95 95)⟩,⟨Z1865,(R (R (R Z5688 u48 48) u112 112) u115 115),Z1865,Z1865⟩,⟨(R (R Z2805 u86 86) u114 114),Z6658,(R (R Z2805 u86 86) u114 114),(R (R Z2805 u86 86) u114 114)⟩,⟨Z3690,(R Z7226 u64 64),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4080 u15 15) u103 103),(R Z7428 u80 80),Z88⟩,⟨Z1146,(R (R Z5086 u86 86) u90 90),Z1146,Z1146⟩,⟨(R u106 Z2163 106),(R Z6022 u52 52),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z3013 57),(R Z6886 u80 80),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z315,(R Z4258 u90 90),(R Z7530 u64 64),Z315⟩,⟨(R Z1390 u95 95),(R (R Z5262 u103 103) u114 114),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u106 Z2282 106),(R Z6294 u80 80),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u96 Z3299 96),(R Z7033 u64 64),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4528 u48 48) u103 103) u112 112),(R Z7684 u64 64),(R u68 Z574 68)⟩,⟨(R u96 (R Z1658 u80 80) 96),Z5429,(R u96 (R Z1658 u80 80) 96),(R u96 (R Z1658 u80 80) 96)⟩,⟨Z2639,Z6502,Z2639,Z2639⟩,⟨Z3539,(R (R Z7144 u64 64) u95 95),Z3539,Z3539⟩⟩,⟨⟨Z879,(R (R Z4913 u15 15) u86 86),(R (R (R Z7796 u52 52) u64 64) u95 95),Z879⟩,⟨Z1926,(R (R (R Z5735 u48 48) u103 103) u112 112),Z1926,Z1926⟩,⟨(R (R Z2880 u52 52) u64 64),Z6721,(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩,⟨Z3743,Z7250,Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R (R u4 Z158 4) u8 8),(R (R Z4126 u86 86) u90 90),(R Z7447 u80 80),(R (R u4 Z158 4) u8 8)⟩,⟨Z1189,(R (R Z5133 u86 86) u115 115),Z1189,Z1189⟩,⟨(R u106 Z2184 106),(R Z6100 u64 64),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z3093,Z6926,Z3093,Z3093⟩⟩,⟨⟨(R u1 Z392 1),Z4314,(R Z7569 u95 95),(R u1 Z392 1)⟩,⟨(R u96 Z1426 96),(R (R Z5295 u48 48) u112 112),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2334,Z6350,Z2334,Z2334⟩,⟨Z3353,(R Z7066 u52 52),Z3353,Z3353⟩⟩,⟨⟨(R u78 Z631 78),(R Z4602 u115 115),(R Z7716 u52 52),(R u78 Z631 78)⟩,⟨Z1765,(R Z5497 u114 114),Z1765,Z1765⟩,⟨(R u53 Z2731 53),Z6549,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3581,(R Z7170 u52 52),Z3581,Z3581⟩⟩,⟨⟨Z954,(R (R Z4938 u15 15) u90 90),(R Z7826 u64 64),Z954⟩,⟨Z1963,(R (R (R Z5817 u48 48) u112 112) u114 114),Z1963,Z1963⟩,⟨Z2907,(R Z6777 u52 52),Z2907,Z2907⟩,⟨Z3801,(R Z7288 u52 52),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3859,Z7358,(R u1 Z13 1)⟩,⟨(R u68 Z1013 68),(R (R Z5010 u15 15) u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2030,(R (R Z5850 u48 48) u112 112),Z2030,Z2030⟩,⟨(R u121 Z2936 121),Z6836,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4178 u86 86),(R (R Z7477 u52 52) u80 80),(R u1 Z182 1)⟩,⟨(R u121 Z1279 121),(R (R (R Z5177 u48 48) u86 86) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2220,(R Z6174 u80 80),Z2220,Z2220⟩,⟨Z3158,Z6976,Z3158,Z3158⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R Z4380 u103 103),Z7619,(R u106 (R u78 Z479 78) 106)⟩,⟨(R Z1496 u95 95),(R (R (R Z5356 u48 48) u90 90) u112 112),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2401,(R Z6414 u95 95),Z2401,Z2401⟩,⟨Z3418,Z7096,Z3418,Z3418⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R (R Z4667 u48 48) u112 112),Z7745,(R (R u78 Z700 78) u80 80)⟩,⟨(R u4 Z1833 4),(R (R Z5570 u48 48) u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2755 53),Z6614,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3641,(R (R Z7201 u64 64) u80 80),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3883,(R Z7408 u80 80),(R u65 Z31 65)⟩,⟨Z1088,(R Z5064 u86 86),Z1088,Z1088⟩,⟨Z2083,(R Z5970 u80 80),Z2083,Z2083⟩,⟨(R u57 Z2955 57),(R Z6862 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z250 u8 8) u14 14),(R (R Z4227 u48 48) u112 112),(R Z7510 u52 52),(R (R Z250 u8 8) u14 14)⟩,⟨Z1349,(R (R Z5215 u48 48) u112 112),Z1349,Z1349⟩,⟨Z2240,Z6246,Z2240,Z2240⟩,⟨Z3237,(R Z7006 u95 95),Z3237,Z3237⟩⟩,⟨⟨Z545,(R (R Z4487 u48 48) u112 112),(R (R Z7659 u64 64) u95 95),Z545⟩,⟨Z1571,(R (R (R Z5401 u48 48) u90 90) u112 112),Z1571,Z1571⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6470,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3489,(R Z7126 u52 52),Z3489,Z3489⟩⟩,⟨⟨(R (R (R (R (R Z782 u8 8) u14 14) u15 15) u32 32) u48 48),Z4718,(R Z7764 u52 52),(R (R (R (R (R Z782 u8 8) u14 14) u15 15) u32 32) u48 48)⟩,⟨(R u53 Z1879 53),(R (R Z5692 u48 48) u112 112),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2809 53),(R Z6671 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3719,(R Z7236 u52 52),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z4095 u15 15) u48 48) u112 112),(R (R Z7433 u64 64) u80 80),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1158,(R Z5093 u86 86),Z1158,Z1158⟩,⟨(R u106 Z2171 106),Z6034,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z3028 121),Z6898,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R Z330 u103 103),(R Z4282 u90 90),Z7540,(R Z330 u103 103)⟩,⟨Z1394,(R Z5267 u103 103),Z1394,Z1394⟩,⟨Z2299,(R Z6309 u80 80),Z2299,Z2299⟩,⟨(R u96 Z3308 96),(R Z7038 u80 80),(R u96 Z3308 96),(R u96 Z3308 96)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4538 u103 103),Z7690,(R u68 Z587 68)⟩,⟨(R u65 Z1692 65),(R (R Z5459 u103 103) u115 115),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2714 u114 114) u115 115),Z6518,(R (R Z2714 u114 114) u115 115),(R (R Z2714 u114 114) u115 115)⟩,⟨Z3547,(R Z7150 u52 52),Z3547,Z3547⟩⟩,⟨⟨(R (R Z913 u86 86) u114 114),(R (R Z4919 u15 15) u86 86),Z7805,(R (R Z913 u86 86) u114 114)⟩,⟨Z1935,(R (R Z5789 u48 48) u112 112),Z1935,Z1935⟩,⟨(R (R Z2885 u52 52) u64 64),Z6736,(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩,⟨Z3763,Z7254,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4134 u86 86),(R (R Z7451 u52 52) u80 80),(R u68 Z162 68)⟩,⟨(R (R Z1208 u8 8) u32 32),(R (R (R (R Z5141 u48 48) u86 86) u103 103) u112 112),(R (R Z1208 u8 8) u32 32),(R (R Z1208 u8 8) u32 32)⟩,⟨(R u106 Z2188 106),Z6114,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3098,(R Z6936 u80 80),Z3098,Z3098⟩⟩,⟨⟨(R u65 Z415 65),Z4334,Z7578,(R u65 Z415 65)⟩,⟨(R u96 Z1438 96),(R Z5301 u114 114),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2346,Z6361,Z2346,Z2346⟩,⟨Z3372,(R Z7071 u80 80),Z3372,Z3372⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4624 u48 48) u112 112),(R Z7725 u52 52),(R u78 Z635 78)⟩,⟨Z1782,Z5508,Z1782,Z1782⟩,⟨(R u117 Z2738 117),Z6557,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3586,Z7174,Z3586,Z3586⟩⟩,⟨⟨(R Z968 u115 115),(R (R Z4950 u15 15) u90 90),Z7833,(R Z968 u115 115)⟩,⟨Z1969,(R (R Z5821 u48 48) u112 112),Z1969,Z1969⟩,⟨Z2911,(R (R Z6791 u52 52) u80 80),Z2911,Z2911⟩,⟨Z3808,(R Z7295 u80 80),Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,(R (R Z7369 u64 64) u95 95),(R u1 Z18 1)⟩,⟨Z1023,(R (R (R (R Z5036 u15 15) u48 48) u112 112) u114 114),Z1023,Z1023⟩,⟨(R (R Z2052 u8 8) u48 48),(R Z5858 u114 114),(R (R Z2052 u8 8) u48 48),(R (R Z2052 u8 8) u48 48)⟩,⟨(R u121 Z2940 121),Z6841,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4184 u86 86),(R (R Z7486 u52 52) u80 80),(R u65 Z202 65)⟩,⟨Z1299,(R Z5188 u86 86),Z1299,Z1299⟩,⟨Z2225,Z6190,Z2225,Z2225⟩,⟨Z3183,Z6986,Z3183,Z3183⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4396 u48 48) u112 112),(R (R Z7632 u52 52) u64 64),(R Z515 u15 15)⟩,⟨Z1500,(R (R Z5371 u90 90) u103 103),Z1500,Z1500⟩,⟨Z2418,Z6426,Z2418,Z2418⟩,⟨Z3425,(R Z7105 u52 52),Z3425,Z3425⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R (R Z4672 u48 48) u112 112),Z7750,(R (R u78 Z704 78) u80 80)⟩,⟨(R u68 Z1853 68),(R Z5575 u114 114),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2759 53),(R Z6628 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3651,Z7205,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4050 u15 15) u86 86),(R Z7413 u80 80),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1101,(R Z5071 u86 86),Z1101,Z1101⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5986,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2999,(R Z6872 u52 52),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z263 78),(R Z4234 u115 115),Z7516,(R u78 Z263 78)⟩,⟨Z1369,(R Z5224 u103 103),Z1369,Z1369⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z6258 u95 95),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3258,Z7018,Z3258,Z3258⟩⟩,⟨⟨(R u4 Z554 4),Z4498,Z7667,(R u4 Z554 4)⟩,⟨(R u96 Z1643 96),(R (R Z5407 u90 90) u114 114),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6486 u52 52),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3500,Z7132,Z3500,Z3500⟩⟩,⟨⟨(R u1 Z814 1),Z4732,(R (R Z7768 u52 52) u64 64),(R u1 Z814 1)⟩,⟨(R u117 Z1903 117),(R (R Z5719 u103 103) u114 114),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2819 53),(R Z6688 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3726,Z7242,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4106 u15 15),(R Z7438 u80 80),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1176 u95 95),(R Z5106 u86 86),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u106 Z2176 106),Z6070,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z3041 121),Z6903,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4288 u48 48) u90 90) u112 112),Z7554,(R u68 Z366 68)⟩,⟨Z1403,Z5283,Z1403,Z1403⟩,⟨Z2310,(R Z6322 u80 80),Z2310,Z2310⟩,⟨Z3321,(R Z7044 u95 95),Z3321,Z3321⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4550 u103 103),Z7694,(R (R Z620 u14 14) u15 15)⟩,⟨Z1712,(R (R Z5481 u48 48) u112 112),Z1712,Z1712⟩,⟨(R Z2718 u114 114),(R Z6532 u64 64),(R Z2718 u114 114),(R Z2718 u114 114)⟩,⟨Z3566,(R Z7157 u64 64),Z3566,Z3566⟩⟩,⟨⟨Z917,(R Z4923 u15 15),(R Z7811 u64 64),Z917⟩,⟨Z1942,(R (R (R Z5796 u48 48) u112 112) u114 114),Z1942,Z1942⟩,⟨Z2898,(R Z6746 u52 52),Z2898,Z2898⟩,⟨Z3780,(R (R Z7263 u52 52) u95 95),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4154 u86 86),(R (R (R Z7459 u52 52) u80 80) u95 95),(R u68 Z166 68)⟩,⟨Z1218,(R (R Z5147 u86 86) u103 103),Z1218,Z1218⟩,⟨Z2193,Z6129,Z2193,Z2193⟩,⟨Z3102,(R Z6950 u95 95),Z3102,Z3102⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4344 u48 48) u112 112),(R Z7587 u64 64),(R u65 Z424 65)⟩,⟨Z1450,Z5310,Z1450,Z1450⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),Z6370,(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨Z3378,(R Z7077 u80 80),Z3378,Z3378⟩⟩,⟨⟨Z651,Z4646,(R Z7731 u64 64),Z651⟩,⟨Z1791,(R Z5538 u103 103),Z1791,Z1791⟩,⟨(R u117 Z2742 117),(R Z6565 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3594,(R Z7186 u52 52),Z3594,Z3594⟩⟩,⟨⟨(R u4 Z976 4),(R (R (R Z4959 u15 15) u48 48) u112 112),(R Z7839 u64 64),(R u4 Z976 4)⟩,⟨Z1974,(R (R (R (R Z5838 u48 48) u112 112) u114 114) u115 115),Z1974,Z1974⟩,⟨(R u57 Z2920 57),Z6798,(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨Z3827,(R (R Z7305 u52 52) u80 80),Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3835,(R Z7318 u52 52),(R u1 Z5 1)⟩,⟨(R u68 Z999 68),(R Z4976 u15 15),(R Z7849 u52 52),(R u68 Z999 68)⟩,⟨Z1986,(R (R (R Z5843 u48 48) u112 112) u115 115),Z1986,Z1986⟩,⟨(R u57 Z2929 57),(R Z6805 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z171 68),(R (R (R Z4164 u48 48) u86 86) u112 112),(R Z7465 u80 80),(R u68 Z171 68)⟩,⟨(R u57 Z1239 57),(R Z5168 u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2202,Z6146,Z2202,Z2202⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6961,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z436,Z4356,Z7594,Z436⟩,⟨Z1470,(R (R Z5329 u90 90) u103 103),Z1470,Z1470⟩,⟨Z2382,Z6386,Z2382,Z2382⟩,⟨Z3386,Z7083,Z3386,Z3386⟩⟩,⟨⟨(R u78 Z687 78),(R (R (R Z4656 u48 48) u112 112) u115 115),(R Z7736 u95 95),(R u78 Z687 78)⟩,⟨(R (R Z1816 u103 103) u115 115),(R (R Z5559 u48 48) u112 112),(R (R Z1816 u103 103) u115 115),(R (R Z1816 u103 103) u115 115)⟩,⟨(R u117 Z2748 117),(R Z6582 u95 95),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3613,(R Z7192 u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3876,(R (R Z7397 u52 52) u64 64),(R u65 Z24 65)⟩,⟨(R u117 Z1062 117),(R (R (R Z5041 u15 15) u48 48) u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2072,(R Z5868 u115 115),Z2072,Z2072⟩,⟨(R u121 Z2945 121),(R Z6847 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z213 65),Z4198,Z7494,(R u65 Z213 65)⟩,⟨Z1310,(R Z5199 u90 90),Z1310,Z1310⟩,⟨Z2233,Z6210,Z2233,Z2233⟩,⟨Z3208,Z6995,Z3208,Z3208⟩⟩,⟨⟨Z531,Z4410,(R Z7643 u95 95),Z531⟩,⟨(R u96 (R u78 Z1529 78) 96),(R (R (R Z5390 u48 48) u90 90) u112 112),(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨Z2443,(R Z6448 u64 64),Z2443,Z2443⟩,⟨Z3445,Z7115,Z3445,Z3445⟩⟩,⟨⟨(R (R Z752 u80 80) u95 95),(R Z4690 u114 114),(R Z7757 u52 52),(R (R Z752 u80 80) u95 95)⟩,⟨(R u68 Z1862 68),(R (R Z5673 u48 48) u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2781 117),(R Z6646 u52 52),(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3684,Z7220,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4064 u15 15),(R (R Z7422 u64 64) u80 80),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1135,(R (R (R (R Z5081 u48 48) u86 86) u90 90) u112 112),Z1135,Z1135⟩,⟨(R u121 Z2123 121),Z6006,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3010 57),(R Z6882 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z303 u8 8) u15 15),Z4250,Z7527,(R (R Z303 u8 8) u15 15)⟩,⟨Z1387,Z5256,Z1387,Z1387⟩,⟨(R u106 Z2272 106),(R Z6286 u52 52),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u96 Z3294 96),(R Z7025 u52 52),(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4522 u103 103),(R Z7676 u52 52),(R u4 Z563 4)⟩,⟨(R u96 (R (R Z1655 u80 80) u95 95) 96),(R Z5416 u90 90),(R u96 (R (R Z1655 u80 80) u95 95) 96),(R u96 (R (R Z1655 u80 80) u95 95) 96)⟩,⟨Z2585,Z6493,Z2585,Z2585⟩,⟨Z3531,(R Z7141 u95 95),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4909 u15 15) u86 86),(R (R Z7790 u64 64) u95 95),(R u65 Z851 65)⟩,⟨(R Z1919 u103 103),(R (R (R (R Z5732 u48 48) u103 103) u112 112) u114 114),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u117 Z2836 117),(R Z6708 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩,⟨Z3737,(R Z7247 u64 64),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4120 u15 15),(R (R Z7444 u80 80) u95 95),(R u4 Z155 4)⟩,⟨(R Z1181 u95 95),(R Z5113 u86 86),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u106 Z2181 106),Z6086,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3087,Z6911,Z3087,Z3087⟩⟩,⟨⟨(R Z384 u80 80),(R Z4306 u90 90),(R Z7565 u64 64),(R Z384 u80 80)⟩,⟨(R Z1419 u32 32),(R (R (R Z5292 u48 48) u112 112) u114 114),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2320,(R (R Z6342 u52 52) u80 80),Z2320,Z2320⟩,⟨Z3341,Z7056,Z3341,Z3341⟩⟩,⟨⟨(R u78 Z627 78),(R (R Z4595 u48 48) u112 112),(R (R Z7703 u52 52) u95 95),(R u78 Z627 78)⟩,⟨(R u106 Z1743 106),(R (R Z5491 u48 48) u112 112),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2725 53),Z6541,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3575,Z7167,Z3575,Z3575⟩⟩,⟨⟨Z941,(R (R Z4931 u15 15) u114 114),(R Z7821 u52 52),Z941⟩,⟨Z1957,(R (R Z5801 u48 48) u112 112),Z1957,Z1957⟩,⟨Z2904,Z6754,Z2904,Z2904⟩,⟨Z3787,(R Z7277 u64 64),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3841,(R Z7351 u52 52),(R u1 Z10 1)⟩,⟨(R u68 Z1008 68),(R Z4998 u15 15),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1997,(R (R Z5847 u48 48) u112 112),Z1997,Z1997⟩,⟨(R u121 Z2933 121),Z6824,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z175,(R Z4174 u86 86),(R (R Z7473 u64 64) u80 80),Z175⟩,⟨(R u121 Z1274 121),(R (R (R Z5174 u48 48) u86 86) u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2215,(R Z6166 u64 64),Z2215,Z2215⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6969 u52 52),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4368,(R (R Z7603 u52 52) u95 95),(R (R Z466 u14 14) u42 42)⟩,⟨Z1479,(R Z5338 u90 90),Z1479,Z1479⟩,⟨(R u106 (R u78 Z2392 78) 106),Z6402,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨Z3413,(R Z7093 u52 52),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z697 78),(R (R Z4664 u48 48) u112 112),(R (R Z7740 u64 64) u95 95),(R u78 Z697 78)⟩,⟨(R u4 Z1825 4),(R (R (R Z5567 u48 48) u112 112) u115 115),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2752 117),Z6602,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3635,(R Z7198 u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3880,(R Z7401 u80 80),(R u65 Z28 65)⟩,⟨(R u117 Z1069 117),(R Z5058 u86 86),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R Z2080 u103 103) u112 112),Z5958,(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨(R u57 Z2950 57),Z6856,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z225,Z4220,(R Z7503 u95 95),Z225⟩,⟨Z1343,(R (R Z5203 u90 90) u115 115),Z1343,Z1343⟩,⟨Z2237,(R Z6232 u64 64),Z2237,Z2237⟩,⟨(R Z3233 u64 64),(R Z7000 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z541,(R Z4472 u103 103),(R Z7650 u52 52),Z541⟩,⟨Z1564,(R (R (R (R Z5398 u48 48) u90 90) u112 112) u115 115),Z1564,Z1564⟩,⟨(R Z2450 u112 112),Z6462,(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3472,Z7121,Z3472,Z3472⟩⟩,⟨⟨(R (R Z756 u80 80) u95 95),(R Z4706 u115 115),(R Z7761 u52 52),(R (R Z756 u80 80) u95 95)⟩,⟨Z1871,(R (R Z5689 u48 48) u112 112),Z1871,Z1871⟩,⟨Z2806,(R Z6666 u52 52),Z2806,Z2806⟩,⟨Z3691,Z7227,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4088 u15 15),(R Z7430 u80 80),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1151,(R (R Z5087 u86 86) u90 90),Z1151,Z1151⟩,⟨(R u106 Z2164 106),(R Z6026 u64 64),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z3014 57),Z6889,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z321,(R Z4266 u90 90),(R Z7533 u95 95),Z321⟩,⟨Z1391,(R (R Z5263 u103 103) u115 115),Z1391,Z1391⟩,⟨(R u106 Z2284 106),(R Z6298 u80 80),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3301,(R Z7035 u64 64),Z3301,Z3301⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4530 u103 103) u114 114),(R Z7686 u64 64),(R u68 Z580 68)⟩,⟨Z1659,(R (R Z5447 u48 48) u112 112),Z1659,Z1659⟩,⟨Z2709,Z6506,Z2709,Z2709⟩,⟨Z3540,Z7145,Z3540,Z3540⟩⟩,⟨⟨Z882,(R (R (R (R Z4914 u15 15) u48 48) u86 86) u112 112),Z7799,Z882⟩,⟨Z1929,(R (R (R Z5736 u48 48) u103 103) u112 112),Z1929,Z1929⟩,⟨(R (R Z2881 u52 52) u64 64),Z6725,(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩,⟨Z3750,Z7251,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z4127 u86 86) u90 90),(R Z7448 u80 80),(R u68 Z159 68)⟩,⟨Z1195,(R Z5134 u86 86),Z1195,Z1195⟩,⟨(R u106 Z2185 106),Z6102,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z3095,(R Z6931 u64 64),Z3095,Z3095⟩⟩,⟨⟨(R u1 Z395 1),Z4322,Z7574,(R u1 Z395 1)⟩,⟨(R u96 Z1427 96),(R (R Z5296 u48 48) u112 112),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2342,Z6351,Z2342,Z2342⟩,⟨Z3355,(R Z7067 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u78 Z632 78),Z4616,Z7720,(R u78 Z632 78)⟩,⟨Z1770,(R Z5501 u115 115),Z1770,Z1770⟩,⟨(R u53 Z2735 53),Z6550,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3582,(R Z7171 u64 64),Z3582,Z3582⟩⟩,⟨⟨Z964,(R (R Z4944 u15 15) u90 90),(R Z7829 u64 64),Z964⟩,⟨Z1965,(R (R (R Z5818 u48 48) u112 112) u115 115),Z1965,Z1965⟩,⟨Z2908,(R Z6779 u80 80),Z2908,Z2908⟩,⟨Z3803,(R Z7290 u52 52),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3860,Z7359,(R u1 Z14 1)⟩,⟨(R u68 Z1015 68),(R (R (R Z5022 u15 15) u48 48) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2033,(R (R Z5851 u48 48) u112 112),Z2033,Z2033⟩,⟨(R u121 Z2937 121),(R Z6837 u52 52),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4179 u86 86),(R (R Z7478 u64 64) u80 80),(R u1 Z186 1)⟩,⟨(R u121 Z1280 121),(R (R Z5182 u86 86) u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2221,Z6178,Z2221,Z2221⟩,⟨(R Z3179 u64 64),Z6978,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z493,Z4388,(R Z7621 u52 52),Z493⟩,⟨(R Z1497 u95 95),(R (R Z5357 u90 90) u114 114),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2412,(R Z6416 u95 95),Z2412,Z2412⟩,⟨Z3420,(R Z7098 u95 95),Z3420,Z3420⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R (R Z4668 u48 48) u112 112),(R Z7746 u52 52),(R (R u78 Z701 78) u80 80)⟩,⟨(R u4 Z1836 4),(R (R Z5571 u48 48) u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2756 53),Z6618,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3642,Z7202,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3884,(R (R Z7409 u52 52) u80 80),(R u65 Z32 65)⟩,⟨Z1090,(R (R (R Z5066 u48 48) u86 86) u112 112),Z1090,Z1090⟩,⟨(R u57 Z2095 57),Z5974,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2973 121),Z6865,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z253 u14 14),(R (R Z4228 u48 48) u112 112),(R Z7511 u64 64),(R Z253 u14 14)⟩,⟨Z1358,Z5218,Z1358,Z1358⟩,⟨Z2241,Z6250,Z2241,Z2241⟩,⟨Z3242,(R (R Z7007 u52 52) u95 95),Z3242,Z3242⟩⟩,⟨⟨Z546,(R (R Z4488 u48 48) u112 112),Z7661,Z546⟩,⟨(R (R Z1576 u15 15) u32 32),(R (R (R Z5402 u48 48) u90 90) u112 112),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6471,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3493,(R Z7127 u64 64),Z3493,Z3493⟩⟩,⟨⟨(R (R (R (R Z783 u8 8) u15 15) u32 32) u48 48),Z4729,(R Z7765 u64 64),(R (R (R (R Z783 u8 8) u15 15) u32 32) u48 48)⟩,⟨(R u53 Z1881 53),(R Z5696 u114 114),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2810 53),(R Z6672 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3721,(R Z7237 u64 64),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z4096 u15 15) u48 48) u112 112),(R Z7434 u80 80),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1161,(R (R (R Z5095 u48 48) u86 86) u112 112),Z1161,Z1161⟩,⟨(R u106 Z2173 106),(R Z6042 u80 80),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z3029 121),(R Z6899 u52 52),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R Z332 u103 103),(R (R (R Z4285 u48 48) u90 90) u112 112),Z7542,(R Z332 u103 103)⟩,⟨Z1396,Z5277,Z1396,Z1396⟩,⟨Z2302,(R Z6310 u80 80),Z2302,Z2302⟩,⟨(R Z3311 u112 112),Z7040,(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4540 u103 103),Z7691,(R u68 Z592 68)⟩,⟨(R u65 Z1698 65),(R Z5460 u103 103),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2715 u114 114) u115 115),Z6520,(R (R Z2715 u114 114) u115 115),(R (R Z2715 u114 114) u115 115)⟩,⟨Z3548,(R Z7151 u64 64),Z3548,Z3548⟩⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R (R Z4920 u15 15) u86 86),(R Z7806 u52 52),(R (R Z914 u90 90) u114 114)⟩,⟨Z1937,(R Z5790 u114 114),Z1937,Z1937⟩,⟨Z2892,Z6740,Z2892,Z2892⟩,⟨Z3775,(R Z7255 u52 52),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4142 u86 86),(R (R Z7452 u64 64) u80 80),(R u68 Z163 68)⟩,⟨(R u96 Z1213 96),(R (R Z5144 u86 86) u103 103),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2189,Z6118,Z2189,Z2189⟩,⟨Z3099,(R Z6938 u80 80),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z418 65),Z4338,(R Z7579 u95 95),(R u65 Z418 65)⟩,⟨(R u96 Z1439 96),(R Z5302 u114 114),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2347,Z6362,Z2347,Z2347⟩,⟨Z3373,(R Z7072 u80 80),Z3373,Z3373⟩⟩,⟨⟨Z637,(R Z4626 u114 114),Z7727,Z637⟩,⟨Z1787,(R (R Z5525 u48 48) u112 112),Z1787,Z1787⟩,⟨(R u117 Z2739 117),Z6560,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3589,Z7176,Z3589,Z3589⟩⟩,⟨⟨(R Z969 u115 115),(R (R Z4951 u15 15) u90 90),(R Z7835 u52 52),(R Z969 u115 115)⟩,⟨Z1971,(R (R Z5822 u48 48) u112 112),Z1971,Z1971⟩,⟨(R u57 Z2914 57),(R (R Z6792 u64 64) u80 80),(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨Z3809,(R Z7297 u80 80),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,(R Z7375 u52 52),(R u65 Z20 65)⟩,⟨(R u53 Z1027 53),(R (R (R (R Z5037 u15 15) u48 48) u112 112) u115 115),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z2053 u8 8),(R Z5859 u114 114),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u121 Z2941 121),Z6842,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4186 u86 86),(R (R Z7487 u64 64) u80 80),(R u65 Z206 65)⟩,⟨Z1300,(R Z5190 u86 86),Z1300,Z1300⟩,⟨Z2226,Z6193,Z2226,Z2226⟩,⟨Z3200,Z6989,Z3200,Z3200⟩⟩,⟨⟨(R Z518 u15 15),(R Z4398 u114 114),Z7633,(R Z518 u15 15)⟩,⟨Z1505,(R (R Z5372 u90 90) u103 103),Z1505,Z1505⟩,⟨(R (R Z2423 u15 15) u48 48),Z6430,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨Z3427,Z7107,Z3427,Z3427⟩⟩,⟨⟨Z742,(R (R Z4674 u114 114) u115 115),Z7751,Z742⟩,⟨(R u68 Z1854 68),(R Z5576 u114 114),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2760 53),Z6630,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3675,Z7209,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4052 u15 15) u86 86),(R (R Z7414 u80 80) u95 95),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1129,(R Z5072 u86 86),Z1129,Z1129⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5989,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z3000 57),(R Z6873 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z269 78),Z4238,(R Z7520 u52 52),(R u78 Z269 78)⟩,⟨Z1370,(R (R Z5228 u48 48) u112 112),Z1370,Z1370⟩,⟨(R Z2266 u42 42),Z6262,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3259 u95 95),(R Z7020 u52 52),(R Z3259 u95 95),(R Z3259 u95 95)⟩⟩,⟨⟨(R u4 Z555 4),Z4506,(R Z7671 u52 52),(R u4 Z555 4)⟩,⟨(R u96 Z1645 96),(R (R Z5410 u90 90) u115 115),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6489 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3501,Z7134,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4904 u15 15) u86 86),(R (R Z7775 u64 64) u95 95),(R u65 Z840 65)⟩,⟨(R u117 Z1905 117),(R Z5723 u103 103),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2820 53),(R Z6694 u52 52),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3727,Z7243,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),(R Z4108 u15 15),(R Z7439 u80 80),(R u4 Z143 4)⟩,⟨(R Z1177 u95 95),(R (R (R Z5108 u48 48) u86 86) u112 112),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u106 Z2177 106),Z6074,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3052,Z6904,Z3052,Z3052⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4290 u90 90) u114 114),(R Z7555 u52 52),(R u68 Z367 68)⟩,⟨Z1404,(R (R Z5285 u48 48) u112 112),Z1404,Z1404⟩,⟨Z2313,(R Z6326 u80 80),Z2313,Z2313⟩,⟨Z3323,Z7047,Z3323,Z3323⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4552 u103 103),(R Z7695 u52 52),(R (R Z621 u14 14) u15 15)⟩,⟨Z1724,Z5484,Z1724,Z1724⟩,⟨(R u53 Z2721 53),(R Z6533 u95 95),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3568,Z7159,Z3568,Z3568⟩⟩,⟨⟨Z922,(R (R Z4926 u15 15) u103 103),Z7812,Z922⟩,⟨Z1944,(R (R (R Z5797 u48 48) u112 112) u115 115),Z1944,Z1944⟩,⟨Z2900,(R Z6747 u64 64),Z2900,Z2900⟩,⟨Z3782,(R (R Z7264 u64 64) u95 95),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4158 u86 86),(R (R (R Z7460 u64 64) u80 80) u95 95),(R u68 Z167 68)⟩,⟨(R u96 Z1226 96),(R (R (R Z5158 u48 48) u86 86) u112 112),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2194,Z6130,Z2194,Z2194⟩,⟨Z3103,Z6953,Z3103,Z3103⟩⟩,⟨⟨(R u65 Z427 65),(R Z4346 u114 114),(R Z7588 u95 95),(R u65 Z427 65)⟩,⟨Z1458,Z5312,Z1458,Z1458⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),Z6374,(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨Z3380,(R Z7079 u80 80),Z3380,Z3380⟩⟩,⟨⟨(R u78 Z683 78),(R (R (R Z4649 u48 48) u112 112) u114 114),(R (R Z7732 u52 52) u64 64),(R u78 Z683 78)⟩,⟨Z1793,(R Z5540 u103 103),Z1793,Z1793⟩,⟨(R u117 Z2743 117),(R Z6567 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3596,(R Z7187 u64 64),Z3596,Z3596⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z4960 u15 15) u114 114),(R Z7840 u52 52),(R u4 Z978 4)⟩,⟨Z1975,(R (R (R Z5839 u48 48) u112 112) u114 114),Z1975,Z1975⟩,⟨(R u57 Z2921 57),Z6800,(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨Z3828,(R (R Z7306 u64 64) u80 80),Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3837,(R Z7341 u52 52),(R u1 Z7 1)⟩,⟨(R u68 Z1002 68),(R Z4977 u15 15),(R (R Z7851 u52 52) u64 64),(R u68 Z1002 68)⟩,⟨Z1988,(R (R (R Z5844 u48 48) u112 112) u115 115),Z1988,Z1988⟩,⟨(R u121 Z2930 121),(R Z6809 u95 95),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z4166 u86 86) u114 114),(R (R Z7466 u52 52) u80 80),(R u68 Z172 68)⟩,⟨(R u57 Z1242 57),(R Z5170 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2207,Z6150,Z2207,Z2207⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6964,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z440,Z4362,(R Z7596 u64 64),Z440⟩,⟨Z1471,(R (R (R Z5333 u48 48) u90 90) u112 112),Z1471,Z1471⟩,⟨(R u78 Z2383 78),(R Z6394 u52 52),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3388,(R Z7086 u95 95),Z3388,Z3388⟩⟩,⟨⟨(R u78 Z688 78),(R (R Z4658 u48 48) u112 112),(R Z7737 u95 95),(R u78 Z688 78)⟩,⟨(R (R Z1817 u103 103) u115 115),Z5562,(R (R Z1817 u103 103) u115 115),(R (R Z1817 u103 103) u115 115)⟩,⟨(R u117 Z2749 117),(R (R Z6594 u52 52) u95 95),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3620,(R (R Z7193 u80 80) u95 95),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3877,(R Z7398 u80 80),(R u65 Z25 65)⟩,⟨(R u117 Z1064 117),(R (R Z5043 u15 15) u114 114),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R Z2077 u103 103) u112 112),Z5870,(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨Z2946,(R Z6850 u95 95),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z214 65),Z4206,(R Z7500 u64 64),(R u65 Z214 65)⟩,⟨Z1311,(R Z5200 u90 90),Z1311,Z1311⟩,⟨Z2234,Z6214,Z2234,Z2234⟩,⟨Z3209,Z6996,Z3209,Z3209⟩⟩,⟨⟨Z532,Z4414,Z7646,Z532⟩,⟨(R u96 Z1530 96),(R Z5393 u90 90),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2446,Z6450,Z2446,Z2446⟩,⟨Z3469,(R Z7116 u52 52),Z3469,Z3469⟩⟩,⟨⟨(R Z753 u80 80),(R Z4692 u114 114),(R Z7758 u64 64),(R Z753 u80 80)⟩,⟨(R u68 Z1863 68),(R (R Z5680 u48 48) u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2782 117),(R Z6652 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3686,Z7221,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4068 u15 15),(R Z7423 u80 80),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1137,(R (R (R Z5082 u86 86) u90 90) u114 114),Z1137,Z1137⟩,⟨(R u121 Z2126 121),Z6010,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3011 57),(R (R Z6883 u52 52) u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z306 u8 8) u15 15),Z4252,Z7528,(R (R Z306 u8 8) u15 15)⟩,⟨(R Z1388 u95 95),(R Z5259 u103 103),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2276,(R Z6290 u64 64),Z2276,Z2276⟩,⟨Z3295,(R Z7026 u64 64),Z3295,Z3295⟩⟩,⟨⟨(R u4 Z564 4),(R Z4524 u103 103),(R Z7677 u64 64),(R u4 Z564 4)⟩,⟨(R u96 (R (R Z1656 u80 80) u95 95) 96),(R Z5417 u90 90),(R u96 (R (R Z1656 u80 80) u95 95) 96),(R u96 (R (R Z1656 u80 80) u95 95) 96)⟩,⟨(R Z2634 u52 52),Z6494,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3534,(R Z7142 u95 95),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4910 u15 15) u86 86) u103 103),(R (R Z7793 u64 64) u95 95),(R u65 Z854 65)⟩,⟨Z1924,(R (R (R (R Z5733 u48 48) u103 103) u112 112) u115 115),Z1924,Z1924⟩,⟨(R u117 Z2847 117),(R (R Z6710 u52 52) u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3738,(R Z7248 u95 95),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4122 u86 86),(R Z7445 u80 80),(R u4 Z156 4)⟩,⟨Z1182,(R Z5114 u86 86),Z1182,Z1182⟩,⟨(R u106 Z2182 106),(R Z6094 u52 52),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3088,(R Z6915 u52 52),Z3088,Z3088⟩⟩,⟨⟨Z387,(R Z4308 u90 90),(R (R Z7566 u52 52) u64 64),Z387⟩,⟨(R Z1420 u32 32),(R (R (R Z5293 u48 48) u112 112) u115 115),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2321,(R (R Z6346 u64 64) u80 80),Z2321,Z2321⟩,⟨Z3351,Z7057,Z3351,Z3351⟩⟩,⟨⟨(R u78 Z628 78),(R (R Z4596 u48 48) u112 112),(R (R Z7704 u64 64) u95 95),(R u78 Z628 78)⟩,⟨(R u106 Z1749 106),(R (R Z5492 u48 48) u112 112),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2728 53),Z6545,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3577,(R Z7168 u52 52),Z3577,Z3577⟩⟩,⟨⟨Z943,(R (R Z4932 u15 15) u115 115),(R Z7822 u64 64),Z943⟩,⟨Z1961,(R Z5809 u115 115),Z1961,Z1961⟩,⟨Z2905,(R Z6762 u52 52),Z2905,Z2905⟩,⟨Z3789,(R Z7281 u52 52),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3854,(R Z7353 u95 95),(R u1 Z11 1)⟩,⟨(R u68 Z1010 68),(R (R Z5004 u15 15) u103 103),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1998,(R (R Z5848 u48 48) u112 112),Z1998,Z1998⟩,⟨(R u121 Z2934 121),(R Z6827 u52 52),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4175 u86 86),(R Z7475 u80 80),(R u1 Z176 1)⟩,⟨(R u121 Z1276 121),(R (R (R Z5175 u48 48) u86 86) u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2216,(R Z6168 u64 64),Z2216,Z2216⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6970 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u106 Z470 106),Z4374,(R (R Z7604 u64 64) u95 95),(R u106 Z470 106)⟩,⟨Z1490,(R Z5339 u90 90),Z1490,Z1490⟩,⟨(R u106 (R u78 Z2393 78) 106),Z6409,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨Z3415,(R Z7094 u64 64),Z3415,Z3415⟩⟩,⟨⟨(R u78 Z698 78),(R (R Z4665 u48 48) u112 112),Z7743,(R u78 Z698 78)⟩,⟨(R u4 Z1827 4),(R (R Z5568 u48 48) u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2753,Z6606,Z2753,Z2753⟩,⟨Z3637,(R Z7199 u80 80),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3881,(R Z7403 u80 80),(R u65 Z29 65)⟩,⟨(R Z1070 u86 86),(R Z5059 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R Z2081 u103 103) u112 112),Z5962,(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u57 Z2951 57),Z6859,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z228,Z4222,Z7506,Z228⟩,⟨Z1346,(R Z5207 u90 90),Z1346,Z1346⟩,⟨Z2238,(R Z6234 u80 80),Z2238,Z2238⟩,⟨(R Z3234 u64 64),(R Z7003 u95 95),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z543,Z4478,(R Z7651 u64 64),Z543⟩,⟨Z1566,(R (R (R Z5399 u48 48) u90 90) u112 112),Z1566,Z1566⟩,⟨(R (R Z2451 u103 103) u112 112),Z6466,(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,⟨Z3473,Z7122,Z3473,Z3473⟩⟩,⟨⟨(R (R (R (R Z779 u8 8) u14 14) u15 15) u32 32),(R Z4708 u115 115),(R Z7762 u64 64),(R (R (R (R Z779 u8 8) u14 14) u15 15) u32 32)⟩,⟨(R u53 Z1874 53),(R (R Z5690 u48 48) u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2807 53),(R Z6669 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3692,Z7228,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z4093 u15 15) u48 48) u112 112),(R Z7431 u80 80),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1155,(R Z5088 u86 86),Z1155,Z1155⟩,⟨(R u106 Z2166 106),(R Z6028 u64 64),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z3015 57),Z6890,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z328,(R (R Z4270 u90 90) u103 103),(R Z7536 u95 95),Z328⟩,⟨(R Z1392 u95 95),(R Z5264 u103 103),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2293 u112 112),(R Z6302 u80 80),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R u96 Z3303 96),(R (R Z7036 u52 52) u64 64),(R u96 Z3303 96),(R u96 Z3303 96)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4534 u103 103) u115 115),(R (R Z7687 u52 52) u64 64),(R u68 Z581 68)⟩,⟨(R u1 Z1663 1),Z5450,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2710,Z6510,Z2710,Z2710⟩,⟨Z3545,Z7146,Z3545,Z3545⟩⟩,⟨⟨Z885,(R (R (R Z4915 u15 15) u86 86) u114 114),(R Z7801 u52 52),Z885⟩,⟨Z1931,(R (R (R Z5737 u48 48) u103 103) u112 112),Z1931,Z1931⟩,⟨(R Z2883 u64 64),(R Z6730 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩,⟨Z3754,Z7252,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4128 u86 86) u90 90),(R Z7449 u80 80),(R u68 Z160 68)⟩,⟨(R (R Z1203 u8 8) u32 32),(R Z5135 u86 86),(R (R Z1203 u8 8) u32 32),(R (R Z1203 u8 8) u32 32)⟩,⟨(R u106 Z2186 106),Z6106,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3096,(R Z6934 u80 80),Z3096,Z3096⟩⟩,⟨⟨(R u1 Z398 1),(R Z4326 u103 103),(R Z7576 u52 52),(R u1 Z398 1)⟩,⟨Z1429,(R (R Z5297 u48 48) u112 112),Z1429,Z1429⟩,⟨Z2344,Z6354,Z2344,Z2344⟩,⟨Z3357,(R Z7068 u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z633 78),Z4618,(R Z7721 u52 52),(R u78 Z633 78)⟩,⟨Z1771,(R Z5502 u115 115),Z1771,Z1771⟩,⟨(R u53 Z2736 53),Z6553,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3583,(R (R Z7172 u52 52) u64 64),Z3583,Z3583⟩⟩,⟨⟨(R Z966 u115 115),(R (R (R (R Z4945 u15 15) u48 48) u90 90) u112 112),(R Z7831 u64 64),(R Z966 u115 115)⟩,⟨Z1966,(R (R Z5819 u48 48) u112 112),Z1966,Z1966⟩,⟨Z2909,(R Z6783 u80 80),Z2909,Z2909⟩,⟨Z3805,(R Z7291 u64 64),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3861,(R Z7361 u64 64),(R u1 Z15 1)⟩,⟨(R u68 Z1016 68),(R (R (R Z5029 u15 15) u48 48) u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2036,(R (R Z5852 u48 48) u112 112),Z2036,Z2036⟩,⟨(R u121 Z2938 121),(R Z6839 u95 95),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z187 1),(R Z4182 u86 86),(R (R Z7484 u52 52) u80 80),(R u1 Z187 1)⟩,⟨(R Z1282 u90 90),(R (R Z5185 u86 86) u115 115),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2222,Z6182,Z2222,Z2222⟩,⟨(R Z3180 u64 64),(R Z6980 u52 52),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z509,(R (R Z4394 u48 48) u112 112),(R Z7622 u64 64),Z509⟩,⟨Z1498,(R (R Z5365 u90 90) u103 103),Z1498,Z1498⟩,⟨Z2413,Z6418,Z2413,Z2413⟩,⟨Z3422,Z7101,Z3422,Z3422⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R (R Z4670 u48 48) u112 112),(R Z7747 u64 64),(R (R u78 Z702 78) u80 80)⟩,⟨(R u68 Z1848 68),(R Z5573 u114 114),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2757 53),(R Z6622 u52 52),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3644,Z7203,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3885,(R (R Z7410 u64 64) u80 80),(R u65 Z33 65)⟩,⟨Z1093,(R Z5069 u86 86),Z1093,Z1093⟩,⟨(R u57 Z2099 57),Z5978,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z6867 u52 52),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R (R Z254 u8 8) u14 14),(R Z4230 u114 114),Z7512,(R (R Z254 u8 8) u14 14)⟩,⟨Z1363,Z5220,Z1363,Z1363⟩,⟨Z2242,Z6253,Z2242,Z2242⟩,⟨Z3243,(R (R Z7008 u64 64) u95 95),Z3243,Z3243⟩⟩,⟨⟨(R u4 Z548 4),(R Z4490 u114 114),(R Z7665 u52 52),(R u4 Z548 4)⟩,⟨(R (R Z1577 u15 15) u32 32),(R (R Z5405 u90 90) u114 114),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6474,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3495,(R Z7128 u95 95),Z3495,Z3495⟩⟩,⟨⟨(R (R (R (R Z784 u8 8) u14 14) u32 32) u48 48),Z4730,(R Z7766 u52 52),(R (R (R (R Z784 u8 8) u14 14) u32 32) u48 48)⟩,⟨(R u53 Z1885 53),Z5704,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2817 53),Z6678,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3722,Z7238,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4098 u15 15) u114 114),(R (R Z7435 u80 80) u95 95),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1165,(R Z5100 u86 86),Z1165,Z1165⟩,⟨(R u106 Z2174 106),Z6050,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z3037 121),(R Z6900 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z333 u103 103),(R (R (R Z4286 u48 48) u90 90) u112 112),(R Z7544 u52 52),(R Z333 u103 103)⟩,⟨Z1397,(R Z5279 u114 114),Z1397,Z1397⟩,⟨Z2304,(R (R Z6314 u80 80) u95 95),Z2304,Z2304⟩,⟨Z3317,Z7041,Z3317,Z3317⟩⟩,⟨⟨(R Z595 u80 80),(R Z4544 u103 103),Z7692,(R Z595 u80 80)⟩,⟨(R u65 Z1700 65),(R (R Z5474 u48 48) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2716 u114 114) u115 115),(R Z6526 u52 52),(R (R Z2716 u114 114) u115 115),(R (R Z2716 u114 114) u115 115)⟩,⟨Z3550,Z7152,Z3550,Z3550⟩⟩,⟨⟨(R (R (R Z915 u86 86) u90 90) u114 114),(R (R Z4921 u15 15) u90 90),(R Z7807 u64 64),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,⟨Z1939,Z5792,Z1939,Z1939⟩,⟨Z2894,Z6742,Z2894,Z2894⟩,⟨Z3776,(R Z7256 u64 64),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4146 u86 86) u103 103),(R (R Z7455 u80 80) u95 95),(R u68 Z164 68)⟩,⟨(R u96 Z1216 96),(R (R Z5145 u86 86) u103 103),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2190,Z6122,Z2190,Z2190⟩,⟨Z3100,(R (R Z6944 u52 52) u80 80),Z3100,Z3100⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4342 u48 48) u112 112),Z7582,(R u65 Z421 65)⟩,⟨(R Z1444 u90 90),(R Z5303 u115 115),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2348,(R Z6366 u95 95),Z2348,Z2348⟩,⟨Z3375,(R Z7075 u80 80),Z3375,Z3375⟩⟩,⟨⟨Z639,(R Z4630 u115 115),(R Z7728 u52 52),Z639⟩,⟨Z1788,Z5528,Z1788,Z1788⟩,⟨(R u117 Z2740 117),(R Z6561 u52 52),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3591,Z7177,Z3591,Z3591⟩⟩,⟨⟨Z970,(R Z4952 u15 15),Z7837,Z970⟩,⟨Z1972,Z5834,Z1972,Z1972⟩,⟨(R u57 Z2917 57),Z6793,(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z3823,(R Z7299 u80 80),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,(R Z7386 u52 52),(R u65 Z21 65)⟩,⟨(R u53 Z1032 53),(R (R (R Z5038 u15 15) u48 48) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R Z2055 u8 8) u48 48),(R Z5862 u114 114),(R (R Z2055 u8 8) u48 48),(R (R Z2055 u8 8) u48 48)⟩,⟨(R u121 Z2942 121),Z6843,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4190 u90 90),(R (R (R Z7488 u52 52) u64 64) u80 80),(R u65 Z207 65)⟩,⟨Z1302,(R Z5191 u86 86),Z1302,Z1302⟩,⟨Z2228,Z6194,Z2228,Z2228⟩,⟨Z3205,(R Z6990 u52 52),Z3205,Z3205⟩⟩,⟨⟨Z525,(R Z4400 u114 114),Z7637,Z525⟩,⟨Z1507,(R (R (R Z5383 u48 48) u90 90) u112 112),Z1507,Z1507⟩,⟨(R (R Z2425 u15 15) u48 48),Z6434,(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,⟨Z3428,(R Z7109 u95 95),Z3428,Z3428⟩⟩,⟨⟨Z744,(R Z4678 u114 114),(R Z7752 u52 52),Z744⟩,⟨(R u68 Z1857 68),Z5584,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2761 53),Z6634,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3677,Z7211,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4053 u15 15),(R Z7416 u80 80),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1130,(R (R Z5073 u86 86) u90 90),Z1130,Z1130⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5990,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z3001 57),Z6878,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z277 u86 86),Z4242,(R Z7522 u95 95),(R Z277 u86 86)⟩,⟨Z1375,Z5233,Z1375,Z1375⟩,⟨(R (R Z2268 u42 42) u48 48),Z6266,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R Z3260 u95 95),(R Z7021 u64 64),(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨(R u4 Z557 4),Z4510,(R Z7672 u64 64),(R u4 Z557 4)⟩,⟨(R u96 Z1647 96),(R (R Z5411 u90 90) u115 115),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2579,(R Z6490 u64 64),Z2579,Z2579⟩,⟨Z3503,(R Z7135 u52 52),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4905 u15 15) u86 86) u90 90),(R (R Z7781 u64 64) u95 95),(R u65 Z843 65)⟩,⟨(R u117 Z1907 117),(R (R (R Z5725 u48 48) u103 103) u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2821 53),(R Z6698 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3729,Z7244,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4110 u15 15),(R Z7441 u80 80),(R u4 Z145 4)⟩,⟨Z1178,(R (R Z5109 u86 86) u114 114),Z1178,Z1178⟩,⟨(R u106 Z2178 106),Z6077,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R (R Z3073 u52 52) u64 64),Z6906,(R (R Z3073 u52 52) u64 64),(R (R Z3073 u52 52) u64 64)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4294 u90 90) u115 115),(R Z7556 u64 64),(R u68 Z372 68)⟩,⟨Z1409,(R Z5286 u114 114),Z1409,Z1409⟩,⟨Z2316,(R Z6330 u80 80),Z2316,Z2316⟩,⟨Z3331,Z7049,Z3331,Z3331⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4590,(R Z7696 u64 64),(R (R Z622 u14 14) u15 15)⟩,⟨(R Z1734 u42 42),(R (R (R Z5488 u48 48) u112 112) u114 114),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2722 53),(R Z6534 u95 95),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3570,Z7160,Z3570,Z3570⟩⟩,⟨⟨Z935,(R Z4928 u15 15),(R Z7814 u64 64),Z935⟩,⟨Z1945,(R (R Z5798 u48 48) u112 112),Z1945,Z1945⟩,⟨Z2901,Z6750,Z2901,Z2901⟩,⟨Z3783,(R Z7270 u52 52),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z4161 u48 48) u86 86) u112 112),(R Z7461 u80 80),(R u68 Z168 68)⟩,⟨(R u96 Z1228 96),(R (R Z5160 u86 86) u115 115),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2195,(R Z6134 u95 95),Z2195,Z2195⟩,⟨Z3104,Z6956,Z3104,Z3104⟩⟩,⟨⟨(R u65 Z428 65),(R Z4350 u115 115),Z7590,(R u65 Z428 65)⟩,⟨Z1461,(R Z5313 u90 90),Z1461,Z1461⟩,⟨(R u106 Z2379 106),Z6377,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3382,(R (R Z7080 u52 52) u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u78 Z684 78),(R (R (R Z4650 u48 48) u112 112) u114 114),(R Z7733 u95 95),(R u78 Z684 78)⟩,⟨(R Z1813 u103 103),(R (R Z5552 u48 48) u112 112),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2744 117),(R Z6568 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3606,(R Z7189 u80 80),Z3606,Z3606⟩⟩,⟨⟨(R u4 Z982 4),(R Z4965 u15 15),(R Z7841 u64 64),(R u4 Z982 4)⟩,⟨Z1976,(R (R (R Z5840 u48 48) u112 112) u114 114),Z1976,Z1976⟩,⟨(R u57 Z2922 57),Z6801,(R u57 Z2922 57),(R u57 Z2922 57)⟩,⟨Z3829,Z7309,Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3839,(R Z7342 u64 64),(R u1 Z8 1)⟩,⟨(R u68 Z1004 68),(R Z4978 u15 15),(R (R Z7852 u52 52) u64 64),(R u68 Z1004 68)⟩,⟨Z1990,(R (R (R Z5845 u48 48) u112 112) u115 115),Z1990,Z1990⟩,⟨(R u121 Z2931 121),Z6818,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z4170 u86 86) u115 115),(R Z7468 u80 80),(R u68 Z173 68)⟩,⟨(R u57 Z1245 57),(R (R (R (R Z5172 u48 48) u86 86) u112 112) u114 114),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2208,Z6158,Z2208,Z2208⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6965,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4364,(R Z7599 u95 95),(R (R Z462 u14 14) u42 42)⟩,⟨Z1472,(R (R Z5334 u90 90) u114 114),Z1472,Z1472⟩,⟨(R u78 Z2384 78),(R Z6398 u64 64),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3390,Z7087,Z3390,Z3390⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4660 u48 48) u112 112),(R Z7738 u95 95),(R u78 Z695 78)⟩,⟨Z1818,Z5564,Z1818,Z1818⟩,⟨(R u117 Z2750 117),(R (R Z6598 u64 64) u95 95),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3632,(R Z7196 u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3878,(R Z7399 u80 80),(R u65 Z26 65)⟩,⟨(R u117 Z1065 117),(R (R Z5045 u15 15) u114 114),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R (R Z2078 u103 103) u112 112),Z5914,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u57 Z2947 57),(R Z6853 u95 95),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4210 u103 103),Z7501,(R u65 Z218 65)⟩,⟨Z1313,(R (R (R Z5201 u48 48) u90 90) u112 112),Z1313,Z1313⟩,⟨Z2235,Z6222,Z2235,Z2235⟩,⟨Z3211,Z6997,Z3211,Z3211⟩⟩,⟨⟨Z538,Z4416,Z7647,Z538⟩,⟨(R u78 Z1536 78),(R Z5395 u90 90),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R (R Z2448 u103 103) u112 112),Z6453,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3470,(R Z7117 u64 64),Z3470,Z3470⟩⟩,⟨⟨(R (R Z754 u80 80) u95 95),(R Z4702 u115 115),Z7759,(R (R Z754 u80 80) u95 95)⟩,⟨(R u68 Z1864 68),(R (R (R Z5687 u48 48) u112 112) u114 114),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2787 117),Z6654,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3689,(R Z7225 u52 52),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4078 u15 15) u103 103),(R Z7424 u80 80),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1143,(R (R Z5084 u86 86) u90 90),Z1143,Z1143⟩,⟨(R u121 Z2128 121),Z6014,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3012 57),Z6884,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z310,(R Z4254 u90 90),(R Z7529 u52 52),Z310⟩,⟨(R Z1389 u95 95),(R (R (R Z5261 u48 48) u103 103) u112 112),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2278,(R Z6292 u64 64),Z2278,Z2278⟩,⟨(R u96 Z3297 96),(R Z7030 u64 64),(R u96 Z3297 96),(R u96 Z3297 96)⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4526 u48 48) u103 103) u112 112),(R Z7681 u64 64),(R u4 Z566 4)⟩,⟨(R u96 (R (R Z1657 u80 80) u95 95) 96),(R (R Z5424 u48 48) u112 112),(R u96 (R (R Z1657 u80 80) u95 95) 96),(R u96 (R (R Z1657 u80 80) u95 95) 96)⟩,⟨(R Z2635 u52 52),(R Z6498 u95 95),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3538,(R (R Z7143 u52 52) u95 95),Z3538,Z3538⟩⟩,⟨⟨Z859,(R (R Z4912 u15 15) u86 86),(R (R Z7795 u64 64) u95 95),Z859⟩,⟨Z1925,(R (R (R Z5734 u48 48) u103 103) u112 112),Z1925,Z1925⟩,⟨Z2859,(R (R Z6712 u52 52) u64 64),Z2859,Z2859⟩,⟨Z3739,Z7249,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4124 u86 86),(R Z7446 u80 80),(R u4 Z157 4)⟩,⟨Z1186,(R (R (R Z5131 u48 48) u86 86) u112 112),Z1186,Z1186⟩,⟨(R u106 Z2183 106),(R Z6098 u64 64),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3092,(R Z6916 u64 64),Z3092,Z3092⟩⟩,⟨⟨(R u1 Z389 1),(R Z4310 u90 90),Z7568,(R u1 Z389 1)⟩,⟨(R u96 Z1425 96),(R (R Z5294 u48 48) u112 112),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2325,(R (R Z6348 u64 64) u80 80),Z2325,Z2325⟩,⟨Z3352,Z7062,Z3352,Z3352⟩⟩,⟨⟨(R u78 Z629 78),(R Z4598 u114 114),(R Z7710 u52 52),(R u78 Z629 78)⟩,⟨(R Z1761 u114 114),(R (R Z5493 u48 48) u112 112),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u53 Z2729 53),Z6546,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3579,(R Z7169 u64 64),Z3579,Z3579⟩⟩,⟨⟨Z944,(R Z4936 u15 15),(R Z7825 u52 52),Z944⟩,⟨Z1962,Z5816,Z1962,Z1962⟩,⟨Z2906,(R Z6763 u64 64),Z2906,Z2906⟩,⟨Z3791,(R Z7282 u64 64),Z3791,Z3791⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3858,Z7354,(R u1 Z12 1)⟩,⟨(R u68 Z1012 68),(R (R (R (R Z5005 u15 15) u48 48) u103 103) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2003,(R (R Z5849 u48 48) u112 112),Z2003,Z2003⟩,⟨(R u121 Z2935 121),(R Z6828 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4176 u86 86),(R Z7476 u80 80),(R u1 Z180 1)⟩,⟨(R u121 Z1277 121),(R (R (R Z5176 u48 48) u86 86) u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2219,Z6170,Z2219,Z2219⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6972,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z4378 u103 103),(R Z7617 u64 64),(R u106 (R u78 Z473 78) 106)⟩,⟨(R Z1495 u95 95),(R (R Z5352 u90 90) u103 103),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u78 Z2394 78),Z6410,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3417,Z7095,Z3417,Z3417⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R (R Z4666 u48 48) u112 112),Z7744,(R (R u78 Z699 78) u80 80)⟩,⟨(R u4 Z1831 4),(R (R Z5569 u48 48) u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2754 53),Z6610,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3639,(R (R Z7200 u52 52) u80 80),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3882,(R Z7405 u80 80),(R u65 Z30 65)⟩,⟨Z1087,(R Z5061 u86 86),Z1087,Z1087⟩,⟨(R Z2082 u112 112),Z5966,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z2953 57),Z6860,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z249 u8 8) u14 14),(R (R Z4226 u48 48) u112 112),Z7507,(R (R Z249 u8 8) u14 14)⟩,⟨Z1347,Z5213,Z1347,Z1347⟩,⟨Z2239,Z6238,Z2239,Z2239⟩,⟨(R Z3235 u64 64),(R Z7005 u95 95),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z544,(R (R Z4486 u48 48) u112 112),(R Z7656 u95 95),Z544⟩,⟨Z1568,(R (R (R Z5400 u48 48) u90 90) u112 112),Z1568,Z1568⟩,⟨(R (R Z2452 u103 103) u112 112),Z6469,(R (R Z2452 u103 103) u112 112),(R (R Z2452 u103 103) u112 112)⟩,⟨Z3475,Z7123,Z3475,Z3475⟩⟩,⟨⟨(R (R (R (R Z780 u8 8) u14 14) u15 15) u48 48),Z4714,Z7763,(R (R (R (R Z780 u8 8) u14 14) u15 15) u48 48)⟩,⟨(R u53 Z1877 53),(R (R Z5691 u48 48) u112 112),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2808 53),(R Z6670 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3696,Z7230,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z4094 u15 15) u48 48) u112 112),(R (R Z7432 u52 52) u80 80),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1156,(R Z5090 u86 86),Z1156,Z1156⟩,⟨(R u106 Z2169 106),Z6030,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z3026 121),Z6893,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R Z329 u103 103),(R (R Z4272 u90 90) u103 103),(R (R Z7538 u64 64) u95 95),(R Z329 u103 103)⟩,⟨(R Z1393 u95 95),(R Z5266 u103 103),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2295,(R Z6306 u80 80),Z2295,Z2295⟩,⟨(R u96 Z3305 96),Z7037,(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4536 u103 103) u115 115),(R Z7688 u95 95),(R u68 Z586 68)⟩,⟨(R u65 Z1689 65),(R (R (R Z5457 u48 48) u103 103) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2713 u114 114) u115 115),Z6514,(R (R Z2713 u114 114) u115 115),(R (R Z2713 u114 114) u115 115)⟩,⟨Z3546,Z7148,Z3546,Z3546⟩⟩,⟨⟨Z888,(R (R (R Z4916 u15 15) u86 86) u115 115),(R Z7802 u64 64),Z888⟩,⟨Z1933,(R Z5752 u103 103),Z1933,Z1933⟩,⟨(R (R Z2884 u52 52) u64 64),Z6734,(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩,⟨Z3756,Z7253,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4130 u86 86),(R Z7450 u80 80),(R u68 Z161 68)⟩,⟨(R (R Z1207 u8 8) u32 32),(R Z5136 u86 86),(R (R Z1207 u8 8) u32 32),(R (R Z1207 u8 8) u32 32)⟩,⟨(R u106 Z2187 106),(R Z6110 u80 80),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3097,(R Z6935 u80 80),Z3097,Z3097⟩⟩,⟨⟨(R u1 Z404 1),(R Z4328 u103 103),(R Z7577 u64 64),(R u1 Z404 1)⟩,⟨Z1430,(R (R Z5298 u114 114) u115 115),Z1430,Z1430⟩,⟨Z2345,Z6358,Z2345,Z2345⟩,⟨Z3359,(R Z7070 u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4622 u48 48) u112 112),(R Z7722 u64 64),(R u78 Z634 78)⟩,⟨Z1773,Z5505,Z1773,Z1773⟩,⟨(R u117 Z2737 117),Z6554,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3585,(R Z7173 u80 80),Z3585,Z3585⟩⟩,⟨⟨(R Z967 u115 115),(R (R (R Z4946 u15 15) u90 90) u114 114),(R (R Z7832 u52 52) u64 64),(R Z967 u115 115)⟩,⟨Z1968,(R (R Z5820 u48 48) u112 112),Z1968,Z1968⟩,⟨Z2910,(R Z6787 u80 80),Z2910,Z2910⟩,⟨Z3806,(R (R Z7292 u52 52) u64 64),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3862,(R (R Z7368 u52 52) u95 95),(R u1 Z16 1)⟩,⟨Z1018,(R Z5032 u15 15),Z1018,Z1018⟩,⟨Z2042,(R (R Z5856 u114 114) u115 115),Z2042,Z2042⟩,⟨(R u121 Z2939 121),Z6840,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z192 1),(R Z4183 u86 86),(R (R Z7485 u64 64) u80 80),(R u1 Z192 1)⟩,⟨Z1290,(R (R Z5186 u86 86) u115 115),Z1290,Z1290⟩,⟨Z2224,Z6186,Z2224,Z2224⟩,⟨(R Z3182 u64 64),(R Z6981 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4395 u48 48) u112 112),(R Z7631 u64 64),(R Z514 u15 15)⟩,⟨(R Z1499 u95 95),(R (R (R (R Z5366 u48 48) u90 90) u103 103) u112 112),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2415,Z6422,Z2415,Z2415⟩,⟨Z3424,Z7103,Z3424,Z3424⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4671 u48 48) u112 112),Z7749,(R u78 Z703 78)⟩,⟨(R u68 Z1851 68),(R Z5574 u114 114),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2758 53),(R Z6626 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3647,Z7204,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3886,(R Z7412 u80 80),(R u65 Z34 65)⟩,⟨Z1098,(R Z5070 u86 86),Z1098,Z1098⟩,⟨(R u57 Z2100 57),Z5982,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6871,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u78 Z256 78),(R Z4232 u114 114),(R Z7513 u95 95),(R u78 Z256 78)⟩,⟨Z1364,Z5221,Z1364,Z1364⟩,⟨Z2250,Z6254,Z2250,Z2250⟩,⟨Z3245,(R Z7015 u64 64),Z3245,Z3245⟩⟩,⟨⟨(R u4 Z551 4),(R Z4494 u115 115),(R Z7666 u64 64),(R u4 Z551 4)⟩,⟨(R (R Z1578 u15 15) u32 32),(R (R Z5406 u90 90) u114 114),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6478,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3498,Z7131,Z3498,Z3498⟩⟩,⟨⟨Z811,Z4731,(R Z7767 u64 64),Z811⟩,⟨(R u53 Z1888 53),(R (R (R Z5718 u48 48) u103 103) u112 112),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2818 53),(R Z6682 u52 52),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3725,Z7241,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4104 u15 15) u115 115),(R Z7437 u80 80),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1167,(R Z5101 u86 86),Z1167,Z1167⟩,⟨(R u106 Z2175 106),Z6061,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z3038 121),(R Z6902 u80 80),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4287 u48 48) u90 90) u112 112),(R Z7550 u52 52),(R u68 Z361 68)⟩,⟨Z1398,(R Z5280 u115 115),Z1398,Z1398⟩,⟨Z2308,(R Z6318 u80 80),Z2308,Z2308⟩,⟨Z3319,Z7042,Z3319,Z3319⟩⟩,⟨⟨Z599,(R Z4548 u103 103),Z7693,Z599⟩,⟨Z1706,(R Z5476 u115 115),Z1706,Z1706⟩,⟨(R Z2717 u115 115),(R Z6530 u64 64),(R Z2717 u115 115),(R Z2717 u115 115)⟩,⟨Z3563,(R Z7156 u52 52),Z3563,Z3563⟩⟩,⟨⟨(R (R (R Z916 u86 86) u90 90) u114 114),(R Z4922 u15 15),(R Z7810 u52 52),(R (R (R Z916 u86 86) u90 90) u114 114)⟩,⟨Z1941,Z5794,Z1941,Z1941⟩,⟨Z2895,Z6745,Z2895,Z2895⟩,⟨Z3778,(R Z7259 u95 95),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4148 u86 86) u103 103),(R (R Z7458 u80 80) u95 95),(R u68 Z165 68)⟩,⟨(R u96 Z1217 96),(R (R Z5146 u86 86) u103 103),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2191,Z6126,Z2191,Z2191⟩,⟨Z3101,(R (R Z6945 u64 64) u80 80),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4343 u48 48) u112 112),(R Z7586 u52 52),(R u65 Z422 65)⟩,⟨Z1447,(R Z5305 u115 115),Z1447,Z1447⟩,⟨Z2356,(R Z6368 u95 95),Z2356,Z2356⟩,⟨Z3376,(R Z7076 u80 80),Z3376,Z3376⟩⟩,⟨⟨Z641,Z4636,(R Z7730 u52 52),Z641⟩,⟨Z1789,(R (R (R Z5535 u48 48) u103 103) u112 112),Z1789,Z1789⟩,⟨(R u117 Z2741 117),(R Z6562 u52 52),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3593,Z7182,Z3593,Z3593⟩⟩,⟨⟨(R u4 Z973 4),(R Z4958 u15 15),(R Z7838 u52 52),(R u4 Z973 4)⟩,⟨Z1973,Z5837,Z1973,Z1973⟩,⟨(R u57 Z2918 57),Z6795,(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨Z3826,(R Z7301 u80 80),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R Z7387 u64 64),(R u65 Z22 65)⟩,⟨(R u53 Z1038 53),(R (R (R Z5039 u15 15) u48 48) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R Z2056 u8 8) u48 48),(R Z5863 u115 115),(R (R Z2056 u8 8) u48 48),(R (R Z2056 u8 8) u48 48)⟩,⟨(R u121 Z2943 121),Z6844,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z208 65),Z4194,Z7491,(R u65 Z208 65)⟩,⟨Z1305,(R Z5192 u86 86),Z1305,Z1305⟩,⟨Z2230,Z6202,Z2230,Z2230⟩,⟨Z3206,(R Z6991 u64 64),Z3206,Z3206⟩⟩,⟨⟨Z526,(R Z4402 u115 115),(R Z7641 u52 52),Z526⟩,⟨Z1509,(R Z5388 u90 90),Z1509,Z1509⟩,⟨Z2439,(R Z6442 u52 52),Z2439,Z2439⟩,⟨Z3430,Z7112,Z3430,Z3430⟩⟩,⟨⟨Z746,(R Z4682 u114 114),(R Z7753 u64 64),Z746⟩,⟨(R u68 Z1859 68),Z5586,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2762 53),Z6638,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3682,(R Z7213 u52 52),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4056 u15 15),(R Z7417 u80 80),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1132,(R (R Z5076 u86 86) u90 90),Z1132,Z1132⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5998,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z3002 57),(R Z6880 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z281,Z4246,Z7525,Z281⟩,⟨Z1377,Z5234,Z1377,Z1377⟩,⟨(R u106 Z2270 106),Z6270,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3261 u95 95),Z7023,(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4518 u103 103),Z7674,(R u4 Z560 4)⟩,⟨(R u96 Z1650 96),(R Z5413 u90 90),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R Z2581 u52 52),(R Z6491 u64 64),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3505,(R Z7136 u64 64),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4906 u15 15) u86 86),(R (R Z7785 u52 52) u95 95),(R u65 Z845 65)⟩,⟨(R u117 Z1914 117),(R Z5728 u103 103),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2822 53),(R Z6702 u52 52),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3733,Z7245,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4114 u15 15),(R (R Z7442 u52 52) u80 80),(R u4 Z150 4)⟩,⟨(R Z1179 u95 95),(R Z5111 u86 86),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u106 Z2179 106),Z6078,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R (R Z3074 u52 52) u64 64),Z6907,(R (R Z3074 u52 52) u64 64),(R (R Z3074 u52 52) u64 64)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4298 u90 90),Z7561,(R u68 Z373 68)⟩,⟨Z1410,Z5288,Z1410,Z1410⟩,⟨Z2318,(R Z6334 u80 80),Z2318,Z2318⟩,⟨Z3335,(R Z7051 u52 52),Z3335,Z3335⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R Z4593 u48 48) u112 112),(R Z7699 u95 95),(R (R Z623 u14 14) u15 15)⟩,⟨(R Z1736 u42 42),(R (R (R Z5489 u48 48) u112 112) u115 115),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2723 53),Z6537,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3572,(R Z7161 u52 52),Z3572,Z3572⟩⟩,⟨⟨Z938,(R Z4929 u15 15),(R (R Z7817 u52 52) u64 64),Z938⟩,⟨Z1948,(R (R Z5799 u48 48) u112 112),Z1948,Z1948⟩,⟨Z2902,Z6752,Z2902,Z2902⟩,⟨Z3784,(R Z7271 u64 64),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z4162 u48 48) u86 86) u112 112),(R Z7462 u80 80),(R u68 Z169 68)⟩,⟨(R Z1231 u86 86),(R Z5164 u86 86),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2196,Z6138,Z2196,Z2196⟩,⟨Z3105,(R Z6957 u52 52),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z430 65),(R Z4352 u115 115),Z7591,(R u65 Z430 65)⟩,⟨Z1464,(R (R (R Z5320 u48 48) u90 90) u112 112),Z1464,Z1464⟩,⟨(R u106 Z2380 106),Z6378,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3384,(R (R Z7081 u64 64) u80 80),Z3384,Z3384⟩⟩,⟨⟨(R u78 Z685 78),(R (R (R Z4652 u48 48) u112 112) u114 114),(R Z7734 u95 95),(R u78 Z685 78)⟩,⟨(R (R Z1814 u103 103) u115 115),Z5556,(R (R Z1814 u103 103) u115 115),(R (R Z1814 u103 103) u115 115)⟩,⟨(R u117 Z2745 117),(R Z6570 u95 95),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3609,(R Z7190 u80 80),Z3609,Z3609⟩⟩,⟨⟨(R u4 Z984 4),(R (R (R Z4972 u15 15) u48 48) u112 112),(R (R Z7842 u52 52) u64 64),(R u4 Z984 4)⟩,⟨Z1982,(R (R (R Z5841 u48 48) u112 112) u114 114),Z1982,Z1982⟩,⟨(R u57 Z2926 57),Z6803,(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨Z3830,Z7310,Z3830,Z3830⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34621 ok34621)

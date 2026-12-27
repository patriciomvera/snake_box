import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s23021 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1144031961552699420) (lf 155653) (lf 155653)) (node (lf 3959808043) (lf 124805710217254) (lf 3959808043) (lf 3959808043)) (node (lf 135804653084887) (lf 122056796930084) (lf 135804653084887) (lf 135804653084887)) (lf 2072801)) (node (node (lf 1646761) (lf 11677384750) (lf 1646761) (lf 1646761)) (node (lf 1098977826827436180) (lf 7231790286609372577804) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122610245099679) (lf 122060556337232) (lf 122610245099679) (lf 122610245099679)) (lf 3359035)) (node (node (lf 1728659) (lf 117660227125306) (lf 1728659) (lf 1728659)) (node (lf 98530627489893313900199942) (lf 122060555796494) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 909411) (lf 3391859)) (node (node (lf 157232310509590) (lf 1022424876948422668) (lf 157232310509590) (lf 157232310509590)) (node (lf 44535523106831) (lf 122055857405974) (lf 44535523106831) (lf 44535523106831)) (lf 2007267) (lf 638983))) (node (node (node (lf 1204359) (lf 102265185058846) (lf 1204359) (lf 1204359)) (node (lf 90673421238059478307651596) (lf 114357464334384) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 53332287348761) (lf 1044956070969933862) (lf 53332287348761) (lf 53332287348761)) (lf 3244301)) (node (node (lf 42334217805837) (lf 138550143057966) (lf 42334217805837) (lf 42334217805837)) (node (lf 1532083) (lf 76969840869388) (lf 1532083) (lf 1532083)) (lf 15101321433) (lf 3375437)) (node (node (lf 47832447049751) (lf 139651667968076) (lf 47832447049751) (lf 47832447049751)) (node (lf 7047028805) (lf 1044916484389994516) (lf 7047028805) (lf 7047028805)) (lf 1663147) (lf 3441023)) (node (node (lf 10625756950164884619280) (lf 124809469083662) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 114912656949392) (lf 999917874599100438) (lf 114912656949392) (lf 114912656949392)) (lf 7852564533) (lf 1035951068658057312))) (node (node (node (lf 1351813) (lf 95669054717996) (lf 1351813) (lf 1351813)) (node (lf 11142328842320922066958) (lf 15235530812) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1794139) (lf 120960775290928) (lf 1794139) (lf 1794139)) (lf 3326231)) (node (node (lf 81605370723245044590043142) (lf 9298122882434240004148) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 2089147) (lf 7674512145478718750734) (lf 2089147) (lf 2089147)) (lf 1892455) (lf 3227993)) (node (node (lf 3825410069) (lf 126458065109076) (lf 3825410069) (lf 3825410069)) (node (lf 5302231115) (lf 122055723286548) (lf 5302231115) (lf 5302231115)) (lf 1957999) (lf 954849991481524254)) (node (node (lf 810740302977712260) (lf 1022408384944848918) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14430134467) (lf 14764343328) (lf 14430134467) (lf 14430134467)) (lf 139654554501334) (lf 17046741118))) (node (node (node (lf 598041) (lf 116559775957036) (lf 598041) (lf 598041)) (node (lf 12550824099) (lf 124809469624400) (lf 12550824099) (lf 12550824099)) (node (lf 139103053766861) (lf 7674737355146901635140) (lf 139103053766861) (lf 139103053766861)) (lf 3326247)) (node (node (lf 5436088337) (lf 14630469686) (lf 5436088337) (lf 5436088337)) (node (lf 55531042086981) (lf 78069352497166) (lf 55531042086981) (lf 55531042086981)) (lf 1908841) (lf 3424613)) (node (node (lf 102265185779850) (lf 138553498501216) (lf 102265185779850) (lf 102265185779850)) (node (lf 121509793849485) (lf 936831191234117654) (lf 121509793849485) (lf 121509793849485)) (lf 7315529777) (lf 9060335670)) (node (node (lf 2751782949) (lf 15234203680) (lf 2751782949) (lf 2751782949)) (node (lf 119311307415701) (lf 120959432949792) (lf 119311307415701) (lf 119311307415701)) (lf 16980549853) (lf 117653515976732)))) (node (node (node (node (lf 548871) (lf 819228) (lf 548871) (lf 548871)) (node (lf 11611234467) (lf 936839988602601510) (lf 11611234467) (lf 11611234467)) (node (lf 135804250415255) (lf 120957285400612) (lf 135804250415255) (lf 135804250415255)) (lf 3416479)) (node (node (lf 2885787659) (lf 8265060175009817395246) (lf 2885787659) (lf 2885787659)) (node (lf 11437512781245968597014) (lf 8559955859918876213260) (lf 11437512781245968597014) (lf 11437512781245968597014)) (lf 9371954918371161194654) (lf 3522875)) (node (node (lf 83417800140907063963435012) (lf 138550948364346) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 963880284776317062) (lf 675621311724306452) (lf 963880284776317062) (lf 963880284776317062)) (lf 614443) (lf 3187075)) (node (node (lf 14966579351) (lf 124809334849548) (lf 14966579351) (lf 14966579351)) (node (lf 12322920481182758518798) (lf 122055857471510) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 2023635) (lf 14227767301))) (node (node (node (lf 1335435) (lf 10603839518) (lf 1335435) (lf 1335435)) (node (lf 95119165653132) (lf 15234203704) (lf 95119165653132) (lf 95119165653132)) (node (lf 12691792317210304249880) (lf 107756703416368) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3244303)) (node (node (lf 112711552835723) (lf 12080037940) (lf 112711552835723) (lf 112711552835723)) (node (lf 68723570860085) (lf 76969840934924) (lf 68723570860085) (lf 68723570860085)) (lf 15101305041) (lf 3490125)) (node (node (lf 118208171548823) (lf 14362001486) (lf 118208171548823) (lf 118208171548823)) (node (lf 13490512069) (lf 7674593213570546450452) (lf 13490512069) (lf 13490512069)) (lf 1024109) (lf 9060335621)) (node (node (lf 11208532131) (lf 1022408384810631188) (lf 11208532131) (lf 11208532131)) (node (lf 1728595) (lf 90163174998048) (lf 1728595) (lf 1728595)) (lf 16443416757) (lf 819205))) (node (node (node (lf 188423) (lf 98967589650476) (lf 188423) (lf 188423)) (node (lf 1071952929991475342) (lf 1022435875822960708) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1558312547387064394) (lf 14764441656) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3490079)) (node (node (lf 783705509597364358) (lf 126455917625396) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 17114292383) (lf 6124994650483552600078) (lf 17114292383) (lf 17114292383)) (lf 108203214782563297027211302) (lf 3359067)) (node (node (lf 5973155865) (lf 123159664394326) (lf 5973155865) (lf 5973155865)) (node (lf 14698520779) (lf 990906277163565076) (lf 14698520779) (lf 14698520779)) (lf 909359) (lf 10604306462)) (node (node (lf 30239724199971) (lf 1022425977131155478) (lf 30239724199971) (lf 30239724199971)) (node (lf 1744981) (lf 118753161838624) (lf 1744981) (lf 1744981)) (lf 1007675) (lf 94561624227868))) (node (node (node (lf 1253511) (lf 123156845821996) (lf 1253511) (lf 1253511)) (node (lf 33538930286629) (lf 1044959922616074328) (lf 33538930286629) (lf 33538930286629)) (node (lf 139103053717709) (lf 8560262135479863541828) (lf 139103053717709) (lf 139103053717709)) (lf 3522861)) (node (node (lf 14026940557) (lf 16912449590) (lf 14026940557) (lf 14026940557)) (node (lf 97926681115943860034904068) (lf 120955808972814) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 7047258185) (lf 3457383)) (node (node (lf 119859250872458) (lf 17046683748) (lf 119859250872458) (lf 119859250872458)) (node (lf 130306960662733) (lf 1044917583901622294) (lf 130306960662733) (lf 130306960662733)) (lf 1657385143260282928) (lf 12482723845)) (node (node (lf 3288670245) (lf 124809065988128) (lf 3288670245) (lf 3288670245)) (node (lf 8117540287063797563540) (lf 972891874627551264) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1720444884832141422) (lf 1135009369000722460)))) (node (node (node (node (lf 286739) (lf 17046683676) (lf 286739) (lf 286739)) (node (lf 26941055131685) (lf 1044959919260631078) (lf 26941055131685) (lf 26941055131685)) (node (lf 9076798002144061571270) (lf 1044926379994775590) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3178761)) (node (node (lf 13624254603) (lf 1135002771931119662) (lf 13624254603) (lf 13624254603)) (node (lf 1405154423445192728) (lf 999881590043754508) (lf 1405154423445192728) (lf 1405154423445192728)) (lf 1843297) (lf 3350935)) (node (node (lf 117110136283283) (lf 13690847308) (lf 117110136283283) (lf 117110136283283)) (node (lf 1035945575395639430) (lf 738671705165398036) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 2056429) (lf 3416479)) (node (node (lf 18144022470681) (lf 1022407284896333838) (lf 18144022470681) (lf 18144022470681)) (node (lf 5436465229) (lf 122055857504278) (lf 5436465229) (lf 5436465229)) (lf 1859763) (lf 1035945571099918422))) (node (node (node (lf 1597603) (lf 119857371365406) (lf 1597603) (lf 1597603)) (node (lf 1062944631225090188) (lf 124809065988152) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123709622509721) (lf 14764441648) (lf 123709622509721) (lf 123709622509721)) (lf 3277077)) (node (node (lf 918828891447050372) (lf 9371783757939645825076) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 33538661785629) (lf 972854491232043020) (lf 33538661785629) (lf 33538661785629)) (lf 843875) (lf 3244369)) (node (node (lf 963857191877664902) (lf 819278) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 14027399365) (lf 122055723188244) (lf 14027399365) (lf 14027399365)) (lf 7315693645) (lf 123151744991239)) (node (node (lf 29140078338083) (lf 1022424877485293588) (lf 29140078338083) (lf 29140078338083)) (node (lf 5704933395) (lf 91262686642208) (lf 5704933395) (lf 5704933395)) (lf 8523800663) (lf 15435874309))) (node (node (node (lf 1237127) (lf 837764093925867564) (lf 1237127) (lf 1237127)) (node (lf 11215841098488869093392) (lf 1022431477910601798) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14967070931) (lf 120959432949820) (lf 14967070931) (lf 14967070931)) (lf 3244321)) (node (node (lf 1140973581) (lf 12482723894) (lf 1140973581) (lf 1140973581)) (node (lf 13356277955) (lf 990874390923231246) (lf 13356277955) (lf 13356277955)) (lf 128108608413863) (lf 3490139)) (node (node (lf 118757524684948) (lf 139652339056726) (lf 118757524684948) (lf 118757524684948)) (node (lf 44535388872717) (lf 999917874464882708) (lf 44535388872717) (lf 44535388872717)) (lf 8523735119) (lf 810742494416699399)) (node (node (lf 88859811120682653817520134) (lf 138003474464790) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12544308434414017740820) (lf 107756703416352) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 2056379) (lf 1135001672419213340))) (node (node (node (lf 1253509) (lf 139649520484396) (lf 1253509) (lf 1253509)) (node (lf 93091568025198314593337380) (lf 639588115048153100) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1135028616763703500) (lf 999913479773749318) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 3211569)) (node (node (lf 10134659219) (lf 112162668904506) (lf 10134659219) (lf 10134659219)) (node (lf 918844288368394372) (lf 122055320633358) (lf 918844288368394372) (lf 918844288368394372)) (lf 15638249640) (lf 3457387)) (node (node (lf 33537319477261) (lf 1022395190134030348) (lf 33537319477261) (lf 33537319477261)) (node (lf 130306960629901) (lf 7674593214670058078230) (lf 130306960629901) (lf 130306960629901)) (lf 958515) (lf 13691297868)) (node (node (lf 7046832169) (lf 124805575999524) (lf 7046832169) (lf 7046832169)) (node (lf 9003002018649834291348) (lf 120960775290912) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 210015244697710) (lf 117653516173340)))) (node (node (node (node (lf 1204357) (lf 95668115193886) (lf 1204357) (lf 1204357)) (node (lf 33538393350157) (lf 124807723647024) (lf 33538393350157) (lf 33538393350157)) (node (lf 9076798002144061472918) (lf 120957419618342) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3293449)) (node (node (lf 1400971) (lf 119858445107246) (lf 1400971) (lf 1400971)) (node (lf 1414197357230645298) (lf 120955674558476) (lf 1414197357230645298) (lf 1414197357230645298)) (lf 193520556703776) (lf 3260741)) (node (node (lf 954862087049461892) (lf 123158993305676) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 5973286983) (lf 936830091722489876) (lf 5973286983) (lf 5973286983)) (lf 1958091) (lf 3539325)) (node (node (lf 53328528777241) (lf 936826794463068174) (lf 53328528777241) (lf 53328528777241)) (node (lf 101553310987325458780586000) (lf 7969930271034297679894) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 8389566565) (lf 14630469637))) (node (node (node (lf 303109) (lf 1144001175227236382) (lf 303109) (lf 303109)) (node (lf 26941189349391) (lf 124807723647036) (lf 26941189349391) (lf 26941189349391)) (node (lf 1008925627905638552) (lf 1044942872669356080) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3211543)) (node (node (lf 43432789811215) (lf 1135006070466002996) (lf 43432789811215) (lf 43432789811215)) (node (lf 11658617006051033448476) (lf 990906276626694156) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 57731139018789) (lf 3424597)) (node (node (lf 2214797335) (lf 117661971955796) (lf 2214797335) (lf 2214797335)) (node (lf 15638077641) (lf 882786895388966932) (lf 15638077641) (lf 15638077641)) (lf 7315497005) (lf 1105948)) (node (node (lf 99517413499043) (lf 124809334915092) (lf 99517413499043) (lf 99517413499043)) (node (lf 14698586323) (lf 3758489632) (lf 14698586323) (lf 14698586323)) (lf 7986667575) (lf 16912523388))) (node (node (node (lf 139271) (lf 9298077842039919706156) (lf 139271) (lf 139271)) (node (lf 3959873587) (lf 1044959921408114758) (lf 3959873587) (lf 3959873587)) (node (lf 123709890977997) (lf 122060286918716) (lf 123709890977997) (lf 123709890977997)) (lf 3162407)) (node (node (lf 2214731789) (lf 639030) (lf 2214731789) (lf 2214731789)) (node (lf 14161633475) (lf 120955808776206) (lf 14161633475) (lf 14161633475)) (lf 9076870068535266394278) (lf 3408225)) (node (node (lf 14698143883) (lf 138553095848026) (lf 14698143883) (lf 14698143883)) (node (lf 12249124497688531386380) (lf 1044957169273602068) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 16040911023) (lf 95666571755566)) (node (node (lf 1035920284480454790) (lf 124805575901216) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 121510599237829) (lf 14898659360) (lf 121510599237829) (lf 121510599237829)) (lf 1711436586065756220) (lf 837768490630152220))) (node (node (node (lf 1384593) (lf 98967723868206) (lf 1384593) (lf 1384593)) (node (lf 99517749035156) (lf 990869992742436876) (lf 99517749035156) (lf 99517749035156)) (node (lf 123710025195679) (lf 122060556255302) (lf 123710025195679) (lf 123710025195679)) (lf 3424567)) (node (node (lf 1237139) (lf 1135009369000886330) (lf 1237139) (lf 1237139)) (node (lf 1630279) (lf 990906276760911886) (lf 1630279) (lf 1630279)) (lf 15638003880) (lf 3408241)) (node (node (lf 1279055281669775372) (lf 1022407284762116108) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 8707854109071898132620) (lf 82467130572822) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 811059) (lf 123154362794062)) (node (node (lf 15637749925) (lf 1022435873675477028) (lf 15637749925) (lf 15637749925)) (node (lf 12618104419007622332438) (lf 127558113624096) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 2089199) (lf 14227767324))))) (node (node (node (node (node (lf 90119) (lf 14630469660) (lf 90119) (lf 90119)) (node (lf 3959775267) (lf 124805710315558) (lf 3959775267) (lf 3959775267)) (node (lf 122610110881943) (lf 1044925280483147812) (lf 122610110881943) (lf 122610110881943)) (lf 17047716064)) (node (node (lf 7379454317793767374980) (lf 102266258800686) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 134152566636692) (lf 7674512144379207122956) (lf 134152566636692) (lf 134152566636692)) (node (lf 140202699612319) (lf 1044956073788506192) (lf 140202699612319) (lf 140202699612319)) (lf 3391803)) (node (node (lf 1220629) (lf 119859250413626) (lf 1220629) (lf 1220629)) (node (lf 98531217785703672605851654) (lf 1044956069359321102) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 909387) (lf 3424627)) (node (node (lf 157232310509582) (lf 1022425976460066828) (lf 157232310509582) (lf 157232310509582)) (node (lf 12322920481182758551622) (lf 936831191234314262) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 2007251) (lf 1105998))) (node (node (node (lf 1335431) (lf 918821190637289502) (lf 1335431) (lf 1335431)) (node (lf 90673421238057828838834188) (lf 124809065988144) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 103971162662587912732344344) (lf 4026990640) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3260685)) (node (node (lf 80999653353768227677749252) (lf 139649654702126) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1532075) (lf 936825693676109836) (lf 1532075) (lf 1532075)) (lf 15101321425) (lf 3391821)) (node (node (lf 84022336846697872777953286) (lf 14227767374) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 5973352521) (lf 738671706776043540) (lf 5973352521) (lf 5973352521)) (lf 9224444023323630321834) (lf 3473791)) (node (node (lf 10625756950164750401552) (lf 1044959917650018318) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 123159329734800) (lf 122060555862038) (lf 123159329734800) (lf 123159329734800)) (lf 7852433461) (lf 15033475168))) (node (node (node (lf 1613957) (lf 6862999537914772619308) (lf 1613957) (lf 1613957)) (node (lf 96218744414351) (lf 127558583386172) (lf 96218744414351) (lf 96218744414351)) (node (lf 1558312547387064394) (lf 14899970096) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3490077)) (node (node (lf 96217938911371) (lf 119858847760436) (lf 96217938911371) (lf 96217938911371)) (node (lf 1433759) (lf 990873291411587086) (lf 1433759) (lf 1433759)) (lf 57731273252903) (lf 3277145)) (node (node (lf 5972893717) (lf 138552693194836) (lf 5972893717) (lf 5972893717)) (node (lf 6107537483) (lf 1044916484390223892) (lf 6107537483) (lf 6107537483)) (lf 909415) (lf 963857190736281630)) (node (node (lf 810742502000967812) (lf 124804636540950) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14430134419) (lf 14898561056) (lf 14430134419) (lf 14430134419)) (lf 1024123) (lf 17046683655))) (node (node (node (lf 598057) (lf 117659287601196) (lf 598057) (lf 598057)) (node (lf 12550824083) (lf 1044959922079203408) (lf 12550824083) (lf 12550824083)) (node (lf 123709890928845) (lf 8560181070686570725444) (lf 123709890928845) (lf 123709890928845)) (lf 3375405)) (node (node (lf 5436219409) (lf 15033172022) (lf 5436219409) (lf 5436219409)) (node (lf 97926090784102505085681668) (lf 936826793187737614) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 7047274597) (lf 3457381)) (node (node (lf 119857371824266) (lf 139653010145376) (lf 119857371824266) (lf 119857371824266)) (node (lf 121510062301381) (lf 972859988789952534) (lf 121510062301381) (lf 121510062301381)) (lf 7047094321) (lf 1089590)) (node (node (lf 3288670247) (lf 124807723647008) (lf 3288670247) (lf 3288670247)) (node (lf 121510330671253) (lf 936857579513495584) (lf 121510330671253) (lf 121510330671253)) (lf 16980484317) (lf 442396)))) (node (node (node (node (lf 155659) (lf 138546787418140) (lf 155659) (lf 155659)) (node (lf 12550774955) (lf 1022431475763118118) (lf 12550774955) (lf 12550774955)) (node (lf 122609976631495) (lf 122056797028388) (lf 122609976631495) (lf 122609976631495)) (lf 3449251)) (node (node (lf 9597722763) (lf 112161863598126) (lf 9597722763) (lf 9597722763)) (node (lf 11437512780695877238806) (lf 675616913946230796) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1144037465621479582) (lf 3195197)) (node (node (lf 83418980732527781374738436) (lf 139650460008506) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1035937878814244998) (lf 7674521155976508391444) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 109412288176133264657432618) (lf 3219847)) (node (node (lf 1302671) (lf 124809469067276) (lf 1302671) (lf 1302671)) (node (lf 12322920480632667160590) (lf 1044917583901818902) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 2023603) (lf 14228168788))) (node (node (node (lf 1597579) (lf 1144001175227056158) (lf 1597579) (lf 1597579)) (node (lf 129753983303844) (lf 124807723647032) (lf 129753983303844) (lf 129753983303844)) (node (lf 123709622509781) (lf 108856349261872) (lf 123709622509781) (lf 123709622509781)) (lf 3178773)) (node (node (lf 112711552868493) (lf 837768491972378676) (lf 112711552868493) (lf 112711552868493)) (node (lf 33539064438813) (lf 120955674755084) (lf 33539064438813) (lf 33539064438813)) (lf 15101272273) (lf 3408207)) (node (node (lf 118208171532435) (lf 14630469710) (lf 118208171532435) (lf 118208171532435)) (node (lf 14027399367) (lf 990883187419037716) (lf 14027399367) (lf 14027399367)) (lf 893005) (lf 126452897726469)) (node (node (lf 12013838499) (lf 124804502257684) (lf 12013838499) (lf 12013838499)) (node (lf 5839167571) (lf 90163711868960) (lf 5839167571) (lf 5839167571)) (lf 138554908508340) (lf 1089636))) (node (node (node (lf 319495) (lf 9297969755648862617644) (lf 319495) (lf 319495)) (node (lf 3288719405) (lf 124809335308356) (lf 3288719405) (lf 3288719405)) (node (lf 14967087323) (lf 14898659384) (lf 14967087323) (lf 14967087323)) (lf 3522847)) (node (node (lf 783713206245908614) (lf 138550545711156) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 17114194079) (lf 675618013457858574) (lf 17114194079) (lf 17114194079)) (lf 135805726957799) (lf 3391835)) (node (node (lf 10268893333) (lf 14362116182) (lf 10268893333) (lf 10268893333)) (node (lf 14698504387) (lf 999913476418306068) (lf 14698504387) (lf 14698504387)) (lf 8523735143) (lf 1134993976576671774)) (node (node (lf 56628540203047) (lf 1022431474689376278) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933972254741) (lf 14764408864) (lf 48933972254741) (lf 48933972254741)) (lf 2072827) (lf 837764092583575580))) (node (node (node (lf 1384583) (lf 11543543852) (lf 1384583) (lf 1384583)) (node (lf 33538930286613) (lf 15235530972) (lf 33538930286613) (lf 33538930286613)) (node (lf 1008927827197329612) (lf 122060556238916) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3359023)) (node (node (lf 114358941237388) (lf 17046683702) (lf 114358941237388) (lf 114358941237388)) (node (lf 117111747289283) (lf 122055320600590) (lf 117111747289283) (lf 117111747289283)) (lf 7047258153) (lf 3342697)) (node (node (lf 981886983952547978) (lf 138553901154406) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 121510062301325) (lf 990882088041611286) (lf 121510062301325) (lf 121510062301325)) (lf 974965) (lf 12483338298)) (node (node (lf 3825541157) (lf 15235514400) (lf 3825541157) (lf 3825541157)) (node (lf 9003002018649834406036) (lf 120960238354464) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1720444884832141422) (lf 1144016568389681180)))) (node (node (node (node (lf 548899) (lf 1144052852273938460) (lf 548899) (lf 548899)) (node (lf 26941055131661) (lf 15234170928) (lf 26941055131661) (lf 26941055131661)) (node (lf 8191327264458147414166) (lf 120957419585574) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3211529)) (node (node (lf 1171595) (lf 1144009971320078382) (lf 1171595) (lf 1171595)) (node (lf 1405154423310975000) (lf 76969035431948) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 53332287299617) (lf 3547567)) (node (node (lf 117110136316053) (lf 116561923440716) (lf 117110136316053) (lf 117110136316053)) (node (lf 1646665) (lf 81367081943060) (lf 1646665) (lf 1646665)) (lf 1941707) (lf 3441021)) (node (node (lf 53328528793629) (lf 124804099604494) (lf 53328528793629) (lf 53328528793629)) (node (lf 5436465225) (lf 990900779739562006) (lf 5436465225) (lf 5436465225)) (lf 1728691) (lf 14362001413))) (node (node (node (lf 7158066364012550996100) (lf 9371927861033094037534) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129753983254668) (lf 15235514424) (lf 129753983254668) (lf 129753983254668)) (node (lf 123709622493385) (lf 14898659376) (lf 123709622493385) (lf 123709622493385)) (lf 3293461)) (node (node (lf 918828891648401540) (lf 112162266251316) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 68723570810925) (lf 120955674787852) (lf 68723570810925) (lf 68723570810925)) (lf 1892579) (lf 3260753)) (node (node (lf 963857191810515078) (lf 16912449614) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 14564270277) (lf 81367887446036) (lf 14564270277) (lf 14564270277)) (lf 7315693613) (lf 229381)) (node (node (lf 29140078370853) (lf 1022425976996937748) (lf 29140078370853) (lf 29140078370853)) (node (lf 6107619411) (lf 120957419438112) (lf 6107619411) (lf 6107619411)) (lf 8523800631) (lf 15436128358))) (node (node (node (lf 1368199) (lf 102266124582956) (lf 1368199) (lf 1368199)) (node (lf 1466419) (lf 1022435875957178438) (lf 1466419) (lf 1466419)) (node (lf 14967070923) (lf 120960238354492) (lf 14967070923) (lf 14967070923)) (lf 3277089)) (node (node (lf 2214731791) (lf 13690830902) (lf 2214731791) (lf 2214731791)) (node (lf 13624713411) (lf 999881590177972238) (lf 13624713411) (lf 13624713411)) (lf 135805726941383) (lf 3539291)) (node (node (lf 12550660243) (lf 123159932829786) (lf 12550660243) (lf 12550660243)) (node (lf 12249124497688531386436) (lf 8560262109091584475156) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 8523735087) (lf 11543814188)) (node (node (lf 88859811120685952419553286) (lf 124809469149206) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 121510599237843) (lf 114354578489376) (lf 121510599237843) (lf 121510599237843)) (lf 2072701) (lf 1144008871808172060))) (node (node (node (lf 1384581) (lf 6862999539014284247086) (lf 1384581) (lf 1384581)) (node (lf 93091568025196665124454420) (lf 639588116121894924) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1135030266232471756) (lf 8560226107782356140102) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3244337)) (node (node (lf 1220755) (lf 963872580610670650) (lf 1220755) (lf 1220755)) (node (lf 954873085387358340) (lf 990900779202691086) (lf 954873085387358340) (lf 954873085387358340)) (lf 128108541313192) (lf 3506539)) (node (node (lf 33537050976269) (lf 1022398488668962828) (lf 33537050976269) (lf 33537050976269)) (node (lf 8707854109071898132676) (lf 7969741119849947774998) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 974931) (lf 13690830855)) (node (node (lf 7046897705) (lf 124805576065060) (lf 7046897705) (lf 7046897705)) (node (lf 1761367) (lf 122060286918688) (lf 1761367) (lf 1761367)) (lf 1720444884832141422) (lf 6711525404)))) (node (node (node (node (lf 1335429) (lf 9371729702649489375262) (lf 1335429) (lf 1335429)) (node (lf 33538124849165) (lf 124807857881136) (lf 33538124849165) (lf 33538124849165)) (node (lf 9076798001593970114710) (lf 122056931246118) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326217)) (node (node (lf 1663115) (lf 9298140893534214635566) (lf 1663115) (lf 1663115)) (node (lf 1414197357230645290) (lf 122055186186252) (lf 1414197357230645290) (lf 1414197357230645290)) (lf 123710025212121) (lf 3342661)) (node (node (lf 954862087250813060) (lf 13691027532) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 7047028807) (lf 972858889278324756) (lf 7047028807) (lf 7047028807)) (lf 1958059) (lf 3359103)) (node (node (lf 53328528777233) (lf 1022431474152505358) (lf 53328528777233) (lf 53328528777233)) (node (lf 123709085556937) (lf 990906277297782806) (lf 123709085556937) (lf 123709085556937)) (lf 8389566549) (lf 14630821978))) (node (node (node (lf 565253) (lf 126454441230366) (lf 565253) (lf 565253)) (node (lf 26941189316623) (lf 124808529051708) (lf 26941189316623) (lf 26941189316623)) (node (lf 977398781112287384) (lf 1044943972181000240) (lf 977398781112287384) (lf 977398781112287384)) (lf 3227927)) (node (node (lf 43433863667727) (lf 116560312827956) (lf 43433863667727) (lf 43433863667727)) (node (lf 11658900734476825231388) (lf 999913475881435148) (lf 11658900734476825231388) (lf 11658900734476825231388)) (lf 107598678076773038304280644) (lf 3408215)) (node (node (lf 3825410071) (lf 119860995244116) (lf 3825410071) (lf 3825410071)) (node (lf 15638143177) (lf 936830091722719252) (lf 15638143177) (lf 15638143177)) (lf 16980484301) (lf 86870478733342)) (node (node (lf 99517413531813) (lf 124809469132820) (lf 99517413531813) (lf 99517413531813)) (node (lf 14295916739) (lf 4026925088) (lf 14295916739) (lf 14295916739)) (lf 17114783975) (lf 16912449543))) (node (node (node (lf 204807) (lf 1008900880974069804) (lf 204807) (lf 204807)) (node (lf 12550840499) (lf 1022435876628267088) (lf 12550840499) (lf 12550840499)) (node (lf 139103322218715) (lf 14899970108) (lf 139103322218715) (lf 139103322218715)) (lf 3227943)) (node (node (lf 3288473613) (lf 14227767350) (lf 3288473613) (lf 3288473613)) (node (lf 1613893) (lf 122055320403982) (lf 1613893) (lf 1613893)) (lf 8781695141208057757862) (lf 3490145)) (node (node (lf 14698373279) (lf 139652607492186) (lf 14698373279) (lf 14698373279)) (node (lf 12249124496039062568972) (lf 82466593570838) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 17114718383) (lf 11678031918)) (node (node (lf 1035923583082487942) (lf 124805710135328) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 134705007239381) (lf 127550328635424) (lf 134705007239381) (lf 134705007239381)) (lf 1711436586065690684) (lf 12080021532))) (node (node (node (lf 1646737) (lf 9297969756748374245422) (lf 1646737) (lf 1646737)) (node (lf 134152566751396) (lf 999877191997177868) (lf 134152566751396) (lf 134152566751396)) (node (lf 140202833862871) (lf 990910679236673616) (lf 140202833862871) (lf 140202833862871)) (lf 3227961)) (node (node (lf 12013723795) (lf 954865382295502906) (lf 12013723795) (lf 12013723795)) (node (lf 47834058006599) (lf 999913476015652878) (lf 47834058006599) (lf 47834058006599)) (lf 909421) (lf 3457393)) (node (node (lf 1279055281468375052) (lf 124803965386764) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 8707854107422429315212) (lf 82467399008278) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 679987) (lf 9060515918)) (node (node (lf 1400875) (lf 124809335046180) (lf 1400875) (lf 1400875)) (node (lf 122610110882003) (lf 127558247841824) (lf 122610110882003) (lf 122610110882003)) (lf 2089183) (lf 1135023662652096540))))) (node (node (node (node (node (lf 155655) (lf 15033171996) (lf 155655) (lf 155655)) (node (lf 3959775243) (lf 1022424878693253158) (lf 3959775243) (lf 3959775243)) (node (lf 135804250415303) (lf 120957285367844) (lf 135804250415303) (lf 135804250415303)) (lf 3195139)) (node (node (lf 1138699) (lf 9297996778346138517550) (lf 1138699) (lf 1138699)) (node (lf 31339772698647) (lf 990873291277369356) (lf 31339772698647) (lf 31339772698647)) (node (lf 1144037465621479638) (lf 122060556402776) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3473723)) (node (node (lf 46731190542357) (lf 123157785346106) (lf 46731190542357) (lf 46731190542357)) (node (lf 98531217821732469624815622) (lf 1044957168870948878) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 909355) (lf 3252619)) (node (node (lf 157232243326990) (lf 1022431474018287628) (lf 157232243326990) (lf 157232243326990)) (node (lf 100949364581849158054887438) (lf 972859988790149142) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 2007219) (lf 138547525812302))) (node (node (node (lf 1597575) (lf 112160789856286) (lf 1597575) (lf 1597575)) (node (lf 95119232770189) (lf 15235514416) (lf 95119232770189) (lf 95119232770189)) (node (lf 12691760790363645214744) (lf 14764408880) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3293453)) (node (node (lf 81000833945388945089052676) (lf 9372080992216517935150) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 33539064504365) (lf 120955674689548) (lf 33539064504365) (lf 33539064504365)) (lf 123709890961617) (lf 3440973)) (node (node (lf 84023517438318590189256710) (lf 1144030862041055310) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 7047094345) (lf 7231862348601457147924) (lf 7047094345) (lf 7047094345)) (lf 1941613) (lf 3506559)) (node (node (lf 1335331) (lf 124804502126612) (lf 1335331) (lf 1335331)) (node (lf 123159329702032) (lf 1044956069896192022) (lf 123159329702032) (lf 123159329702032)) (lf 16980549845) (lf 15033491552))) (node (node (node (lf 1105927) (lf 7527082324569524437036) (lf 1105927) (lf 1105927)) (node (lf 11745419407) (lf 1022425980218163268) (lf 11745419407) (lf 11745419407)) (node (lf 190223699632210) (lf 127558113624112) (lf 190223699632210) (lf 190223699632210)) (lf 3359007)) (node (node (lf 6420178585566483398790) (lf 123157382692916) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 2089135) (lf 999880490666328078) (lf 2089135) (lf 2089135)) (lf 108203214782563847118798918) (lf 3293529)) (node (node (lf 3825475609) (lf 139652204838996) (lf 3825475609) (lf 3825475609)) (node (lf 6107553867) (lf 7674728321559367811092) (lf 6107553867) (lf 6107553867)) (lf 1040495) (lf 981871589245796382)) (node (node (lf 1368103) (lf 124804636573718) (lf 1368103) (lf 1368103)) (node (lf 14698569923) (lf 4026990624) (lf 14698569923) (lf 14698569923)) (lf 1040507) (lf 10603446300))) (node (node (node (lf 79791760605869320014184452) (lf 9298122878036193493036) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 837768498751226002) (lf 124809335472216) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 139103322218709) (lf 7969930296323065118788) (lf 139103322218709) (lf 139103322218709)) (lf 3440941)) (node (node (lf 9731956877) (lf 819254) (lf 9731956877) (lf 9731956877)) (node (lf 97926681079912863791333380) (lf 120955808907278) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7047274569) (lf 3506533)) (node (node (lf 119859250970770) (lf 15435874404) (lf 119859250970770) (lf 119859250970770)) (node (lf 130306155323589) (lf 120956345647126) (lf 130306155323589) (lf 130306155323589)) (lf 1657385143260479568) (lf 442375)) (node (node (lf 3825541159) (lf 124807857881120) (lf 3825541159) (lf 3825541159)) (node (lf 134704470204565) (lf 120959567183904) (lf 134704470204565) (lf 134704470204565)) (lf 1139548161054703836) (lf 139646432886812)))) (node (node (node (node (lf 286731) (lf 15435874332) (lf 286731) (lf 286731)) (node (lf 11611234443) (lf 1022435873809694758) (lf 11611234443) (lf 11611234443)) (node (lf 135804653068487) (lf 91263223595046) (lf 135804653068487) (lf 135804653068487)) (lf 3514795)) (node (node (lf 1155211) (lf 1008901980485697582) (lf 1155211) (lf 1155211)) (node (lf 11511025036863824265240) (lf 7674521151578461880332) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 1144037465621446814) (lf 3244349)) (node (node (lf 83418980840614172431630340) (lf 9372080998813587701818) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8486466154191170060422) (lf 990874391325884436) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1958125) (lf 3375485)) (node (node (lf 14966579343) (lf 1044959917515800588) (lf 14966579343) (lf 14966579343)) (node (lf 1712209) (lf 936831191234347030) (lf 1712209) (lf 1712209)) (lf 2056419) (lf 14227767303))) (node (node (node (lf 1335443) (lf 116558836432926) (lf 1335443) (lf 1335443)) (node (lf 1062944631225090188) (lf 124807857881144) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311441764553) (lf 114354578489392) (lf 119311441764553) (lf 119311441764553)) (lf 3195157)) (node (node (lf 774698310208405636) (lf 102266661453876) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 68723570860077) (lf 882782497342455820) (lf 68723570860077) (lf 68723570860077)) (lf 1013431976714764496) (lf 3457359)) (node (node (lf 711652314142883974) (lf 1144034160575987790) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 14564270279) (lf 81367887380500) (lf 14564270279) (lf 14564270279)) (lf 892973) (lf 98959536390151)) (node (node (lf 12013887651) (lf 124804502323220) (lf 12013887651) (lf 12013887651)) (node (lf 6107603027) (lf 90163980304416) (lf 6107603027) (lf 6107603027)) (lf 2023543) (lf 819207))) (node (node (node (lf 581639) (lf 11543167020) (lf 581639) (lf 581639)) (node (lf 3288719401) (lf 124809469526084) (lf 3288719401) (lf 3288719401)) (node (lf 14832853203) (lf 122059749982264) (lf 14832853203) (lf 14832853203)) (lf 3178785)) (node (node (lf 783713206178758790) (lf 139650057355316) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 139650460401822) (lf 7305586271203111387150) (lf 139650460401822) (lf 139650460401822)) (lf 135805324288199) (lf 3440987)) (node (node (lf 14563877015) (lf 126458199326806) (lf 14563877015) (lf 14563877015)) (node (lf 14698504331) (lf 8560226080294565445652) (lf 14698504331) (lf 14698504331)) (lf 7449927759) (lf 1144001175697211422)) (node (node (lf 88858040197222780681601030) (lf 1022435872735952918) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12544308436063486623812) (lf 14898626592) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 2089211) (lf 94563234840604))) (node (node (node (lf 1646727) (lf 126455380754476) (lf 1646727) (lf 1646727)) (node (lf 31339638464533) (lf 127558584336488) (lf 31339638464533) (lf 31339638464533)) (node (lf 1135030266232520916) (lf 7969930297422576746566) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3457327)) (node (node (lf 1204243) (lf 918836583800078394) (lf 1204243) (lf 1204243)) (node (lf 117111747322053) (lf 936826793187835918) (lf 117111747322053) (lf 117111747322053)) (lf 13282128667113555558440) (lf 3359083)) (node (node (lf 18143888187405) (lf 139653412798566) (lf 18143888187405) (lf 18143888187405)) (node (lf 130306155323533) (lf 999889287296352278) (lf 130306155323533) (lf 130306155323533)) (lf 958563) (lf 112159246368844)) (node (node (lf 7046766629) (lf 15235530784) (lf 7046766629) (lf 7046766629)) (node (lf 9002984002601856041108) (lf 122059749982240) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 210015244730486) (lf 13690830876)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94568603549726) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538393350181) (lf 15234203696) (lf 33538393350181) (lf 33538393350181)) (node (lf 9076798002144061571222) (lf 1044926379994841126) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3227913)) (node (node (lf 11476787339) (lf 116559910174766) (lf 11476787339) (lf 11476787339)) (node (lf 1531963) (lf 76969840738316) (lf 1531963) (lf 1531963)) (lf 193520556769360) (lf 3178821)) (node (node (lf 810731505810817156) (lf 117661435084876) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4899528773) (lf 81367618813972) (lf 4899528773) (lf 4899528773)) (lf 1941675) (lf 3473789)) (node (node (lf 53328528793625) (lf 1022424877082640398) (lf 53328528793625) (lf 53328528793625)) (node (lf 6510223439) (lf 999907978994302998) (lf 6510223439) (lf 6510223439)) (lf 9224480056518695862450) (lf 14362386518))) (node (node (node (lf 106501) (lf 123155906297886) (lf 106501) (lf 106501)) (node (lf 1433647) (lf 15235530808) (lf 1433647) (lf 1433647)) (node (lf 1008925627905638600) (lf 127550328635440) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3326229)) (node (node (lf 1171471) (lf 9298077846437966217268) (lf 1171471) (lf 1171471)) (node (lf 68723570810909) (lf 122055186415628) (lf 68723570810909) (lf 68723570810909)) (lf 1859779) (lf 3342673)) (node (node (lf 1253401) (lf 17046683726) (lf 1253401) (lf 1253401)) (node (lf 15638012101) (lf 972858889278521364) (lf 15638012101) (lf 15638012101)) (lf 8389501005) (lf 1089564)) (node (node (lf 55528894341157) (lf 1022431474555158548) (lf 55528894341157) (lf 55528894341157)) (node (lf 5839151123) (lf 122056931065888) (lf 5839151123) (lf 5839151123)) (lf 7986798679) (lf 15435874311))) (node (node (node (lf 1630343) (lf 9297996777246626889772) (lf 1630343) (lf 1630343)) (node (lf 3691421747) (lf 124809335324742) (lf 3691421747) (lf 3691421747)) (node (lf 9224371956933029675210) (lf 122059749982268) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3195173)) (node (node (lf 3288473615) (lf 117653516173366) (lf 3288473615) (lf 3288473615)) (node (lf 13624729795) (lf 78068547059726) (lf 13624729795) (lf 13624729795)) (lf 131407143297191) (lf 3318163)) (node (node (lf 14698143891) (lf 14630551642) (lf 14698143891) (lf 14698143891)) (node (lf 12248998395249496195084) (lf 122060555845652) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 7449731119) (lf 11543085063)) (node (node (lf 783718705347707014) (lf 138003608682518) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 121510330785941) (lf 118753161871392) (lf 121510330785941) (lf 121510330785941)) (lf 1711436586065756268) (lf 11677319196))) (node (node (node (lf 1646725) (lf 810743595673223214) (lf 1646725) (lf 1646725)) (node (lf 99517816152213) (lf 639588116927201292) (lf 99517816152213) (lf 99517816152213)) (node (lf 123710025195735) (lf 999917877820325958) (lf 123710025195735) (lf 123710025195735)) (lf 3309873)) (node (node (lf 12013707411) (lf 1008908577555464250) (lf 12013707411) (lf 12013707411)) (node (lf 954875284410613892) (lf 999907978457432078) (lf 954875284410613892) (lf 954875284410613892)) (lf 128108541313192) (lf 3285391)) (node (node (lf 1279039888305586188) (lf 1022399588180606988) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 8117504253868195217548) (lf 990883187553255446) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 974899) (lf 1135019265209892940)) (node (node (lf 11342766245) (lf 124805576097828) (lf 11342766245) (lf 11342766245)) (node (lf 48934106488855) (lf 1044953867785797664) (lf 48934106488855) (lf 48934106488855)) (lf 17114783967) (lf 639004)))) (node (node (node (node (lf 1597573) (lf 98966650126366) (lf 1597573) (lf 1597573)) (node (lf 90673421238059478307651620) (lf 114355853721648) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1777753) (lf 999913477626265638) (lf 1777753) (lf 1777753)) (lf 3178765)) (node (node (lf 1155085) (lf 123156980039726) (lf 1155085) (lf 1155085)) (node (lf 11585104750433446281258) (lf 1044912086343483404) (lf 11585104750433446281258) (lf 11585104750433446281258)) (lf 15101321437) (lf 3162439)) (node (node (lf 1237015) (lf 126457528238156) (lf 1237015) (lf 1237015)) (node (lf 5436416069) (lf 120956211429396) (lf 5436416069) (lf 5436416069)) (lf 1859787) (lf 3383707)) (node (node (lf 10625473221738958618640) (lf 1022435872199081998) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 123159329734856) (lf 999913476552523798) (lf 123159329734856) (lf 123159329734856)) (lf 8389566517) (lf 14630469639))) (node (node (node (lf 1155205) (lf 138549069316126) (lf 1155205) (lf 1155205)) (node (lf 11142328842871013457958) (lf 124809065988156) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 1008925627905540248) (lf 120960238354480) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3277079)) (node (node (lf 81604190059559036492267526) (lf 9371900851529957670964) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1532079) (lf 122060555780108) (lf 1532079) (lf 1532079)) (lf 107598678076773038304280612) (lf 3424599)) (node (node (lf 5972893719) (lf 123159530176596) (lf 5972893719) (lf 5972893719)) (node (lf 8560262142083443769540) (lf 972858889278554132) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16980484269) (lf 918821194462494750)) (node (node (lf 6641602578041397330052) (lf 1044959918052671508) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14295916691) (lf 114354578391072) (lf 14295916691) (lf 14295916691)) (lf 17114783959) (lf 16912539772))) (node (node (node (lf 598033) (lf 11543363628) (lf 598033) (lf 598033)) (node (lf 12148170915) (lf 124809335406672) (lf 12148170915) (lf 12148170915)) (node (lf 121510733455565) (lf 127558113624124) (lf 121510733455565) (lf 121510733455565)) (lf 3260711)) (node (node (lf 5435957261) (lf 981902372551442486) (lf 5435957261) (lf 5435957261)) (node (lf 46734412161093) (lf 1044913185855111182) (lf 46734412161093) (lf 46734412161093)) (lf 9076843046387410583718) (lf 3514795)) (node (node (lf 14698373267) (lf 15033204832) (lf 14698373267) (lf 14698373267)) (node (lf 12249124497688531337228) (lf 82467130441750) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 139654017630382) (lf 12080685108)) (node (node (lf 1035923583015338118) (lf 15234105376) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121510599237781) (lf 891820483057057824) (lf 121510599237781) (lf 121510599237781)) (lf 14020088513050675347516) (lf 1135006070465789980))) (node (node (node (lf 1384601) (lf 9371756733043346669614) (lf 1384601) (lf 1384601)) (node (lf 134152566751380) (lf 6051198665889813790732) (lf 134152566751380) (lf 134152566751380)) (node (lf 123710025162911) (lf 999917878491414608) (lf 123710025162911) (lf 123710025162911)) (lf 3277113)) (node (node (lf 14161207443) (lf 116560715481146) (lf 14161207443) (lf 14161207443)) (node (lf 47834057990211) (lf 990910674807488526) (lf 47834057990211) (lf 47834057990211)) (lf 893003) (lf 3482023)) (node (node (lf 1302559) (lf 124803965452300) (lf 1302559) (lf 1302559)) (node (lf 8707854109071898083468) (lf 936831191234248726) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 111830139851395718072385586) (lf 638981)) (node (node (lf 3154485291) (lf 124809469263908) (lf 3154485291) (lf 3154485291)) (node (lf 119311441748167) (lf 90163711967268) (lf 119311441748167) (lf 119311441748167)) (lf 2089213) (lf 117654455762972))))) (node (node (node (node (node (lf 286727) (lf 126450683117596) (lf 286727) (lf 286727)) (node (lf 11745468587) (lf 1022425978204897318) (lf 11745468587) (lf 11745468587)) (node (lf 119311441649815) (lf 1044925280483213348) (lf 119311441649815) (lf 119311441649815)) (lf 3227907)) (node (node (lf 1006739467) (lf 918829986730311726) (lf 1006739467) (lf 1006739467)) (node (lf 11437233557518980268054) (lf 999880490532110348) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 1008928926708973726) (lf 1044956074325377112) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3506491)) (node (node (lf 46732801187861) (lf 12483067962) (lf 46732801187861) (lf 46732801187861)) (node (lf 127008023044291) (lf 675621310113693716) (lf 127008023044291) (lf 127008023044291)) (lf 811083) (lf 3449251)) (node (node (lf 1302679) (lf 1022435872064864268) (lf 1302679) (lf 1302679)) (node (lf 12322920481182758551566) (lf 120956345843734) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 2023651) (lf 139647037456462))) (node (node (node (lf 1204363) (lf 9371864810638310735902) (lf 1204363) (lf 1204363)) (node (lf 130303739076749) (lf 127558583386160) (lf 130303739076749) (lf 130303739076749)) (node (lf 12691792317210438467608) (lf 127550328602672) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3162383)) (node (node (lf 81000834017453136398098436) (lf 963869282075590708) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 33539064504349) (lf 122055186317324) (lf 33539064504349) (lf 33539064504349)) (lf 15101305049) (lf 3457357)) (node (node (lf 84023517546404981246148614) (lf 1008923970718318670) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 7047159881) (lf 990882087907393556) (lf 7047159881) (lf 7047159881)) (lf 893029) (lf 3539327)) (node (node (lf 2617548835) (lf 1022407285298987028) (lf 2617548835) (lf 2617548835)) (node (lf 1008921229187940496) (lf 1044957169407819798) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 16980549813) (lf 1144037459715145824))) (node (node (node (lf 122887) (lf 7896017206044386557996) (lf 122887) (lf 122887)) (node (lf 131403384938639) (lf 1022431477776384068) (lf 131403384938639) (lf 131403384938639)) (node (lf 190223699632202) (lf 114354578489400) (lf 190223699632202) (lf 190223699632202)) (lf 3408159)) (node (node (lf 711647915559436422) (lf 12080414772) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 2089119) (lf 675618011578810382) (lf 2089119) (lf 2089119)) (lf 108203214782563847118798886) (lf 3342681)) (node (node (lf 5972959257) (lf 119861129461846) (lf 5972959257) (lf 5972959257)) (node (lf 5302214667) (lf 7674737328758622568468) (lf 5302214667) (lf 5302214667)) (lf 909391) (lf 1035914784774340638)) (node (node (lf 30239724216359) (lf 1022424877619511318) (lf 30239724216359) (lf 30239724216359)) (node (lf 14698569875) (lf 114354578456608) (lf 14698569875) (lf 14698569875)) (lf 1007707) (lf 810742494416699420))) (node (node (node (lf 1187975) (lf 119858310889516) (lf 1187975) (lf 1187975)) (node (lf 1482805) (lf 124809469689944) (lf 1482805) (lf 1482805)) (node (lf 139103322218701) (lf 8560226106682844512324) (lf 139103322218701) (lf 139103322218701)) (lf 3457325)) (node (node (lf 14026940559) (lf 15435874358) (lf 14026940559) (lf 14026940559)) (node (lf 97926681115941660810297348) (lf 122055320535054) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7047274537) (lf 3424615)) (node (node (lf 119859250970762) (lf 16912449636) (lf 119859250970762) (lf 119859250970762)) (node (lf 114912724033677) (lf 122055857274902) (lf 114912724033677) (lf 114912724033677)) (lf 1657385143260479536) (lf 139647037456438)) (node (node (lf 7046766631) (lf 124808529051680) (lf 7046766631) (lf 7046766631)) (node (lf 9003002018649834406084) (lf 122059078811680) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2089087) (lf 12482723868)))) (node (node (node (node (lf 548875) (lf 16912449564) (lf 548875) (lf 548875)) (node (lf 1417261) (lf 124809335062566) (lf 1417261) (lf 1417261)) (node (lf 122609976533143) (lf 91263492030502) (lf 122609976533143) (lf 122609976533143)) (lf 3383707)) (node (node (lf 11476770955) (lf 11677581358) (lf 11476770955) (lf 11476770955)) (node (lf 1405154423445291032) (lf 990874390789013516) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 1144036915530088606) (lf 3309885)) (node (node (lf 83418980840616371656237060) (lf 981896874993238092) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1035945575462789254) (lf 999881590580625428) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 1941731) (lf 3391869)) (node (node (lf 1826975) (lf 124804099473422) (lf 1826975) (lf 1826975)) (node (lf 53331750412365) (lf 120956345876502) (lf 53331750412365) (lf 53331750412365)) (lf 1859795) (lf 1008923973335646294))) (node (node (node (lf 1597587) (lf 117658348077086) (lf 1597587) (lf 1597587)) (node (lf 129753983303820) (lf 124808529051704) (lf 129753983303820) (lf 129753983303820)) (node (lf 123709622509769) (lf 118753161871408) (lf 123709622509769) (lf 123709622509769)) (lf 3227925)) (node (node (lf 918813498284261508) (lf 9297996781644673400884) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 68723570860061) (lf 936825693676208140) (lf 68723570860061) (lf 68723570860061)) (lf 827491) (lf 3490127)) (node (node (lf 963853893275631750) (lf 15033172046) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 15638012103) (lf 120956211560468) (lf 15638012103) (lf 15638012103)) (lf 8389501029) (lf 9060335644)) (node (node (lf 1351717) (lf 124804502355988) (lf 1351717) (lf 1351717)) (node (lf 5704933443) (lf 936838887815544864) (lf 5704933443) (lf 5704933443)) (lf 8523800679) (lf 1106020))) (node (node (node (lf 1171591) (lf 1144008871808253996) (lf 1171591) (lf 1171591)) (node (lf 3288719377) (lf 1044959921273897028) (lf 3288719377) (lf 3288719377)) (node (lf 14832853195) (lf 127558113624120) (lf 14832853195) (lf 14832853195)) (lf 3211553)) (node (node (lf 1187857) (lf 9372080995515052818484) (lf 1187857) (lf 1187857)) (node (lf 4765294659) (lf 7674521152677973508110) (lf 4765294659) (lf 4765294659)) (lf 135805324288167) (lf 3473755)) (node (node (lf 14563877013) (lf 138552827412566) (lf 14563877013) (lf 14563877013)) (node (lf 1679437) (lf 990910675210141716) (lf 1679437) (lf 1679437)) (lf 7449927727) (lf 1144001175831429150)) (node (node (lf 88859811084653856798556166) (lf 124809334931478) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12544308436063486623764) (lf 127550328602656) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 2056411) (lf 11543085084))) (node (node (node (lf 1187973) (lf 138550008840236) (lf 1187973) (lf 1187973)) (node (lf 33538661720085) (lf 127558584352872) (lf 33538661720085) (lf 33538661720085)) (node (lf 1135030266232520908) (lf 990906280519008326) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3506479)) (node (node (lf 1543675923) (lf 8265060181606887161914) (lf 1543675923) (lf 1543675923)) (node (lf 7822338331541218279556) (lf 120955809005582) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15638249672) (lf 3391851)) (node (node (lf 33537319477269) (lf 139654889193596) (lf 33537319477269) (lf 33537319477269)) (node (lf 121509793800333) (lf 7305658333195195957270) (lf 121509793800333) (lf 121509793800333)) (lf 958547) (lf 13690830853)) (node (node (lf 3825606697) (lf 127558583386144) (lf 3825606697) (lf 3825606697)) (node (lf 9003002017000365523092) (lf 1044949469739221024) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 210015244730478) (lf 1135019264605519900)))) (node (node (node (node (lf 1138821) (lf 9371720695450234617886) (lf 1138821) (lf 1138821)) (node (lf 26941055082509) (lf 16844816432) (lf 26941055082509) (lf 26941055082509)) (node (lf 9076770979996205891734) (lf 936839987327369254) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3260681)) (node (node (lf 13624270987) (lf 117659421818926) (lf 13624270987) (lf 13624270987)) (node (lf 11585104750433446281258) (lf 936825693675978764) (lf 11585104750433446281258) (lf 11585104750433446281258)) (lf 193520556769312) (lf 3195205)) (node (node (lf 954846693886673028) (lf 119860458373196) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 5436416071) (lf 81367887249428) (lf 5436416071) (lf 5436416071)) (lf 1958115) (lf 3506557)) (node (node (lf 53328528793617) (lf 1022425976594284558) (lf 53328528793617) (lf 53328528793617)) (node (lf 6510223437) (lf 8560181045397803286550) (lf 6510223437) (lf 6510223437)) (lf 2007157) (lf 14362402902))) (node (node (node (lf 172037) (lf 10604019742) (lf 172037) (lf 172037)) (node (lf 26941189349415) (lf 127558583386168) (lf 26941189349415) (lf 26941189349415)) (node (lf 8265118743802991411352) (lf 891820483057057840) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 3162391)) (node (node (lf 25840603766799) (lf 12080234548) (lf 25840603766799) (lf 25840603766799)) (node (lf 68723570745373) (lf 1044912086343712780) (lf 68723570745373) (lf 68723570745373)) (lf 1859747) (lf 3391829)) (node (node (lf 1677910037) (lf 1144052852273938510) (lf 1677910037) (lf 1677910037)) (node (lf 14564335817) (lf 120956211626004) (lf 14564335817) (lf 14564335817)) (lf 8389500973) (lf 229383)) (node (node (lf 88253503491431971867082756) (lf 1022435872601735188) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14430150867) (lf 1044926379994693664) (lf 14430150867) (lf 14430150867)) (lf 7986798647) (lf 16912449541))) (node (node (node (lf 57349) (lf 112161729380396) (lf 57349) (lf 57349)) (node (lf 3959857203) (lf 124809469542470) (lf 3959857203) (lf 3959857203)) (node (lf 123709890978005) (lf 120960775290940) (lf 123709890978005) (lf 123709890978005)) (lf 3309861)) (node (node (lf 5435957263) (lf 119852807864374) (lf 5435957263) (lf 5435957263)) (node (lf 14161600707) (lf 936826793187606542) (lf 14161600707) (lf 14161600707)) (lf 9076870068535266394310) (lf 3375457)) (node (node (lf 12550660235) (lf 126458467762266) (lf 12550660235) (lf 12550660235)) (node (lf 100344827885064449117683724) (lf 1044956069761974292) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 17114718439) (lf 1135001673023848492)) (node (node (lf 8486285992611741450374) (lf 1044959918186889238) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 117112149942421) (lf 14764441632) (lf 117112149942421) (lf 117112149942421)) (lf 14020088513050675347516) (lf 1135002771930857500))) (node (node (node (lf 1253521) (lf 8043591159733843034158) (lf 1253521) (lf 1253521)) (node (lf 134702322458773) (lf 7674485122781442850828) (lf 134702322458773) (lf 134702322458773)) (node (lf 140202833862875) (lf 8560262136579375169606) (lf 140202833862875) (lf 140202833862875)) (lf 3424565)) (node (node (lf 14161191059) (lf 12482887738) (lf 14161191059) (lf 14161191059)) (node (lf 954875284611965060) (lf 7969930266636251168782) (lf 954875284611965060) (lf 954875284611965060)) (lf 128108541313192) (lf 3375473)) (node (node (lf 1279055281669775380) (lf 124803965255692) (lf 1279055281669775380) (lf 1279055281669775380)) (node (lf 8707800064226900869260) (lf 999890386807996438) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 811091) (lf 117656804573262)) (node (node (lf 15637749927) (lf 1022424878559035428) (lf 15637749927) (lf 15637749927)) (node (lf 12618104419557713788950) (lf 14899970080) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 2089207) (lf 138546787237916)))) (node (node (node (node (lf 1138823) (lf 10603642910) (lf 1138823) (lf 1138823)) (node (lf 90673421184014633310388236) (lf 124808529051696) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 53332287348821) (lf 122060555993126) (lf 53332287348821) (lf 53332287348821)) (lf 3195149)) (node (node (lf 42333143965709) (lf 11677761582) (lf 42333143965709) (lf 42333143965709)) (node (lf 1414197357163462698) (lf 999889286625263628) (lf 1414197357163462698) (lf 1414197357163462698)) (lf 123710025179345) (lf 3342663)) (node (node (lf 30238650343447) (lf 138552156323916) (lf 30238650343447) (lf 30238650343447)) (node (lf 5973286981) (lf 122055723057172) (lf 5973286981) (lf 5973286981)) (lf 1859755) (lf 3408255)) (node (node (lf 87046200935750735069642768) (lf 124809334865934) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1008921229187940496) (lf 990910675344359446) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 7852564565) (lf 14630838362))) (node (node (node (lf 1220741) (lf 139648580960286) (lf 1220741) (lf 1220741)) (node (lf 11142328842871013457934) (lf 15235514428) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1008925627771322520) (lf 122059749982256) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3293463)) (node (node (lf 81605370723237347941498886) (lf 117659824472116) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1532063) (lf 1044956069225103372) (lf 1532063) (lf 1532063)) (lf 107598678076771388835266596) (lf 3211609)) (node (node (lf 2214797333) (lf 14227898452) (lf 2214797333) (lf 2214797333)) (node (lf 1663051) (lf 120956211658772) (lf 1663051) (lf 1663051)) (lf 15906480301) (lf 86870478929950)) (node (node (lf 774711505958748292) (lf 124804636344342) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 14698602707) (lf 118753161773088) (lf 14698602707) (lf 14698602707)) (lf 16577781975) (lf 17046683653))) (node (node (node (lf 335897) (lf 1135001672419491884) (lf 335897) (lf 335897)) (node (lf 12148170899) (lf 122059750137936) (lf 12148170899) (lf 12148170899)) (node (lf 139103053766869) (lf 127558247841852) (lf 139103053766869) (lf 139103053766869)) (lf 3309863)) (node (node (lf 3288604689) (lf 14362001462) (lf 3288604689) (lf 3288604689)) (node (lf 55531042054213) (lf 7674593210272011567118) (lf 55531042054213) (lf 55531042054213)) (lf 9076870067985174806694) (lf 3375461)) (node (node (lf 14698373259) (lf 126458870415456) (lf 14698373259) (lf 14698373259)) (node (lf 114912724082829) (lf 891795194289324054) (lf 114912724082829) (lf 114912724082829)) (lf 7315726417) (lf 12080701492)) (node (node (lf 1384489) (lf 15234170912) (lf 1384489) (lf 1384489)) (node (lf 134704738771141) (lf 936856480001851424) (lf 134704738771141) (lf 134704738771141)) (lf 16980549869) (lf 1144013269854748700))) (node (node (node (lf 1646745) (lf 963865983540707374) (lf 1646745) (lf 1646745)) (node (lf 1098977826827436180) (lf 666609713886167052) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 140202699612375) (lf 8560262142076933308496) (lf 140202699612375) (lf 140202699612375)) (lf 3309881)) (node (node (lf 1466515) (lf 8043744288718243676218) (lf 1466515) (lf 1466515)) (node (lf 56630687948871) (lf 999917874062229518) (lf 56630687948871) (lf 56630687948871)) (lf 892971) (lf 3539313)) (node (node (lf 18144022421519) (lf 124803965485068) (lf 18144022421519) (lf 18144022421519)) (node (lf 44535523139655) (lf 120956345778198) (lf 44535523139655) (lf 44535523139655)) (lf 2023669) (lf 1089614)) (node (node (lf 3959791659) (lf 1044959919126413348) (lf 3959791659) (lf 3959791659)) (node (lf 122610110881991) (lf 90163980402724) (lf 122610110881991) (lf 122610110881991)) (lf 2089185) (lf 14362001436))))))
set_option maxRecDepth 524288 in
private def p23021 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10e62f788cd0bf610e2688cd250a45340638886d899e304841454cb785fe1312377cd5b19e118362c2826107ce0bac01945ef8bde3442304c539014232da2f7c5530b8a1824324860d0e4a17ba304cd490c12230c40e87db0dde22fc45b8d0111511bbe21c8475118a22dc0c986a48c13154c2e285d11ae6232c6b886090d961bbc6a184451ada322c1d688ba9ae3154c2e28d709ae7154c2e28d5b0bdd35c638f85ee9adf0cd40414d6d8a4a14ec29e88b31092231c1a181fd095e142a6b3c8b30326359a6a4cd4902b6230a6a4c5531a9135ae3298d5f8c2e01926a5c6510cf71c1433d46c58d8a19fe36a867e9a5310ac6a54cf389a213d2307c60f0cc51d7e2a28cf28be31bc42854439887234a42f888c30872170c3af845708b222ec459859b0a6a1754386860f0e36357a3afcd110be2230c0af82bf0ebd35662cd88ba8ebf08d440e875f1ab135a6304870e9ac70e442b44d0b8b8e0d0c29a8d0a9ac317fc4664cf38b8e356c6798cf09a7f34fc35e4d4b876e10522f8c5c7087217c44658d5b0bfe233467885290a8a33ce36485e90c1e15ac6794d278e3a1b22678c5c7088e11142818d268be3180421ccd610fb6352c40e85f11186171c462819319e217f446685450bde1c6c38f860f0c121b5c3658499088a0e5c1d684388be3352c40e88c50fb6064c678875d1ac21184459815f0be2212405880a1153517c66b08cf10bc21184459845f1176358c6a5881d118a1f6c0c982a10be133662fe88cc8be3082c2e8875f0eba0574226844f1a4a33642ca85410bf216b446685f10e36183c36b8d6789320e3c45b4d658b8a17ba6b1cd4b103a23143ed819319e2149429e8849118e0284170839706ba1a8c30486d9093135866a5881d118a1f6c0c98bf69abf0b0446685ed115135762a885ee8bdb16cc2f64d5b8b861c6c38f860f0c121c343658d5c8db7183436d4bf580ca2fd41494cf19196170c6a5881d118a0b0446682bd10f2154c2f787250c1a19246788d5a9abb111c22284fd0ade17526adc183017622da6acc8b7019a02ec5804d5781f204ca6aac8cd1aa722a46a8c5450be5352e6a582c91199353e2a888b69a9715146a54d4d8b4a0faa6a5c15b118635262e388a90b6617a438f86090d96111c1a288b69a8f107c1fb4d458bfa232a6a1c445088e0eb41a18439917611a44594435886a01fc21c441987760ef40194413883216242094d418aa617ca69fc7070e4134f62e285af0a9617aa264c4b109911bb630786ed0a151b4630686d09a7714d469cc5c50886175469bc70d0c1e1b2438d8caa88870d142a885c50ad615bc2f483a3088534d638886ca9a67026c0ae834b006534c62f483a387461b2a697c02f02c534b62ca82d981360b6408080329a5714f41154d298c02232a373c6e70e41349e2b985e89a4b12d425b80329a4714ec2ed88ca9a4316c42f44d1f8e2a347637e86a69a37183c683c71b1a0e17a268cc52d07220d0405083589a13323437b466b8a5a34242b3866b0e3a1bda68bc53f19a9345609083f89a171c7c30486cb0e36183c3868d0b0ba9344e2a285e89a230af443c4d0f99d61c6a686c599118d342e2b784488dcf1c1c3734d0983fa092c11e4c939926142a683c5b31151341628586cf0dfa1bc2681c4ff0a1215a411c83869a03056c40e80bb19ff04840c24cfd8402096414f4cfb8a5233e62e185d499ef138c4634cf5919a17a62e285e899e71c342ea4cf183261f6a677c71b0e3a1a82676c6c919d71c74386466d8dfa19b2674c66d0dfa1c8a673c1d50ab20762672c05303aa156464e4291852201945fac67d0c2f1bd430b428385a20c2a13cc04103ea06a40e040f784f2161414140f581ee03d42ca440186560e821fdc3fb080216525f7cbef17ea0c945f44bef864e0c8c5f74ce3896613542914ce1835206fa66fc27903f213d266ec27d0b520bca66dc4b505e1336666a85230b9e05aa5f1c1f504552f765ee8317062a2f7a5eecbe3063a2f7266bc9e5062e279a66ac5d10416148a669c0f3022933460b081630546114c291440d840e14fc1a48522881710342058594999f0cac1d24ccd820200f408b8ccb8772058a664c4b30b9a16ec2ca4cc7815a02bc662c53f0455330e19c84f6815b00f405646558e16195264ec1f500a606a40ec469d8e121a72341c29f030a191e34187110c8d17762e186810d0e183c306870d0da21114223856f09fa1772352c0bb03051996105822a8c1706d4158860a8be717142d985f28c170b842cf80a1095e12fc370860b0cca1a9464e850906b53306354850b0c1a1bca0acc15502b200ca65fc71d0d0132f62e282590b660a7c65085ea997732a424a4cb98e3a1b5a1d1c6090e3d0e761ce807b074532de1c7834106b132d62e286830d0e1824306871f0da217a42818446993b14e464e4cb38a7a08ba64cc4af0b4214cc64c4cb184b60a02657c09d035e08c2656c41f092932ae2e28551068a17a42b984429953323436b4ca782420602652c59d0a6e0acc2eb4ca38b8a17b42f7856b09f6175a650c71f193f1c443414c9d8142088a64dc257052d32660da84be992f0e3c24a4c958b8a1b24365860f0c121c3438f85d509f617a2649c7110ddd324612c829c991f171c1d68442991b1c7438d4c8b8b4a1792644c45f08a913c610081ff108113be277808109e1) (ReplayFast.packedGroup 6 0x175a1f8cd351ad20fc26c6c1270c6e181a6c5c093018d355622e8d038772115267ac53519f133761008cdc99d733b467c4cdd855e175c668cd6d053533361a18448998f116422a4cb788d20bca64dc3450891323e34d86cc991303e4096471d8686111a388c4750e170efc22a470983fa17c2383c2d1061918361a18c8e84c7098c3064705831e334237ec0351aa91bee2aa8d028deb010c66e46838b921a0a1f8c5c307e119ae125866a8de700f466345b58b6a32da375c5c919351b760248cf48dab12c464446c78b8a33aa35bc08d19990a6e2e4829a897712bc25d4109806e0422262c4b1098906de01c81b685cb00ec17242e380760b8a173c03b05cd028e01a80a2814b00d405240a7806a029a093c049024d0496024812482470124091410d806e043205ec047017902fe02380be8183011c06041cf8096073a0e8c04b03a1073602581cc821f00dc08742e980760ba20e9c04b03a5042e01b810a860701341814305809a0c12180c04d06011a8e38886a28d671c4435b46458e3a191234cc6f50d31197637a865c8c471bd431146938dea1aca00ac7050029196e382865a8c771c1431d462f8e0a18ba334c6930cd1192e349864a8d531b7435446498dba1922321c6dd0c8517c637e85f08d731bf437d46778e0e19da34dc7070d711a46348869a8d6b1a44375469f8d221b1a34bc6910d691a3e348869e8d171b5434746758daa19d232fc6d50cbd195e36a86568c0b1c2c30246598e161a5a30dc70b0d15186638486588a171bcc28540658c360192309c61900c9184630980648c0f184403240158c0e0052302c60500291a2634486930e4e17a2365c71f0e221b2c2244d5d8b8a357214fc5c9053d0a662e48298853b172414e45db8b86176a223c5c7088d11162e384448893171c22444bd895e12f225fc4af097d182e29c860a9b0301546c04cf180a233c2672c1f519c9339e0298ce69917172c645428380aa0a0a695c20b1a55355e0288d569b1315446904ce183ea3382669c03f19a5075602981d483af014c0eb41d980a607620eec05303b90c3602a830c86230154188430b80aa0c2a184c05506110c3e02a830e83b7014c0ed41bf808206fa22ac5cf08a91a9e2e786a6816300f405840af807a02ba08cc03f0231045e01f8116822b00fc08a40c9809e0322066c04f0199137e25984de825f0144097413380a204ca098c0510261032e02780ca818b013c06240c7809e031a059c03d016504b6028812c823700fc08d44dd8966137226dc4b309b5136625984d889af12cc26b41bd808206f20e0c0410381070e02081c285e3010c17842ef80860bba17ac04305e90bce02182f285ef010c17b4ca58b8632922f2c5cb0bc91c3e020870e99b7010c66d4d87889605926c2c30d096a0b5c2ca43c187820f0c0194d83981e308c1428b7a9b030b541854d7f8aa602ec2f98ce9048135f629981b5043935ee02a84129af312dc28f81c1045935de1a0838f070d34065aa816d15791c3e03580230381153e00f802102c5072e258854f0b6e072a263cd010e1d072e0e584c68bd7170c2f5468182820a42307c60f0d0135d62cc852f0baf170c2eb46678dfa199a6b9c345191d35c617f8a568bb3170c2ec4c9b8402326a675c3b3088917ae2eb8ceb0bd51ab637e86ac87fb0ff42ca42978b92080414b4d0d9a1a01926aac0651a1a029a6a7c03f00860fb420e84948dc71bf43714c898a96131230ac7050c2a0192358c0650d6206da370c6e10e0e1c4a380c1a11912109a31bc7090c6d15f638887010af9348e1c08d1b87ea1dda35fc6bf0c5b1c2c3164d0d8c3e184a683c651034533d6077812499e3053409646798e0e19e265cc5a10e071c1c381857c8d831c1436046278e12189a644c6c10e0a194230fc70b0c3d314614282908d63195430946178852175603286170d85059e36087050d6105960b3802702c90fc6647859b09fa17521f4c3e90b060fc238dc19309311bc616b82d107cd1ba634486930da517b62e485ec8d93126465c86c88d7b16e467846af8e0e1af2353c3b9191117be36e86ae8bbf1a4c34445118dfa1ba221cc439119a17bc45685c50a4a1a9c38d871d0e1a177c353871b0e3a1c3446384af0e461bf43788439119a151428888c30bde22b42e285250686142c0ff88490a7a343446546a7887235522efc8b30a7e14ec6918849055a232a288c439119a149428985110d4e14ec29e85e30bbe21242a28c5107723224683871d0d421bdc45988b706820e441ac83530ad20b6c10c83e718a612841ce4c5188722334353853d10921514463853b1166178c29288bb05c2167c6288601118a0e5c68d84af0dbe1a8425f821b06b9314646388b311760b843ae8c5105ee0cc46b98c528d4f10e446685ef115a149428985111196343438a86fd0d4e353c424853f118e180c45985451ae222fc1df847508aa115c3ed88bb055e0b8467a850906a635ce1c888b69a9f10e446685ef115a3434386871d055a07fc6a785eb8e361a042e28d730bd5353e21c8d4f119933d6386871d0d0210e446685ef115a171467a8d738aea0a7267ac71b087233d26b8c70d0e3a1c6c21c8d21119910e66a28439115a356c45482590b92343414c8d6d997e1c326adc2af0fb532462e48c909a1b17242928d0c9a9317242234d0d9a1a17526a1c6d70931)) (q (ReplayFast.packedGroup 6 0xbd24d4c4351df62012345c61312fe05b44d7461382de3bf215dca011df226a44d5804b05763b240b7856314290aee09f803701c2296415d83170d16184a77bc01f00ce02ba501ca63092629a24d4ca0314223bdc4d44f0393de279c2b189dc9e03022c0644eff97c6076277ec17112e53bee7788ef9092628f477b8a689403280451381e3142128060f881e714010aee15d8a429d9f0cb476749ab937a158c4d54ef99476298c4da8ef782de3b2215dc16f05753bd64f68ef394c2124c5334ef1936e124c4da4941896624fe49f84e3128133de0798118919333dc4644eef8d8610a2776ccd300d23ae2775c4b9118d3abe0a58eae9dd3009c0574ee78972278a772c13902493b8e026804913913b862c3858f096612d418584169dbf12cc25b81d89dbb27ac76dca5d0926299276cc4b71daf07e40e04ed593c60f2c4f44ed387661112768c4b507b20bca6bcc06f00f203a46bc4ecf896612d41ff830c9d9b0d8c765c33105e13ae601f8eb89d9312cc763c80909c62032762c33101d20d9c1d34ec3993e0a62338c6050ce13b064c4816d13713aae30a8eaa9d7f19d41284d7181d20e7a3d0c5870b1e12cc02880550f42106c3c78d710ef13af64ef89d904da269275dca5714ce0fd44e94eb981e63ade0468d249d6b01fc03e84f29d670f7470a4eb1868a111a679c32f19e517562ea84229d5f03c408a4ead865a10ea679c1f719e53aae32881a0910f137c6cc84d68b0b0e5c1ca888684c7117413142eb8a7e08c2131c01d04b6164c2c2826305d60fbc754c14f19a5302e55a8c0b042e30ca753c34908a93a960c7848a9b5712cc2df8daa9bf70fb41b783ea9b570edc6fd45b59b5617a2258c4b10b69345617c8d149d4733e46768c9a9b8f0d142948dc719f13a861df84109d3f06e47404d078c2a341a74ec46919153a6e22f8c8a9d3311d46634e978c42028a74ac0db04a2028c30f86709d2717a4282829c9d231b8c3674e8f85fe362439186ad07053a3638b85da9d17151429583970ac93a260ff829c9d0f162c13d4e858a52176a741c47508213a0612d827a9cff14a467c8599113d1bfe33486fe9cfb08cc11781b9041a00ca73dc2af0bb539e664685e89cef167415485d69ceb34242f44e73872e1252738cd090ac939be2cd8cf881fb03f407d85949cdb058415e80c49cd70f2c1bec0ef02190dd61be851306e90dc61b883610a4539a601a80dd0c0d0d961b282f09ccf1334202830c9ccb036401a804901de18443168e6382da042a347c68f0c8139861e582cf05c5397e0268049172913de27b8e5d80fa10f272dc123002207326aac3491aa939662bf858907d5395e286851906f1395629f8dee9ca7020403c83a499e303e46784e5186361852727c5130a4208aa726c53d06db169c2f2435f86be0db42914e4b83d600e4024813b1abd39260a180ef07ea049a723c4ab0879195e07f85948c4b00bc18444a581de042a13bc1ab038103d60fc802d01ea09dc0e041f583ea0752030c4a5087d0176030805d00c606dc32b86330c4a3916084800b01453816030805d001a00447024e43899a13d221bc3f3086d390607981169c0b028c702810a9c7f02340574e3d80fa13e271dc4ab073d38e616882f29c6f0f7408b4e3580ee10f21efc3df05e538ce04580e5018d38c62f48e2f99420a72716c08f1c5703a40574e29834e074426084f49adf010c6b74e27877e1052712c95d083e24fa711c5c70b8a256a710c5750539387e06a80d31779387607080d715a9386e01b803b00722c9261ec32314c51b9e5e08c41092630f21e0c3c108291b562d78d3d0dce1b52383c3290e0d38664de826f13fd385e2f085a505e60dca654cd651952126270ac14f02350f3e20f810707560f3a709c08d02c5384604981629c1f154c2f44e0d83da357a705c59b1b1d382620f84969c0f14c46f54e058c4618c21adc34306b5380e6af86c30849380629a85da9bff15cc28184489bfb07f411f4dfb8b5216526fcc33b09f137de0da85a109791bae15486ea9beb154c6b24df384020a7a6f8c207045d37be10385229bdb0eb42224deb85c212fa6f4c6731bcf19ec1494de58b7e1652283c5070891378e2a885f29bc3052c0964ddf8b661b3436887030e4a14042f94ddd8dce072a2dbc4b10b6e1c0a384c5550e11376e15a859d0bb108fe05d8555047d35ae6b5819c9bb3020403e843e9baf0b441f64dd5817615546bb4d47824216e41d58d469ba714841174dd184b20a626e7c14d026134460af815d054634426e6c07b05e134b62fc85f71a5a33526e5c32905e137261db83ea9b8f33b42234dc58b5209f26e1c2eb07cd370603b83a69b7f096c13e4ba1974205fc57f4dbd80ee10fa6ddc1ff0535098e1dc845d02be098a6dcc25b0b2936de36887251a2536d6297859919f136ce0dc822a87e30eb41f84cc78692331a0bcc64302f1325668785e887e3166c1f88c9508921c7c6d94d3f9a7e0fda6d9c5030bd136c636884449b5f1c7c6b48cf89b5b0ee41f34dab9a1e175a6d4c55909ad369e16883089b4b175c6b682989b47155c2dd832d0676135a6d0c5570b76137c26b8d9f83ee13e26cec52f1a71366e17883e69b3307dc0ea4d978b3633d2348c2e30d2201926cac3b905da11741f346bb9ad21aea33ac6750c25364e04980cc9b2333b42eb4d8f8a6e) (q (ReplayFast.packedGroup 6 0x3d607a8f3e8d1f00b4026804b18563d64607446d8876100c6194061879630bc0308c3081eb00bc50a8a1701ea30ac2368c290d1e0c7c18e8c2f19bf30b47928c328d1f03d4615868f0d2b0cbc1ffc02f07fe30ca347cc2f142e285407a8c2b08da30a41978b2d026e012408e803700be03b401681c104ce097c735862b0c6218dc30c8d5f019e337c26084d1181e360c09181d302fa02dc7a9446d865e009c0108019005a00bc78f84190382097c2d48e430b2903d65968137009200dc02f80ed004e008400c802d005e1a3c2368c2f01ea30a419a8f1f05e20f2420c81c104ce16a408683eb1bf618c41b18aa11abe0c0606e8c2c81eb04dc01b802d059e03d405cc3f50092017c07680270c5618c434e86371abe0c0478b80cf017218d60be8f4488db1a3c2368b2d026e012401b805f005a0cec31a8c29059e1bd4303869d0382371412f8cdf09821a5418246f5823a00b46c18bbb03aa034c7a3468f86320c546178635185111b601681c104be2cb42368c2f0c6a30a4167833b026e03b46e28cdf09821a3c34ac3f31ebd1a3e093868f060918d619d802d005e070412f86f488db04dc076802d005e392431c862d08da30a478f83c90382099c086446d9c9218e4316813701eb11b47354063826e012402f802706720cd46168c291cd21a54550405f805a077c07c8b7b184607ac0f98bff186a03d4197833b066a30ac6178c2900c62cb402f846d84ce0702031cc2303e630d40f58bff03ca303c0ef802d142a285c03140f5984607cc61a81eb17fe079460781df005a285450b846d00c7018c07a446d8c6a00bc61181f3186a3d3c78f8c29165a079460780f916f6099c12f827d19be15fc2c185a709a230ac02f8c2f1ebe106c61884a708d93d7e79b84349e9f18d46e2c25f1b8918d60168c2303d62ffc0ef81c086e308941b880ae80c7133c0ec405f87ea018c02f8e6b079618ac31886350d3a1a6434f8f4f08453d761b78c309eb705f47a08f449eb313440ec4f5783822ffa7aac493185a0cac1844f539b162b82236c44b08d93d460d181a102da3ccc5504f4f80c6077c1678301060a0b8c260838f09ea0ce46164f4d9e3e30a27a5cf3708793d261b780ae9e8f09145704f45818e2b827a1c34f06a202bc5504f4182fe3cfe07c8b7a9e7b0f241e582ef18513cee168832905dd3ce618b83009e6f12846194f35831a38ca799c17d02fe38cc5704f31811603940574f2f81e204ba3a6c74f0e9a020a796c08d0de53cae0798e369ca301347284f298032008404141ab83560992793c017003e020a791c1891e45391630f8e44886f012409b86070ba618dc1e48437024d0b4e16982f09e4b0cdc1ffc3ff06111a461b783d905dd024602682cf0d21023e04780910a453c8e2018dce9e4300dc0d1864f0ca218b430a800502151b1621486c505253c7e19a82f28ba700dc2e94f1d806e050c19185d286070b3c26183029e3703940564f19866e38ea34ac31300f61a54730834f015d3c5e1fa81249e230cbc2688d808cff0cd427c428d8cfe0a32706c039027a01241938e0c9c6f053c71b4eab81be3aaa6d3c3291b4d3c1601d831f1abd3be62d381c09dd7147c25b8f0d015e01e478249d787ea275a387c51f04623c3438780a91a493ade0498d2493e73bdc75b49a7934e27cc514826f1359336e069899a996f32346894be387ba3c3a4d7c9a5028627a24d5c26b028204224d4c4e312391ac63588a4f063a298a3d0c147027e26da2e9cd5f0c62042a15dc0e50116031208dc51f0a7a08bc29e851f0f422f8c03e807900d612d42c085e51e2232dc784811b0462161c2c784b3041e174c0468e3f1d723494233846906d603e421f8ef913560c2c20b82bb135226bc0b78eeb14511e8629e85810bca3c4466d806700d23c5c71f846708d211841b5843f0a9e063c3d04f178a7a3c3628f822e8f433bd43d04cdb8a7a336a4b8c171131a26044c38971064e07cc7864f15945205c44be4231808200f41184f118a7a01b40408cda9e1b00ec02380d317e9336e28f8591096e1604117822b1d723c4208dc53d0b02179408d84a719b63c4c2c8827d0a3e12dc117822b038201e403e8f0d087d3c4e0a783dd087d336e29e85810bca046c28f8591096e01ec03f808119b608bc11580af0382009c71b827c99b7020429e85810a3e164425b8cdb04fa3c160e0822a99b712d429e85810bca046c66d851d066e0ddc03f807b1e09336e1998cb6823714f42c085e519b6046a65bccb705e13c4613e81c099b7147c2c884b7096a1604117822b06de3bec66d827d01020702786ce9d1c7d3bae25984ef04d6290c51c8ed5879625024d7ca31147a09ac4db411b896613bc25b89e313de3bac78689411daa269408d8f0f03b226ba787c14b01e2045a786c4b30a7a160427789ef13c6277c4f48eeb008207cc18f803b0292163c74e83ed1e1e277428f822f1dee3c32787ceaf04f226ba786c26702220a4c692867d0116263c02380d51abd26be4ed84b309de27bc4ef89bf050a239427188e6919312cc46449a79e1a26bc13489a69e1b09ac13689f49dd727844ef85910b02276413d82691dd5046e03e81bb02353c2e51d849314793c2625984ee9e0f0dac05746b1864a0c8452341a7834e1ac2782c0f31c7e11a408b4efd8c2a18443108e458c5a391277dc3e306de) (ReplayFast.packedGroup 6 0x2cb401b8061185a03840318d5f0c7a3d6c36e406181e62cb409c80ed004e03040828ee50c7218b408583c900c202e461440618792003c03e808100c102e60078081005e06f4177409186be02ba007c0f3001d018e1898325062e30d46158a15142e0c741918c29185e0f7c7338594801f03e40074013809a341a007c00f186a018c617832700262cb402f80ed005e2dec02480b9012230a41e585d3033e0fcc1fa8c2b06120cac0e98c2c833f0c9c0cf409181722dec024800f186a018c617832700262cb401b805f01da09145dd8233021602443158c2d0c6e030436e4233864e0b8c122804904650b8e024803700be0cc461680e105c508ce6188327006e017c0178f3d04660d8c5508c2d01b2124c172cd5f0d86109a171c4931a0d091601783f307ea30ac1948308837b0d8c618419f82161afc21240b996f601240078063185e004c596819f18560fd45dd8c35185e0c9c013816d020a02e45508c31067a01ec7a4419f96f6009c0cf807b06560ca46168c291e8606f40e9c0e1177506f60318c2f165a0f2c024800f186a0c9c009803700be00b46af86110c62196473582e904ce12e47ab409181c202420cfcb7b0092003c61a8063185e0c9c0098b2d0c4a0fcc5dd80b9806e017c013802f02da04145508c31185a1904119809189261752031c06318560cb41ff40639e7e009c5968bbb00c630b40828013001e30d402f80ed005a285450b80c10122033c06c86f501a62a840918ae10c7e18e4611865f0c5a0424133826d17fe06f41128f01046a067c12380b8833f0cdc1af8e3a81232eec0318c2d0182009c5968105012103060be80c0820b05b45508c3101eb03a478340c1804e3d0457080a781ce031a031c0a700c502e660784c303a5029e0c78c328123013402f800f186a0c6c0098b2d006e35ac5dd4063809a017c0078c350636004c5968037177603846af86311ca21884076802f012201fc03b8c23017230a406085d3014e0f2403140c182da0302053cbbb01c2004c59680ed005a00bc084826704da2ffc0de820f014e03065508691186102e65968037009a003c61a831b00be004c07086110cb2009c05c4091965a00dc026800f186a0c6c02f8013177603843088659004e02447948333185202e61678f4305ca013402f800f186a0c6c0098b2d006e03846af86310c0e1a740768027005a285450b84b917fe07040df8267021205b45508c311c660dc4570838119ce0c0c607409180be003c61a8013165a00dc5dd80e11ca2194403d8091092203e47a88b7a81233cfc6198b2d00262eec0078c3506360384026803700be181c31b8e510ca22eec0708013165a00dc02f80ed005a3d446188d87057a07540488123032610da048c11d1b05018e1a782ee802702e4596400f965a02e4007806301ea2ffc59680ed004200640098c2f06762eec04880831e96033c07283f315c23d0406086dd1e7d030631c86370c5a1934085819f0792124421f409197760cec347803700be03b4016814d16f6308c13681090c5618c431386370c321a546158091020a1bd40ea8d5f046a09145708f4101820bec36e410581da0424315863717763ccc0914091981e360c7144013801e1a3c0318b2d00be03b40178091021618ac31886190d32041419c834f1eba30a418f8f051cc20b8c6158013065e33cc27a8c0f0982073c11a8bbb01a63c045704339965a018c347800f005e02440828ee886030ce427c410580be03b406780e91e3a30b2048c3c9079630a4618833506de0bba007cb2d00c61a3c5508091001e04146178143060213e2236c30918550c0602f80ed06260ce418085d2820b00bc19d83df185203e45bd813700be1a545dd8c2b062a3992007cb2d001e02e60a08c22801f2a8400780d91775003e550809100c603b4596868f00be00bc2e98313001e0d3c082831f01710416596806315420244007834f0d1e03b402f85d3062600bc617810518520bbc1ec8c30820b00bc18a831d19be30aa05cc2f11851003e34780ed00be174c189810b0c62188c013802f142a285c052800f010e2b8407c810101fe2dec2ca80b9185e399c6158317185a039c0c580c6817303b402f85d30626042c01b802f017230ac266830a81232cb401783c9012230bc1e58f4c81230f2403180f517fe2cb4618833b01222dec0a6846c812304dc01b80ed17760364048810904da308a048c0490676017c01786311abe1a546158315062e30a4616836305dd018e07a8b2d012204141e4803700be03b4013802f177605b45508c3101f219045bd804900c63ccc1198c2f0d2230a431a8c2d063a357c329863d1dca0fcc21a84911ea118d6074836b1c5a1bca119c3cb1e7a0dbc6144091965a00dc02f80ed004e18d407c8b7b026e2eec0b68aa118623ccc0488c2f046630ac3208dc506460c7c6168c2906c638aa6e2c137009200dc02f80ed005e357c329863d1dca0fcc7aa8f508c83033c0708e3f06d630b2119c04906320fd478b863d0c82357c34f819b084502465dd8f33026e012401b805f01da009c017869118521a546158315012202bc03b80cf1abe3cdc31e843d07e63b92048c315069e0dac04880e1185902e618c80b8845308a428a82328c6b3cfc031c33b185e050c19a8c29065e30ac1678339185a0c4c03d80ed004e0fd4031869d0c6e3ce478b83810c69)))) (q (q (ReplayFast.packedGroup 6 0xa5e12c82969ac714ac6b14fa38d4e144c64542d185a20bc27d0c3970a5615a27cfc5450ac90c1e24083069f3b173c259855908193e6e24886029f1316a41f383eb05da3e227ccc16f16193e5e115822f03723e5604680329e2f14d478b4f93895e14c47c8c5c90aa608042f84cb58b9207fc29685f08e17096465a870a9f1f0e5c38d4f8d82e20d6221bc397086d39ce39286db1ce53e2e19983ee8e170a7c28285090e153e2608980829f0f0b6c1f74f858b7e0a0a7bec3b70856104c20a857f0b7e0a0c1f64f6d83fe3db27bdc25909f6175c7bd8f7c9f07081c124417982f21a1a43dc2a710f53e062a981bc9bfb092c6fe4f558b7e1052183c3bf0b9e16fc6f28307082133461578cd11ea93dfe0c78f6e9efb13ec2da4f7b8e1a141465f8c909bcb12cc6f24f798e3e3dde6b48db481f703ec0994e05855a38127a0cf410bd13dd608382b1167d2ace05082b115653dce0c48d569b0f361c2224f71887e105a280c3ad04b21724280430784ba0c1c0ac4de5877e37927b7c34908c23d142c1845499e70aac6794f6d8a8a2bfa7b5c1ff15fd3da6016816091eb0e4447a4f678a5233e465bccb70e193d96344829e95c30abc7ac8f548a0f151457045018bda141c39085010e05382e0ff82ad1c1635b414e4e6b8b9207fc7354f63869211840824e6b868239aa7b0c6c7074634827afc5451a413d7604c81688a0f171c2f487210a0e1c7a2bcc2ab03fe14b42bc4f458a763d12718c553040238c27adc24b0acd34c62a98d308ddb15541a086ec9e1b0d14786451b8a3608ba70fce1d1c3e11527acc70d191a32fc7494f578aa217a27aac2af0bb10ce61a483389ea707041144e0b855a382a7a8cced1bd93d3e29385f09a0b34146b94e0583fe38127a6c481077e061c20a4f4b9e1e105a140c041007e0a02698cd310c193d1e368860c9e8b11842f245078e0634d42834f438a8a14a42da4f41874637b279fc5cd0ab6103274ecceb1ae538ee04c8e9c910f38ec4434f3d8aae135a6f7c53d023637ba660ccc1086d3ce61a483789e6f34741a94f33811e02c2792c32705c915e62bc829c9e4318942ca4f1d85c210da78dc32507313c5e1a085f09e1b15542f84f0780a6015426f465d8a4208b20e6c1cd0cba18f2782c08103ad3c061a183589dd70e4421b4ee9869a0d2c3128033037209ea768c3bf0b2930a62df8c289d33151c74c4bd1811a05a259ccbd102da2ce237fc6ff0ad13a7606081689c7b01fc71e4e9987221592716c4d91c5a137a748c33305dd3a3e020803d045105ae017816a8af315e42f84ae597822b940bf8b7e9d13028429c82209d0f2cfc559816d17ad39ae29c85f09cd305cc5eb4e6797222e260bf8af095d72f345758b889ac7151c6b14b9785fe2e5a730c59f05c239843064a8982de05c45444e65811e02ba731cddf02c5398674884be9c930ccc1794e4395de2f5c0bf8b8e9a5f00ac6974e3b80aa0c1c0194e3981d2074a70bce1708a938d62d889388d9734841d986ca9c5b0cbc27c4db38afe3a1a0a5c2091b6504c6098814b04f938ae2d988da9c5314bc2cc84bc9c3f0d340194e1d878a0d2c22a4d178692345a70bc58f0a4538162eb8d6d192137862cc894285d3154c05d82e90bd1377e1df8e989b9700a401681629b8b02340584d7d856607f41258ca51afa19a633487188dd739dc6b686ea8397138c0e5423384ae08ca6dcc257054a3a226d7c13f1e411b160a486c49a2317446884ae18a522b8230cc4a90c31162e1db858a851b07ac1464d8b8a76385a6c3c5c51bbd361602a8d8495ff16cc57f4d8380ee390234ac3270d291c3e29f870e9b03143c7754d79827239926b5c0f11bc133f62a88e8e89ef0cec27b466b8a9219aa679c2591d111a3e193868e8caf050432b49f3807a27ca674c13f1cc5339e09e8e6a88130534204436586620d9233fc1f90cfd1a46199869099cb143c6bc454d8a1e3c32258c54d0961338606b8e1e99bf038c70e46dd826e1b72653c5c919f931f60458f1a98eb0ca471c4c3586663b42615c53b1d3930a61958d80981f06a4672428386520a0a599c04119c12bfe3448c9095d705fc5754ae19b5e17ca312c25f0c49285e0b68b32847f33a411f470b9a62111a27dc4fb09fe38c21c5c0bb0aaa17a4391866d0d5a0904284838a8813102409743e581d202ca1ebc3d707ca165237ac0e70d7f06346c54699866a0bda34ac1f302921852347c1490851197e702805c8caf09b4087464181d20dac71f463f9b4213ba31ac50d0a3608aa04cc09b0132148a312c25d006507d60d481f48c330e7423486028b1739641f48dcb082d13360ae8032894b14d41a1835288db17446dc443786820d4a1ffc32b06150f7e1f483e70b52334a1b8c07b1c690d8e38f8c9f1ba10d7e653864b0e4e17ca085c10b06e50cf625a82f285d30ba40c14339877e11fc22a43039aa2329c174c6490e490b8e2bf858b04f90916015802f02c108ce153829883a7023405641bd840232f20cfcaff18fa0e0463a410b8a7e02b41ba410589021c2a080c1370949003e0078f3e817309b4149405f841e070a007c05f001e02041f9807d01723d2c61740c18202195a05cc05f07e6003c040802f07ea11b2031c08700c5017e02f8bba80c703440524061844a148a02fc049001e01e402f8027005e04e408080ff01e6) (q (ReplayFast.packedGroup 6 0xfde271883a850f350446f42118112179c2d386030b4e0a1c1088959011215144b38f79050e02242f483cd8b662382108c0890422259c2a28db50e1a0e2e6468d6486ff149c1708d1f1b2d084604486a312ce169c21b891f1bbe253c6c487230a22084449f896a8423022435185a712ce10dc48f8ddf129e362439286490e421abc39186b90dc60eac2d8858308b23efc41e83490a8a149c2e284af0b2e15fc1e682db09760be426b83f7071613842b284bd0ace0e341bf83730be214fc108886e89af135c41e44bb8112362439086af0b62169c38d883c879b02246c487250c921c84357869b0e461b8c1d585b112ce149c2d385970afe0f3425d84e10bde0e2a38dc3f909af0484474438b8b62135c26e8559038a22841c580bb07ea061221bc5450a4e0b8477586a1191a10dc2f446a38a8a1a8c38f8d6912ce169c6da89328d4717a42d988d88a0316cc28045ef9a2a23a22adc821057a2062143c08912ce169c2d482870112259c2ad852f1a7202242cb850711b1156e04485a7126635cc36887251bc623a221bc5b311d10a1e4a18d9d124509062a28d64811302244b384370a5e2b842cb82c1058a23dc4478cdd0fe9022621b808915c23dec12082871062160c7d5883512ce14bc6da87150d7217bc271883b0aae0e542a385690e1a32fc2c082c51032092c40a8d1710421f141578297103d0a1e7bd82410b5220b47ea8436848309044b384370a5e022457085a90b2e160c14388fd0ab63eac48283951cde1c5c36d871b0fcd156e2978e9d12050a1e1608ae08483259c21b852f0b2e156c74e855b048210dc0448ae10b060a1c3518cad04b23f3c2c185811f563cfc7058868995b238c7d588e0850f151c4b3852f04ce165c1ca8e6f0e2a1c4c38687170d7219e465f86db0ad217bc24c84eb09c6065c0ca8287058a2202143c6ad04b23eb412886730cf6196c149829f04b214241018387039e05fc143455b8482259c21b852f01122b842d485970b02225446d855b195a24ec2068e0510c132b62cb8dc68483259c21b852f0b86022457084af0b52160c1008cad0482236c49e82591f5624ec78686851be532b621b89670a5e165c66e87e3194e177c38c8e6e927f138c25846a3913a3eac44c4241872a151c4b385a90afe02ec10086a309c2090449f46a38a5e17bc37c8d691cf61fe2263c3951cde131c656443781122b847bd85a70b0610dc4ac883d05820b1448488a111d224cc7d589610c8e203a341c1210d0510de4b385270b4e16a44a184af0b8e24cc2a38345058a2284160890904023412044cae10b4e022421b82c5114110de0448f7b15c2169c2d4894312ce247c1708527126610dc35586a31dd510de2d3883d1baa17fc4b0408995c23dec2d48437105a16a44898923068216a41c8854712ce022444a80bb070e3ddc35540898b52259c2cb8235057a23f47a883410722151c29785c3095e33d438a87171a3a1ae478b8e6b0db60d646b185ef01121c6c2758e949ea317fc49e443795c2259c2cb84371ea13f3e2ff89529ea314bc2ff8919125e0b8467a8d1f9a3e3baa21bcf5112ce14bc5708f7b04ce39bc38a86e31a3a1ae47e78437104a1dcc3b7852f1cde1c5c36d87150d7212441ce8911072a17bc24c8cad09d613a40cb8195122a357c23f867d0526313221bc96705c20e5c703843706ba0d4c0d7809d0a0615a410b822910b93f3e2978917086e24aa570c9670b5225142d3896f15c23f4c4ad4ae19ef620fc2d3896f12ce20446da87170db62b844b189351f970e5438d4ae19f9e242c5708f7b08b2377c49a8951107e0af44518d9311d6355c7e54ae18b5225144b3892105c2169c4b7852715c2365a7e7c5a712de3f3c2cb89670b4e25bc29385d70e1a32fc6e888ea8713138c1c44f7b8b4e3dec163896e9ef70b1c7bd4f5192ce3d446da4fd592ce0eb429785971d453dee7bd895b0b5225144b38fd39b6a1c346938fd19ae624d27e7c2af10213dee2d482c7128a259c29785a70b2e160c3018479198e248467d82e115c31c5468e8eeb1269259e4728f7b120e09644b385971f9e25a42d98ae110113f3e7e782c5113d3f3e7bd89070402259c2cb8cd110113dee7bd82c112d13dee4b385970a0d38b62d98f7a865f0cbc0fc84f89a6714a47374d1183ea06ec7164ced8546344411581b91a6518363068ced1b2d259e2d389669127151c2a488929f9b138c4b34fcb824202ec5684fc981260582675c5350ae615ac6758ccc9f8f1b6436b8d35191a33347e2c5731a25120e2418d549f870ee422b84549f830ee47dfc479198d396e12a85a30af90786014802d02d1069e0f081a68c7718ec32d8e5a9f7b021c05e4fbb8b2a030422681689f73115c2564c9b8766326a370ce290dc236d22e9c0ef0ba53ede1a185f09bd7167c6f5440d8b9e1032734c16d1cd1098e01282629bcb173c6f24e078b3e381a6f7c5cb1bdd37862cf8de09bef14cc6fb4d2d8ba234b24b8c14512e13ed603c84f89f6714f46454fb18a6210da79ecd0117ed0e7e19b839e8d4b16ec79e46478326329c32386a49f5f0ccc21d4fad8a6e38127d5c477198d3e9603f8fa49f5311847d3c53b06d910de17084369b7b01ec6de4cc1868233027d2c077074119be6b682968bdf151c1ca85648713150c2b242418aae136479e81c505f209041c485ef0cdd) (ReplayFast.packedGroup 6 0x382e3208a4a9c13062c6c94e0581c628626fdc0cb132937de1858a449beb012c0f386109be7101c5224deb81a6037c4c94de7807e12dc25a809301e600ca6e3c4b3096e07dc0ec490d830e35aa409c1411bcd1f7e3f588cf11620abc3ef47eb8fd60ad4153890c8fd7204c15487ea945328a44ef816f1e2a3ae44d64dbb9d72019c0e94a0b9416294261ecc3d064e0c9452d4c3d987a29a26cec31b063229a26c8c4b51d99282e53184c31415361e25984b50615324664889ee9a973c9c0564d3193ba08544f04d2d9bf60bc251dc97f14720d4451d4d1f92ee277410b89d886770cec4ae4d15944a27ec10b898886cf0d9c1784407896612d4203830c9a0b0f845f24ced88c60bc2648cee713b131e678589e0981309b44fc44f380f601e42794be586660cf25a7c9fb0972292a577c00b19d12b8607c8eb692c709ac1368c0892c336f44a9c337074924f640888cd020e2512351c6a30e3d24be2948d3892330edc6a6490582ca05841dc80291c3d23166408b01070231e244ec3bf1d4d21a62de83bf080116ee03680690879155e2ab85bb1e0d1aae0bf8be507022faa341c38115a11a0670e81588803014402a841a85a7115c7e1842b08020b4c1f444018856377c7578cd31f72104c03b840085a710ac6ef83bf05a601fc1948cd315c20faa1e2cd250b9e02242ca83c51d3e00ca33bc12d1ee109c629e85e482f30aac050817904e116863558a5f192509ce12c868284e30aac6dd42238e3e327c39086770e46199c371853303fe095c15285a1036a37dc648821d04e2088c13984bf064207c434048058c0208423d2c5530bd51c9e2ff82108d4734d475844bd8a7a3a6a1d9c107169d0d76295854904961bfc744421186ba25841d989530d463d145778963100a08444828089118a095c15382990bbe1c9c25e46a3923214ac1ae89610766254c35186a90f4a21a429e8e9b127a2274775892e8f4b2bbc4b18545100a084448281ff05561e92577caef06bb20141088905055e14a42ed870d197e0d723d1c2af0f460a6a1a6c0890b9e14741a68f20999b12bc7a74aef8bfa2582471c70d0bb50ece35186d107650d766e888e28537080414d435586ba13f41aa495d896613d244ec2e112b920d66a581a28f4b2bfc47147a38bbe1c642ed45eb8bd61e8c2b88e2e8f4717a42b585ea8d47084448287a312c21a8c3d189610a523a323d1c5fd12c61c9425e46898b663a4a331c2ad0a6e07fc34387170bae15c414e427b811207d413d460d83f206fa108c60d12a6056c15e8211113a20d44978d9301762bc42258aee8423084443482bd113a07f4160896311c61e940d7860d12a620143d189190a720284125821f0d12198a4afc08904f51e963d288c51293022474047a5900a084443482b112ba06d415e889d04962ffa3d1c2b7056225847d488c48c1b183416089628c1b12f438f8d350dde111c6f68961068624f46158918897b35444714211842225721d9c3b3088d084610889610a7a18344a98e9b127a0b044b188e3097a2464105822b035e381c34486de8423238c1608963097a24642988211118a16843d188048c1b238c16089630b6612f448c82bd113a34c4689893d0e3e34d43068d0b12c1183629e8ced191512f6160896311c616cc4028211118a12f46158961056a14bc2d085d70e1a32347ab892e897b08444628805127a168425782c112c6238c12a860d12a612f44b0852f0f470ad42eb870d0d1332346f1892e897b08444628461097a1a22306c3ad1b0d08463d287a30112096c10889190a7e18347a28c2b0236254c49e8e81037234b4682896287670d1449742118c1a1e8c3d283b312a6057c0ae8d250a560224105853d1c9a0a041158e9b089a15042fc81af127a11b44b1895d0b5a0842306c9610582238c4b185070b3225721d9c08906861834287853d12c225742cc8db50e1a349c22483a9076611b44a485bd11c6141c4b1460d84b6082c2e88d1512c2183449e822b035e25746da87150e1a1b8c6938e29199a138c1d9895e9a2b0224220852b04161e943d18665035e06e44ae8e61127a0afc6df8cb31a5e04447ca495f92be36ac4a44d058a8a3d042d988e299db37b4223893d068611a448c4cad8b9e3b42344c5c5057a238c44e85b31cb632b225ec5fd12c614f4645893d1c9a23141d68953125e12f448282bd02b622746c9880519ee20d405d8107158512f62b98545097a1c8c2f444bd875a254c34485770ade179c2e286e3196a21a4301853d12ba149c7c885f1113a07ec11581af1c0e12f448c84e31f3a257a344c57b0a120a7c2b9868889b32ccc197c4df065e1362140c08904b60a04676405b8326382200ac62f002a016c084438f895e0e3a662c20b1989337614e84458af61112370c1af0dc133062a48f5a96730d2422c837288631c4c6cb412988fa160c2bf843102521052556cb39155932b638f8d408447088c06d821c874735cc1d18f5698330d0c3654ae18b0615fc741496786823e4a49fc53f06e520ee15e87d48e3717b43f146b38a5e39ba351c2af100917be6188aef047630622d4c1651c7e082c11745a79aca344c2828e208aeb36446b944d78d661b621c7c2e10a620e3a25dc7231be90e3e1c78cc0842337ac73c86de811302242d482110a8a38ac2d489670b4e250c7bc85e8886f0abc2da85751b49))) (q (ReplayFast.packedGroup 6 0xcc4178861d0b021cb44c484b3193a0a3425b81d903be01f40ee89d7028e0d3c2c7833d07d6010c07881b7025a021406180a50ea2189a396c3e51312280405c83e513ae18740a384b50022108c19882f1069e163c2c0833d07d6010c259803513223b8438389a50e5a184430f80a500c602144ce80f31a492676027899e932302e406c8035028e004402181b7010a029430f8a6d141e0c9c6fa46278c4e34323a8c4b3009a011c14189968d8b00d430a86fd0c42083c10b80631666264232ac1f103de28da313c01109660a0c4d2461d896a0044211833105e20d3c2c78581067a0fac1f280b9130e1d4430e86270caa288c4d1899d01b2371c506823b1f7a05f40bf86c49347108c00883310b1e160419e819d07d51b166b589cc8cab163c2c0801108460cc419e83eb096a0bc41a783e5130e02e406c87510c3e195401a8a690d8a2694506860d1be91d4603187508d8b108c1f289870caa29a452980b9096a004419882f1069e163c2c0833d07d61b143a8c19d13391b1606c8035096612dc031862103b2077c3068e508cab1954008442394ca02e452e8011096a143c1f2851d06f20bc418982f507923b6c0a386c508461b0432887510eef26240b88a3e8ea303840d146c58172297400884b50a1e0f9428e837905e20ca419a8313010201fc17a83c9136229b436281f314651b161f987771db612dc3a88035051a07044be82670d891dde7978ee28ea3051c0708edb0c2d0f9605c801106ce0f94395c0e114b90f967848a6d1d920f9405c89b90e5305bc51f43e587ca3c2400883670172067472088131d720f2402a84031dee0d3c39489a3021a27943bb472980aa204c4c98c3d1db61ca434b869f0852296c4ce8a5307020e62394c05500a601144098993187a12cc50080650e521cac3a88a0a836f01440db43e580220d9c7848c3d01723b6c021858f096e12d42c0807f00fa01a403b8135067a0bc47c483c907d63abc0e08a6d14ca27ec1f289ce82cf0c8c1cc81670845275e06f80d912f526966ce8a53064e29624c9c147027227323a8c56313260e0450d472d809a012c503463393c22952306c14708e70514518428d807200d44bc41a781c2336a086ca6913ae296205cc0110ea2004405c898f08e627dc19a895d13be27740f789e701c626940a08037096a3c7c1e4833505e2013c021851d0a1e12dc0fb81f913b6276475e804b034e27a461a8379011600cc076810d0c6218cc6af828d19ae0a1420389be834f012c4ee80e3134a00dc20e83230e5a18340d349f78ea23c0a306c4b7041e183468f462b865233b463a40b9802218ac05c89f6940b078c10c823b1d292796531838114b102e62598283096a27941c089e713da0cc46c88367067a0bc44bb83c9069e018c310862f0d8202e468289e90632127c4df83f5027a109224fc1891ad502e61e4858f0b0226941f58101093e02e44df49f78c561fd24f1c4b507920bd452e834f06de018c4c245d3826e174a4f0ca6507ea273a4e3c3ab07a126c62c784b50b020bd4178833307d50d9e25a833106cd2656530838114ad260625a808d06de37347a4481380a203e4409462b802218ac3a8cd9113d519561948d868c5700443158c3513d518ae4f389e90c5600442c3858f09660a0c4f283810caa204c07c8417137e0fd4494472d8b1e12d42c083351a5a3c7a32ac6550d6326944bb817313c1195623980108c57279c4f4805100aa100c4df8d2313c911ce079847307c627aa239c33d00fe045a093c1d9141d004652581270021100e2c3858f00a2015420b43e59c1a3bba186c36b08e5004652685fb002106de0788d24802312cc2778a4f1d92180c4f1811b002226c40db8dbb130108d61b583e4836f05c451c419d809e379a02ec3371e25004602e801113c605bc51c4127893a293202eca2b03de2862008c05d148e28ac0a08011138e03bc0ce81091c0a049a0cec19d1455049e0778049148e28ac0a08037096612d431586310c6e357c18986b1062e291418683f3024e0a146e38a04802301745238a2b028200dc0288235080618c4702872d132a011c30886550ea227dc136810901da00440db88131302085c50c4813896e12d401e8f948ea301745238e05006e08d451581410e5a265402386110c3e100c3188051096e12d40208a191026099c08480ed001600cc04689810146083c30687509027286476c87518ac6293a396c0510e5a27dc0208ae08e5b100c3188a1900ba291c702823500a228ac0a0803704da0424002801115c2184401e86551302085c0db440380ba291c702803700ba291c11a8a2b0282357c0258a051456100c13c89f704da1cb2201c1030b2212cc2c08c9d04fd08d61898323062e37cc52440b9829a100c21e405d93c601740698e2080bb28ac05c805d033b09ac51c40b98966077c0f98cc3149d01765158141017206740be88130c4219cc11a81030b22160413f89f71456050450c8ce500ba38e44c0405d806e085c0518e450ea2003402e861099cb147c2878e0b045908d625b8a191bee070c13c820f19ca28141288235047637ea6fbc1030b22160413e4813902628aa05cca2b0ca202e44fb8df704ce38a26fbca2b143207bc0a08037096612dc25a8ed90382293c0408e511bed38a65158a1903de204c32840b98ca219ec0a081eb0171388652686f51329) (q (ReplayFast.packedGroup 6 0x15443bf4019803202540458752812b0064086803d00821dd43ab820705d500663dc810d0f561dc400c875d036a00643ae801d012a069e1588734812b1e2c01f8041012a2c8a00cc019002e0af47d48168821b00fc02087b9021a1eac045875301ee069a118c2ab0e69069e3ae860b0e69043600e878a812b041c39a40718772115c23c8454803b08c40388101003a115c232879b034e1ee200ec071012a1e54086823102020074039807509f21dfc1848341072233f46d487b2846301c401f803d008608c43b8424380923632038c1010bce01c430141a79a761dfa038c0710ee2040410885a5034e1e6c1a18545072e1b2c3ca83b71f8e353a038c1010bce01c4301423188c60fa4255837480e301c401f803d008601d42d2846907d20fbc1ba83b71c8d069e1dc803f008616940d341d9895e32e20e6c2191801069e22f83ee831335242848cdc82472eac1378bc4821b00fc021857f0b120fba084c529098d040616287c081e3051459a40e78b7a389a061c3091b41025601f804308560fa2045c2070a7a08c202cc04715a6012c5bb80590a2a025464e80c30452039404586f28187012c5bb8095193a2db40238ad317021d5410b8c7d1521025e19482d0812b397c0258b7709a22e9c0238ad3170201642b18b9d01ce0cac1d08369174501660238ad300962ddc72f89d513a601640738b9d012e090c12385231e22025204bc04715a601640738b9d00f2012c5bb8e5f03b6134404ac097174d01660238ad300962ddc72f89d50186025202bc0570012001c002800300b209bc0b980151d2d025e2b18b80812b03240158029012a025c6718f050615030e0238ad300962ddc72f89d513a6090c1238b810a463c445d38e5f0ac62e7419583a509522e8a05cc23b04a1029623f8d548147004c05189e701c62772051c065002619044f5406580ca036c00989dc80cb004c4bb4063896612d41ff405f839a048a009c0df01c237ac4eb8a1f011603d45124011802202e400980a313ad004e0088013186a017c4e78f2314d5017e0088013186a3c2453680a500be26240328be5079202e46bc831b00c502960088013186a289408480f080c702e400880131a0a30d402f8ec1014a18e428789b10a3a0de4032834f17ca0f2425980c3021a03bc080817f0c623b9431183f300c61c1c4c1410d8022004c199810d14ae101c4e9410d9d9e3c8c4e4405f902600441b380b900ca04fc01b8013186a017c3188a5d144a273c0248a6b1d9e295418b8d5f03de28ca02fc0650022004c5f283c9186a273c02f8100814b00440098be50792019405c862d186a34144d8834f014a04040868813139d04360088013186a2622052c61f0c5a2bbc05240f183be0044009833303de257451b40c38026004406189971d9e2682061c4b305061bd452b40a386ce004c61a872b0171019600880131a0a30d44dc405f8022004c61a87290171004e78480110186364461e80b9096a183402f801300ca29a4531898d1406038477d836f137a0bd4178803707920ca452c804d0baa204c08640658022030c02f8013017218346c88c3d096a028c1e483e300ca28c4517897d135a124c070836f006e0bc41948a2d009a17541fa88131385019600880c31b22028c078805f002602e43068c3d03b2030c0088189018600446c880b900ca124c4c0898480cb030c00883c91b2202e4032821101c2069c2318f31130903c625980f083b312cc3d684e30f690196061801100ca1a7c34781899302261a051c0110186017c00980b90c1a364461e84b505ea31d41a7836f1306261c4c2804d09260384108846708b206247878973006e028c30983988313260c02689870b0e163c20b897507ea1e4c172405f80be04260f881f31425017e0ef84b3096e28dc0f281d91421004e02f80b901b2183400880c31b2230f4084818900260f241f18daf1379004e05c80d9006a004463a801314b1062605c801102da0a344de410980be02e430680110186364461e810903120a344db41898172036401a8011096a084405181710c5606241e483e30c2e01344d941898422364425a833d05ea01fc1a7846708b206241cc804d1dc63c3c4d943998966019430b86970d6a0e642af83e509da255c4b58de11d390f967e684e30b3615d44aa41899c8226d2051c0a30171042602f80b901b200d430680110186364461e816d01471cdc683405f8172183400880c31b2230f42598ef314060f947788189146207cc02f8a530e0e31d420783c91af2273202fc1f3017205b406c8035002212dc0268e510c2218843168109079233a408786570016099c4fc805f0145042601a86110c5a12dc25a833d05ea02041a780a50dfa002c1078109037e30220c4c0b90022030c6c88a0307ca3bc40b68ef30922036401a85870c1a30f4021858f0966124c51781f30896108c528804d1ca2184403286210c5a1a7c0c483c9083e278c19e899b00da02045708edf082e282c4a64189820210944e583f30312121a211c0b9002212cc3838c75081e0f246bc89ca87cb0044061828d87c60cf403f8e40818702e41f28777018506de0f9861681e31ec427187a881873c2405c861d028e12d4008842306620bc41a7858f0b020cf41f583e5096612dc4eb872d03b2077c4c48a2501863b8438389a51dc6067436240c381720f9421184b50022) (ReplayFast.packedGroup 6 0x1ba2376c5591bdd1ba60ff82ad15fd10b66ee8d4087db0edc21683ec8dcb03cc70946df8286051c0a48b148d9300dc77e46c58b721f92352c41f19763d7a34fc41f1ce63d7a34bc5451ec11a1e14e86e90d8d001e03f8115000d189e1cb862688530c8c2144179832605e2341cca1048107de02981f70105101e0a284068d0334d438e4675858e059232eccbb0481195e0b98171163d192e60581cd839a085410d8aa6839b073454f401b8496006a31dc391111918ae0f98145106a0a4a313c39110b5189655a8b4102da2f62311c21b097312e44354041808223bc1ca88ec8a470c541de445b9e4e3ca40b4436384ba06fa1aec1ad0a450d2e1a5834c86a716541f382db002108961b185ec807f180415f85fd007e08942fe883f06ba30ac2fe8211128a204415e8ded0326228c1a986d286bb17f401f895a86a7192c0c180bb12690896112895b0422248441f83431022064c3648446844b08441cb8920843f082c65941af813a32ca048c6a906a500fe01f85fd012206bc25e8c2b1b8a20444388ab3124106be3008091007e099c2fe8211035e082c0ad8cf7057a34ac6598279057620444a2810715862c745978b2b032608ec40d41af8bfa25142fe8091007e21c41338cf71eea2042048c45f0bfa02444a2417583fa0d72048c0910bfa2042048c4610bfa248401f810708c2117c22d82670bfa056c67b8211107e064c1088397073a2c6201fc6010bfa084404883970a5623340ad82bd114620444a48549007e06bc43880a103fa092c37f821e807f17f441f8969044a17f44a286010422064c048820b0bfa0a54466803f035e381c27e8cb30dca040c04e864302e90896048834f0bfa180425e845f02b6371446685fd057a096c27e895f1ad62ccc4088211044a064c40d88170142092c552422597962d9454c8bb3050a028442740918bfa24842fe8fa91199005622f8e4c801301fc6e040079f160faa002c42b0421000e0048007000a000c0b680151d2d023e0748225011e02421e7c2a9079d121e6d88620817b3d1c310405f8c42344c6b286d11bfd003636786d30bbe121a005c1e30c7618a405e800b001a017a310c7250481187e12c829e8c3b1f3c3ed8db90fcd0dbe2e38fb6807300d401c803b006e2c9c53e836f1649184e01a803b0c25152e2a58d208c2f02340b045f39f4a12b21abc03500760d04295839106ad14be0908d3f0be5010e03b8042897f12fc3d444318b3614bc34d84308a5f00ec01b89c6897f1ec430087b70a5e12fc36f8c8d0bfe34f43df4613872e0d5225fc0390076166425f4017802e2b821e2c01707890d3600b834c8c1f005c482460d802e1a022f5c0171f11179e00b8f968ba7005c4434307802e0c1a0acc01702b116ae00b8e1e8b47005c7744579802e1892266c017099915d600b8e7c8783005c1e042d9802e0b6220cc017083100ce00b80328107005c04145678ba2173c0b2455f90a2217c15787cc8aab08bc106820b02c114e62c78f87002114c61b88f18802b00dc00a40b981aa02e2169c47505a511fe2988f1c834f0e440d340578436015a073c47f01cd13fe2a2889289fb02246df446d811211b213ec08904f9134604485aa80b3012402c44c788fe21a2243c5c90af1119e04c87048263022409844658b8e3c32212c5cf1c2d108e2958eea880f07bc75543cf9ad2327c12b8e7709fe0a721b4c5a3079d0d9e034805500a201b42bf85830b4a3dc2146c28d0f0e1d3c1b487a6851b1d24108828d072a0d9a1c0c055009e0144563838116bd0f963418b9286cf0d9c14643bd83c619d405c43858afe160c20b4367809e01441b3428d84220094036877b070a1e1414682f10eda1cfc3978ef703262a645f5839986a22f82146c28d004a01b41a4853b06e630ac17943859ef235443b04369809e01441ca836797362be402a86aa867b0fd40cf428d89160a32199cb9507022e72146c28d009e014439f82eb96022e8c0bf8bf685cf01540278bed15b60e045f3428d80aa013c462427f811209fa11cc2cf062a0b9a11bc5d104b636aa118c5af12ad07662cd893a83af16746ac41b5863a0c9463141a78682151c1c140c9877a332a03acc0f0c6901ce015802f02d101be0b789aa808702347318e3e80830e5c47a403f919a2524485403d8d0e177c3688719089213f42ed4017802e010401f80f6803707f41558e890c1e0a5a00ccadd04762eda00bc06f00ea069c2ff83a5002e1d740da8019007a010402187b90eb61dc43d58d7d03b21d4a00bc77f051a005c1c8824b0a7207f40378555068201d41a783a11442287464986f90ad1005e74781b50eae14ac3ae85c30b3a33e41c8852b0aaa0d040378075069e0e840d380170032032400d80730e2a1c3435686b90ad215942708231070a266417c86ed0d4a08dc0eb8ade84630e442958019003601cc11c823b0dda075450441d98a7e0baa0dac5fd034f1f047478753051a092c0ec875d0ea61eac02081b5034e2ffa0ecc1d91d1e0a342a987530ec61dac1188f6a8657095c71842f5889e05a2175c65d06ed0b462cd8506851b00643ad424784021e92103c2ad0bd5076601f8041011232c2086c25503b1040639186b91f3d02562a28566811701242e9401d8b3233d200cc0191d1e1d4a00cc0190a6e1d8c00e82b70e69007608085b3003200743c5859b0b6a))))) (q (q (q (ReplayFast.packedGroup 6 0x13c00b43bd80960ef22e9c5bf0ba5168e04485a2860f022418342998d060a621a6c055080a0d32015c78b005500060008ee489db0c9427640959a26342404a476b97f61dac5e1477b8ef62f1a3e6cb3116b2158c5a547a59866211462f4265828a04e45c341ad88760f4c2b182d68033158c00c41ab835609940d6822a84d32cfc59b8269164d0e661cc8a988eef39d42b447718a4e14b443547639352246a3adc0f302d11d5e3ab8bfa87df1d6c43540d187de03423b0caed02fe2e32318c0111a0e1e1418a8a5084c3098401945f982de2d222fbc0791e590f861f08fae87df037c1f745cd8a7e08ba087c761021d15e61c887f687b72fac5a4816d15710f4e618817387b62f02020c173008229fc0b88b2c82e72eec549817316250c2670e8d2e81ef04ec005404182da05bc550400387a617fc020800306e2074a020c5fb01ee053c2ff843d00da0b1c020811107ba0c2207bc5ff01ed0c3e42c830f0efd15860148f6881ef1e9c020800301ed036e275843a80833aa402082c70bf6355416081648117022c3b140418bfe17ec1b880db000617f416382c50582373c06580410af21f14575863117da158413587dd0fb20ab43e340418ee201041fb457998aa21645f644f78f9a2b0a25cc50f0a3a0dca1bdc50f0a3a0dea07bc0f704f90d8e40d8bda81ef0d8c07b443b97d6314c0b88ab887b705c455243d98af209f21e9c5ff0869002e142800a800717fc001437d829e39020f6c049097107ae03d80770875030e39687770c29000e0018434805707ac3d28bfd03da309a001c02b094e0f741ed83d300060dc43d3808d06fa17e401584a706e2000c71f845d06c214fc1ed85cd0bee030a1bec5870a3e16442e6827d04ee1bca061ccd51c75000e01583d307b6000c66482a11b460b1c061430f82e62a5a045ca89156e05b45a140038056129c3d385fb07a60f6c2e6854d0452146c2fb82c10b2a09dc12f80030a7e35547ae40038056129c27b83c907ba0f4c1ec85fb0452327439687a70b9a0f6c2fb827704ce153404584e7058a0b1c1b88531041e036c06b830f01961ecc3bb86110c5a0df42758c3f18aa148c42c800286fb1dfc1be8bec90b305bc0b88a828f4f020472e437d86fa1e9a428c44b08dd1bfe5fc8bc10ac62faa064c08d0191183e0a28bf4805717ec015437989d61592015c02b029e17fc21e806d01e60b1c184c2c10c1d0b5e5fc8abf02e23172015c5ff06e2254c1bc8da31b4210f416b8da7061201f4044802b00620b540e0884f04510de62ff837112a613dc42888170fca0de476386fe90a338fc6aa8675858219d237fc6ff1905213e08580ae908b158c62a483597f231740b78b56904709f40e0481b9776158c5e948178a26374a28dc50d0a351f9640b87e51639205e743817102de2a123f2ce6915311d8e5ed8b2102e62a72273c76309cd0c3e196830e81870914061408b829a022a1bcc53f06f11f360b68a7880c3089c03045238a462b023e0c32106363182091c12316222c541348b168f7f36d4463426d84da2c623dcc395116d1e567e6896a84db2f1c1368bae8a6300dc01d8035150109de0e082770f29036e255853081af035c06d47b389ca06d4639831518cd12e602684b889cf139c583813b16291d5e3ab8b048f63077c0ed872c8f571ec43d541eb8f4a07aa3d8c139028a2de42b18b8a81c712cc2778f0281af037c06b40db81ae038c06d8a9682d700ac0b5476b8ac62fb2375cb891389189e008822912f62854513862313e115865c48b8c87ef1dac5e1431787ee20da0dac3170369139627484e512c914e62c08538825f00dc01d8b4480831584020812f0496189c42c86eb10891eae09c814517051dc63b882108f4f2d6c2b18b688eeb01243ba4785807603843c2477780921dda3b0c0df0ec11dfe3bf8b18821f043c3b04763827e1d8a3b5c76b1701043e071810e814f024c05347a583e207a40f7878b180d1e6e3cd8c39062a30ea3cdc321063630da0f5c78b03d51e5625b85948f1709e439641eb83d607cc6014785863a341a3bfcb130ac62c823bdcbb90ac62f3a3bbc04d00962dba3bac04b008e2b22091c12304d609b45d6476d808e2b4231dc1f30e9d03c636f80f089d71ca410844e7828204fc09b8b5c83cb13ac273896481bb07945d840d781ae03640708aa281af2a4c06e8bbc81a318ec56a80d11525034e06980d70ed91dc61cb83951045035e06e80d714e11db654b80d115ad034e06c80e101a629da3b5c17f15cd1d8e0a281391611039602780e501051d866708cdf15c518ee06c80d314e518c658c8b0b02fe2b022c2cde904a104be2c2863b1111043e06a8ad681fb0c5c63b408b8b9a04bc2fb80fc800704fc0878631006e037c0458d5f171a2a3410c80028ebb320c2498c868eb7138c43644b9808e2b3210bc21709710fbe06a80db14e10b5e6d3830905ae0fba3abc17f174d1d4e0bf8b0e8ea305fc548474f864e2fd239ac1871aad103e20781328e5f143c28e837684eb022413a85948e5b1cb439781f103c63052397c72d181a079c613472d83ca07cc0f78c108a5f16c4297472b875a121a394c397072a2442383c395072e243a382c2bf1b95002e11d800a8a472d1c5a2852316511bfe10883970fd91bf661586028df3096c3f3420783fe081a344ccbf191a096434446e98a8a) (q (ReplayFast.packedGroup 6 0x12f4003891510c637141ce8729014100360068505076602cc4618c9b0da21c947af8cd881670ecc4608505001a02cc45d85fd0efa2332059c505001a10e474d400d8a0a17f41d988c1001a02cc42a83950b62344c352871f127634d464d40b38a0a2304248800d086a0ecc1ca8369128a02cc489846102b623f415381a710c2046c04741a79eda236a059c5b11a261c9436d87230d721ab42e283950a8e12441a081a7192e1bec6668e24801b230424880b3090a14141d98395044600fc48582a7001a3ecc30c8c5484470ecc46085050166388c2488485185616c42a385e90e3e34d464d87230d721ab41ca8491073a245c52f8341034e14ac2f840b382b6141422f84bd118212440038dc5073a0ecc39480b31242028443840b38a8e16c42f487231a3a02cc4788d1910a502ce2d885470bd20a9c19581a70ede215c3b982231235001e22f83b90b4a055400380b300ee0dc408a8d4c816714ec22f83a501663ce23bec3950d49135e63783f517350ece28285fd116e0ecc49a82bf09ae23da1d9c8b70a0a0ecc15f88a908d23ecc49a87810efa23dc42e8f5f044624c2454c50507662304248892b122212f422f839d0e5221746e280a181422ae21d9c8b71256230428288a908c233dc4578491086a0ecc49148a991522302457c41f124522a6488839706d2248a43cc5fd0a090da620f83688a0b0b1c28246099252154447945059f36230226bc2a70a09069e7af87250db61c8c35c86ad1a3a15443098e8b0846069c6bb8d63192e1824190804d03e203542108ebe86d3135c1b44865915221e443288ac90e70ad4153890890cb0abc3ee82968fb30abc3ec485592b625146f68c8f06d10a6e45688cb10f20abc14d47d78fae0ad415788728a0b095c2824847908e2192425c855109622ba42ac2b1054e0ad442a46818d021c7a479c87f0bd123be5548a17178921fe2d8887e908f0ad415b884691830afc038486591820ac443248e3922224bc49048d585563daa110c52d049607f411045f18df617c2006c54712b625444388345001a326a038c2110c0201c243fc5b311bd212e15382ab109513ee360842680e308442ff8070888716644aa4071842201c443f8951129e14a422188ff1a7223ca221c2af11aa110c27d88dc91ab0abc46a887b8b6621ea43fc951129e2404157887f1272166c71688de90ff14a4157824708f2355448a8e010e1a1a24161887e89f716cc27d407180e2084243dc5290a8a344c2da871f0ae23b0a038c07112de01c448580710fd323ac38cc2af1ba2177c38c87e880e30b0c43d82c300e216c4467c2af0a52344c123833f8e3e35a473f407191ee14a46c487230e3e347469a8d691936240c0388e6f11f901c623c852908ae01c46aa833f11e20e447428f8d17ed13ee12c82af0d1213ec47148ab8d2e2382444c59b0b3223ea443c2b5055e22aa343c53f00c20dda1ddc3bb1b85141634385051ec10d4e2c3835290db1a2438647e9855e3a12381c5b904b21c0a2c2c1ef0b091f762ef87191d0918963ee86248537383c650829a8fbb195c54d816f150d1f466aa8e3e8f572bc46258b911866306c07bc0d501ed1dc622f8fa28ea7173c289851906923992043c08714091cbe00882db0e5d0d4e2c085910b1e0d4a0b5c4fd02d60f620fbc33503ed145e6198af10476306a212c753158905660478159090a29aa0acc08f0a3e14742878517084a12d425b81590919023e04782108ea32a6c3a88a7a8eb702343ad455982e22a3a2a9c2af048d0cc63d58d06811f154c301808f0ab22af4198885b18b631ac5fb8c8502e21f4447c87708fa321b442d433190b60cc443682f300e60afc69745598aa6216c62d8603011e3b144368559071a31ac642877196aa0f2c3fc40b398563ecc05946e7827a05245ae46a7828a04e45c2455981e6023437282bf02d1154e04784848a4b16241f342a58fd21f7415287d089b301fc477438d97ee05bc5aa408f811e1b9a0e6cf5f0ffd023e301808f02b6073471c82bd007e233c1c688890d4e115447c85830fca179429287d50aa6359439186b90faa154c2b4824b0f9d0736138853d0b06221a047c603011e07347bf839c839b38e4467838d048a0b3447a88f90fca20443b887cf091a040462d84551d8e07342c4855909b123e67208cf71f4e002247acc2b0b4a22167658dac811f09c429e8583110a023a3f0c5b10b661f82477c0770749233e1a4839c91630a9c47c47eb8fd622c415788ce8dcf221442d45f98dce1bfc2b185f88203040412048ed81d238fa449c07b1f690c6e18d8c6c8ebb1d745fc463b829218ea446c13b16c5002e5fc8c45189e30845818ba502fe002a444c15b0919221e246808e910b063c246484397e22e7c0bf8afc8fb30adc4214515855a0acc3ec42498a2a092243dc90911423e04474408f8b9e115442d8519011e393a3ebc7d710f622122a6cd81011a1532436cc2b0739135e26b849490d305fc57b485f98ae2f5c2498c5290b7216c5fb4209841200ca42dcc8109263212047c08f102d21662cc85b4908b2bec61f8c4d183a002c5ce44f789ee2b6218ac01106420c5452c4443888634dc2ec475f991a32aa34ec5290ebd0c1634e8304903713742ae47f781f2384a3e0ce6717b103c609f80f085eb026c17a478b8a5a330205cc1e301711a0e19287c0802f) (ReplayFast.packedGroup 6 0x48c6eb841281ef0e5403040f190ce092c44c40cf83c608ec05c81cf0cb619ca059cba301ee307a04cc3b70826048c20a8f8507cd00e62d9809880330edc20b40078072001c00c81050a3a144c00080b3019e3aa43f28c8b1b7a1d4a067c481113a0e7417a40198072001c05980190902117c3d240b380021412030c887116202ca00cc001000e00e416386031ec6117c67b80191b7a38fa00cc03900020b1c30180070902056c7b18dc51e6217842f1817d02aa190471f8079019e061c16181ab01e237940ed84eb10890006003803905a6006467b87e5000e00e424085cf1bbe056c30080190e22144c28c851d05a633dc03083bf030e062c2178e1d1d2212ac0aa852109220fcc0be8f311dee1d4c087860d00f208ac0d584e70352134427c812f106a00ac34180f5024a00040d0418b895a1054614841280c33ccc3f240198072001c1698cf70922180425384a9030e001c01c8ddf05a612042098f3b07e60b1c1df84150b0e16fc00c826d02b608a428d8061193a062c7c1887306b909b6003803902b60fcc3be8061955a0e8c2f8853101ae01040c5831f02fa18e447781ef080e17541e58b168033173c0be8f31089e33dc71f8dc5058601e406784f3041e076c3d880190aba018200cc775028203c470d837705ca09b400c8ebe82530e74667853b070a1792091c57f0b06105204cc5af11cd00e604c812319a613640918cd3000e33dc7548eaf007211f409484130de21352091c18f000e0b1c01c80990fca38e4091832b01d2254c15f86dc865715fc138860282470afc4768bd100e604ac09141e189b2334a091c47d09560e6c209878106150266091803903c21f9421d82c70c06026467b429b8a7a14ec6e241e1811a048c01c82c70c060a6c15f807303c20a0c7d982711b7a3764724884f1df2393a14dc03902460b1c30180070c5a09c415f857f06ce063c1e041b58a720fea091c123000e11f401c84ad0856385479e412f880a0ff2000c0490c9a194431b80010c29048e003847d007212b42158e1509220fcc0be82c3057e061c0c58bd109ce043c07681230342193431b8ee5024b3e645c7412383c21bfc6cc80f595b22ecc5b28bcb01ee2f0201cc039058e1864003803909520b1c30185e10f9a0dac6b880f51d8a11ac0048027022a0fb204ccc2b09d500e601c818f01323acc3124099830e001c15f818f082601cc01c862519ee334c1db807f0fb20caa01cc099000e0a6c15f86010bc2172c5e880ff07860a0c08d85950b7e13bc14d818b000e0afc04c818717a203fc2f085cb07861804141811b0b2a10140f681e1058616fc0ee820f01da043c03986911d66139c1f9817d005600e4275812f06e20ef45ee879b02de148a01cc099000e0a6c15f80730d22178401581e105862f4407f85cb07861804141811b0b2a16fc0ee82c7031e062c2ae8405041e03b40878eb3030e139c1f9817d18560d843438039024604943d983bc824b07b40da8d5f0c7a04943d5816f161d048e09185d2850702340568dc5185636f204cc2bf0eb6063c003818708260a6c2f182bf0f0218b410782c30c0217842e583f302fa07840c58bd1013203b414184268d4b0d8c3bd826b0efd109e08780f109de08443968141077a109c5b38bc3179a2ed407b8ada877b1dd40978d5f0c7a04945678b7d077a2dc2316c007057e063c0c3878117a2074c07984f30e51109e352862c85370afc14d414182821d7c63f832118c90dde0d086510c2a012c024870116e50b9656a8bbf008e0b920a0c3230ee503c607886df02810a6e0c382c70c06129c0c7800706ee1e0414d426d84da109a3c0c41300aa16fc1e0429b85860ddc003818f058e180c253841300aa05f40f083c1031607742d6829b0f550dde1638603094e063c00384130f02205c03984d508e214fc63a837685371fac439829a8f03001c3c0812b17a21e04757818f0c491e061638603094e063c003841300aa1e040e98073078201ec3ecc5bf06151e061638603094e063c3c087cd831e1e9667b86248f031e0400346e7828e1b9a3c0c41300e613523bec84b10e61f6226acd290b7e3df4185807f19a502660ee85bf09aa0262394c7290f490f0604683c082832f240a0814516351dce18e832518d11d7e18f832718cd1ca63e6816f0ed51b76046816900420f021d1c3a317a90f060f083c1025605a2352c49302de2d4231cc049008e2b2a316cbd9092631622f8c5f1162e050c5ea45f1828e04fc59e45d3842222dc1ca84990db234d44618d73001a22f2282c2c70c050dc66238b8d185a0dc4576448598ea105a213cb1916c22f7c36e8be90c7218b467343b3874a0dda1d1cb3d02da2ac21c6c68100bd0dc607b8c1686d30e3462d435d90ca232a17ac85b04210266259809901823eec2e982f506b90cae7578eb30829088e19185d4834f0c8c21340b3910e22e2050c3b907d500361ca84990db21b5c69a875e800f23042828007014217f40068929128e24e44a8887f074502862828c2b001a001c248839d10f224544948395128e124424289510d0232ac62a8d271a8605c40b78abb169638fc03b8cd2800f14142fe88c1001a141445f80071272041c24884350142118467b89b9011d0286460800d125222fc0038939020e0e54248839d01420a9c67b8b3a8143056c48040078a0a117c4608491001a))) (q (ReplayFast.packedGroup 6 0x7cc1218285024d00c6018801100ca1fb2018c02b1b7a0df40184063802e01740158dd906762504536405d80220b6c00b806306f616341a9805d14ca25041e58eb91371018e02e806300950196170880880c7005c015858d06a6084476e8a6500c600442c3858f00ca107c1e582e113723d2c4a54065802e16341a9894100bb3c2400b8a6c80af100c058805500a6014400b84b314da283c52a86330251012e2598762805700ac00b84a114d500c600b8e3f01b500ae01584a3002e29aa015c0170b1a0d4c4f58a65002600c40258017096613bc53684ad09223b2402b847d0055015e460802a8097005c25984ef14da004401d851d096a1c440ce8cf706220c7c51982670c7500c625984ef0b1a005c1a9801114ca29b476a89b88057005c51f89eb02e21b944c44017802e00c4025805500a2161c2c784010b7600aa025c01708960bd2018c01700aa12742c7858708020144253802b9d761e5a00bc0e30236017411a806500623c2402b802b002e12dc1cd81bf03862ccc141808100f2077c13383a708d23c3c025813e80bb0174018c0570056005c2c3858f00623c4c1968be30835038e07180570056005c28f850f096e3c2411780e9037e020478981a1058e35ac4f68e530a3e143c117835d0639068600b8602827f004401d8a6f146a1d3c53340e981c6147c287822f1e1200ac1cd40e39d72015a02ec02b1dea005c10840578a3e143c784805d045e06a403281e103c6189c10b837110d609b41b8801113fe26f44c68e1903d2015c09f86c905be197a02ec5810b0e163c2c6859104fa038c13b808103c2046c0158017096612d402e8603058e0b04185854d02ca0b9422e8dd881c73c242c8827d134e00ac4648a6e80bb03a4015801706d60a6c3e8846e805700ac00b81b701c617f4031805d0b0e163c225818f0912127c20b40e3802e06dc7848f2b00220b6c25980e3063a00245148eb9033a099c4b8872f03410c760088ec9144e298c5348a030caa051c398878484db12cc1f741e38a3e143c115801105b60d9a0dbc02b002e046c25984ef036e07862c884b704fa070a015c017005506de28f85910a1e09fc11580091d92289c52189ff1c3208543e3402b8bf6180a00bc4a9094e180401581e3093a0ef475782671e1e0f2418e8491096613bc00b80d314820e8c141801100760b6c0f08a2912e2263c4f78047036d078e2c3858f096612d424e8415077a06741888ebb03c609b43f841e3893a00ac0f18f0906bb12d4259858f0b0e1054188801103c23aec77184b7014600ec514835d0386099c31d8a6e86bb16441ae895f108d078e2c78587082a078c051831d0922004401d851f0a1e12cc25b84b509de3bfc0258a010c2a19441888ebb13da068c5378f2503c10ef624e802b1e1206a41d1cec914dd0d76397801105b612cc0d0ca3b0ec6290a015ceb91026163c2c3849d082a0234051835d063a1244008803b0b22163425984b70b023c2413e802b0746070413c80810096361430a89ed137618c432881a1000e05bc71986ea874700442c8827d0b0200ac051803b0b0e147c2c684b30de6269c03d88c91b0a290c4f789bd1dc605bc318439b94820044537898b0c4627f2116c51f0a1e08b468a886a86e3085410c897886cf27646488d3110d5085e008897f13ea085c52141e39326078a141c28308e627a218fc04d008e265a18ec011063a0c7c52d435d8f4226ba11cc6110cb208e2195c01105b603cc79584b913e50c36157888919f507860f089e885eb063c2a742e58b1e161c40984151dea3aec719826d124d0a6e186811b04690a0e0a4814713bd09b64ca89a083c727a409e89be8097012c02489c083c3261c0b88a3c83b70a6c2f241cf81f2185a06ec1ef01b906d60108069022d04a62618790816301b4035895c811f00d431d403187ba10d2016c41907d50026004802d096e12cc77680310386074c71c807b00f213d42fd86030506269c10888c918f206d44f74031805a02c428780070a9a17ec332870f02ba122a016c007039e17f409481cf001200b46e28c2b03a601dc03d853b050638e42fe80070bca023c2bf858300620bcc63a802f0ced00c60188372805b073c2fe8007005a04a6225848a805b073c29e80b1041617f42e8800704e215fc15e822b03ea084401680f9081e32242338e3d103500b629e80b1041608ac7d982710b0615fc004808d000e04a40ed80ab005a023c20b8c75109e00c6229848a805b02346ec8ef9006200b4724809b109d076e67b8e3f112636f441a85f910bd04a6074848d12a604a20e7c0b10582180a0dac16f169a124c5a941ab903e16cc41f41a98d161ac204dc09b08a6058a06dcec113d50026004844b01620b0475240098fca33dc66985fb0c0630ac00480da82db112c3f240b18bf602c2097c4cf09dd02c6097816d08961f94301812f0896114c003848d02da173c30b80ff01f206a4058896101d204a2058c0070c2e03e40468603048a0efc0d581d3016201ec6c58f448357180c003832b0356213c03d8dbd082e0c2c37682cc8357392424241a98b4a06d448c40fd864a0c8c07e416d800e04bc7548cf70896334c03f8451048a05b430185a51b35062e37386a7111a2f220b6c16d025e180c29d846103c23ce20b6c00702ab03cc30b412f800e0592091cb3b155e05b45e94105876e) (q (ReplayFast.packedGroup 6 0x4406040c580223952051c01108150196008846680b300442ca40418a523e7a018c05707e100062ff800108b200c402089588063010401880a30e3e34d47588932808300c4000845908c61a740ec869d19f61c346468d5111c100c64b7800108b2256c0008463006233ec3868d271bda00c467d870d1a4e3ac449240318b362512000c5ff000200c479d847100820194062847500b23a82062c041101e0104018806501021c3464681cc80cb0104408403188ae010440788110fda00c440140578b661f8a020c5ff0002015c23880650082056c48f896f05b6242447489330bda33bc2114041808220f4032c05708e2000424e849100ca230479d84131e1e046c00340658082015c094883e80af000422b805701ce0b6c06280fb00ca238207dc5291a7203ec1578e850e1a1a2446c40fb8a5203ea074c2af056e214a062c90b124214a415785db0e2a3474211893480af00041f18457093a010424880c500ae001c460825b04fe054c0ab818703720414019405789fa015c41e82b51039015e41e81ab05b63a1438a870d1a3a323468988271066015c25240c580020f8c24e8dc50c49018e248847d11810106020800101d2039c0be814102f5010600080e9093a039c79d847102fa11340ae80c5029a104c031812d00ee01020a6c4fd02fa355c4a1894f11d2232c0908107161d0316238815f1e7605f47878cf71c82099c15e8077018a38fc34c819d15d6034c0f687570f6e18ea074c00101d205340bb817b82fa0914177807b066a010671f804082ef115c0be8164829b05f41f18141848a390403f82ee81d300040a08457093a05dc22b8f3b02fa05ec0a684fd01c61c346468f5f03ae141c29488a7056a03a20bdc4571e7605f40bd814d88260534644417b85b613f449080e30e261a6c38a8d1d084625440eb8925127a271a0bbce41029b01fc17b414188e20f8c24e814d122e05043868c8d0e2a347416d842302ee354446b417782821c5468e82db084624b20a6c8e305b60d0c29a84470d9e1b4468e871706b6195c70041419b6a255209fc5150f960aa43e3413992120aac43740e788ae039a093cd390fe901964818065055e21b207dc90b01df34e447b40659d0a36d415789068003000422b85ff00ca039e4ac896f123e0d0c22386d10e4a028e6a888e8811702ec49b4065800201942ff84570116256a04fc2af086e3a142b585711eb1022e47084430a0d01962ff869d00ca16644b4406599f61c346938eb11269012e2128b1e8003012c00085ff1021012e00080fb1e1e11c4025847901460efc20a8059901e16b465b80808097012c07d8f0f00021514238849d00b20efc20a85ad00c901663e28059101d000607d8f0f0206012c0a0847109221274045812702fa056c000807107e60efc073841508260c1c4b789210b5a0be407787150e2e39042888643026a12fc4b6890b0a86132426282af038a079c0bd8177013e0dda093c08b009603ec24e8f0f08e2049c1df8cf701ce105413385bf107e03cc72080771c7e04c425f8aeb0eae034c0ce87c30c75049e04581270bfe25ba093c08b009603ec24e8f0f028217fc41f80f31c8233dc03b813504ce38fc0988aeb0eae034c0f987c3027d022e07d849d1e1e11c4248808b02b600044608307077e105420985ad05f2049c4b587950da9022e02580fb093a3c3c0a08471029a0efc67b841504ce16fc09c80f31c8201dc09a8e3f026212fc575875701a61e540f9808b0526141c33e859b0f1a357a0a6c04b01f612747878141027201640798e4119ee01dc09a82671c7e04c4575875701a607cc0a6419d97422fca0a6c94f0f761edc148860f06050166787814101e6390467b8077026a099c71f813115d61d5c06981f300b204fe149867d1abe1e243c984310edd04e6094883c8263024c7364129905a0b4440f4127996e03ba07dc0fb0bfe204407d8127101e02043868c8d09fa1c6c3f3412781f617fc40880fb101e075c091c5070fc5046e1718f4c81f7012c24e872881df0c34742408b8eca0a42020c0410116158c187812281d321fc2a281d70b69038e0eb8cfa81b707c475f404b809638f472040b192420e4449a40a38fc21514032c80f192a0202025c5ff0096204440787f50102343c6ae40638822104c2df8eb51911012e238804b08ea018a02ec05d1049012e27080650bfe20443f085450bd21c7c0258d69010333ec2cd87f880cb1274031c625112638fa02ec3911051015e41383911055012e3f787fb0a561c8c38f86b91ad215946cb8578808b03ec0984017877e005a018cd0b19d6344a015c25b0789005e16a834c802714dc1034011802e27ac009802b0b1a005c01881b506a616ec1f980b100aa0c5402880a300a6011400b80110076273c5078a5514da04e40f382cf09860c143034031802601a4036802b002e14e421f80568027005c00882db002614e40188eb906f500c602e802b00620cdc6b88017006201740098f0914da00ac025806300f20e7a031c0170a72143c25b84b5038206fc08885748097005c00882db169e08b2018c01700ba004c29c801714ba3c24008803106a20cac4c44031802e012c5364013802e27ac009805d0056004416d84351b7a37641f9806300ca020c19b84b9006101960088017067629b4190803b096612dc09a814f029a26e451989cf01de) (ReplayFast.packedGroup 6 0x200a0dfc5ad0e0a178c615803f057e344c38f8d35043a008e2fe860109121c14615803f038637143258023046904e62d285cb037e08b409c41bf84b6169430085fd04e205644af87a70e0a06fa116c601045a0842011c6c7004508b6615803f04c2200c1168c2b1b8a0af412d827b185618042fe82bf046a122431280f302c6024c1ce87071132145c61f8219157509862d6825d9b6e013a09cc25b0272016211ac867045b30ac15f853d0e0a0876332821f054216a437280791045085e19f8f5e80d302a40344091895e0b84048850a841334742958359013a37c20f4c2e10dc634747038caf06a9048e2ff8123102100c60188802824707a4300880f0b36048a0f4c42b0ff1079e191832718e503fe24e84a9094e068200fc15f04c6007c07f4153803e054a0d0c01f0341000600f800082af007c0ab4141803e0502016c01f005905ae00f816a82b3007c0ac41cd803e0f62015c01f005506d600f834a833f007c3064189803e0a020b4c01f0bd5058600f85e68107007c2d5406d803e168a035c01f099901a600f857480cf007c6b74055803e0b62029c01f083100ce00f803280a3007c041404f9da6008e22383431229008612c8188803f05843cb8783003e18040b0806900da084421e8050803f013c02a805302d20584011873900d2019c035806d033e084400f88c10e861cfc3a5874d1b122314497871f0e8a35a422b8cfb0b361d0200fc73902c2008c0cf8021003e06d43a140218e720584011819f036a1cfa00fc5570046067c108816900a60154010801f009e07343a382ff118a31c41c8873d08b2058a0e6c73902c2067c0dac2c900e1067e7cd81610f2e0584001878300a305a40298055009e01441ca820903cd05a60c7819e82c3008c3a4816108fa014439c81cd036a0154003806900ce01ac03682bf08b60efc171841a82c3008400f8161098e05a40b082c9033f008c3a4416180461d24301819f02c21e7a0cfc4810ee209720b0c2bf0042007c220816880a7019c03683a509221ce40338021003e01b402982bf02d201c46ef83a080a71804011806900d6019c0368021003e0584160874d0e76153c3a582d10e820e842518d54804b128c0044023804617ec0cf402382fa008c012828d033e05f4225854e804b008c033806d0749008e300819f0942067c03480670042007c012806d093a08742288023015e09b408b82f107bd008e0cf821d093a05f4010801f02c201a4011806b00da08b427c8053022a096c0f481bf12bd07a60f482170b620874010817d003e058408285410bd21c7c6b487bd19f616643d7405384c201a4033805500a601ac0368e5904da13746a58105057a1572116c19f0946007c24e806702fa008404d810b004a01b4179421d842e067c1f9826102fa123a0f4c261033e128c24e821700aa013c0288787043a08b40f4823507c90876130819f0f0e128c10b82750439085e0be819f042e153a136c7e50e7109860cf8477050507a602a805109ae31ea0cfc06700da09841d2873900aa01440f4841304da064c3c7819f0ef109860f4817d00d2019c010801f00da09dc05783a1095a153c1308457022d067e0f4817d00aa008400f804f00a2067c0f383f502422bd405d8161057a1d6213bc17d003e00840b1845904ed07a60f482831aaa09fc034806d087d0a0e0be854e83d305f4034806d0a9e09fc21e84c703d109fe253827780a2013c17541e980ce007c057817d004207a471b826084eb04843b3426d80aa01445f38b6717e60b9c68d42618c4a1ce212ec06900aa01440368481087e104a121c5450eed08fe65d85e8846b015402783f502fe2bca116c04f00a2210a10ec05107022d8210bc4750f2d082619e8c70839b10ac0e642079cb20fa404b841081ff03fc1308160838b0abc3378e7a831307fc15687dd053904762a3834107220e1a071c5510176071202dc05b1186038c6a9871f1a6a1bbc38e88cb116630ac6f688ba81c7233407182c11159038e07188cb100a016c461811d11660d0c07188cb0bfa23340d78189118d06be36787231f8a11220c4c4af01c6232c2fe88cd0a8a0e5c295805b11860d0c2e38d1d199a32d478081fb035e212208ec0e31196336402d88c301c6232c3958c2b1175038e6ad805b11863a143868d27197e062201ec56f0079016e3ed8007103a0824108819300b61b5c3dc849880b7191410388cd1a8a082410b805b0db235a4071405b8fb6001c40e82110326002445d805b092e22fc20e83bf0b7a105408e81808413085c30088cb01c6082438642178872085c46682070e1a087210bc2170e1a1efc6a242178872085c38b821d8f7e3a6c46542178db61f6c003881d041208440048d551acd08266b08207991a354a0f9c57f0a4907a6033806d074e0a320f3c33315a5078e4348b9883c3121c31085730af61b4422385090a063d920ecc5b30e1504fe3be813e8003126c00041d78a6e363c334821c839b01446bd41c5870e1ab425d41b78a563a620d4c23f1bc506860a084ac830f198c14e86d10889053612e814c8273164c1ea827c81d303a409c417b8fc21b144004177867e35420abc20d041104fe09f82a482a7126c0a0414d8372257a0a0c601000312a40004011802209d2096c011195904a6008840c8237004479f41058022345a07dc01107ad039e008846c8183)))) (q (q (ReplayFast.packedGroup 6 0x1244004406589fa2dfc5b28267041e2b4406a82bd00da01940828cc5181e2dd45c3826500e9019671f80651b0501b65c78b7f151e08a40b8808703ea2dd2032cb6504ca2b445bf815d04ce0354151806d1292089c0328d02824f05c45b2411182b6057c15e80cc82172e3c10a821916d62a3c63e8ad102070af43ea81f5021502e65bf8b8f003e08645478dc503a601dc5b2821516d62b4409282b71c8230ac5998b7504760af4450401f96ca09945bf8ad116ca007c15e82c105421f243ea87d31aa208ec2d9872116ea19e40fa828b12be095402d401f970e056c5688b7f01aa2e3c0928171151e074c6e280771b06334c00f826712be2ccc05c4065841e03cc4e8822b00ca2e1c60780b8819f2e1c13c80b996ea01d611d858480df2e1c1338cd31d5233dc03e8b9f0792070413c81a516ea033c05c84c10ce61b043478eb51749013e29f806f041608bc3328ad116fe01d40278b0c80eb1b94081810480df14fc5b2806f01da0492037cb650f8a0bac0b2807500dd03b607981550aa901be5c78b7f15a2083c5ba808701722a3c339861702aa18bc0768b0d00de2e1a03ac075025217ec166410b84762dd2081cc0f16ea08ec41d404f8a7e2e3c5c3810304d6016c27e827d048a097c02740a980921db2001c0030f9d014e5f7805901fa078a001c10b0c02200c0858ddf1f82000c029817b01521f1415e87d509fe20442f487230cda37f43fa40539006042c00188091bbe05ec408854500a5042e40180030df902a63f382ad101d014e407853310b1000e02983390006014c19c83b91f5602a402d81270b4a04e4088815f021504e609c8715194a203a09cc2db0dc6144464c81390ff9042e1a483b907be01dc26c810a8223049c2d28053067202a402d83b91f5608443f3813f0ffe07fc12b829d0d0a1b8c288813902220f7a09cc2db05da369c64c8da10fe63b1c2588806824f014c054833907723eac1088003014236b46ca8cd31b4e368471e84d91d8e1d72088c4d910bd02a624180530672355c04487c5000636b46ca8da70ffe368431f87f50fc620347638121172d014e22e88030152014c40840a9858211a440787e70f9e07fc15685dd030d014e3e7845d1006014c29b812680a711a4407402d81120eec29f80890296014c1068157022200b2029c53f029608ac11781bb015202ac02981688133054c42840598632079a027c15702c1013600287ec808310ac04c4023829e0f8200ec6b50cc100163fa8139000a203c0268d3b1005001609c880f037e01343fa8341009e00140ad87c501c620ea002c04d00461cdc39983c903861fd402787e70082001402b801d0421010639b87330b860d042a3852b02f61ffc2f482430e461c8435686b907060e1c02087e305fa03540f88809095e16646668f930e0608141018251076a19c2002c45709220ee41a7800508ea081c486809880470ee402685cf0fea151c02782090112079402c85ad0a8e14ac2f482430e461c7c1258d690faa0af43f382ad1cd615b42ec401d8a8e007473c80228413013409c81c30fea016c652870d191a36243ff82d30c05079600986f8809b070c408401d8a5616c41218d890e461ae402081f10682151c356838701aa0e0c17d804d1a3a0d5c38f8d69047e007421184210471070e2fd81390fea151c027852b069e17fc1ce82c70f8a0b1416087d50682203c10887e70b86375410085a0837f1fd43fc837f1011065e16587d4827317f403fc7f50a8e013c4088601042201fc3fc88091f620e2c350407f9022202403f84af02721c8c02b8d1282731f3c2e283410a8e14ac735870910761f9a03fc5c50682151c29e84bd100606bc03f8ccd101101fe1a086ad0d72082437d87d4809f0e443fa403982be00aa011c3970a56151436b86f70e1a125424c85690aca365c193814701be07c4701400d8c0200fc0118039127608443fc82bf105a064c00689228073201401f8545009e17a438f8d351bda0afc418803900b61244011880319ee00240c98055820e2c7a027c03f0b66238401f85b30c421b446b988d8807300fc3958955057e0af401f802304821c8c288889911c2072c4ab87210d5e20c46a389470b7e039c1d4859f0e4a1b6c34d849109fa040c3728e4107a21c14027807f00ee0b6c02a853b0765008e01f86010a8a00e40118c2b027208440cb8527037e0e5c34b8914837f15140df89150ec62474738854a837f15141a186cb035e253435c8388832f252c60c891a827300fc3008545057e008c61582310bd21c9436d804f842220c44018f8f122d00e615f8023007e00e41f98c2b0c020f242a282110bd21c8c3928d1d0d721b6c09c804f0a4e15141bc404f8422079418b876309d613942718613093212543da804e827300e42a285e90e4a1b6c39186b90f521eb441b891b1f420e5c745865d03e21264272804f832a065c70140238046172c2d283b70b7e0a8402c40238272008c2fe8601037e12242d2803f10fe30ac0ed81c30a8a17a438f8d35043a08d4116804f106108d643f85450bd21c7c69a88ab122a1c7446e422d8a8a0d7c48a871d128d08766808ea902b1070e01f887f1856070a0dfc03f10fe30ac10e4023845a04e42f1803f0b4a21fc2e581bf0542344c02c80c10e3e03242aa8d35004508b62fe8139000e05ec61581c3007d087600381c384ba) (q (ReplayFast.packedGroup 6 0x8c1ba40379aae35ac07c8c8900861f9200dc037026e3afa00ac603001b17f400a88110076171400680150c0208442fe87cf097a1fe400d817b0ffe3d7c34f83ab0e421fb47d4805b007e1f8a00dc0150bfa006c00a800d00761f3c25e87f90e6e1ccc2e2860104223ea47b18f4500b61f8c02b87c50b2e09543fa88091aa20e5425785270e461c7c08082430afa1ab435c8ec709d20ec41d78f9d0faa093c37d82e91afe038c0ca81c91bea0d1c302403b801a00542fe820f0fc600ec3e28d510e461c7c3368c9f00fe1fb47d4861d0fea37f441d403b8076005400685fd1ec6006a01dc01500ae1f8c10785c5001a11043ff8f5f0e4200ec7d4800300b61fe41d5803f821a202201dc0150bfa006e03f87ec801b17f400a8811001a005400d8803002a1f9c3f68c2b0ff21f8c280859f1011006e2a28601042214ac1cb801b0c42022c1a18fc7017a040436886a900760c8436581af06b2112424a8ca90d7202742bb80d9028e3e841b781f103f6084c7018cb30ea9006e40180158c02084400d80cb002a003401f809100aa017c39187250db61a0406083970d723a2c4aa84e90f3a15147d0820f0932066c0cc80db12ce24aa048c91703c223c202ac0150036017c34086010422006c2a2801500be1c8c35c8fa1016a032c02a82c301e1017e689805f07990156418838d10490056065801b016a015402d8601042217f40488825002a20542a2881f0356344c391871f0d72327c7d08cf30496156a00ac397002a20b40d58d130e46347441b847f105102460ad80cb00360b0c04888f111a63e0444540918586015402d80d5002a056c00d860104220e5c04888d1110623f46a087231a3a241c23f88f68123180410883970a56015402d80d50586005400d85450b8a039c46d8881040203ac04888e481d70d0446c40e7872e005429e85ed0e461c7c64f82591f020a7c44a889f03f607a206ac15b0196006c2a2860104220b0c06a839701ce13c40758cbd109903ae2a282ab02ea2bfc44040e78a8a234442988830b66092c7078d091f41035647888d311aa215a065c01b016a015402d8fa9001a032c418882103b2207a065c2c300aa016c7d4800d1f4e11a400d80cb018223847c088988197078439588fc807f1da40f08798803717f44b485fd11d6015402d801b1f5200fc4ad8fa708d225141d6890b0b3e3f4436980cb0bbe33cc43840cb8bfa00fc48582590b921b3436985b70bbe25b465388a30dda0d8440b401b8bfa248401f890b0b9202d441f801b12b60d0c47582c3114615241008ca70d0a33344b4401b8bfa00fc48588eb0c02084449085c900aa016c06588a30a92080400d8871002a25144b4838f1269032e2fe80b5058620fa05ac05500b6180410885fd02fa032c7d480b5048a0354485892102f221c429e80ed039a0b340468df0816b015402d80cb1f521804108819302fa022401f82bd04b613f4120895f1ad61c940fa86db0c9206040c180b5089639340ed83d31f1e222c1258856816b02d45e683f7176a0a1411d888081ab1514108819309d632a2065c17d0195033e15588f680ab099c0038055019700340b240558c02099c0048007042217f402a803f1ede1dc467b80cb106e2094416860b072e205429e820b035607a43918d128197099c00482110326189471f88ed11261daa02ac601042217f40658193019e099c00480d519ee015447e40d580121dc2067c601042217f4065819304ce0024153825705321dc467b893d163d032e1338007104220fc1538225103d0306006890281732c340bf8ac2816710ac1be408f829e0562045c343072e3cdc0d740878116229203ac50d049101be4b18c0504de3122035c5ef00ca05bc56c8bb304762f02032cb2f165608ec561400b845201bc06784fd0582082c0358075057e03cc15e8d930b9a087c30180ff1ad6002c1e983f70f89002e068860301fe35ac11481bb04ce16242bf851b001601942df808702260f9c255843301d60142043c775010e0684180808f01662c02047c757033a023c3a84087829e37e475684da8017180c07f8d6b0b82002c0a7842b022d002e277818b05d60c5c0054075857e01bc114806b0b120b0410f8817019e13f46b580f30c0603fc22a8e1115d603d45748c491556304c6128171010d01be105806b058208bc10f82bf00de180c0368cf71d520c240f98365034101be03582bf057a1624160821f102e08a4036845500de1f9438285bf0f8a070439a807901960baa035c06b00ea0b0410f881719ee334c03e86031ea63f0c382406b817201d4160821f0a3608a42e881b901ce01ac15e82bf1ad6344427780890182058c049860301fe0b5c3ab87c48173146c11480b9065e033e15e81f4817302e402d80e70ba2022406080750582087c3018229037201ac15f80ce80d7057c035844d1c39033e0b18093121a0c5c07f82ea8173087c03a82c10452205c133860319ee3f0c38281c100fa334a03ac4fd0452146c13c832f00df0b0410f82bd00da1f943ea8ec70fc62044216880c80db03fc30140658cfe025c26d404f82c6024c175401f8222007c02780b8803f013c5bf810b003d013e027806516fe2d945868ad1171e049402d826f02062daa027c065041e2b445bf80d50546057c0ae815b0232334c5b28077026a0af40368e3f0de61f4402780cf00de) (ReplayFast.packedGroup 6 0x10c02e8bb916b604ec03784a309422ef45df832300920aec08787e302420a140d38bb10d8607d47258ba8809304ec02480d7152600d410d8ba903ea2ec406e8c5080df2d6c0be83f705762a4c10d8ba903ea2ec414287e280bb310c0108015094612840c5805d16fa05fc7048ae280bb008400a84a11882008400a8491008603840d186510d82007429681a708521f8c09085b916f2017406a80d301461a5404a405d8086068c328867b056601bc3158293038e19aa00ec02102fa010c6198015094612842488c2d185e308c0078bbb01c205240d186510cf61b040d383f302662dec09080b511d6220400e828e80870084021805d0076021c1258c3303fa092c15b80b5014606a405f4087804201b202ec02100ba092c036c8a3016205dc440405d8042017400a80ff1861017610782bf01cd010e010804300c60052021c0210086000400a40438076008401180430496017405188eb056e04846ab8b7a80bb0084011804304821c8c333824b004600ec00a80ff07a6027411082b7056202d402d81210037011400d40439146085c058401d83fa1524125852d194a16746be871503ae3d0c33686b9036206cc2d7823d0f1615a4276801d03a1008616382c10bfe17ec108803b0042092c02180b70fce0adc02e4043849600ec02180cb055601760c98bba8087092c1568c32804302c444080211105008e3ff808700860b240114043817a24041578043112e03a43868cbf052e237a021c0230596021a011c0bd0a52008c036895100ba16644a540238086084405e82b5056e016c011886280db1c9c021c82f01d21c5c36d8fcb1251008e01180431251008e07f85ff0ffe1244460806d0ffe20bc022848f05d60da471980a7004501b629f814b00da20bc076853f029601b4022882f017a00b449c859b01d611dc4a8850711bd03ae0d0809f814e0baa021c0bd122a14d43ff84910bfe23044a88545072220bc04f804301d62402076c04501da07ac2508cc705d60f1c09840ed89423552043c0bd12a2021c48082af10f6237a043c0bd01da1c7c6b4808681db254414380eb857a225a074c0bd010f36d44a5405981fa021c02c8c7e8047008c0d0406d88f2067a006c00d00d9039e00680e881c7003409f40df801a1f7a06dc00d0fad018600680608133003404c40d9801a157a06ac00d0f6d034e00687ba8197003440740c9801a21ba060c00d123d02fe0068932817b00344a740b7801a242205ac00d11d102c600688a0814700344b74097801a22d2045c00d1015021e1928327063501fe00680f680df01bc03f8727010b34cc35d8d4680ff0b44451406f87e601bc00a8491103223043ea406f8bfe0844084888e80bf01bc134405d8bae1c3464680479ebe1822000c47508fa0004418800100ba017a000c47508fa059415e800d08ea11f400080b5001a11d423e80011b2601fc045847b1c86011c3f2808d02d6021404382b510fa24bc43b4087801a021c44d86a31ab902160068891056a21d2023c00d08fa11d40b280011b260a84721807f0ace022c25184a107e6124437280f301a610ec0b1808501222fc45b28323027a011c04480a30d5602fc27d8628808f003423e84750dca00046c9807f1c86024454c803509422fc45b2813d094610ec069804707e6124467b83c91796088c0f78172812305fc2ac408b801a000423e84751b26022c03fcad900fe390c0b7817115861b9453c407f9ad601fa045c00d08fa00046c98475011602446b5816519ee1b941508e4304f605cc11d8bb302fe2dd2048c00d000211f46c9847502ca372c15187e500d607540fa85f681170034000847d094211d41e4808b069e024469780970162162a04bc00d08ea11f46e581650002128c5f585671b2635ac3728e4307320a840b980fb047616fc0ee8bb2812300341e4808b069e11f40008d93094211d40bf80911ad61b947218127151d02466e483e90fca025c3fb83848117003405b80bb09461284000847d08ea0fcc248808b032205fc0488167173602d648680b18fee1f92048c00d000211f42508037173d022e5f58bf102ce050c09e8b1d1ad62d9203fc7f709ed017e006847d1079017623d847d0d3a20ac1a284470da21c5c6da883880ab33ec38a86b90d5a14a41ca8ea30df615dc23240438682038a020c08d001500fe248801702b601c2015c6e501e602342c480c90d6e33dc03b802b03a500ee006883d007e20fc0d5803b1ecd00fe3e2800d107a14a4162881f1032071416088208077166441b401b9702054c5bf4017802e144c07f8710802f00ec23a8ddf01fe387401f84ab002e03fc2ff80b11901005e02180ff007611d470e803f024612ac020837d0e2214646ef8017003601544918391190101560ad805500ba0bac71987e480ab0f6c5a48dc5020e062402d401791b623641c88b4907b6041c798805b002e231200dc0ff003623f41128055055e250a00dc5b301fe180468982d10e4624cc3dd89091a3a1ae41c88d19084606dc6b18f8117362fac5a482dd03e2037c00d40558b66344c38f8c9f04660db402d404381fe00ec23a80411bbe244c46982d10c02247a01fc475077e3d5420983ff034100ee01f80ff007500fe6ef804d01fe1c4423a8e1d0256377c1df8007036a10240d088ed007e3c3c79e403f8112221201dc4751bbe33c42f98c888047))) (q (ReplayFast.packedGroup 6 0x3c6a014c027057e027401480171aae0b040bd82bd0faa00ec2488019041600f467b8ea919a6062c03b80af0de61f4429f81f509462ce471e8da70eea043c39680530e6600dc3fa8d0705d100f600b8d5702ba0af401d801900b601bc04d804d0032016c03784a102a2128c08784e701fe1244105853f015624fc115803d0652019c0fa831303da1cb435287331a0d00a615f82bd0e0a075437287f70faa00ec00c805b005201a428b40298032027415f82bd0dca00a201ec05109420542014c1530051009e04e82bd004d00a602d803d03ea017a013c02700521f5400c805b0082024c04681531ea608a403e81f5022a017201ec05b00ba1f5200cc019057e0af4160800d1b2613f46b58039807600ce01e8ae480330afc15e82c1002a00cc0ae80390b1200346c9814d0106128c08784fd1ad612840c5894903ea1dd400b85c10922099c14a820f009a041426584d300b21ccc00c4033857e00ec15e8d2f09fa35ac07986e502c600cc00580930132008457240198e5a0cc4061808706c50026022856102ca02c4025844b001205b41e98eaf19a63aa467b85fb003210ec2b182d7017601140798fc91d5e00ec0718e42804b2a2c0bf8a74803301dc2518ccf011e021400c40098096002402286171c66073c0aa816508961584058803b004a3b5c0074009808a185c71981cf011a05540b2804b089602c401d80091c7202b4449800e8013012c2fd86350012012c2fd80450c2e159c71981cf02aa0594229844b016200ec00788ed018a0b32007c835001e1bfc0b780b8801f003c1b185630ec1002631a80451c66073c0aa816508a6112c058803b0012128c25081511c86138402285671c66055405880df00c2090439186b9036e025c29f80ab06e603140fb806b01b5012e02280b10076018c0aa81cf1c661f04025816f05d603fc320821100fe2fb2031c0b7008a018c05840b7816202dc31240bb9dae08a205bc0450ac200ec7578cd30f8201f47a980e280c73f240798062816b122c000848e812f23c415782a7012d02c606587e700b6095c2ce82a90a5236943f34045858e001c0658045000e2042022c05b000e01143f340a7802e000a04ec2c10029022e2ff8036810f1a3415c40858bea005200ec01d0f9d01be3e0806995d609ac0254065831a364a031ce3301261f9407f86250012112c0b5405d8bde01941358ae9182608ec612405591e20abc060404981ae1bd40684037902200dc000802300c6012407f80550e1a349c769895b004620fc4758121003f355c00f4055814636d44b4403780aa012407f8811007a0afc408883f006e0bac71983d280ab0af4024c81101461fa4485400380061ffa002c5290a4e022a001c003000a2042019c53f029601a40194005819616c4689871f1ad236d440440038fc61f9c02487c500061f5410087f5017609ca001c04902ca110402487c5019617fc1088085000a1fb43fc811b000501263fa80cb0bfe08440848049009a120c3fc4049900617fc10880cb00921664404404980aa065a022c3cf0e3e0aa42d38d6d1945008601e80210057016c065859d0fc6032c28382c11021008615f803d0fc6008401e802b003a1f5416088111aa21c7c6b487230a22011406588090d66072c3fc880d046e1232015c2c1005501161608811049e00ec13382951aa21c8438f87250cf235a432485b30922032c4048d750572186c327804505d21fd2022c1a3023e05140c2823b051100f6010803d00760124021805d00da021c00a80451aa21c8438f87250cf235a43248ddb00b600ac03785710a0d011601e804900ba01b404380150076011402d8255056a376c389870d001a19e4322806f18b50116010804300da00f402e8087002a00ec4b4802b0002008c0228121013a158c3708948813b054c2518b9a8057002c4a484fd037203cc01586e5001a020a043c06d007a00ec024805d014616cc043821103260ba405f408780860084043826700ba00f401d804900da028c6a887250c921c8435786790b66034c06a824f049a152404e800100de008c2bd812106be0fe42978185063208ec3078288813b002c15d800d00e1021e02e803d0076012403680a31aa21c9432487210cf20084021805b04aa0054037800b057603fc038c03705d501be000802302421af411d818480db0b04021405d8086012401082c1016a23ac34e88e100ba016c0ae88e5007216b47bc8e0e80bb0ad42ce80151e86005c43f4043807a0b3402e85ff042200f401d81930092010c29487a280bb02dc2ff803d007602d402482110c8e02fa024c049058201b2024c88101621c64441403d807a0afc1638881110602c445185b3119d00f6163803c808723dc1ca84990db235a46da8906807b0afc2a48015092201c400b80430092242c475895b04020abc30f803d19a101262a4849100e2005c02185290aa603bc4814043814602dc0de80b48043010c00a82c1003a1f3c064852900422102021c5ff003a1f3c0648529108221c402180e7048e214a021c01d10e20afc00e8841019200ec34e80f110ba357405d87230e4a1ab4324811d10ae377c0118cff1099008642981c510990076021801d04961f5200ec01d00760afc021802110221f8c06586e90fcd0076010800d004205f4166801d008601246b584fd00b60acc065404980420054248817d003a) (q (ReplayFast.packedGroup 5 0x3cc00b8616800b114400380f3002617fc24880011182128c2b380ff035a002c0028555045200247e482cd00ea04bc008400b8026124400088c10076128c07f843b0032002c15e8d931aae00340078a99012229e2006c0130942124400088c11aae062c01d84a301fe10ec00c81ad00620f2400582bd1b260f4c0248035001a05c410c801f005202a45f8884d03de0484111400d8026124400088c11aae03fc006400b8026124400088c10076355c00380f301fe3f2472180550722002a007c02515290006003890d002a004c00080070166068407f800e802b0afc1618042801f027c01d40078026001c007802700360592007c0070076005400980ff094600042508d57003600240b282450112114c05086bf003a023430b884f1e3e003a00dc015002603fc00281d30fc9001e0098037000e007415f808d0035007601c8012802b004c07f87e50026023400a8007006e0afc00dc0730399005603d807900ee039401d8c89002a004c07f82eb002f004c00280191b8900560468009048a0732009c015058a01b2006ce430075002e00180cf01b1000e005867500160b043f380030b7a0b143ea8201009a032c0158089025a0294129829f1ada0202005c0150016008c3f1800b00060af4006803b02420084005802b0036003600582bf0005002e00587e7000a0af400e400b805620440658545002600540918017001a002c3e7802d009900ae01580088033054c0c784a30032024c71981ad1126031a00cc18f005e24340a9803b15ca00bc0c78153006606b400c81548067063c01781530002224c0198e5706ea369c277867f066a367c71e84df1b66334a019c155000a074a017c1530002063c01d87e51e6a17fc0178617057a3dcc019402f8fca02340c7802f039a00240ae80b48063009c270847508ee00c44a289130a8a38d42f487230d7206dc4914031806214a42cd8cf90e1a32340138475008e022a018c02708ee028c27082410e461ae406081b7017d009e00b8031006e009c71980031f9203cc01cc0ff0fc900c601b803b01fe0bac0188d56806f00fc0ad80a6806300fc0ad800280532f2c014806515d100a601d817f1aae2e1a00cc2bd0041002e06580310ff1001604e8019000a001c01d8029001638cc01b814100e100de75480ff06d100a600c8005000e00046ab802902a600640028007057a00e2014c019000e009e15e8d92800b0afc15e8027019a082c00285cd0099001601382bf05820af401d809d0922006402d820b005201e403e81df015e1bcc6448cd3069e07d40fc8775000a01bc27384a3021e1a940d186530e6600dc01086931a0e015c12180950726) (ReplayFast.packedGroup 1 0xc003801301fe124407980011182355c01d8005004e013a002c0130bfe124400088c10012001405a40098026124400088c1000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23021 : (runProg 6 (evenMask 217) (s23021,get4 s23021 0) p23021).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h46 h47 h56 h60 h64 h77 h78 h91 h95 h96 h103 h114 h124 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u94 := (R u128 (R u96 (R u95 Z1636 95) 96) 128)
  have u92 := (R u128 (R u96 (R u95 Z1639 95) 96) 128)
  have u88 := (R u128 (R u96 (R u95 Z1641 95) 96) 128)
  have u80 := (R u128 (R u96 (R u95 Z1642 95) 96) 128)
  have u53 := Z2719
  have u117 := Z2720
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s23021 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4875 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u53 Z1038 53),(R Z6402 u88 88),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2221,(R (R Z7509 u47 47) u88 88),Z2221,Z2221⟩,(R u128 (R u96 Z3306 96) 128)⟩,⟨⟨(R u68 Z173 68),(R (R (R Z5219 u60 60) u91 91) u124 124),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1339 u94 94),Z6740,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2440,(R (R Z7837 u46 46) u47 47),Z2440,Z2440⟩,Z3589⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R (R Z5556 u60 60) u124 124),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1787,(R (R Z7031 u46 46) u47 47),Z1787,Z1787⟩,(R u53 Z2726 53),Z3835⟩,⟨⟨(R (R (R Z728 u13 13) u31 31) u47 47),Z5998,(R (R (R Z728 u13 13) u31 31) u47 47),(R (R (R Z728 u13 13) u31 31) u47 47)⟩,⟨Z1984,(R (R Z7235 u47 47) u88 88),Z1984,Z1984⟩,(R u121 Z2932 121),(R (R (R Z4543 u60 60) u103 103) u124 124)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4976 u60 60) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1100,(R Z6471 u88 88),Z1100,Z1100⟩,⟨Z2249,(R Z7628 u46 46),Z2249,Z2249⟩,Z3375⟩,⟨⟨Z248,(R (R Z5310 u60 60) u124 124),Z248,Z248⟩,⟨(R u95 (R u77 Z1485 77) 95),(R (R Z6819 u88 88) u94 94),(R u95 (R u77 Z1485 77) 95),(R u95 (R u77 Z1485 77) 95)⟩,(R u128 Z2486 128),Z3671⟩,⟨⟨Z512,(R (R Z5706 u60 60) u124 124),Z512,Z512⟩,⟨(R u4 Z1834 4),(R Z7080 u80 80),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2751 117),Z3883⟩,⟨⟨(R Z783 u32 32),(R Z6090 u47 47),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z7284 u47 47),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,(R u57 Z2955 57),Z4656⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5070 u60 60) u124 124),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1155 u31 31),(R (R Z6558 u47 47) u94 94),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2295,(R (R Z7678 u46 46) u88 88),Z2295,Z2295⟩,Z3430⟩,⟨⟨Z306,Z5388,Z306,Z306⟩,⟨(R u96 (R u95 Z1583 95) 96),Z6895,(R u96 (R u95 Z1583 95) 96),(R u96 (R u95 Z1583 95) 96)⟩,Z2613,Z3727⟩,⟨⟨(R u4 Z560 4),(R (R Z5780 u60 60) u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u53 Z1874 53),(R (R Z7134 u47 47) u94 94),(R u53 Z1874 53),(R u53 Z1874 53)⟩,Z2806,Z4084⟩,⟨⟨(R Z914 u114 114),Z6182,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u121 Z2123 121),(R (R (R Z7430 u46 46) u80 80) u88 88),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R Z3050 u91 91) u124 124),(R (R Z4726 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z5154 u60 60) u124 124),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u121 Z1279 121),(R Z6662 u47 47),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2382,Z7797,Z2382,Z2382⟩,Z3506⟩,⟨⟨(R u4 Z352 4),(R (R (R Z5485 u60 60) u91 91) u124 124),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1729,(R (R Z6972 u88 88) u94 94),Z1729,Z1729⟩,Z2666,Z3778⟩,⟨⟨(R (R u77 Z646 77) u78 78),(R (R Z5850 u60 60) u124 124),(R (R u77 Z646 77) u78 78),(R (R u77 Z646 77) u78 78)⟩,⟨Z1959,(R Z7196 u80 80),Z1959,Z1959⟩,(R u56 Z2875 56),(R (R Z4328 u91 91) u103 103)⟩,⟨⟨(R u4 Z973 4),(R (R Z6310 u80 80) u94 94),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2177,(R (R Z7464 u46 46) u80 80),Z2177,Z2177⟩,(R u128 Z3196 128),(R (R Z4804 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R (R Z4891 u60 60) u78 78) u114 114) u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u117 Z1056 117),Z6425,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2225,(R (R Z7527 u46 46) u94 94),Z2225,Z2225⟩,Z3331⟩,⟨⟨(R u1 Z181 1),Z5251,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R Z1366 u31 31),Z6746,(R Z1366 u31 31),(R Z1366 u31 31)⟩,Z2450,Z3596⟩,⟨⟨Z461,(R (R Z5584 u60 60) u124 124),Z461,Z461⟩,⟨(R Z1813 u103 103),(R Z7042 u92 92),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u53 Z2735 53),Z3866⟩,⟨⟨(R u77 Z744 77),(R Z6014 u46 46),(R u77 Z744 77),(R u77 Z744 77)⟩,⟨(R Z2002 u47 47),(R (R Z7245 u47 47) u92 92),(R Z2002 u47 47),(R Z2002 u47 47)⟩,(R u121 Z2937 121),(R (R Z4577 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z5009 u60 60) u103 103) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1123 u88 88) u94 94),(R (R Z6494 u92 92) u94 94),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R Z2268 u60 60),(R (R Z7644 u88 88) u94 94),(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3385⟩,⟨⟨Z264,(R (R (R Z5324 u60 60) u91 91) u124 124),Z264,Z264⟩,⟨Z1507,(R (R Z6829 u92 92) u94 94),Z1507,Z1507⟩,(R u128 Z2494 128),Z3677⟩,⟨⟨Z526,(R (R (R Z5722 u60 60) u103 103) u124 124),Z526,Z526⟩,⟨(R u68 Z1848 68),Z7101,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u56 (R u53 Z2755 53) 56),(R Z3930 u103 103)⟩,⟨⟨(R u65 Z840 65),Z6118,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2083,(R (R Z7399 u80 80) u88 88),Z2083,Z2083⟩,(R u121 Z2982 121),(R (R (R Z4681 u60 60) u114 114) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5085 u60 60) u124 124),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1178 u88 88),Z6610,(R Z1178 u88 88),(R Z1178 u88 88)⟩,⟨(R (R Z2320 u13 13) u46 46),(R (R (R Z7693 u46 46) u92 92) u94 94),(R (R Z2320 u13 13) u46 46),(R (R Z2320 u13 13) u46 46)⟩,Z3465⟩,⟨⟨(R Z330 u103 103),(R (R Z5409 u60 60) u124 124),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨(R u95 Z1595 95),Z6904,(R u95 Z1595 95),(R u95 Z1595 95)⟩,Z2639,Z3733⟩,⟨⟨(R u4 Z566 4),(R (R Z5799 u60 60) u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u117 Z1905 117),(R Z7159 u46 46),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u56 (R u53 Z2810 53) 56),(R (R Z4112 u60 60) u124 124)⟩,⟨⟨Z928,Z6206,Z928,Z928⟩,⟨Z2136,(R (R Z7439 u80 80) u92 92),Z2136,Z2136⟩,(R u57 (R u53 Z3123 53) 57),(R (R Z4753 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5175 u60 60) u124 124),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1299,Z6682,Z1299,Z1299⟩,⟨Z2391,Z7810,Z2391,Z2391⟩,Z3534⟩,⟨⟨(R u68 Z373 68),(R (R (R Z5506 u60 60) u91 91) u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1738,(R (R Z6988 u46 46) u92 92),Z1738,Z1738⟩,(R u56 Z2678 56),Z3789⟩,⟨⟨(R (R u77 Z650 77) u78 78),(R (R (R Z5861 u60 60) u114 114) u124 124),(R (R u77 Z650 77) u78 78),(R (R u77 Z650 77) u78 78)⟩,⟨Z1964,(R Z7200 u80 80),Z1964,Z1964⟩,(R (R u56 Z2883 56) u64 64),(R (R Z4409 u60 60) u124 124)⟩,⟨⟨(R u4 Z982 4),(R Z6330 u80 80),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2184,(R Z7474 u80 80),Z2184,Z2184⟩,(R (R Z3232 u47 47) u64 64),(R Z4824 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4902 u60 60) u78 78) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1077,Z6442,Z1077,Z1077⟩,⟨Z2236,(R Z7576 u88 88),Z2236,Z2236⟩,Z3351⟩,⟨⟨(R u65 Z208 65),(R Z5266 u103 103),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R (R Z1419 u32 32) u60 60),(R Z6761 u47 47),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,Z2454,Z3613⟩,⟨⟨Z476,(R (R (R Z5660 u60 60) u103 103) u124 124),Z476,Z476⟩,⟨(R Z1817 u103 103),(R Z7068 u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u117 Z2739 117),Z3875⟩,⟨⟨Z759,Z6046,Z759,Z759⟩,⟨(R u56 Z2033 56),(R (R Z7254 u47 47) u94 94),(R u56 Z2033 56),(R u56 Z2033 56)⟩,(R u121 Z2943 121),Z4604⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5033 u60 60) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1127 u94 94),(R Z6514 u92 92),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2275,(R (R (R Z7648 u46 46) u88 88) u94 94),Z2275,Z2275⟩,Z3417⟩,⟨⟨(R Z279 u78 78),Z5339,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1517,(R Z6843 u94 94),Z1517,Z1517⟩,(R u57 (R u53 Z2518 53) 57),Z3691⟩,⟨⟨(R Z544 u91 91),(R (R (R (R Z5740 u60 60) u103 103) u114 114) u124 124),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u68 Z1857 68),(R (R Z7115 u47 47) u88 88),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2759 53),(R Z4023 u78 78)⟩,⟨⟨Z869,Z6138,Z869,Z869⟩,⟨(R u57 Z2093 57),(R (R Z7411 u80 80) u88 88),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u57 Z3011 57),(R (R Z4697 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5104 u103 103),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1203 u32 32),Z6630,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u77 Z2334 77),(R (R Z7744 u46 46) u94 94),(R u77 Z2334 77),(R u77 Z2334 77)⟩,Z3471⟩,⟨⟨(R u4 Z335 4),(R (R (R Z5428 u60 60) u91 91) u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u65 Z1689 65),(R Z6913 u46 46),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2649,Z3739⟩,⟨⟨(R (R Z595 u80 80) u92 92),(R (R Z5815 u60 60) u124 124),(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨Z1937,(R Z7164 u47 47),Z1937,Z1937⟩,(R u53 Z2820 53),Z4127⟩,⟨⟨Z941,(R Z6220 u46 46),Z941,Z941⟩,⟨(R Z2161 u46 46),(R (R Z7445 u80 80) u94 94),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u121 (R u117 Z3149 117) 121),(R Z4766 u78 78)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5191 u60 60) u124 124),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1310,(R Z6716 u80 80),Z1310,Z1310⟩,⟨(R Z2399 u78 78),(R Z7820 u47 47),(R Z2399 u78 78),(R Z2399 u78 78)⟩,Z3546⟩,⟨⟨(R u65 Z415 65),(R (R Z5529 u60 60) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1761 u114 114),(R (R Z6998 u47 47) u94 94),(R Z1761 u114 114),(R Z1761 u114 114)⟩,(R (R (R Z2714 u114 114) u120 120) u124 124),Z3806⟩,⟨⟨Z666,Z5954,Z666,Z666⟩,⟨Z1970,Z7221,Z1970,Z1970⟩,(R u57 Z2918 57),(R (R Z4502 u60 60) u124 124)⟩,⟨⟨(R u4 Z989 4),(R Z6354 u88 88),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2188,(R (R Z7479 u46 46) u80 80),Z2188,Z2188⟩,(R (R (R Z3236 u31 31) u47 47) u64 64),(R (R Z4850 u78 78) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4934 u60 60) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1090,(R Z6462 u88 88),Z1090,Z1090⟩,⟨Z2240,(R (R Z7593 u46 46) u94 94),Z2240,Z2240⟩,Z3357⟩,⟨⟨(R u77 (R u65 Z218 65) 77),(R (R Z5289 u60 60) u124 124),(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨(R (R Z1470 u13 13) u31 31),(R (R Z6789 u46 46) u80 80),(R (R Z1470 u13 13) u31 31),(R (R Z1470 u13 13) u31 31)⟩,(R (R (R Z2478 u46 46) u47 47) u64 64),Z3637⟩,⟨⟨(R Z491 u78 78),(R (R Z5690 u60 60) u124 124),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u4 Z1827 4),(R Z7076 u80 80),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2744 117),Z3879⟩,⟨⟨Z771,Z6077,Z771,Z771⟩,⟨Z2052,Z7278,Z2052,Z2052⟩,(R u57 Z2951 57),(R (R Z4637 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5046 u114 114),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1132,(R Z6538 u94 94),Z1132,Z1132⟩,⟨(R Z2291 u124 124),(R Z7665 u88 88),(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3424⟩,⟨⟨Z290,(R Z5371 u103 103),Z290,Z290⟩,⟨(R Z1521 u32 32),(R Z6870 u46 46),(R Z1521 u32 32),(R Z1521 u32 32)⟩,Z2576,Z3710⟩,⟨⟨(R u4 Z551 4),(R (R Z5758 u60 60) u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u68 Z1863 68),(R Z7129 u94 94),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u53 Z2763 53),(R (R (R Z4040 u60 60) u78 78) u124 124)⟩,⟨⟨Z895,(R Z6154 u46 46),Z895,Z895⟩,⟨(R u121 Z2115 121),(R (R (R Z7423 u80 80) u88 88) u92 92),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z3015 57),(R (R Z4722 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 Z144 4),Z5136,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u57 Z1248 57),Z6646,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2376,(R (R Z7760 u47 47) u94 94),Z2376,Z2376⟩,Z3498⟩,⟨⟨(R u4 Z345 4),(R (R (R (R Z5461 u60 60) u91 91) u103 103) u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u65 Z1703 65),(R (R Z6942 u46 46) u80 80),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2661,Z3759⟩,⟨⟨(R u77 Z640 77),(R (R Z5835 u60 60) u124 124),(R u77 Z640 77),(R u77 Z640 77)⟩,⟨(R Z1948 u46 46),(R Z7170 u47 47),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u117 Z2845 117),(R Z4196 u91 91)⟩,⟨⟨(R Z967 u91 91),(R Z6294 u80 80),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2173,(R (R (R Z7450 u47 47) u80 80) u94 94),Z2173,Z2173⟩,(R (R Z3181 u46 46) u64 64),(R Z4785 u78 78)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5205 u60 60) u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R (R Z1335 u92 92) u94 94),(R Z6727 u46 46),(R (R Z1335 u92 92) u94 94),(R (R Z1335 u92 92) u94 94)⟩,⟨Z2431,(R (R Z7827 u46 46) u47 47),Z2431,Z2431⟩,Z3575⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R Z5540 u103 103),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1765,(R Z7023 u46 46),Z1765,Z1765⟩,(R (R (R Z2718 u114 114) u120 120) u124 124),Z3827⟩,⟨⟨(R (R Z676 u13 13) u46 46),Z5974,(R (R Z676 u13 13) u46 46),(R (R Z676 u13 13) u46 46)⟩,⟨Z1974,(R (R Z7227 u88 88) u92 92),Z1974,Z1974⟩,(R u57 Z2927 57),(R Z4528 u103 103)⟩,⟨⟨(R u68 Z1012 68),Z6382,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2215 u47 47),(R (R Z7484 u46 46) u80 80),(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u128 (R u95 Z3246 95) 128),(R (R (R Z4865 u60 60) u78 78) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4880 u60 60) u78 78) u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u53 Z1041 53),(R Z6410 u94 94),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2222,(R Z7510 u88 88),Z2222,Z2222⟩,(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩,⟨⟨(R u68 Z174 68),(R (R Z5232 u60 60) u124 124),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R (R Z1340 u92 92) u94 94),Z6742,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2443,(R Z7838 u46 46),Z2443,Z2443⟩,Z3591⟩,⟨⟨Z440,(R (R Z5563 u60 60) u124 124),Z440,Z440⟩,⟨Z1788,(R Z7032 u46 46),Z1788,Z1788⟩,(R u53 Z2728 53),Z3837⟩,⟨⟨(R (R (R Z729 u13 13) u31 31) u47 47),Z6002,(R (R (R Z729 u13 13) u31 31) u47 47),(R (R (R Z729 u13 13) u31 31) u47 47)⟩,⟨(R Z1998 u47 47),(R Z7242 u92 92),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u121 Z2933 121),(R (R (R Z4544 u60 60) u103 103) u124 124)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4991 u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1101,(R Z6474 u88 88),Z1101,Z1101⟩,⟨Z2264,(R (R (R Z7633 u88 88) u92 92) u94 94),Z2264,Z2264⟩,Z3376⟩,⟨⟨Z249,(R (R Z5311 u60 60) u124 124),Z249,Z249⟩,⟨(R u95 (R u77 Z1487 77) 95),(R Z6823 u88 88),(R u95 (R u77 Z1487 77) 95),(R u95 (R u77 Z1487 77) 95)⟩,(R u128 Z2488 128),Z3672⟩,⟨⟨Z514,(R (R (R Z5714 u60 60) u103 103) u124 124),Z514,Z514⟩,⟨(R u4 Z1836 4),(R Z7085 u94 94),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2752 117),Z3884⟩,⟨⟨(R Z784 u32 32),Z6094,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z7287 u46 46) u47 47),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,(R u57 Z2956 57),(R (R Z4662 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z5074,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1167,(R Z6562 u94 94),Z1167,Z1167⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R (R Z7682 u46 46) u47 47) u88 88),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3456⟩,⟨⟨Z321,(R (R Z5394 u60 60) u124 124),Z321,Z321⟩,⟨(R u96 (R u95 Z1587 95) 96),(R Z6897 u46 46),(R u96 (R u95 Z1587 95) 96),(R u96 (R u95 Z1587 95) 96)⟩,Z2623,Z3729⟩,⟨⟨(R u4 Z561 4),(R (R Z5786 u60 60) u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u53 Z1879 53),(R Z7135 u94 94),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u56 (R u53 Z2807 53) 56),Z4088⟩,⟨⟨(R Z915 u114 114),(R Z6190 u92 92),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u121 Z2125 121),(R (R (R Z7431 u47 47) u80 80) u88 88),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 (R u53 Z3110 53) 57),(R (R Z4727 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z5162 u60 60) u124 124),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u121 Z1280 121),Z6666,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2385,Z7801,Z2385,Z2385⟩,Z3527⟩,⟨⟨(R u4 Z353 4),(R (R (R Z5491 u60 60) u91 91) u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1734,(R Z6976 u88 88),Z1734,Z1734⟩,(R u56 Z2667 56),Z3780⟩,⟨⟨(R (R u77 Z647 77) u78 78),(R (R Z5851 u60 60) u124 124),(R (R u77 Z647 77) u78 78),(R (R u77 Z647 77) u78 78)⟩,⟨Z1961,(R Z7197 u80 80),Z1961,Z1961⟩,(R u56 Z2878 56),(R (R (R Z4358 u60 60) u91 91) u124 124)⟩,⟨⟨(R u4 Z976 4),(R Z6318 u80 80),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2180,(R Z7468 u80 80),Z2180,Z2180⟩,(R u128 Z3198 128),(R (R (R (R Z4810 u60 60) u78 78) u91 91) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4892 u78 78) u114 114),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1058 117),Z6426,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2226,(R (R Z7528 u47 47) u94 94),Z2226,Z2226⟩,Z3333⟩,⟨⟨(R u65 Z202 65),(R (R Z5255 u60 60) u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1367 u31 31),(R Z6754 u94 94),(R Z1367 u31 31),(R Z1367 u31 31)⟩,(R Z2451 u103 103),Z3599⟩,⟨⟨Z462,(R (R Z5585 u60 60) u124 124),Z462,Z462⟩,⟨(R Z1814 u103 103),Z7047,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u53 Z2736 53),Z3868⟩,⟨⟨(R u95 (R u77 Z745 77) 95),(R Z6018 u47 47),(R u95 (R u77 Z745 77) 95),(R u95 (R u77 Z745 77) 95)⟩,⟨(R Z2003 u47 47),(R Z7246 u92 92),(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u121 Z2938 121),(R (R Z4578 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5011 u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z6502 u92 92),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2269,(R (R Z7645 u88 88) u94 94),Z2269,Z2269⟩,Z3412⟩,⟨⟨Z270,(R Z5329 u103 103),Z270,Z270⟩,⟨Z1508,(R (R Z6835 u46 46) u92 92),Z1508,Z1508⟩,(R u128 Z2497 128),Z3682⟩,⟨⟨Z532,(R (R (R Z5729 u60 60) u103 103) u124 124),Z532,Z532⟩,⟨(R u68 Z1851 68),(R Z7103 u46 46),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u56 (R u53 Z2756 53) 56),Z3954⟩,⟨⟨(R u65 Z845 65),(R Z6122 u88 88),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u57 Z2086 57),(R (R Z7400 u80 80) u92 92),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R Z2998 u114 114) u124 124),(R (R (R Z4682 u60 60) u114 114) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z5086,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u56 Z1186 56),(R Z6614 u46 46),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R u77 Z2325 77),(R (R (R Z7694 u47 47) u92 92) u94 94),(R u77 Z2325 77),(R u77 Z2325 77)⟩,Z3467⟩,⟨⟨(R Z332 u103 103),(R (R Z5415 u60 60) u124 124),(R Z332 u103 103),(R Z332 u103 103)⟩,⟨(R u95 Z1599 95),(R Z6907 u94 94),(R u95 Z1599 95),(R u95 Z1599 95)⟩,Z2644,Z3735⟩,⟨⟨(R u68 Z574 68),(R (R (R Z5804 u60 60) u114 114) u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u117 Z1914 117),(R Z7160 u47 47),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u53 Z2817 53),Z4116⟩,⟨⟨Z935,Z6210,Z935,Z935⟩,⟨Z2151,(R (R (R Z7440 u46 46) u80 80) u92 92),Z2151,Z2151⟩,(R u121 (R u117 Z3136 117) 121),(R Z4754 u78 78)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z5180 u60 60) u114 114) u124 124),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1300,(R (R Z6690 u46 46) u47 47),Z1300,Z1300⟩,⟨(R Z2396 u78 78),(R (R Z7812 u46 46) u47 47),(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3536⟩,⟨⟨(R (R Z384 u80 80) u88 88),(R (R (R Z5507 u60 60) u91 91) u124 124),(R (R Z384 u80 80) u88 88),(R (R Z384 u80 80) u88 88)⟩,⟨Z1743,(R (R Z6989 u47 47) u92 92),Z1743,Z1743⟩,(R u56 Z2679 56),Z3800⟩,⟨⟨(R u77 Z651 77),(R (R Z5866 u60 60) u124 124),(R u77 Z651 77),(R u77 Z651 77)⟩,⟨Z1965,(R Z7211 u46 46),Z1965,Z1965⟩,(R u57 Z2914 57),(R (R Z4410 u60 60) u124 124)⟩,⟨⟨(R u4 Z984 4),(R (R Z6334 u46 46) u80 80),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2185,(R (R Z7475 u46 46) u80 80),Z2185,Z2185⟩,(R (R Z3233 u31 31) u64 64),(R Z4825 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4903 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1079,(R (R Z6450 u88 88) u92 92),Z1079,Z1079⟩,⟨Z2237,(R (R Z7584 u46 46) u92 92),Z2237,Z2237⟩,Z3352⟩,⟨⟨(R u77 (R u65 Z212 65) 77),(R Z5267 u103 103),(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨(R (R Z1420 u32 32) u60 60),(R (R Z6781 u80 80) u88 88),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,Z2472,Z3620⟩,⟨⟨Z482,(R (R Z5669 u60 60) u124 124),Z482,Z482⟩,⟨Z1818,(R (R Z7070 u80 80) u88 88),Z1818,Z1818⟩,(R u117 Z2740 117),Z3876⟩,⟨⟨Z762,(R Z6054 u88 88),Z762,Z762⟩,⟨(R u56 Z2036 56),(R Z7274 u46 46),(R u56 Z2036 56),(R u56 Z2036 56)⟩,(R u121 Z2944 121),(R (R Z4609 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5035,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1128 u88 88) u94 94),(R (R Z6518 u46 46) u92 92),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2279,(R (R (R Z7649 u47 47) u88 88) u94 94),Z2279,Z2279⟩,Z3418⟩,⟨⟨(R Z280 u78 78),(R (R Z5360 u60 60) u124 124),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1518,(R (R Z6844 u46 46) u94 94),Z1518,Z1518⟩,(R u121 (R u117 Z2544 117) 121),Z3692⟩,⟨⟨(R Z545 u91 91),(R (R (R Z5750 u60 60) u103 103) u124 124),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u68 Z1859 68),(R (R Z7118 u92 92) u94 94),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2760 53),(R (R (R Z4037 u60 60) u78 78) u124 124)⟩,⟨⟨Z875,Z6142,Z875,Z875⟩,⟨(R u57 Z2095 57),(R (R Z7419 u46 46) u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3012 57),(R (R Z4698 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5112 u60 60) u124 124),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1235,Z6634,Z1235,Z1235⟩,⟨(R u77 Z2336 77),(R (R Z7755 u46 46) u94 94),(R u77 Z2336 77),(R u77 Z2336 77)⟩,Z3472⟩,⟨⟨(R u4 Z339 4),(R (R (R Z5451 u60 60) u91 91) u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u65 Z1692 65),(R Z6914 u47 47),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2656,Z3741⟩,⟨⟨(R u77 Z637 77),(R (R Z5820 u60 60) u124 124),(R u77 Z637 77),(R u77 Z637 77)⟩,⟨(R Z1945 u46 46),Z7165,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u53 Z2821 53),(R (R Z4178 u60 60) u124 124)⟩,⟨⟨Z942,(R Z6222 u47 47),Z942,Z942⟩,⟨Z2163,(R (R Z7447 u80 80) u94 94),Z2163,Z2163⟩,Z3158,(R Z4767 u78 78)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z5194,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1313,(R Z6719 u88 88),Z1313,Z1313⟩,⟨(R Z2400 u78 78),Z7821,(R Z2400 u78 78),(R Z2400 u78 78)⟩,Z3547⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R Z5533 u103 103),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R Z1762 u114 114),(R Z7018 u46 46),(R Z1762 u114 114),(R Z1762 u114 114)⟩,(R (R Z2715 u114 114) u120 120),Z3808⟩,⟨⟨Z669,Z5958,Z669,Z669⟩,⟨Z1971,Z7222,Z1971,Z1971⟩,(R u57 Z2921 57),(R (R Z4503 u60 60) u124 124)⟩,⟨⟨(R u4 Z990 4),(R Z6358 u92 92),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2189,(R (R Z7480 u47 47) u80 80),Z2189,Z2189⟩,(R (R Z3237 u31 31) u47 47),(R (R (R Z4853 u78 78) u103 103) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4936,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1093,(R Z6466 u88 88),Z1093,Z1093⟩,⟨Z2241,(R (R Z7594 u47 47) u94 94),Z2241,Z2241⟩,Z3359⟩,⟨⟨(R u77 (R u65 Z219 65) 77),Z5290,(R u77 (R u65 Z219 65) 77),(R u77 (R u65 Z219 65) 77)⟩,⟨(R (R Z1471 u13 13) u31 31),(R (R Z6790 u47 47) u80 80),(R (R Z1471 u13 13) u31 31),(R (R Z1471 u13 13) u31 31)⟩,Z2481,Z3641⟩,⟨⟨(R Z492 u78 78),(R (R (R Z5695 u60 60) u114 114) u124 124),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u4 Z1828 4),(R Z7077 u80 80),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2745 117),Z3880⟩,⟨⟨Z773,Z6078,Z773,Z773⟩,⟨Z2067,(R Z7279 u46 46),Z2067,Z2067⟩,(R u57 Z2952 57),(R (R Z4638 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5048 u60 60) u124 124),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1135,(R Z6546 u94 94),Z1135,Z1135⟩,⟨(R Z2292 u124 124),(R Z7671 u88 88),(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3425⟩,⟨⟨Z301,(R (R Z5379 u60 60) u124 124),Z301,Z301⟩,⟨(R Z1526 u32 32),(R Z6871 u47 47),(R Z1526 u32 32),(R Z1526 u32 32)⟩,Z2581,Z3718⟩,⟨⟨(R u4 Z554 4),(R (R Z5765 u60 60) u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u68 Z1864 68),(R Z7131 u94 94),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2787 117),(R Z4064 u91 91)⟩,⟨⟨Z901,(R Z6158 u47 47),Z901,Z901⟩,⟨(R u121 Z2117 121),(R (R (R Z7424 u80 80) u88 88) u94 94),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z3036 121),(R (R Z4723 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z5141 u103 103),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u121 Z1268 121),Z6654,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2377,(R (R (R Z7763 u46 46) u47 47) u94 94),Z2377,Z2377⟩,Z3501⟩,⟨⟨(R u4 Z346 4),(R (R (R Z5470 u60 60) u91 91) u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1712,(R (R Z6943 u47 47) u80 80),Z1712,Z1712⟩,Z2662,Z3762⟩,⟨⟨(R u77 Z641 77),(R (R Z5836 u60 60) u124 124),(R u77 Z641 77),(R u77 Z641 77)⟩,⟨(R Z1949 u46 46),(R (R Z7190 u80 80) u88 88),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u117 Z2847 117),(R (R Z4242 u60 60) u124 124)⟩,⟨⟨(R Z968 u91 91),(R Z6298 u80 80),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2174,(R (R Z7451 u80 80) u94 94),Z2174,Z2174⟩,(R (R Z3182 u46 46) u64 64),(R (R (R Z4796 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z5206,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z6728 u47 47),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2433,(R Z7833 u46 46),Z2433,Z2433⟩,Z3583⟩,⟨⟨(R u65 Z427 65),(R Z5545 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1770,(R Z7024 u47 47),Z1770,Z1770⟩,(R u53 Z2721 53),Z3829⟩,⟨⟨(R (R Z677 u13 13) u46 46),(R Z5982 u88 88),(R (R Z677 u13 13) u46 46),(R (R Z677 u13 13) u46 46)⟩,⟨Z1975,(R (R Z7228 u88 88) u94 94),Z1975,Z1975⟩,(R u57 Z2928 57),(R (R Z4532 u103 103) u114 114)⟩,⟨⟨Z1023,(R Z6386 u46 46),Z1023,Z1023⟩,⟨Z2216,(R (R Z7486 u47 47) u80 80),Z2216,Z2216⟩,(R u128 (R u95 Z3247 95) 128),(R Z4866 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4886 u60 60) u78 78) u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u53 Z1043 53),Z6418,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2223,(R (R Z7518 u46 46) u92 92),Z2223,Z2223⟩,Z3319⟩,⟨⟨Z175,Z5233,Z175,Z175⟩,⟨Z1349,(R Z6744 u46 46),Z1349,Z1349⟩,⟨(R Z2448 u103 103),(R (R Z7843 u46 46) u47 47),(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3594⟩,⟨⟨Z453,(R (R Z5569 u60 60) u124 124),Z453,Z453⟩,⟨Z1789,(R Z7034 u47 47),Z1789,Z1789⟩,(R u53 Z2729 53),Z3854⟩,⟨⟨(R (R (R Z731 u13 13) u31 31) u47 47),Z6006,(R (R (R Z731 u13 13) u31 31) u47 47),(R (R (R Z731 u13 13) u31 31) u47 47)⟩,⟨Z2000,(R Z7243 u92 92),Z2000,Z2000⟩,(R u121 Z2934 121),(R Z4548 u103 103)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4999 u60 60) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1108,(R (R Z6478 u46 46) u88 88),Z1108,Z1108⟩,⟨(R Z2266 u60 60),(R (R (R Z7639 u46 46) u88 88) u92 92),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3378⟩,⟨⟨Z250,Z5312,Z250,Z250⟩,⟨Z1505,(R (R Z6825 u46 46) u88 88),Z1505,Z1505⟩,Z2491,Z3674⟩,⟨⟨Z515,(R Z5716 u103 103),Z515,Z515⟩,⟨(R u4 Z1837 4),Z7087,(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2753,Z3885⟩,⟨⟨Z811,(R Z6110 u80 80),Z811,Z811⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z7288 u46 46),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,(R u121 Z2978 121),(R (R Z4664 u60 60) u124 124)⟩⟩,⟨⟨⟨Z88,Z5076,Z88,Z88⟩,⟨(R u95 Z1172 95),Z6602,(R u95 Z1172 95),(R u95 Z1172 95)⟩,⟨(R (R (R Z2318 u13 13) u46 46) u47 47),(R (R Z7683 u46 46) u88 88),(R (R (R Z2318 u13 13) u46 46) u47 47),(R (R (R Z2318 u13 13) u46 46) u47 47)⟩,Z3460⟩,⟨⟨Z328,(R (R Z5400 u60 60) u124 124),Z328,Z328⟩,⟨(R u96 (R u95 Z1588 95) 96),(R Z6898 u47 47),(R u96 (R u95 Z1588 95) 96),(R u96 (R u95 Z1588 95) 96)⟩,Z2634,Z3730⟩,⟨⟨(R u4 Z563 4),(R (R Z5787 u60 60) u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u53 Z1885 53),Z7146,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u56 (R u53 Z2808 53) 56),Z4092⟩,⟨⟨Z917,(R Z6194 u94 94),Z917,Z917⟩,⟨(R u121 Z2126 121),(R (R (R Z7434 u80 80) u92 92) u94 94),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 (R u53 Z3116 53) 57),(R (R (R Z4748 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z5163,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1282 u91 91),(R Z6674 u46 46),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2386,Z7803,Z2386,Z2386⟩,Z3530⟩,⟨⟨(R u68 Z361 68),(R (R (R (R Z5496 u60 60) u91 91) u114 114) u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1735,(R (R Z6978 u46 46) u88 88),Z1735,Z1735⟩,(R u56 Z2672 56),Z3782⟩,⟨⟨(R (R u77 Z648 77) u78 78),(R (R (R Z5854 u60 60) u114 114) u124 124),(R (R u77 Z648 77) u78 78),(R (R u77 Z648 77) u78 78)⟩,⟨Z1962,(R (R Z7198 u46 46) u80 80),Z1962,Z1962⟩,(R (R u56 Z2880 56) u64 64),(R (R (R Z4359 u60 60) u91 91) u124 124)⟩,⟨⟨(R u4 Z978 4),(R Z6322 u80 80),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2182,(R (R Z7470 u46 46) u80 80),Z2182,Z2182⟩,(R Z3209 u94 94),(R (R Z4812 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4895 u60 60) u78 78) u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1059 117),Z6430,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2232,(R (R Z7567 u88 88) u92 92),Z2232,Z2232⟩,Z3337⟩,⟨⟨(R u77 (R u65 Z206 65) 77),(R Z5261 u103 103),(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,⟨(R Z1415 u32 32),Z6758,(R Z1415 u32 32),(R Z1415 u32 32)⟩,(R Z2452 u103 103),Z3601⟩,⟨⟨Z464,Z5586,Z464,Z464⟩,⟨Z1815,(R Z7049 u46 46),Z1815,Z1815⟩,(R u117 Z2737 117),Z3873⟩,⟨⟨(R u77 Z746 77),Z6022,(R u77 Z746 77),(R u77 Z746 77)⟩,⟨Z2030,(R Z7251 u94 94),Z2030,Z2030⟩,(R u121 Z2939 121),(R (R Z4579 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5018 u60 60) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1125 u88 88),(R Z6506 u92 92),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2270,(R (R Z7646 u88 88) u94 94),Z2270,Z2270⟩,Z3413⟩,⟨⟨(R Z275 u78 78),(R (R Z5337 u60 60) u124 124),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1509,(R Z6840 u94 94),Z1509,Z1509⟩,(R Z2502 u80 80),Z3684⟩,⟨⟨(R Z540 u91 91),(R Z5731 u103 103),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u68 Z1853 68),(R (R Z7108 u88 88) u94 94),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u56 (R u53 Z2757 53) 56),(R Z3987 u78 78)⟩,⟨⟨(R u65 Z854 65),(R Z6126 u92 92),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u57 Z2089 57),(R (R Z7401 u80 80) u94 94),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z2999,(R (R (R Z4683 u60 60) u114 114) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z5099 u60 60) u91 91) u124 124),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u56 Z1189 56),(R Z6618 u47 47),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u77 Z2328 77),(R (R Z7720 u47 47) u92 92),(R u77 Z2328 77),(R u77 Z2328 77)⟩,Z3469⟩,⟨⟨(R Z333 u103 103),(R (R Z5416 u60 60) u124 124),(R Z333 u103 103),(R Z333 u103 103)⟩,⟨(R u95 (R Z1605 u91 91) 95),Z6910,(R u95 (R Z1605 u91 91) 95),(R u95 (R Z1605 u91 91) 95)⟩,Z2647,Z3737⟩,⟨⟨(R u68 Z581 68),(R (R Z5808 u60 60) u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u117 Z1917 117),Z7161,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u53 Z2818 53),Z4118⟩,⟨⟨Z938,Z6214,Z938,Z938⟩,⟨(R Z2157 u46 46),(R (R (R Z7441 u47 47) u80 80) u92 92),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u121 (R u117 Z3142 117) 121),(R (R Z4757 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z5184 u60 60) u124 124),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1302,(R Z6694 u46 46),Z1302,Z1302⟩,⟨(R Z2397 u78 78),Z7818,(R Z2397 u78 78),(R Z2397 u78 78)⟩,Z3540⟩,⟨⟨Z387,(R Z5521 u103 103),Z387,Z387⟩,⟨Z1749,(R Z6995 u94 94),Z1749,Z1749⟩,(R Z2690 u60 60),Z3801⟩,⟨⟨Z663,(R (R Z5867 u60 60) u124 124),Z663,Z663⟩,⟨Z1966,(R Z7212 u47 47),Z1966,Z1966⟩,(R u57 Z2916 57),(R Z4472 u103 103)⟩,⟨⟨(R u4 Z986 4),(R (R Z6338 u47 47) u80 80),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2186,(R (R Z7476 u47 47) u80 80),Z2186,Z2186⟩,(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z4846 u60 60) u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4918 u60 60) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1087,(R (R Z6454 u88 88) u94 94),Z1087,Z1087⟩,⟨Z2238,(R Z7586 u92 92),Z2238,Z2238⟩,Z3353⟩,⟨⟨(R u65 Z213 65),(R (R Z5274 u60 60) u124 124),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1447,(R (R Z6783 u80 80) u94 94),Z1447,Z1447⟩,(R (R (R Z2475 u46 46) u47 47) u64 64),Z3632⟩,⟨⟨(R Z487 u78 78),(R (R Z5677 u60 60) u124 124),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u4 Z1822 4),(R (R Z7071 u80 80) u92 92),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2741 117),Z3877⟩,⟨⟨Z765,Z6070,Z765,Z765⟩,⟨(R u56 Z2038 56),(R Z7275 u47 47),(R u56 Z2038 56),(R u56 Z2038 56)⟩,(R u121 Z2945 121),(R (R Z4610 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5039 u60 60) u124 124),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1129,(R (R Z6522 u47 47) u92 92),Z1129,Z1129⟩,⟨(R Z2289 u124 124),(R (R Z7650 u88 88) u94 94),(R Z2289 u124 124),(R Z2289 u124 124)⟩,Z3420⟩,⟨⟨Z281,Z5361,Z281,Z281⟩,⟨Z1519,(R (R Z6845 u47 47) u94 94),Z1519,Z1519⟩,(R u121 (R u117 Z2550 117) 121),Z3696⟩,⟨⟨Z546,(R (R (R Z5751 u60 60) u103 103) u124 124),Z546,Z546⟩,⟨(R u68 Z1860 68),(R Z7123 u92 92),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2761 53),(R (R (R Z4038 u60 60) u78 78) u124 124)⟩,⟨⟨Z882,Z6146,Z882,Z882⟩,⟨(R u57 Z2099 57),(R (R Z7420 u47 47) u80 80),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u57 Z3013 57),(R (R Z4699 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5113,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u57 Z1239 57),(R Z6638 u46 46),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2342,(R (R Z7756 u47 47) u94 94),Z2342,Z2342⟩,Z3489⟩,⟨⟨(R u4 Z340 4),(R (R Z5455 u91 91) u103 103),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u65 Z1698 65),(R (R Z6934 u80 80) u88 88),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2658,Z3756⟩,⟨⟨(R u77 Z638 77),(R (R (R Z5825 u60 60) u114 114) u124 124),(R u77 Z638 77),(R u77 Z638 77)⟩,⟨(R Z1946 u46 46),(R (R Z7167 u46 46) u47 47),(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u53 Z2822 53),(R (R Z4179 u60 60) u124 124)⟩,⟨⟨(R Z964 u91 91),(R Z6224 u47 47),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2169,(R (R Z7448 u80 80) u94 94),Z2169,Z2169⟩,(R (R Z3179 u46 46) u64 64),(R (R (R Z4781 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z5197 u103 103),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1322,(R Z6721 u94 94),Z1322,Z1322⟩,⟨Z2428,(R Z7824 u47 47),Z2428,Z2428⟩,Z3550⟩,⟨⟨(R u65 Z421 65),(R Z5535 u103 103),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1763 u114 114),(R Z7019 u47 47),(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R (R Z2716 u114 114) u124 124),Z3823⟩,⟨⟨(R (R Z674 u13 13) u46 46),Z5962,(R (R Z674 u13 13) u46 46),(R (R Z674 u13 13) u46 46)⟩,⟨Z1972,(R Z7223 u46 46),Z1972,Z1972⟩,(R u57 Z2922 57),Z4506⟩,⟨⟨(R u68 Z999 68),(R Z6362 u94 94),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2198,(R Z7481 u80 80),Z2198,Z2198⟩,(R u128 Z3243 128),(R (R (R (R Z4856 u60 60) u78 78) u103 103) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4949 u60 60) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1098,(R Z6469 u88 88),Z1098,Z1098⟩,⟨Z2242,(R Z7620 u47 47),Z2242,Z2242⟩,Z3372⟩,⟨⟨Z228,(R (R Z5295 u60 60) u124 124),Z228,Z228⟩,⟨(R Z1472 u13 13),(R Z6791 u80 80),(R Z1472 u13 13),(R Z1472 u13 13)⟩,(R u128 Z2483 128),Z3642⟩,⟨⟨Z493,(R (R Z5699 u60 60) u124 124),Z493,Z493⟩,⟨(R u4 Z1831 4),(R (R Z7078 u46 46) u80 80),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2747 117),Z3881⟩,⟨⟨(R Z779 u32 32),Z6082,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z7280 u47 47),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R u57 Z2953 57),(R (R Z4639 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5054 u60 60) u124 124),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1151 u31 31),(R Z6550 u94 94),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R Z2293 u124 124),(R (R Z7674 u46 46) u88 88),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3427⟩,⟨⟨Z302,Z5381,Z302,Z302⟩,⟨(R u96 (R u95 Z1581 95) 96),(R (R Z6878 u46 46) u47 47),(R u96 (R u95 Z1581 95) 96),(R u96 (R u95 Z1581 95) 96)⟩,Z2582,Z3719⟩,⟨⟨(R u4 Z555 4),(R (R Z5771 u60 60) u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1865,(R Z7132 u94 94),Z1865,Z1865⟩,(R u117 Z2788 117),Z4076⟩,⟨⟨Z911,Z6162,Z911,Z911⟩,⟨(R u121 Z2119 121),(R (R Z7428 u80 80) u88 88),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z3037 121),(R (R Z4724 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z5145 u60 60) u103 103) u124 124),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u121 Z1270 121),(R Z6658 u46 46),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2379,(R (R Z7764 u46 46) u94 94),Z2379,Z2379⟩,Z3503⟩,⟨⟨(R u4 Z347 4),(R Z5473 u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1723,(R Z6944 u80 80),Z1723,Z1723⟩,Z2663,Z3763⟩,⟨⟨(R u77 Z644 77),(R (R (R Z5840 u60 60) u114 114) u124 124),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨(R Z1950 u46 46),(R (R Z7191 u80 80) u92 92),(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R (R Z2857 u103 103) u120 120),(R (R Z4302 u60 60) u124 124)⟩,⟨⟨(R Z969 u91 91),(R (R Z6302 u80 80) u88 88),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2175,(R Z7461 u80 80),Z2175,Z2175⟩,(R Z3183 u46 46),(R Z4797 u78 78)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5207,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R (R Z1337 u92 92) u94 94),Z6734,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2434,(R Z7834 u47 47),Z2434,Z2434⟩,Z3585⟩,⟨⟨(R u65 Z428 65),(R (R Z5548 u60 60) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1776,(R Z7027 u46 46),Z1776,Z1776⟩,(R u53 Z2724 53),Z3830⟩,⟨⟨Z705,(R Z5986 u92 92),Z705,Z705⟩,⟨Z1976,(R Z7232 u88 88),Z1976,Z1976⟩,(R u57 Z2929 57),(R (R (R Z4541 u60 60) u103 103) u124 124)⟩,⟨⟨(R u53 Z1027 53),(R Z6390 u47 47),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2217,(R (R Z7501 u88 88) u92 92),Z2217,Z2217⟩,(R u128 (R u96 Z3294 96) 128),(R (R Z4870 u78 78) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4889 u78 78) u114 114),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u117 Z1053 117),Z6422,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2224,(R Z7520 u92 92),Z2224,Z2224⟩,Z3321⟩,⟨⟨(R u1 Z176 1),(R Z5247 u103 103),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1362 u31 31),(R Z6745 u47 47),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R Z2449 u103 103),(R Z7844 u46 46),(R Z2449 u103 103),(R Z2449 u103 103)⟩,Z3595⟩,⟨⟨Z459,(R (R (R Z5574 u60 60) u114 114) u124 124),Z459,Z459⟩,⟨Z1805,(R Z7038 u80 80),Z1805,Z1805⟩,(R u53 Z2731 53),Z3861⟩,⟨⟨(R u95 (R u77 Z743 77) 95),Z6010,(R u95 (R u77 Z743 77) 95),(R u95 (R u77 Z743 77) 95)⟩,⟨(R Z2001 u47 47),(R (R Z7244 u46 46) u92 92),(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u121 Z2936 121),(R Z4552 u103 103)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5001,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1121,(R Z6486 u88 88),Z1121,Z1121⟩,⟨(R Z2267 u60 60),(R (R Z7641 u88 88) u92 92),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3382⟩,⟨⟨Z254,(R Z5318 u91 91),Z254,Z254⟩,⟨Z1506,(R (R Z6826 u47 47) u88 88),Z1506,Z1506⟩,(R u128 Z2492 128),Z3675⟩,⟨⟨Z517,(R Z5718 u103 103),Z517,Z517⟩,⟨(R u4 Z1838 4),(R Z7091 u46 46),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u56 (R u53 Z2754 53) 56),Z3886⟩,⟨⟨(R u1 Z814 1),Z6114,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z2082 u120 120),(R Z7290 u47 47),(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u121 Z2979 121),Z4672⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z5079,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1174,Z6606,Z1174,Z1174⟩,⟨(R (R (R Z2319 u13 13) u46 46) u47 47),(R (R Z7691 u92 92) u94 94),(R (R (R Z2319 u13 13) u46 46) u47 47),(R (R (R Z2319 u13 13) u46 46) u47 47)⟩,Z3462⟩,⟨⟨(R Z329 u103 103),(R (R (R Z5405 u60 60) u114 114) u124 124),(R Z329 u103 103),(R Z329 u103 103)⟩,⟨(R u96 (R u95 Z1589 95) 96),(R Z6902 u80 80),(R u96 (R u95 Z1589 95) 96),(R u96 (R u95 Z1589 95) 96)⟩,Z2635,Z3732⟩,⟨⟨(R u4 Z564 4),(R (R Z5793 u60 60) u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u53 Z1887 53),Z7152,(R u53 Z1887 53),(R u53 Z1887 53)⟩,(R u56 (R u53 Z2809 53) 56),Z4104⟩,⟨⟨Z922,Z6202,Z922,Z922⟩,⟨(R u121 Z2128 121),(R (R Z7438 u80 80) u92 92),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 (R u53 Z3122 53) 57),(R Z4752 u78 78)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5169 u60 60) u124 124),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1288,(R Z6678 u47 47),Z1288,Z1288⟩,⟨Z2388,Z7806,Z2388,Z2388⟩,Z3531⟩,⟨⟨(R u68 Z367 68),(R (R (R Z5500 u60 60) u91 91) u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1736,(R (R Z6979 u47 47) u88 88),Z1736,Z1736⟩,(R u56 Z2673 56),Z3787⟩,⟨⟨(R (R u77 Z649 77) u78 78),(R (R (R Z5860 u60 60) u114 114) u124 124),(R (R u77 Z649 77) u78 78),(R (R u77 Z649 77) u78 78)⟩,⟨Z1963,(R (R Z7199 u47 47) u80 80),Z1963,Z1963⟩,(R (R u56 Z2881 56) u64 64),(R Z4368 u91 91)⟩,⟨⟨(R u4 Z980 4),(R Z6326 u80 80),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2183,(R (R Z7471 u47 47) u80 80),Z2183,Z2183⟩,Z3211,(R (R (R Z4823 u60 60) u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4901 u60 60) u78 78) u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1076,(R Z6434 u46 46),Z1076,Z1076⟩,⟨Z2233,(R (R Z7568 u88 88) u94 94),Z2233,Z2233⟩,Z3341⟩,⟨⟨(R u65 Z207 65),(R (R (R Z5265 u60 60) u103 103) u124 124),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R (R Z1417 u32 32) u60 60),(R Z6760 u46 46),(R (R Z1417 u32 32) u60 60),(R (R Z1417 u32 32) u60 60)⟩,(R Z2453 u103 103),Z3603⟩,⟨⟨Z466,(R Z5655 u103 103),Z466,Z466⟩,⟨(R Z1816 u103 103),(R Z7050 u47 47),(R Z1816 u103 103),(R Z1816 u103 103)⟩,(R u117 Z2738 117),Z3874⟩,⟨⟨(R u95 (R u77 Z747 77) 95),(R Z6042 u80 80),(R u95 (R u77 Z747 77) 95),(R u95 (R u77 Z747 77) 95)⟩,⟨Z2032,(R (R Z7253 u46 46) u94 94),Z2032,Z2032⟩,(R u121 Z2942 121),Z4596⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5026 u60 60) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z6510 u92 92),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2273,(R (R Z7647 u88 88) u94 94),Z2273,Z2273⟩,Z3415⟩,⟨⟨(R Z276 u78 78),Z5338,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1510,(R Z6842 u94 94),Z1510,Z1510⟩,(R u57 (R u53 Z2512 53) 57),Z3686⟩,⟨⟨(R Z543 u91 91),(R (R (R Z5735 u60 60) u103 103) u124 124),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u68 Z1854 68),(R (R Z7114 u46 46) u88 88),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2758 53),(R (R Z4008 u78 78) u103 103)⟩,⟨⟨Z864,(R Z6130 u94 94),Z864,Z864⟩,⟨(R u57 Z2091 57),(R Z7405 u80 80),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u57 Z3010 57),(R (R (R Z4684 u60 60) u114 114) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5101 u91 91),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u56 Z1192 56),Z6622,(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨(R u77 Z2330 77),(R (R Z7728 u46 46) u92 92),(R u77 Z2330 77),(R u77 Z2330 77)⟩,Z3470⟩,⟨⟨Z334,Z5417,Z334,Z334⟩,⟨(R u1 Z1663 1),Z6911,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2648,Z3738⟩,⟨⟨(R u68 Z587 68),(R (R Z5814 u60 60) u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1924,(R Z7163 u46 46),Z1924,Z1924⟩,(R u53 Z2819 53),Z4120⟩,⟨⟨Z940,(R Z6218 u46 46),Z940,Z940⟩,⟨(R Z2159 u46 46),(R (R Z7442 u80 80) u92 92),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u121 (R u117 Z3148 117) 121),(R (R (R Z4765 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5190 u60 60) u124 124),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1305,(R Z6702 u47 47),Z1305,Z1305⟩,⟨(R Z2398 u78 78),(R Z7819 u46 46),(R Z2398 u78 78),(R Z2398 u78 78)⟩,Z3542⟩,⟨⟨(R u1 Z389 1),Z5525,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1760,(R (R Z6997 u46 46) u94 94),Z1760,Z1760⟩,(R (R (R Z2713 u114 114) u120 120) u124 124),Z3803⟩,⟨⟨Z664,(R (R Z5872 u60 60) u124 124),Z664,Z664⟩,⟨Z1968,Z7220,Z1968,Z1968⟩,(R u57 Z2917 57),(R (R Z4501 u60 60) u124 124)⟩,⟨⟨(R u4 Z987 4),(R Z6342 u80 80),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2187,(R Z7477 u80 80),Z2187,Z2187⟩,(R (R (R Z3235 u31 31) u47 47) u64 64),(R Z4847 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4920,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1088,(R (R Z6456 u88 88) u94 94),Z1088,Z1088⟩,⟨Z2239,(R Z7591 u94 94),Z2239,Z2239⟩,Z3355⟩,⟨⟨(R u65 Z214 65),(R (R Z5282 u60 60) u124 124),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1469 u31 31),(R Z6787 u80 80),(R Z1469 u31 31),(R Z1469 u31 31)⟩,(R (R (R Z2477 u46 46) u47 47) u64 64),Z3633⟩,⟨⟨(R Z488 u78 78),(R (R Z5684 u60 60) u124 124),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u4 Z1825 4),(R (R Z7072 u80 80) u94 94),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2742 117),Z3878⟩,⟨⟨Z767,Z6074,Z767,Z767⟩,⟨(R u56 Z2044 56),Z7276,(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z2946,(R (R Z4612 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z5044 u60 60) u114 114) u124 124),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1130,(R Z6526 u92 92),Z1130,Z1130⟩,⟨Z2290,(R Z7660 u88 88),Z2290,Z2290⟩,Z3422⟩,⟨⟨Z289,(R (R (R Z5370 u60 60) u103 103) u124 124),Z289,Z289⟩,⟨Z1520,(R Z6846 u94 94),Z1520,Z1520⟩,(R u121 (R u117 Z2551 117) 121),Z3708⟩,⟨⟨(R u4 Z548 4),(R Z5752 u103 103),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u68 Z1862 68),(R (R Z7124 u46 46) u92 92),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u53 Z2762 53),(R (R (R Z4039 u60 60) u78 78) u124 124)⟩,⟨⟨Z885,Z6150,Z885,Z885⟩,⟨(R u121 Z2112 121),(R Z7421 u80 80),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z3014 57),(R (R Z4721 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 Z143 4),(R (R Z5135 u60 60) u124 124),(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R u57 Z1242 57),(R Z6642 u47 47),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2375,(R (R Z7759 u46 46) u94 94),Z2375,Z2375⟩,Z3495⟩,⟨⟨(R u4 Z341 4),(R (R Z5456 u91 91) u103 103),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u65 Z1700 65),(R Z6940 u80 80),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2660,Z3758⟩,⟨⟨(R u77 Z639 77),(R (R Z5829 u60 60) u124 124),(R u77 Z639 77),(R u77 Z639 77)⟩,⟨Z1947,(R Z7168 u46 46),Z1947,Z1947⟩,(R u117 Z2843 117),Z4182⟩,⟨⟨Z966,Z6226,Z966,Z966⟩,⟨Z2171,(R (R (R Z7449 u46 46) u80 80) u94 94),Z2171,Z2171⟩,(R Z3180 u64 64),(R Z4782 u78 78)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z5200,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1334,Z6725,Z1334,Z1334⟩,⟨Z2430,Z7825,Z2430,Z2430⟩,Z3566⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5539 u60 60) u103 103) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1764 u114 114),Z7022,(R Z1764 u114 114),(R Z1764 u114 114)⟩,(R (R Z2717 u120 120) u124 124),Z3826⟩,⟨⟨(R (R Z675 u13 13) u46 46),(R Z5970 u80 80),(R (R Z675 u13 13) u46 46),(R (R Z675 u13 13) u46 46)⟩,⟨Z1973,(R Z7224 u47 47),Z1973,Z1973⟩,(R u57 Z2926 57),(R Z4520 u103 103)⟩,⟨⟨(R u68 Z1006 68),Z6370,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z2212 u47 47),(R (R (R Z7483 u46 46) u47 47) u80 80),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u128 (R u95 Z3244 95) 128),(R (R Z4857 u78 78) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4963 u60 60) u91 91) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1099,(R Z6470 u88 88),Z1099,Z1099⟩,⟨Z2243,(R (R Z7627 u46 46) u47 47),Z2243,Z2243⟩,Z3373⟩,⟨⟨Z243,(R (R (R Z5300 u60 60) u114 114) u124 124),Z243,Z243⟩,⟨(R (R Z1473 u13 13) u31 31),(R Z6803 u47 47),(R (R Z1473 u13 13) u31 31),(R (R Z1473 u13 13) u31 31)⟩,Z2485,Z3651⟩,⟨⟨Z499,(R (R Z5705 u60 60) u124 124),Z499,Z499⟩,⟨(R u4 Z1833 4),(R (R Z7079 u47 47) u80 80),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2748 117),Z3882⟩,⟨⟨Z780,(R Z6086 u46 46),Z780,Z780⟩,⟨(R Z2078 u103 103),(R Z7283 u46 46),(R Z2078 u103 103),(R Z2078 u103 103)⟩,(R u57 Z2954 57),(R (R Z4640 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5055 u60 60) u124 124),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1153 u31 31),(R (R Z6554 u46 46) u94 94),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R Z2294 u124 124),(R (R Z7675 u47 47) u88 88),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3428⟩,⟨⟨Z304,(R (R Z5387 u60 60) u124 124),Z304,Z304⟩,⟨(R u96 (R u95 Z1582 95) 96),(R Z6879 u46 46),(R u96 (R u95 Z1582 95) 96),(R u96 (R u95 Z1582 95) 96)⟩,Z2585,Z3726⟩,⟨⟨(R u4 Z557 4),(R (R (R Z5776 u60 60) u114 114) u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1871,(R (R Z7133 u46 46) u94 94),Z1871,Z1871⟩,(R u117 Z2789 117),(R Z4080 u103 103)⟩,⟨⟨(R Z913 u114 114),(R Z6174 u80 80),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u121 Z2121 121),(R (R Z7429 u80 80) u88 88),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z3039 121),(R (R Z4725 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z5146 u103 103),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u121 Z1271 121),(R Z6661 u47 47),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2380,(R (R Z7766 u47 47) u94 94),Z2380,Z2380⟩,Z3505⟩,⟨⟨(R u4 Z351 4),(R (R (R Z5478 u60 60) u91 91) u124 124),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1726,Z6965,Z1726,Z1726⟩,Z2665,Z3775⟩,⟨⟨(R u77 Z645 77),(R (R Z5844 u60 60) u124 124),(R u77 Z645 77),(R u77 Z645 77)⟩,⟨Z1954,(R Z7195 u80 80),Z1954,Z1954⟩,(R u56 Z2871 56),(R (R Z4304 u60 60) u124 124)⟩,⟨⟨Z970,(R (R Z6306 u80 80) u92 92),Z970,Z970⟩,⟨Z2176,(R Z7462 u80 80),Z2176,Z2176⟩,(R u128 Z3195 128),(R Z4798 u78 78)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5213 u91 91),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1338 u92 92),(R Z6736 u88 88),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2439,Z7835,Z2439,Z2439⟩,Z3586⟩,⟨⟨(R u77 (R u65 Z430 65) 77),Z5551,(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1782,(R Z7028 u47 47),Z1782,Z1782⟩,(R u53 Z2725 53),Z3832⟩,⟨⟨Z710,(R Z5990 u94 94),Z710,Z710⟩,⟨Z1978,(R (R Z7234 u46 46) u88 88),Z1978,Z1978⟩,(R u121 Z2930 121),(R (R (R Z4542 u60 60) u103 103) u124 124)⟩,⟨⟨(R u53 Z1032 53),Z6394,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2220,(R (R Z7502 u88 88) u94 94),Z2220,Z2220⟩,(R u128 (R u96 Z3300 96) 128),(R (R (R Z4873 u60 60) u78 78) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23021 ok23021)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s31232 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3440943) (lf 127550328799258) (lf 155653)) (node (lf 6715398561535624495238) (lf 9372080991117006307372) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 918844288368394372) (lf 1135026961187209306) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9003074085041039229092) (lf 846753702068322316) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 9597722763) (lf 3391835) (lf 1044926379995037734) (lf 9597722763)) (node (lf 8707655931444491223180) (lf 9371927873127721943092) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121509793849485) (lf 124804502634516) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941613) (lf 7305793436785970806798) (lf 1941613) (lf 1941613))) (node (node (lf 1237015) (lf 1008900883457245228) (lf 1237015) (lf 1237015)) (node (lf 33538661720085) (lf 117661569302606) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511432038939215151126) (lf 1022418282294476848) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121131109) (lf 7231952420594004721684) (lf 8121131109) (lf 8121131109))) (node (node (lf 6375612439) (lf 917511) (lf 6375612439) (lf 6375612439)) (node (lf 105016045559987) (lf 9298167931624653324364) (lf 105016045559987) (lf 105016045559987)) (node (lf 139103053766861) (lf 5534689831825006821388) (lf 139103053766861) (lf 139103053766861)) (node (lf 115457101795695841518534718) (lf 846759199626461206) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1597579) (lf 3227961) (lf 792721500716531744) (lf 1597579)) (node (lf 11342766245) (lf 138550143057966) (lf 11342766245) (lf 11342766245)) (node (lf 8486466157489772093574) (lf 9372081021903331885156) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129454243941) (lf 6124985643284297842702) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 918828891648401540) (lf 3457383) (lf 891809488611885104) (lf 918828891648401540)) (node (lf 105015240155303) (lf 123157516910646) (lf 105015240155303) (lf 105015240155303)) (node (lf 100949364581849158054887438) (lf 96763667415066) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 15906480301) (lf 7305586274501646270484) (lf 15906480301) (lf 15906480301))) (node (node (lf 3825410069) (lf 12080685108) (lf 3825410069) (lf 3825410069)) (node (lf 9002839869819446395028) (lf 16912449620) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103972048106303450790821912) (lf 1044959920468590648) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8121147495) (lf 8117450179329202356244) (lf 8121147495) (lf 8121147495))) (node (node (lf 10551960982613844475918) (lf 1008919575289135182) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 8389107765) (lf 1144027563506171982) (lf 8389107765) (lf 8389107765)) (node (lf 8523620447) (lf 6789077436038792790028) (lf 8523620447) (lf 8523620447)) (node (lf 1729451534465302640) (lf 828750296124751898) (lf 1729451534465302640) (lf 1729451534465302640)))) (node (node (node (lf 581639) (lf 3162439) (lf 7305766425083811184672) (lf 581639)) (node (lf 11611234467) (lf 1135002771931398190) (lf 11611234467) (lf 11611234467)) (node (lf 14564270277) (lf 124803965648908) (lf 14564270277) (lf 14564270277)) (node (lf 1117020816129425576) (lf 675618015739559950) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 2214731791) (lf 3539315) (lf 7969885255928744820796) (lf 2214731791)) (node (lf 8781505959233624260750) (lf 12483166266) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843418129) (lf 1022407286104293408) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114718383) (lf 6493974571253223391252) (lf 17114718383) (lf 17114718383))) (node (node (lf 745499) (lf 918836583665713157) (lf 745499) (lf 745499)) (node (lf 105015642742935) (lf 125359358771296) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584825608357357961290) (lf 1022438074846249028) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 66527500640313) (lf 855766396733440022) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 11476967587) (lf 138547391594608) (lf 11476967587) (lf 11476967587)) (node (lf 4228341807) (lf 1135020364117442638) (lf 4228341807) (lf 4228341807)) (node (lf 6510338081) (lf 1044912086343434252) (lf 6510338081) (lf 6510338081)) (node (lf 3244301) (lf 846773490995822618) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1187975) (lf 3293521) (lf 990879885260718112) (lf 1187975)) (node (lf 90673421238057828838834188) (lf 12080513076) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13893197963) (lf 124804099981326) (lf 13893197963) (lf 13893197963)) (node (lf 109412288176133264657432618) (lf 8117288046444081840142) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1204243) (lf 3506559) (lf 990900775847329862) (lf 1204243)) (node (lf 3691421747) (lf 1135009369001164858) (lf 3691421747) (lf 3691421747)) (node (lf 981902380672499858) (lf 1022413883442593828) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 974899) (lf 8117306064141126238228) (lf 974899) (lf 974899))) (node (node (lf 4093911053) (lf 14362386518) (lf 4093911053) (lf 4093911053)) (node (lf 136901614297269) (lf 16912449648) (lf 136901614297269) (lf 136901614297269)) (node (lf 6241869909) (lf 138003474006108) (lf 6241869909) (lf 6241869909)) (node (lf 2056411) (lf 747680006884605974) (lf 2056411) (lf 2056411))) (node (node (lf 99517413531813) (lf 123156845821996) (lf 99517413531813) (lf 99517413531813)) (node (lf 4765294659) (lf 1144050653250650196) (lf 4765294659) (lf 4765294659)) (node (lf 1876195) (lf 747674510265991180) (lf 1876195) (lf 1876195)) (node (lf 3522845) (lf 972880879511109658) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 548871) (lf 3211569) (lf 1044956066809085978) (lf 548871)) (node (lf 8486322024707295297670) (lf 102266258800686) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1026932878649892996) (lf 8486529217773582450784) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1892455) (lf 8117450174931155845132) (lf 1892455) (lf 1892455))) (node (node (lf 13624270987) (lf 3539291) (lf 7305757426680649449520) (lf 13624270987)) (node (lf 1433647) (lf 9371972909123995729972) (lf 1433647) (lf 1433647)) (node (lf 1062970472097464516) (lf 1022420479572934678) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7584194605) (lf 8117459183229922230286) (lf 7584194605) (lf 7584194605))) (node (node (lf 118209782145171) (lf 1135001673023848492) (lf 118209782145171) (lf 118209782145171)) (node (lf 103916265447603) (lf 126457662455886) (lf 103916265447603) (lf 103916265447603)) (node (lf 119311441649815) (lf 1022424879364341808) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389566549) (lf 828743701605318676) (lf 8389566549) (lf 8389566549))) (node (node (lf 1812127759) (lf 16643981319) (lf 1812127759) (lf 1812127759)) (node (lf 1126004373065261234) (lf 9371972922318135263308) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 138553499295962) (lf 6493920523659648335884) (lf 138553499295962) (lf 138553499295962)) (node (lf 140204511707326) (lf 882787995705966614) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 7158066364012550996100) (lf 3359035) (lf 8560081971703559094304) (lf 7158066364012550996100)) (node (lf 11879653541) (lf 8265069182209072152622) (lf 11879653541) (lf 11879653541)) (node (lf 5436416071) (lf 9372081023002843512934) (lf 5436416071) (lf 5436416071)) (node (lf 62129454243913) (lf 7231790287708884205582) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 81605370723237347941498886) (lf 3359083) (lf 8560280138883256778800) (lf 81605370723237347941498886)) (node (lf 131404458762415) (lf 138550679928886) (lf 131404458762415) (lf 131404458762415)) (node (lf 131405532684431) (lf 138001326243866) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584211023) (lf 720657306387431444) (lf 7584211023) (lf 7584211023))) (node (node (lf 5973155865) (lf 1008905281503756340) (lf 5973155865) (lf 5973155865)) (node (lf 34638441930791) (lf 125358687682646) (lf 34638441930791) (lf 34638441930791)) (node (lf 136904298930391) (lf 1022435875286089788) (lf 136904298930391) (lf 136904298930391)) (node (lf 8523800663) (lf 972858889278717972) (lf 8523800663) (lf 8523800663))) (node (node (lf 794657) (lf 1008923973335646294) (lf 794657) (lf 794657)) (node (lf 139100906021037) (lf 9150548944137946316878) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825364451407) (lf 8117243009348296425484) (lf 69825364451407) (lf 69825364451407)) (node (lf 3416479) (lf 87966299193370) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1630343) (lf 3375437) (lf 855771896439357472) (lf 1630343)) (node (lf 12550791339) (lf 9150404814656219037748) (lf 12550791339) (lf 12550791339)) (node (lf 5302231115) (lf 1044959917515800588) (lf 5302231115) (lf 5302231115)) (node (lf 1117020815994978472) (lf 792711602964217870) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 3288473613) (lf 3219847) (lf 990895278423507004) (lf 3288473613)) (node (lf 11215841098488869093392) (lf 8043708259921224646714) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 101553901350691461164236816) (lf 1130506871300915232) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7584210993) (lf 7231844334202947633172) (lf 7584210993) (lf 7584210993))) (node (node (lf 2214813709) (lf 1026922978548154426) (lf 2214813709) (lf 2214813709)) (node (lf 855785096552431766) (lf 138553498501216) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 104576584825607806998102042) (lf 124807857963078) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 136904835801273) (lf 82469680529430) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 8338730055520019054755) (lf 98967589650476) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 69823216672815) (lf 1144031961552699476) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332287299617) (lf 7010483400919983849484) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178773) (lf 972874282441244698) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1187973) (lf 3473749) (lf 792723699739787300) (lf 1187973)) (node (lf 95119232770189) (lf 918833287546896436) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388921869) (lf 1022407285298987028) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941707) (lf 747675609777618958) (lf 1941707) (lf 1941707))) (node (node (lf 14161191059) (lf 3277185) (lf 1044956066809086032) (lf 14161191059)) (node (lf 12550840499) (lf 113263388508236) (lf 12550840499) (lf 12550840499)) (node (lf 48933972254741) (lf 1022425978070679588) (lf 48933972254741) (lf 48933972254741)) (node (lf 111830139851395718072385586) (lf 747678907372978196) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6241296397) (lf 15033475168) (lf 6241296397) (lf 6241296397)) (node (lf 833265998702641304) (lf 139654889193596) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 53332555767885) (lf 5534662810227242549260) (lf 53332555767885) (lf 53332555767885)) (node (lf 114852565098911132447113276) (lf 7231916392896497319958) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8412490009117514285188) (lf 138550008840236) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13624729795) (lf 9298140915524447191126) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 7231916387398939181068) (lf 1876069) (lf 1876069)) (node (lf 3522847) (lf 882809985133166618) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1138821) (lf 3424565) (lf 8117306070738196004896) (lf 1138821)) (node (lf 3825541159) (lf 11677630510) (lf 3825541159) (lf 3825541159)) (node (lf 98531217785703672605851654) (lf 9298276029010826690656) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214782563297027211302) (lf 76972122832908) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 5167751181) (lf 3375461) (lf 846773493277622320) (lf 5167751181)) (node (lf 25841409253391) (lf 9372062981116543303732) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707854107422429315212) (lf 1022435872735952918) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389501005) (lf 972855591146553358) (lf 8389501005) (lf 8389501005))) (node (node (lf 963870386017198214) (lf 95666437783598) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 101716973625493) (lf 139651802185806) (lf 101716973625493) (lf 101716973625493)) (node (lf 118761685827734) (lf 1044959919931719728) (lf 118761685827734) (lf 118761685827734)) (node (lf 7852433461) (lf 846758099175309332) (lf 7852433461) (lf 7852433461))) (node (node (lf 6375563279) (lf 17046683653) (lf 6375563279) (lf 6375563279)) (node (lf 1548349) (lf 1135019264605814860) (lf 1548349) (lf 1548349)) (node (lf 53332690034767) (lf 666609716033650700) (lf 53332690034767) (lf 53332690034767)) (node (lf 8523817073) (lf 82469680971798) (lf 8523817073) (lf 8523817073)))) (node (node (node (lf 565253) (lf 3506491) (lf 8117396142730743578656) (lf 565253)) (node (lf 15637815465) (lf 1135002771931168814) (lf 15637815465) (lf 15637815465)) (node (lf 5973286981) (lf 1022399588180606988) (lf 5973286981) (lf 5973286981)) (node (lf 66527500738633) (lf 675618011176157198) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 113811198697611) (lf 3539307) (lf 8117414170323392626744) (lf 113811198697611)) (node (lf 105015105872015) (lf 112162668904506) (lf 105015105872015) (lf 105015105872015)) (node (lf 130855776862350) (lf 124807857881114) (lf 130855776862350) (lf 130855776862350)) (node (lf 7449927727) (lf 855765297221812244) (lf 7449927727) (lf 7449927727))) (node (node (lf 14563877015) (lf 1116991672560844852) (lf 14563877015) (lf 14563877015)) (node (lf 93696104730988573316399126) (lf 139652339056726) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 136904298930377) (lf 1044959920737026108) (lf 136904298930377) (lf 136904298930377)) (node (lf 7986667575) (lf 8117540251321749930004) (lf 7986667575) (lf 7986667575))) (node (node (lf 123156108083344) (lf 1117012563281772634) (lf 123156108083344) (lf 123156108083344)) (node (lf 138551150198964) (lf 981897975981359182) (lf 138551150198964) (lf 138551150198964)) (node (lf 6376054863) (lf 792710503452590092) (lf 6376054863) (lf 6376054863)) (node (lf 3383707) (lf 1044923081459761178) (lf 3383707) (lf 3383707)))) (node (node (node (lf 335879) (lf 3490125) (lf 891800692518862880) (lf 335879)) (node (lf 1417261) (lf 112162266251316) (lf 1417261) (lf 1417261)) (node (lf 6107553867) (lf 1022405085873045518) (lf 6107553867) (lf 6107553867)) (node (lf 892971) (lf 78070694494222) (lf 892971) (lf 892971))) (node (node (lf 5436219409) (lf 3441021) (lf 891820483728162884) (lf 5436219409)) (node (lf 97318524526737) (lf 1144016568389894202) (lf 97318524526737) (lf 97318524526737)) (node (lf 5704933395) (lf 124805307826208) (lf 5704933395) (lf 5704933395)) (node (lf 7584161841) (lf 720657310548230164) (lf 7584161841) (lf 7584161841))) (node (node (lf 4093861909) (lf 13691297868) (lf 4093861909) (lf 4093861909)) (node (lf 31339772813337) (lf 136354743648356) (lf 31339772813337) (lf 31339772813337)) (node (lf 137453652033738) (lf 124809065988176) (lf 137453652033738) (lf 137453652033738)) (node (lf 1121530463204868280) (lf 7010483406417541988374) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 55528894308389) (lf 9371765739143089799212) (lf 55528894308389) (lf 55528894308389)) (node (lf 140200551866551) (lf 1135030259721961556) (lf 140200551866551) (lf 140200551866551)) (node (lf 123709890961569) (lf 8117288045344570212364) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162391) (lf 846777889042399258) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1253521) (lf 3473751) (lf 846766895268331556) (lf 1253521)) (node (lf 103915728511117) (lf 1026919677798547508) (lf 103915728511117) (lf 103915728511117)) (node (lf 51132458639373) (lf 1022420479438716948) (lf 51132458639373) (lf 51132458639373)) (node (lf 1958091) (lf 792711605111881742) (lf 1958091) (lf 1958091))) (node (node (lf 1220629) (lf 810742499852582956) (lf 1220629) (lf 1220629)) (node (lf 12282388643) (lf 123158993305676) (lf 12282388643) (lf 12282388643)) (node (lf 102762974708232082422267924) (lf 1044959919126413348) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2056403) (lf 7231916391796985692180) (lf 2056403) (lf 2056403))) (node (node (lf 10478164998020239933452) (lf 15301910628) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 1116994424628641944) (lf 1008918473160163404) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 6510321741) (lf 6493893502061884063756) (lf 6510321741) (lf 6510321741)) (node (lf 1139548161054703804) (lf 8117360108436166410262) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1368103) (lf 9371909854331165917228) (lf 1368103) (lf 1368103)) (node (lf 55530505150531) (lf 1144031961552912470) (lf 55530505150531) (lf 55530505150531)) (node (lf 107598678076771388835266596) (lf 8560081960708442816524) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309861) (lf 104459913379866) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138823) (lf 3359031) (lf 6789194540624220913696) (lf 1138823)) (node (lf 7046766629) (lf 125356003328046) (lf 7046766629) (lf 7046766629)) (node (lf 127008023109831) (lf 1135032458745348196) (lf 127008023109831) (lf 127008023109831)) (node (lf 1071984270166999206) (lf 990868890144440332) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 774698310208405636) (lf 3506533) (lf 882802289357127728) (lf 774698310208405636)) (node (lf 91277957943850287122169870) (lf 113261912113206) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535523106831) (lf 124805307432986) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906676941) (lf 5903633724897170210836) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214797335) (lf 1116988374025961518) (lf 2214797335) (lf 2214797335)) (node (lf 134702322458773) (lf 15301640276) (lf 134702322458773) (lf 134702322458773)) (node (lf 66526426882133) (lf 124806918438968) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980549861) (lf 8560136008302017871892) (lf 16980549861) (lf 16980549861))) (node (node (lf 6375858199) (lf 1026932874152804428) (lf 6375858199) (lf 6375858199)) (node (lf 68723570860077) (lf 963883575726997582) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825498701911) (lf 8559955859918876213260) (lf 69825498701911) (lf 69825498701911)) (node (lf 8389599329) (lf 1044917583902130198) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 1613957) (lf 3178821) (lf 846764696245076000) (lf 1613957)) (node (lf 3154485291) (lf 9150593962542034059310) (lf 3154485291) (lf 3154485291)) (node (lf 7047159881) (lf 1022418279878557708) (lf 7047159881) (lf 7047159881)) (node (lf 136904835915945) (lf 6936651389728249266190) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 927837190414786694) (lf 3391859) (lf 972878680890736696) (lf 927837190414786694)) (node (lf 8781505959783715651750) (lf 119859250413626) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62127843434569) (lf 138003473989658) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114718439) (lf 990873288056193044) (lf 17114718439) (lf 17114718439))) (node (node (lf 12416458905) (lf 12214255623) (lf 12416458905) (lf 12416458905)) (node (lf 105015777091751) (lf 14630649946) (lf 105015777091751) (lf 105015777091751)) (node (lf 1117015867454570648) (lf 1044959920871243838) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 66528440164409) (lf 8560280123490093989908) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 123156108083344) (lf 1117015861816655968) (lf 123156108083344) (lf 123156108083344)) (node (lf 1564735) (lf 9371954909019137376334) (lf 1564735) (lf 1564735)) (node (lf 6510338141) (lf 76971182866444) (lf 6510338141) (lf 6510338141)) (node (lf 3260681) (lf 855775192826560538) (lf 3260681) (lf 3260681)))) (node (node (node (lf 335897) (lf 3178833) (lf 87967239110688) (lf 335897)) (node (lf 33538393350157) (lf 119858847760436) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698520779) (lf 1022424877082640398) (lf 14698520779) (lf 14698520779)) (node (lf 909355) (lf 6493974567954688507918) (lf 909355) (lf 909355))) (node (node (lf 10805715085) (lf 3359103) (lf 1044942872669454404) (lf 10805715085)) (node (lf 97318457409680) (lf 981886980865081402) (lf 97318457409680) (lf 97318457409680)) (node (lf 14430134467) (lf 124805307940896) (lf 14430134467) (lf 14430134467)) (node (lf 958547) (lf 6936714443421567451156) (lf 958547) (lf 958547))) (node (node (lf 6241624091) (lf 688133) (lf 6241624091) (lf 6241624091)) (node (lf 11511308765289750364184) (lf 136354877866086) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 68725987057755) (lf 1022438076188426328) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007707) (lf 720658410059857942) (lf 1007707) (lf 1007707))) (node (node (lf 88255274414894044227608580) (lf 113261241024556) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1144019321196298414) (lf 136347495825492) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 15101264032) (lf 6789140486433576091660) (lf 15101264032) (lf 15101264032)) (node (lf 3326231) (lf 1044936275599491098) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1646745) (lf 3227993) (lf 8560081975002093977638) (lf 1646745)) (node (lf 130303739076749) (lf 8265105214304626065460) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939107644646129676) (lf 124804502519828) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2056395) (lf 846754800640425998) (lf 2056395) (lf 2056395))) (node (node (lf 83572884127876) (lf 918828890909671468) (lf 83572884127876) (lf 83572884127876)) (node (lf 1482805) (lf 136353133035596) (lf 1482805) (lf 1482805)) (node (lf 52232775720983) (lf 1022421580158320678) (lf 52232775720983) (lf 52232775720983)) (node (lf 1728691) (lf 8117360107336654782484) (lf 1728691) (lf 1728691))) (node (node (lf 4228128795) (lf 15436128358) (lf 4228128795) (lf 4228128795)) (node (lf 94905178124558541550665754) (lf 981896876469731404) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389369941) (lf 639588118269378572) (lf 8389369941) (lf 8389369941)) (node (lf 2089087) (lf 7010609507207108591638) (lf 2089087) (lf 2089087))) (node (node (lf 127005338443943) (lf 1026915280557473836) (lf 127005338443943) (lf 127005338443943)) (node (lf 97926681079912863791333380) (lf 9371954915616207143002) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 134705812644005) (lf 7231970430594467725324) (lf 134705812644005) (lf 134705812644005)) (node (lf 3457325) (lf 108857959956506) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 548869) (lf 3457327) (lf 990910671452045338) (lf 548869)) (node (lf 8486285992611741450374) (lf 6715425586424339398702) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412634141899923931268) (lf 1144034160576168026) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8707908163813707907236) (lf 855760900383555596) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 11476770955) (lf 3440987) (lf 6936804530807277813808) (lf 11476770955)) (node (lf 8707709976289488486540) (lf 9371954894725486215220) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306960629957) (lf 1044959918052671508) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584194661) (lf 882783597659455502) (lf 7584194661) (lf 7584194661))) (node (node (lf 5838921751) (lf 1026915281966759980) (lf 5838921751) (lf 5838921751)) (node (lf 93091568025198314593337364) (lf 119860592590926) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038389123694614) (lf 1022420481317765168) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121131093) (lf 828743700665794580) (lf 8121131093) (lf 8121131093))) (node (node (lf 4228128783) (lf 1106032) (lf 4228128783) (lf 4228128783)) (node (lf 105016045559979) (lf 8486529206778466173004) (lf 105016045559979) (lf 105016045559979)) (node (lf 139103322218701) (lf 666609712409772044) (lf 139103322218701) (lf 139103322218701)) (node (lf 17114808558) (lf 855766397941694486) (lf 17114808558) (lf 17114808558)))) (node (node (node (lf 1335443) (lf 3277113) (lf 7969786161343779700768) (lf 1335443)) (node (lf 11879653543) (lf 139649654702126) (lf 11879653543) (lf 11879653543)) (node (lf 8486466157489704943750) (lf 1135033558256975974) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500755045) (lf 6493920524759159963662) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1171471) (lf 3506535) (lf 891809489551409200) (lf 1171471)) (node (lf 97318524477583) (lf 126456051843126) (lf 97318524477583) (lf 97318524477583)) (node (lf 100949364644900102929465358) (lf 124806381305882) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1957999) (lf 675621313334919188) (lf 1957999) (lf 1957999))) (node (node (lf 5972893717) (lf 12080701492) (lf 5972893717) (lf 5972893717)) (node (lf 9002857884217955877012) (lf 17046683732) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103972048137830297584074776) (lf 1022421581634715708) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8121147479) (lf 882786897133862932) (lf 8121147479) (lf 8121147479))) (node (node (lf 10551960982613441822734) (lf 123154228576340) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 8389107757) (lf 8043744299713359953998) (lf 8389107757) (lf 8389107757)) (node (lf 52232909938767) (lf 7010438364923710062604) (lf 52232909938767) (lf 52232909938767)) (node (lf 1729451534465302624) (lf 846764694902669338) (lf 1729451534465302624) (lf 1729451534465302624)))) (node (node (node (lf 1171591) (lf 3211591) (lf 855771895499833376) (lf 1171591)) (node (lf 12550774955) (lf 1144009971320356910) (lf 12550774955) (lf 12550774955)) (node (lf 15638012101) (lf 1022435872064864268) (lf 15638012101) (lf 15638012101)) (node (lf 1049465172316979368) (lf 8559964868217642598414) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3288473615) (lf 3252619) (lf 891816086621175868) (lf 3288473615)) (node (lf 1450033) (lf 136351925076026) (lf 1450033) (lf 1450033)) (node (lf 101553310987325458780586000) (lf 1022413883174158368) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16040714415) (lf 6789122476433113088020) (lf 16040714415) (lf 16040714415))) (node (node (lf 6107389979) (lf 918836587491065914) (lf 6107389979) (lf 6107389979)) (node (lf 855785096552530086) (lf 126458870415456) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 104576584825608357357961242) (lf 124807723860036) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905641238745) (lf 891795194289274902) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12013838499) (lf 139646433361927) (lf 12013838499) (lf 12013838499)) (node (lf 69823216705583) (lf 9298276019115222040654) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510321753) (lf 6493974566855176880140) (lf 6510321753) (lf 6510321753)) (node (lf 3211535) (lf 855780690384781338) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1253511) (lf 3342673) (lf 8560280130087163756576) (lf 1253511)) (node (lf 90673421238059478307602444) (lf 136351522422836) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14698504387) (lf 137998239514638) (lf 14698504387) (lf 14698504387)) (node (lf 1958125) (lf 720654012013346830) (lf 1958125) (lf 1958125))) (node (node (lf 1543675923) (lf 3539327) (lf 990910671452045392) (lf 1543675923)) (node (lf 3959857203) (lf 1144016568390123578) (lf 3959857203) (lf 3959857203)) (node (lf 51132995625029) (lf 1022418281489170468) (lf 51132995625029) (lf 51132995625029)) (node (lf 811091) (lf 738671709057744916) (lf 811091) (lf 811091))) (node (node (lf 6241394701) (lf 14630469637) (lf 6241394701) (lf 6241394701)) (node (lf 136901614297257) (lf 17046683760) (lf 136901614297257) (lf 136901614297257)) (node (lf 68725718605901) (lf 1044959922884509788) (lf 68725718605901) (lf 68725718605901)) (node (lf 2056379) (lf 747680007824130070) (lf 2056379) (lf 2056379))) (node (node (lf 125906229469349) (lf 125355869110316) (lf 125906229469349) (lf 125906229469349)) (node (lf 13356277955) (lf 1144052852273938516) (lf 13356277955) (lf 13356277955)) (node (lf 1892579) (lf 6789194529629104635916) (lf 1892579) (lf 1892579)) (node (lf 3359007) (lf 990895278289027098) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 548883) (lf 3244337) (lf 127550328913946) (lf 548883)) (node (lf 1384489) (lf 837765195719196718) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 1026943867859796064) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 882782499087351820) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 909820592747806859) (lf 3318163) (lf 846773492338098224) (lf 909820592747806859)) (node (lf 34637904994343) (lf 9371981916323250487348) (lf 34637904994343) (lf 34637904994343)) (node (lf 990904631520952460) (lf 1130507970141470742) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8389501029) (lf 972855590743834638) (lf 8389501029) (lf 8389501029))) (node (node (lf 819738705199775878) (lf 810743599364210734) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 101716973740197) (lf 13825343566) (lf 101716973740197) (lf 101716973740197)) (node (lf 118761685926086) (lf 124806381568048) (lf 118761685926086) (lf 118761685926086)) (node (lf 8389566517) (lf 8560117993903508357140) (lf 8389566517) (lf 8389566517))) (node (node (lf 4228079639) (lf 16912449541) (lf 4228079639) (lf 4228079639)) (node (lf 1126004373065261226) (lf 1035940071998275660) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 138553297944780) (lf 6789068428839538032652) (lf 138553297944780) (lf 138553297944780)) (node (lf 8523849849) (lf 882787996645490710) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 106501) (lf 3391803) (lf 6936804522011184791584) (lf 106501)) (node (lf 12416524453) (lf 927837188266770478) (lf 12416524453) (lf 12416524453)) (node (lf 5973286983) (lf 1135043453861691504) (lf 5973286983) (lf 5973286983)) (node (lf 66528037642341) (lf 666610815545278478) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 96216999387275) (lf 3391851) (lf 1044931877553291312) (lf 96216999387275)) (node (lf 131403519221903) (lf 139650191573046) (lf 131403519221903) (lf 131403519221903)) (node (lf 130855776895174) (lf 124807320944666) (lf 130855776895174) (lf 130855776895174)) (node (lf 7584210991) (lf 792714901499101204) (lf 7584210991) (lf 7584210991))) (node (node (lf 10268893333) (lf 1026919680013271092) (lf 10268893333) (lf 10268893333)) (node (lf 34638441930775) (lf 14362214486) (lf 34638441930775) (lf 34638441930775)) (node (lf 123709622509721) (lf 1022438074309378108) (lf 123709622509721) (lf 123709622509721)) (node (lf 8523800631) (lf 990873288056635412) (lf 8523800631) (lf 8523800631))) (node (node (lf 6509830169) (lf 1117010363385823237) (lf 6509830169) (lf 6509830169)) (node (lf 139100905971885) (lf 9298122896727891165262) (lf 139100905971885) (lf 139100905971885)) (node (lf 6376087631) (lf 675616916227932172) (lf 6376087631) (lf 6376087631)) (node (lf 3449251) (lf 972865486348091418) (lf 3449251) (lf 3449251)))) (node (node (node (lf 57349) (lf 3391821) (lf 8560145022098342395936) (lf 57349)) (node (lf 11745452171) (lf 102266661453876) (lf 11745452171) (lf 11745452171)) (node (lf 5167996995) (lf 1022398488803180558) (lf 5167996995) (lf 5167996995)) (node (lf 909421) (lf 846754799297970190) (lf 909421) (lf 909421))) (node (node (lf 5435957261) (lf 3375485) (lf 8560280145480326545468) (lf 5435957261)) (node (lf 11216124826914795094032) (lf 9298086856935755857978) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1728595) (lf 1130507970812559392) (lf 1728595) (lf 1728595)) (node (lf 62129856716849) (lf 720657309608706068) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 4093911067) (lf 102262098051077) (lf 4093911067) (lf 4093911067)) (node (lf 855784546461073558) (lf 139653010145376) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 137453719216338) (lf 1022435875957178438) (lf 137453719216338) (lf 137453719216338)) (node (lf 136905574121688) (lf 6493974572352735019030) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 1351717) (lf 810742498443296812) (lf 1351717) (lf 1351717)) (node (lf 8523341879) (lf 1008926169741606996) (lf 8523341879) (lf 8523341879)) (node (lf 6510288929) (lf 7231844329804901122060) (lf 6510288929) (lf 6510288929)) (node (lf 3195157) (lf 990888681219162138) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1253509) (lf 3490133) (lf 8117360116132747804708) (lf 1253509)) (node (lf 103915460059277) (lf 9371864822732938641460) (lf 103915460059277) (lf 103915460059277)) (node (lf 51132727140421) (lf 1022413882368851988) (lf 51132727140421) (lf 51132727140421)) (node (lf 1941675) (lf 6936768483318561112078) (lf 1941675) (lf 1941675))) (node (node (lf 12013723795) (lf 3309953) (lf 127550328914000) (lf 12013723795)) (node (lf 12148170915) (lf 13690896460) (lf 12148170915) (lf 12148170915)) (node (lf 51132995510293) (lf 124805576261668) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007267) (lf 6789194534027151147028) (lf 2007267) (lf 2007267))) (node (node (lf 6241624085) (lf 15033171975) (lf 6241624085) (lf 6241624085)) (node (lf 1116994424628740264) (lf 927853680941187148) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 68725987057749) (lf 639588114645499916) (lf 68725987057749) (lf 68725987057749)) (node (lf 139104664395965) (lf 7305703369191469744150) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8412526037914533249156) (lf 139649520484396) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14161600707) (lf 9371927891819419615318) (lf 14161600707) (lf 14161600707)) (node (lf 57731139018789) (lf 792710505600253964) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195173) (lf 104458973855770) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204357) (lf 3473717) (lf 738678306127511584) (lf 1204357)) (node (lf 7046766631) (lf 117659421818926) (lf 7046766631) (lf 7046766631)) (node (lf 98531217821732469624815622) (lf 9372081019704308629600) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108608413863) (lf 1044912086343876620) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 81000834017446539126980612) (lf 3391845) (lf 8560136023695180660784) (lf 81000834017446539126980612)) (node (lf 34637770711055) (lf 9372080995515052818484) (lf 34637770711055) (lf 34637770711055)) (node (lf 1062970472097415308) (lf 1022438071759241238) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8389500973) (lf 990869989656068110) (lf 8389500973) (lf 8389500973))) (node (node (lf 963870385950048390) (lf 981880385204600878) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 134702591025317) (lf 14362001492) (lf 134702591025317) (lf 134702591025317)) (node (lf 118211594469526) (lf 846777891659677752) (lf 118211594469526) (lf 118211594469526)) (node (lf 16980582645) (lf 7969840197942238478356) (lf 16980582645) (lf 16980582645))) (node (node (lf 6375858203) (lf 17046741118) (lf 6375858203) (lf 6375858203)) (node (lf 4094124085) (lf 1144026463994773580) (lf 4094124085) (lf 4094124085)) (node (lf 69825498701915) (lf 7969660049559096819724) (lf 69825498701915) (lf 69825498701915)) (node (lf 8523817057) (lf 1044917583902015510) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 1155205) (lf 3522875) (lf 828750298675085344) (lf 1155205)) (node (lf 15637881001) (lf 963865985285799982) (lf 15637881001) (lf 15637881001)) (node (lf 7047028805) (lf 124803965206540) (lf 7047028805) (lf 7047028805)) (node (lf 108807751488355205353373736) (lf 5903633721598635327502) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 783705509597364358) (lf 3285391) (lf 7969876246530466807864) (lf 783705509597364358)) (node (lf 131403384938639) (lf 113262180548666) (lf 131403384938639) (lf 131403384938639)) (node (lf 1071970524325265550) (lf 15234367514) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8523735119) (lf 882786895388688404) (lf 8523735119) (lf 8523735119))) (node (node (lf 10805780629) (lf 1144013269854748677) (lf 10805780629) (lf 10805780629)) (node (lf 105015777091763) (lf 123159932829786) (lf 105015777091763) (lf 105015777091763)) (node (lf 136904298930329) (lf 1022424880303865918) (lf 136904298930329) (lf 136904298930329)) (node (lf 2039929) (lf 972858889681436692) (lf 2039929) (lf 2039929))) (node (node (lf 15033704600) (lf 1026943869269082208) (lf 15033704600) (lf 15033704600)) (node (lf 138551150198956) (lf 9150566958536455831630) (lf 138551150198956) (lf 138551150198956)) (node (lf 8523604055) (lf 828739301008424972) (lf 8523604055) (lf 8523604055)) (node (lf 3178761) (lf 828752495148040218) (lf 3178761) (lf 3178761)))) (node (node (node (lf 598023) (lf 3408207) (lf 891800693458386976) (lf 598023)) (node (lf 24741897609229) (lf 113261777895476) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107521035) (lf 1022413881966198798) (lf 6107521035) (lf 6107521035)) (node (lf 909411) (lf 990869989521309710) (lf 909411) (lf 909411))) (node (node (lf 9731956877) (lf 3473789) (lf 891820484667686980) (lf 9731956877)) (node (lf 797232803100295312) (lf 963872582355566650) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 6107619411) (lf 1022435873407041568) (lf 6107619411) (lf 6107619411)) (node (lf 62129454063665) (lf 8560009907512451268628) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 6241345557) (lf 13690830855) (lf 6241345557) (lf 6241345557)) (node (lf 66524279136309) (lf 138553766936676) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810525) (lf 124809334456400) (lf 1810525) (lf 1810525)) (node (lf 136904768684216) (lf 7305631311597431685142) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 55528894341157) (lf 102266124582956) (lf 55528894341157) (lf 55528894341157)) (node (lf 140200551866543) (lf 1144037459110920276) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101296856) (lf 720652912501719052) (lf 15101296856) (lf 15101296856)) (node (lf 3211543) (lf 101160438923290) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1384593) (lf 3490135) (lf 846766896207855652) (lf 1384593)) (node (lf 130304812916909) (lf 98963563380788) (lf 130304812916909) (lf 130304812916909)) (node (lf 100344827939109294114947140) (lf 855765299705135124) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1958059) (lf 792711606051405838) (lf 1958059) (lf 1958059))) (node (node (lf 5704458261) (lf 11543085061) (lf 5704458261) (lf 5704458261)) (node (lf 12282388627) (lf 125358016593996) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726246480931749908) (lf 1022413883576811558) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056371) (lf 7305703368091958116372) (lf 2056371) (lf 2056371))) (node (node (lf 10478164998019837231116) (lf 15301640199) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 1116994424494424216) (lf 112157702914124) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 8389402717) (lf 7010402336126691033100) (lf 8389402717) (lf 8389402717)) (node (lf 1139548161054572732) (lf 792716004097916950) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 56628540153895) (lf 981879284283686956) (lf 56628540153895) (lf 56628540153895)) (node (lf 46734412161093) (lf 9298276023513268551766) (lf 46734412161093) (lf 46734412161093)) (node (lf 130307766132933) (lf 8117396131735627300876) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227943) (lf 107757508788250) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 6936768493214165762080) (lf 1204359)) (node (lf 3825606697) (lf 126455514972206) (lf 3825606697) (lf 3825606697)) (node (lf 7896134315035445444742) (lf 1144039658134306916) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1044962122311188646) (lf 5534689832924518449166) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 918813498284261508) (lf 3359079) (lf 7969876242132420296752) (lf 918813498284261508)) (node (lf 91277957943850287122137102) (lf 12214501430) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 52232238784527) (lf 137999446966298) (lf 52232238784527) (lf 52232238784527)) (node (lf 15906676909) (lf 6493929535256949604372) (lf 15906676909) (lf 15906676909))) (node (node (lf 3825410071) (lf 1144009971790233646) (lf 3825410071) (lf 3825410071)) (node (lf 6936804533563976614036) (lf 15435874388) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526963769431) (lf 1022435875017654328) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980549813) (lf 855765298430066708) (lf 16980549813) (lf 16980549813))) (node (node (lf 6375858191) (lf 112159112429644) (lf 6375858191) (lf 6375858191)) (node (lf 8389107771) (lf 981897974504915022) (lf 8389107771) (lf 8389107771)) (node (lf 6510338135) (lf 675616911664529420) (lf 6510338135) (lf 6510338135)) (node (lf 8389533793) (lf 738678302235164698) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 122887) (lf 3195205) (lf 8117414157129253093408) (lf 122887)) (node (lf 3959791659) (lf 9298167915131978907694) (lf 3959791659) (lf 3959791659)) (node (lf 13490512069) (lf 1022420478901846028) (lf 13490512069) (lf 13490512069)) (node (lf 136904835899593) (lf 7010438366023221690382) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 927837190347636870) (lf 3424627) (lf 1044936275599802424) (lf 927837190347636870)) (node (lf 8781442908838841073806) (lf 123157785346106) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62128917192783) (lf 15234482202) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040911055) (lf 81370168901652) (lf 16040911055) (lf 16040911055))) (node (node (lf 14563942553) (lf 12214919222) (lf 14563942553) (lf 14563942553)) (node (lf 105015777091735) (lf 136354072559706) (lf 105015777091735) (lf 105015777091735)) (node (lf 1117012018962432152) (lf 1022425980218163268) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8121032793) (lf 720658405899059222) (lf 8121032793) (lf 8121032793))) (node (node (lf 2617548835) (lf 125351842578439) (lf 2617548835) (lf 2617548835)) (node (lf 34638576148527) (lf 1026933972255146062) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690018385) (lf 972854491231764492) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293449) (lf 990883183660941338) (lf 3293449) (lf 3293449)))) (node (node (node (lf 598041) (lf 3211601) (lf 1044923081460154400) (lf 598041)) (node (lf 90671650296583557193433100) (lf 123157382692916) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13758980235) (lf 1022425976594284558) (lf 13758980235) (lf 13758980235)) (node (lf 811083) (lf 6936696425724523053070) (lf 811083) (lf 811083))) (node (node (lf 11879456909) (lf 3383707) (lf 8560262135479863541828) (lf 11879456909)) (node (lf 97318457376912) (lf 9298140900131284402234) (lf 97318457376912) (lf 97318457376912)) (node (lf 14430134419) (lf 137999447474208) (lf 14430134419) (lf 14430134419)) (node (lf 958515) (lf 7231862348601457147924) (lf 958515) (lf 958515))) (node (node (lf 2214764557) (lf 1089620) (lf 2214764557) (lf 2214764557)) (node (lf 11511308765289750265880) (lf 138553901154406) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 6510321755) (lf 124809066037336) (lf 6510321755) (lf 6510321755)) (node (lf 1007675) (lf 8560009908611962896406) (lf 1007675) (lf 1007675))) (node (node (lf 99517413499043) (lf 11543412780) (lf 99517413499043) (lf 99517413499043)) (node (lf 139650796044470) (lf 138546787516500) (lf 139650796044470) (lf 139650796044470)) (node (lf 1859683) (lf 8117306059743079727116) (lf 1859683) (lf 1859683)) (node (lf 3375389) (lf 855787287454646298) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1646761) (lf 3277145) (lf 882796792738512934) (lf 1646761)) (node (lf 130304812884109) (lf 963869283820683316) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827939109294114897932) (lf 972858890016981012) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2056363) (lf 846754801579950094) (lf 2056363) (lf 2056363))) (node (node (lf 810731505810817156) (lf 918828887084204039) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33538930286629) (lf 138552156323916) (lf 33538930286629) (lf 33538930286629)) (node (lf 48934106488855) (lf 1022424878693253158) (lf 48934106488855) (lf 48934106488855)) (node (lf 1126034062429536434) (lf 792714904586289172) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 6375612443) (lf 15435874311) (lf 6375612443) (lf 6375612443)) (node (lf 94905178124558541550600218) (lf 9150566957436944203852) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8389369933) (lf 7969633027961332547596) (lf 8389369933) (lf 8389369933)) (node (lf 8523800687) (lf 7305757412386998288406) (lf 8523800687) (lf 8523800687))) (node (node (lf 100617059360931) (lf 9371981911925203976236) (lf 100617059360931) (lf 100617059360931)) (node (lf 97926681115941660810297348) (lf 1026940569324912730) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108474179749) (lf 846753701128798220) (lf 128108474179749) (lf 128108474179749)) (node (lf 3506477) (lf 118753162035226) (lf 3506477) (lf 3506477)))))) (node (node (node (node (node (lf 90119) (lf 3506479) (lf 118753564753946) (lf 90119)) (node (lf 8486322021408760414342) (lf 98967723868206) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1026930679425286276) (lf 9372063002007264231514) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9003056068993060733092) (lf 8117423153333391573004) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 13624254603) (lf 3473755) (lf 7010609521500759752752) (lf 13624254603)) (node (lf 8707709974640019669132) (lf 1026919678603984948) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121509793800333) (lf 124804636295190) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389533805) (lf 882783598598979598) (lf 8389533805) (lf 8389533805))) (node (node (lf 84023517546404981246148614) (lf 94565516541959) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93091568025196665124454420) (lf 123159127523406) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311441748167) (lf 1130506872374657072) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121131061) (lf 7969822183543728963604) (lf 8121131061) (lf 8121131061))) (node (node (lf 6375612431) (lf 16643981317) (lf 6375612431) (lf 6375612431)) (node (lf 103916399648939) (lf 9150611993433217990732) (lf 103916399648939) (lf 103916399648939)) (node (lf 1135030266232520908) (lf 5903624713299868942348) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 140204511707326) (lf 855766398881218582) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 1597587) (lf 3309881) (lf 8117360113933724549152) (lf 1597587)) (node (lf 12416524455) (lf 918829989012013102) (lf 12416524455) (lf 12416524455)) (node (lf 1646665) (lf 9298276032309361573990) (lf 1646665) (lf 1646665)) (node (lf 57731273498697) (lf 6936642382528994508814) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 5301739535) (lf 3539303) (lf 990888681219424304) (lf 5301739535)) (node (lf 131403519221927) (lf 12214730806) (lf 131403519221927) (lf 131403519221927)) (node (lf 100949364644899552838074382) (lf 124806918242330) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584211047) (lf 8117243013746342936596) (lf 7584211047) (lf 7584211047))) (node (node (lf 3825475609) (lf 918833288956182580) (lf 3825475609) (lf 3825475609)) (node (lf 9002857885867424645268) (lf 119861129461846) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103972048137830297449857048) (lf 1022424880169648188) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8121147447) (lf 8560172037099036901396) (lf 8121147447) (lf 8121147447))) (node (node (lf 1318945) (lf 125353251864660) (lf 1318945) (lf 1318945)) (node (lf 103916399665325) (lf 8265105228598277226574) (lf 103916399665325) (lf 103916399665325)) (node (lf 69825364451415) (lf 675616915288408076) (lf 69825364451415) (lf 69825364451415)) (node (lf 1729451534196801632) (lf 855771894291628058) (lf 1729451534196801632) (lf 1729451534196801632)))) (node (node (node (lf 1237127) (lf 3260743) (lf 7969849211738563002400) (lf 1237127)) (node (lf 11611234443) (lf 9298276001523035996206) (lf 11611234443) (lf 11611234443)) (node (lf 15638143177) (lf 1022438071088152588) (lf 15638143177) (lf 15638143177)) (node (lf 9150634525732254580904) (lf 720654007852548110) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5435957263) (lf 3449251) (lf 1044938474622943292) (lf 5435957263)) (node (lf 62125695688749) (lf 138550948364346) (lf 62125695688749) (lf 62125695688749)) (node (lf 101553901283135817486237712) (lf 1022418281220735008) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1144045712428351662) (lf 6936696429023057936404) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 6107389979) (lf 102263507550266) (lf 6107389979) (lf 6107389979)) (node (lf 855785096552530070) (lf 15033303136) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 104576584825608357357895706) (lf 1044959921273897028) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905641238713) (lf 82468741005334) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 11476983971) (lf 1144050653720461432) (lf 11476983971) (lf 11476983971)) (node (lf 8523341883) (lf 9372081009808703979598) (lf 8523341883) (lf 8523341883)) (node (lf 6510321697) (lf 6789122472035066576908) (lf 6510321697) (lf 6510321697)) (node (lf 3244303) (lf 882802288551657498) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1384583) (lf 3375445) (lf 1044923081460269088) (lf 1384583)) (node (lf 103915728511147) (lf 138550545711156) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698504331) (lf 124804502077460) (lf 14698504331) (lf 14698504331)) (node (lf 1941731) (lf 8560009904213916385294) (lf 1941731) (lf 1941731))) (node (node (lf 10134659219) (lf 3211649) (lf 118753564754000) (lf 10134659219)) (node (lf 3959873587) (lf 9372062984415078187066) (lf 3959873587) (lf 3959873587)) (node (lf 51133264076869) (lf 1022420480512458788) (lf 51133264076869) (lf 51133264076869)) (node (lf 811059) (lf 8560027921910960783380) (lf 811059) (lf 811059))) (node (node (lf 6241624097) (lf 14630821978) (lf 6241624097) (lf 6241624097)) (node (lf 136901614297241) (lf 138555109113976) (lf 136901614297241) (lf 136901614297241)) (node (lf 6241869901) (lf 127558583386206) (lf 6241869901) (lf 6241869901)) (node (lf 2072701) (lf 6936768487716607623190) (lf 2072701) (lf 2072701))) (node (node (lf 125906229502117) (lf 11543642156) (lf 125906229502117) (lf 125906229502117)) (node (lf 13624713411) (lf 8265123247394833252438) (lf 13624713411) (lf 13624713411)) (node (lf 1859779) (lf 6936768482219049484300) (lf 1859779) (lf 1859779)) (node (lf 3408159) (lf 103360401735706) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 548899) (lf 3309873) (lf 6493992592248802672672) (lf 548899)) (node (lf 2751782949) (lf 112161863598126) (lf 2751782949) (lf 2751782949)) (node (lf 56630687948871) (lf 1035951067114553440) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563847118798918) (lf 8560172032700990390284) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1155085) (lf 3440993) (lf 7969840213335401267248) (lf 1155085)) (node (lf 26941189316623) (lf 1135006070466281524) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062962225558880396) (lf 1022424877619511318) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7315693645) (lf 990869989521752078) (lf 7315693645) (lf 7315693645))) (node (node (lf 963853893275631750) (lf 11678031918) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 103916265447589) (lf 136353267253326) (lf 103916265447589) (lf 103916265447589)) (node (lf 118761685926038) (lf 1022435874480783408) (lf 118761685926038) (lf 118761685926038)) (node (lf 7852564565) (lf 7010609506107596963860) (lf 7852564565) (lf 7852564565))) (node (node (lf 6375563287) (lf 16912523388) (lf 6375563287) (lf 6375563287)) (node (lf 1126003273486450858) (lf 9150621000632472748108) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 138553499295948) (lf 6936642381429482881036) (lf 138553499295948) (lf 138553499295948)) (node (lf 8523849841) (lf 891795195900248086) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 172037) (lf 3440955) (lf 7010591498306157215776) (lf 172037)) (node (lf 15637749925) (lf 95665028497454) (lf 15637749925) (lf 15637749925)) (node (lf 7047028807) (lf 1144052852273938544) (lf 7047028807) (lf 7047028807)) (node (lf 62129454227529) (lf 8117234003248553295886) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 113809185431691) (lf 3457387) (lf 7010609525898806263864) (lf 113809185431691)) (node (lf 96218744414351) (lf 1144014369366868022) (lf 96218744414351) (lf 96218744414351)) (node (lf 113813011087502) (lf 138001460477978) (lf 113813011087502) (lf 113813011087502)) (node (lf 8523735143) (lf 828743699054936084) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805780631) (lf 1035926879268028468) (lf 10805780631) (lf 10805780631)) (node (lf 31339772698647) (lf 136353804124246) (lf 31339772698647) (lf 31339772698647)) (node (lf 136903762043081) (lf 1130524465366270012) (lf 136903762043081) (lf 136903762043081)) (node (lf 7986798679) (lf 81370169344020) (lf 7986798679) (lf 7986798679))) (node (node (lf 6509830161) (lf 119854284357637) (lf 6509830161) (lf 6509830161)) (node (lf 103916332548268) (lf 9371909873022863589454) (lf 103916332548268) (lf 103916332548268)) (node (lf 8523604059) (lf 720652908340920332) (lf 8523604059) (lf 8523604059)) (node (lf 3514795) (lf 990879885126008858) (lf 3514795) (lf 3514795)))) (node (node (node (lf 139271) (lf 3440973) (lf 882793493264105504) (lf 139271)) (node (lf 12550758563) (lf 837768494254080052) (lf 12550758563) (lf 12550758563)) (node (lf 6107537483) (lf 124804099424270) (lf 6107537483) (lf 6107537483)) (node (lf 893027) (lf 855761998686928910) (lf 893027) (lf 893027))) (node (node (lf 3288604689) (lf 3391869) (lf 8117450202418946539582) (lf 3288604689)) (node (lf 11216124826914660876304) (lf 9371873833230728282170) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 5839167571) (lf 1022424878290599968) (lf 5839167571) (lf 5839167571)) (node (lf 7584194609) (lf 7969714097152671875092) (lf 7584194609) (lf 7584194609))) (node (node (lf 6241394715) (lf 1135009369605242938) (lf 6241394715) (lf 6241394715)) (node (lf 1515577) (lf 126459138850916) (lf 1515577) (lf 1515577)) (node (lf 137453719216330) (lf 124807858077766) (lf 137453719216330) (lf 137453719216330)) (node (lf 136905574121656) (lf 6789122477532624715798) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 55528357404707) (lf 9371756731943835041836) (lf 55528357404707) (lf 55528357404707)) (node (lf 8523341871) (lf 119854284357716) (lf 8523341871) (lf 8523341871)) (node (lf 6510223393) (lf 720652911562194956) (lf 6510223393) (lf 6510223393)) (node (lf 3277077) (lf 96763331870746) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1384581) (lf 3408215) (lf 8560081973902582349860) (lf 1384581)) (node (lf 103915728511141) (lf 927840486801653812) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388872717) (lf 828743701940862996) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958115) (lf 7010555459613533536270) (lf 1958115) (lf 1958115))) (node (node (lf 14161207443) (lf 3342721) (lf 8560280160873489334360) (lf 14161207443)) (node (lf 12148170899) (lf 117661435084876) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400632900) (lf 1022435873675477028) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007251) (lf 6936768486617095995412) (lf 2007251) (lf 2007251))) (node (node (lf 6241624077) (lf 15033491552) (lf 6241624077) (lf 6241624077)) (node (lf 1116994424628740248) (lf 9371873843126332932172) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 6510321749) (lf 5903597691702104670220) (lf 6510321749) (lf 6510321749)) (node (lf 139104127525053) (lf 792716003158392854) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 8412526040113556504708) (lf 918828889500385324) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8338874188302428700867) (lf 9371954913417183887446) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076773038304280644) (lf 8117360102938608271372) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227941) (lf 972881979022753818) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335429) (lf 3506485) (lf 6494001599448057430048) (lf 1335429)) (node (lf 3288670245) (lf 119858445107246) (lf 3288670245) (lf 3288670245)) (node (lf 118211393167559) (lf 9298194966416557129828) (lf 118211393167559) (lf 118211393167559)) (node (lf 131407143297191) (lf 8117540246923703418892) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112711552835723) (lf 3424613) (lf 855780692532379696) (lf 112711552835723)) (node (lf 91276186993368266130636814) (lf 102266795671606) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1695823) (lf 124804636852246) (lf 1695823) (lf 1695823)) (node (lf 7315497005) (lf 1044913185855619086) (lf 7315497005) (lf 7315497005))) (node (node (lf 1253401) (lf 1008901982968873006) (lf 1253401) (lf 1253401)) (node (lf 134702591025301) (lf 14630469716) (lf 134702591025301) (lf 134702591025301)) (node (lf 1777753) (lf 1022420481854636088) (lf 1777753) (lf 1777753)) (node (lf 16712114405) (lf 8117414150532183326740) (lf 16712114405) (lf 16712114405))) (node (node (lf 4228046863) (lf 17046757502) (lf 4228046863) (lf 4228046863)) (node (lf 68723570860085) (lf 9298276018015710412876) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510338139) (lf 8117234002149041668108) (lf 6510338139) (lf 6510338139)) (node (lf 8523751521) (lf 972859989193064470) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 1220741) (lf 3350935) (lf 7010609512704666730528) (lf 1220741)) (node (lf 8560118009301034123428) (lf 981880383795314734) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5973352521) (lf 1022405085738827788) (lf 5973352521) (lf 5973352521)) (node (lf 136904835916005) (lf 6124994650483552600078) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 927820697673220230) (lf 3482023) (lf 8117450199120411656248) (lf 927820697673220230)) (node (lf 131404458745999) (lf 12482936890) (lf 131404458745999) (lf 131404458745999)) (node (lf 53331750412365) (lf 124809065988122) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523735087) (lf 81369229377556) (lf 8523735087) (lf 8523735087))) (node (node (lf 12416393365) (lf 1144013269854748679) (lf 12416393365) (lf 12416393365)) (node (lf 101717107957927) (lf 125358956118106) (lf 101717107957927) (lf 101717107957927)) (node (lf 1117015867454570696) (lf 124807321092158) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8121147481) (lf 8560262109091584475156) (lf 8121147481) (lf 8121147481))) (node (node (lf 15033704592) (lf 1035951068658057312) (lf 15033704592) (lf 15033704592)) (node (lf 1135011022429913260) (lf 9298140911126400680014) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 8523604047) (lf 846753699786342412) (lf 8523604047) (lf 8523604047)) (node (lf 3211529) (lf 990882084149297178) (lf 3211529) (lf 3211529)))) (node (node (node (lf 204817) (lf 3457359) (lf 972865486348484640) (lf 204817)) (node (lf 33538393350181) (lf 12080283700) (lf 33538393350181) (lf 33538393350181)) (node (lf 13893214411) (lf 1022420479036063758) (lf 13893214411) (lf 13893214411)) (node (lf 1007727) (lf 78071634018318) (lf 1007727) (lf 1007727))) (node (node (lf 10805715087) (lf 3506557) (lf 8560181070686570725444) (lf 10805715087)) (node (lf 97318457409704) (lf 9371909862027747311674) (lf 97318457409704) (lf 97318457409704)) (node (lf 6107586579) (lf 1022438072430329888) (lf 6107586579) (lf 6107586579)) (node (lf 7583965233) (lf 6493992585651732906004) (lf 7583965233) (lf 7583965233))) (node (node (lf 4093861901) (lf 13825064965) (lf 4093861901) (lf 4093861901)) (node (lf 66524279119913) (lf 139653278580836) (lf 66524279119913) (lf 66524279119913)) (node (lf 53332555817045) (lf 15234482256) (lf 53332555817045) (lf 53332555817045)) (node (lf 1024123) (lf 720658409120333846) (lf 1024123) (lf 1024123))) (node (node (lf 88253503491431971867082756) (lf 9371783753541599313964) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 140200551833775) (lf 125351842578516) (lf 140200551833775) (lf 140200551833775)) (node (lf 123709823844512) (lf 8560009903114404757516) (lf 123709823844512) (lf 123709823844512)) (node (lf 3277079) (lf 990893079265738778) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1646737) (lf 3178841) (lf 972867685774458916) (lf 1646737)) (node (lf 130304007577741) (lf 1116991671688134708) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344237589254090412032012) (lf 1022424877485293588) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1859787) (lf 8560081961807954444302) (lf 1859787) (lf 1859787))) (node (node (lf 5704687637) (lf 11543814188) (lf 5704687637) (lf 5704687637)) (node (lf 12550824099) (lf 126457528238156) (lf 12550824099) (lf 12550824099)) (node (lf 1761367) (lf 1022418281623388198) (lf 1761367) (lf 1761367)) (node (lf 1859795) (lf 792714903646765076) (lf 1859795) (lf 1859795))) (node (node (lf 2214813719) (lf 15301927012) (lf 2214813719) (lf 2214813719)) (node (lf 1531963) (lf 1135019264605585484) (lf 1531963) (lf 1531963)) (node (lf 68725718556749) (lf 7231763265011608305676) (lf 68725718556749) (lf 68725718556749)) (node (lf 1139548160517701820) (lf 8560081966206000955414) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 56628540203047) (lf 9371927868729675431980) (lf 56628540203047) (lf 56628540203047)) (node (lf 55531042086981) (lf 9372081014206750490710) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307766132901) (lf 828739303558807564) (lf 130307766132901) (lf 130307766132901)) (node (lf 3375405) (lf 990899676335603738) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204363) (lf 3473719) (lf 7231916398394055458848) (lf 1204363)) (node (lf 7046832169) (lf 11677859886) (lf 7046832169) (lf 7046832169)) (node (lf 8486430125394151096454) (lf 9298276031209849946212) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1071983720075411622) (lf 666610811921399822) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 7527046280383705464964) (lf 3408231) (lf 8117450194722365145136) (lf 7527046280383705464964)) (node (lf 91277957943849737030778894) (lf 117659958689846) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 52232104501263) (lf 124805575901210) (lf 52232104501263) (lf 52232104501263)) (node (lf 16980484301) (lf 6789077440436839301140) (lf 16980484301) (lf 16980484301))) (node (node (lf 5972893719) (lf 837768490630152197) (lf 5972893719) (lf 5972893719)) (node (lf 9002857885867424759972) (lf 917588) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526963769429) (lf 990893079735795768) (lf 66526963769429) (lf 66526963769429)) (node (lf 16443547829) (lf 8117423157731438084116) (lf 16443547829) (lf 16443547829))) (node (node (lf 10551960982613844508694) (lf 112157702848519) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 4094074925) (lf 113257214541902) (lf 4094074925) (lf 4094074925)) (node (lf 69825498701903) (lf 5903633720499123699724) (lf 69825498701903) (lf 69825498701903)) (node (lf 8121098337) (lf 747685501624123418) (lf 8121098337) (lf 8121098337)))) (node (node (node (lf 188423) (lf 3260741) (lf 846764697184600096) (lf 188423)) (node (lf 3959808043) (lf 1026916380069101614) (lf 3959808043) (lf 3959808043)) (node (lf 14564270279) (lf 1022424876948422668) (lf 14564270279) (lf 14564270279)) (node (lf 136904835899561) (lf 675618014800035854) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1187857) (lf 3473779) (lf 8117423179721670639676) (lf 1187857)) (node (lf 8781505959783715651726) (lf 125356808634426) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62127843434513) (lf 16845094938) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040911023) (lf 1044916484389945364) (lf 16040911023) (lf 16040911023))) (node (node (lf 14564139161) (lf 12482723845) (lf 14564139161) (lf 14564139161)) (node (lf 101717107859607) (lf 138553095848026) (lf 101717107859607) (lf 101717107859607)) (node (lf 1117015867454455960) (lf 124807723745348) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 8121032761) (lf 792716001010728982) (lf 8121032761) (lf 8121032761))) (node (node (lf 2885984291) (lf 1117018060839911524) (lf 2885984291) (lf 2885984291)) (node (lf 4228341815) (lf 9371972923417646891086) (lf 4228341815) (lf 4228341815)) (node (lf 6510338137) (lf 990868890009681932) (lf 6510338137) (lf 6510338137)) (node (lf 3326217) (lf 91265773649946) (lf 3326217) (lf 3326217)))) (node (node (node (lf 598057) (lf 3244369) (lf 8117540257918819696672) (lf 598057)) (node (lf 90673421238059478307651620) (lf 125356405981236) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13893198019) (lf 124804099866638) (lf 13893198019) (lf 13893198019)) (node (lf 811051) (lf 7010483402019495477262) (lf 811051) (lf 811051))) (node (node (lf 11879587985) (lf 3408255) (lf 990899676470018116) (lf 11879587985)) (node (lf 97318323159184) (lf 9371927876426256826426) (lf 97318323159184) (lf 97318323159184)) (node (lf 14698569923) (lf 1044959918857977888) (lf 14698569923) (lf 14698569923)) (node (lf 974947) (lf 738671708118220820) (lf 974947) (lf 974947))) (node (node (lf 4093911061) (lf 1106004) (lf 4093911061) (lf 4093911061)) (node (lf 11511308765289616048152) (lf 139653412798566) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 51133398294605) (lf 1044959922616074328) (lf 51133398294605) (lf 51133398294605)) (node (lf 2072827) (lf 738672808569372694) (lf 2072827) (lf 2072827))) (node (node (lf 125905692565667) (lf 117659287601196) (lf 125905692565667) (lf 125905692565667)) (node (lf 139650796044462) (lf 139646433362004) (lf 139650796044462) (lf 139650796044462)) (node (lf 827491) (lf 738667311011233804) (lf 827491) (lf 827491)) (node (lf 3440925) (lf 891816085010481178) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7379454317793767374980) (lf 3342681) (lf 8560172046994641551398) (lf 7379454317793767374980)) (node (lf 6936768500368374268044) (lf 9371909858729212428340) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121509793849541) (lf 1022435872601735188) (lf 121509793849541) (lf 121509793849541)) (node (lf 1663147) (lf 855761999895183374) (lf 1663147) (lf 1663147))) (node (node (lf 98966046916740) (lf 94566926155820) (lf 98966046916740) (lf 98966046916740)) (node (lf 33538930286613) (lf 139651667968076) (lf 33538930286613) (lf 33538930286613)) (node (lf 52232641372183) (lf 1022425978204897318) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007157) (lf 8560081965106489327636) (lf 2007157) (lf 2007157))) (node (node (lf 2214780943) (lf 917509) (lf 2214780943) (lf 2214780943)) (node (lf 94905178115550791936065562) (lf 9298140910026889052236) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123709890977997) (lf 8117206980551277395980) (lf 123709890977997) (lf 123709890977997)) (node (lf 8523735135) (lf 846759198686937110) (lf 8523735135) (lf 8523735135))) (node (node (lf 127005875298467) (lf 1144008871808729132) (lf 127005875298467) (lf 127005875298467)) (node (lf 97926681115943860034904068) (lf 9371972930014716657754) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 130307497435301) (lf 7969840193544191967244) (lf 130307497435301) (lf 130307497435301)) (node (lf 3522861) (lf 120952453726234) (lf 3522861) (lf 3522861)))))) (node (node (node (node (node (lf 286727) (lf 3522863) (lf 120952588042266) (lf 286727)) (node (lf 8486322024707362447494) (lf 100067235512366) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1026932878448541828) (lf 9372081016405773746266) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9003074083391570215076) (lf 855760901323079692) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 11476787339) (lf 3490139) (lf 7231970450385677025328) (lf 11476787339)) (node (lf 8707709976289488437388) (lf 9150611980239078457396) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306960629901) (lf 137998775828502) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584194637) (lf 8560172033800502018062) (lf 7584194637) (lf 7584194637))) (node (node (lf 118207768879251) (lf 1116987274514333740) (lf 118207768879251) (lf 118207768879251)) (node (lf 93091568025198314593222676) (lf 125358150811726) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311441748119) (lf 1022421580829409328) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389566565) (lf 8117396136133673811988) (lf 8389566565) (lf 8389566565))) (node (node (lf 6375858209) (lf 16644087928) (lf 6375858209) (lf 6375858209)) (node (lf 9224227824150620029098) (lf 9298185946023162839116) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123160135155916) (lf 6051198665889813790732) (lf 123160135155916) (lf 123160135155916)) (node (lf 17114808510) (lf 8560145016600784257046) (lf 17114808510) (lf 17114808510)))) (node (node (node (lf 1597603) (lf 3326265) (lf 792721501656055840) (lf 1597603)) (node (lf 15637749927) (lf 7896134300734210031662) (lf 15637749927) (lf 15637749927)) (node (lf 4899528773) (lf 9372063008604333998182) (lf 4899528773) (lf 4899528773)) (node (lf 66528037642343) (lf 7010429358823966933006) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5301985295) (lf 3309929) (lf 96763332132912) (lf 5301985295)) (node (lf 105015240155279) (lf 136351656640566) (lf 105015240155279) (lf 105015240155279)) (node (lf 113813078204559) (lf 124807186710554) (lf 113813078204559) (lf 113813078204559)) (node (lf 8523751535) (lf 675621314274443284) (lf 8523751535) (lf 8523751535))) (node (node (lf 5972959257) (lf 98964972666932) (lf 5972959257) (lf 5972959257)) (node (lf 1499191) (lf 123159664394326) (lf 1499191) (lf 1499191)) (node (lf 123709622509769) (lf 1022425979681292348) (lf 123709622509769) (lf 123709622509769)) (node (lf 8523800679) (lf 891794095449096212) (lf 8523800679) (lf 8523800679))) (node (node (lf 270361) (lf 136348368306260) (lf 270361) (lf 270361)) (node (lf 139100906021045) (lf 963883577471844430) (lf 139100906021045) (lf 139100906021045)) (node (lf 6376087639) (lf 7969669056758351577100) (lf 6376087639) (lf 6376087639)) (node (lf 3162371) (lf 882793492458504218) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1368199) (lf 3342663) (lf 8117423164328507850784) (lf 1368199)) (node (lf 11745452195) (lf 100067638165556) (lf 11745452195) (lf 11745452195)) (node (lf 1663051) (lf 124803965763596) (lf 1663051) (lf 1663051)) (node (lf 1117020816129196200) (lf 747675606019424270) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 2214731789) (lf 3187075) (lf 972880879913992252) (lf 2214731789)) (node (lf 62125695672337) (lf 139650460008506) (lf 62125695672337) (lf 62125695672337)) (node (lf 101553901350691461298454544) (lf 1022420480244023328) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129856913489) (lf 7010483405318030360596) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2214813717) (lf 1008908580038639674) (lf 2214813717) (lf 2214813717)) (node (lf 828762948696850582) (lf 136354475212896) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 104576584816600607743361050) (lf 1044942873944719428) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 136905641107641) (lf 990874387567820822) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12013854883) (lf 95669054717996) (lf 12013854883) (lf 12013854883)) (node (lf 4228309039) (lf 117655261069396) (lf 4228309039) (lf 4228309039)) (node (lf 6510288977) (lf 6936696424625011425292) (lf 6510288977) (lf 6510288977)) (node (lf 3293455) (lf 96762392346650) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1646727) (lf 3424597) (lf 6936768495413189017636) (lf 1646727)) (node (lf 97318390292621) (lf 139650057355316) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679437) (lf 1022405086275698708) (lf 1679437) (lf 1679437)) (node (lf 2056429) (lf 738668409583337486) (lf 2056429) (lf 2056429))) (node (node (lf 12013707411) (lf 3244417) (lf 120952588042320) (lf 12013707411)) (node (lf 12282405043) (lf 9372080998813587701818) (lf 12282405043) (lf 12282405043)) (node (lf 51133264076821) (lf 1022424878559035428) (lf 51133264076821) (lf 51133264076821)) (node (lf 679987) (lf 7010510426915794632724) (lf 679987) (lf 679987))) (node (node (lf 4093812749) (lf 15033171973) (lf 4093812749) (lf 4093812749)) (node (lf 136901614280873) (lf 139654620758136) (lf 136901614280873) (lf 136901614280873)) (node (lf 8389369947) (lf 5460875833932270125068) (lf 8389369947) (lf 8389369947)) (node (lf 8389369917) (lf 7010555464011580047382) (lf 8389369917) (lf 8389369917))) (node (node (lf 6641602578041397330052) (lf 136350985551916) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14161584323) (lf 981902374027870294) (lf 14161584323) (lf 14161584323)) (node (lf 1859747) (lf 7010555458514021908492) (lf 1859747) (lf 1859747)) (node (lf 3490079) (lf 1044938474622779418) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375413) (lf 6789140497428692369440) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 113261375242286) (lf 3288670247) (lf 3288670247)) (node (lf 98530627489893313900199942) (lf 1144037459111051360) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563847118798886) (lf 990868890010124300) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 3020038157) (lf 3514795) (lf 8117414165925346115632) (lf 3020038157)) (node (lf 34637904994319) (lf 1144013269855240244) (lf 34637904994319) (lf 34637904994319)) (node (lf 1062970472097464460) (lf 1022425977131155478) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7315693613) (lf 78071634460686) (lf 7315693613) (lf 7315693613))) (node (node (lf 7896026202252887867526) (lf 918829990421299246) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103916265447573) (lf 138552290541646) (lf 103916265447573) (lf 103916265447573)) (node (lf 972895731106496662) (lf 96763667791920) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 7852564533) (lf 7231970434992514236436) (lf 7852564533) (lf 7852564533))) (node (node (lf 4228079631) (lf 16912449543) (lf 4228079631) (lf 4228079631)) (node (lf 1126004372998078634) (lf 1117004865827897420) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332690034775) (lf 7010429357724455305228) (lf 53332690034775) (lf 53332690034775)) (node (lf 8523849825) (lf 972859988790345750) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 303109) (lf 3473723) (lf 828750297735561248) (lf 303109)) (node (lf 12416589993) (lf 1116988373153251374) (lf 12416589993) (lf 12416589993)) (node (lf 5436416069) (lf 1022398488668962828) (lf 5436416069) (lf 5436416069)) (node (lf 62129454227497) (lf 666610816484802574) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 113811198713999) (lf 3506539) (lf 846777890384609336) (lf 113811198713999)) (node (lf 105015105904783) (lf 9372080996614564446262) (lf 105015105904783) (lf 105015105904783)) (node (lf 130855776895118) (lf 124807723647002) (lf 130855776895118) (lf 130855776895118)) (node (lf 7449927759) (lf 846758097832853524) (lf 7449927759) (lf 7449927759))) (node (node (lf 12416393367) (lf 98964972896308) (lf 12416393367) (lf 12416393367)) (node (lf 93696104730989123407855654) (lf 138552827412566) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 136903762043033) (lf 138001326522428) (lf 136903762043033) (lf 136903762043033)) (node (lf 7986798647) (lf 1044916484390387732) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805772432) (lf 119854284357639) (lf 10805772432) (lf 10805772432)) (node (lf 1135011022429913260) (lf 8265123242996786741326) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 69825364418639) (lf 738667307118837772) (lf 69825364418639) (lf 69825364418639)) (node (lf 3547567) (lf 87967238717466) (lf 3547567) (lf 3547567)))) (node (node (node (lf 204807) (lf 3457357) (lf 8117450185926272122912) (lf 204807)) (node (lf 12550758539) (lf 9371783757939645825076) (lf 12550758539) (lf 12550758539)) (node (lf 5167996939) (lf 137998238957582) (lf 5167996939) (lf 5167996939)) (node (lf 893003) (lf 882783596853805070) (lf 893003) (lf 893003))) (node (node (lf 5436088337) (lf 3416479) (lf 972881979022901310) (lf 5436088337)) (node (lf 97318524526761) (lf 102262098264122) (lf 97318524526761) (lf 97318524526761)) (node (lf 6107603027) (lf 1022425977802244128) (lf 6107603027) (lf 6107603027)) (node (lf 7584161873) (lf 8117288049742616723476) (lf 7584161873) (lf 7584161873))) (node (node (lf 1812111373) (lf 13690830853) (lf 1812111373) (lf 1812111373)) (node (lf 31339772813353) (lf 15301738596) (lf 31339772813353) (lf 31339772813353)) (node (lf 1126020867820241098) (lf 1044959921408114758) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 136905573990584) (lf 6936696430122569564182) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 55528894275619) (lf 100067101294636) (lf 55528894275619) (lf 55528894275619)) (node (lf 105015911309487) (lf 1135026961187029076) (lf 105015911309487) (lf 105015911309487)) (node (lf 106389051217826615441096736) (lf 7969714092754625363980) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3326229) (lf 1044931877552914458) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1646725) (lf 3424599) (lf 828752496758816804) (lf 1646725)) (node (lf 97318390243469) (lf 9371873829932193398836) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132727140365) (lf 1022418280415428628) (lf 51132727140365) (lf 51132727140365)) (node (lf 2056431) (lf 7305703364793423233038) (lf 2056431) (lf 2056431))) (node (node (lf 945853788350218387) (lf 783720902088310828) (lf 1044953867785846872) (lf 945853788350218387)) (node (lf 12550856883) (lf 119860458373196) (lf 12550856883) (lf 12550856883)) (node (lf 102762974726248130400632852) (lf 124805576376356) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007219) (lf 7010555462912068419604) (lf 2007219) (lf 2007219))) (node (node (lf 10478164998020239933460) (lf 15301640197) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 9150418326558640242840) (lf 981896874993287244) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 68725987057741) (lf 6124958620587021942796) (lf 68725987057741) (lf 68725987057741)) (node (lf 1139548161054703836) (lf 7969786155846221561878) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 8412526040113757855876) (lf 94565516869676) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1613893) (lf 1035945569556414550) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280612) (lf 792710506539778060) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260709) (lf 990896377800671258) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1597573) (lf 3522869) (lf 747685505382268960) (lf 1597573)) (node (lf 3825541157) (lf 123156980039726) (lf 3825541157) (lf 3825541157)) (node (lf 118211393151171) (lf 9371981942711529554020) (lf 118211393151171) (lf 118211393151171)) (node (lf 1071984270166999238) (lf 972854491634925580) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 112711552868493) (lf 3457381) (lf 8560145030894435418160) (lf 112711552868493)) (node (lf 91277957943850287122169894) (lf 9371783759039157452854) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 52232238784583) (lf 137998776385558) (lf 52232238784583) (lf 52232238784583)) (node (lf 16980484325) (lf 675621309711040532) (lf 16980484325) (lf 16980484325))) (node (node (lf 1677910037) (lf 95666438012974) (lf 1677910037) (lf 1677910037)) (node (lf 103915996881045) (lf 15033172052) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287348821) (lf 1022424879901212728) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712114357) (lf 846758100114833428) (lf 16712114357) (lf 16712114357))) (node (node (lf 6375530511) (lf 112159112200268) (lf 6375530511) (lf 6375530511)) (node (lf 4094124077) (lf 9372081008709192351820) (lf 4094124077) (lf 4094124077)) (node (lf 53332690001999) (lf 666609716973174796) (lf 53332690001999) (lf 53332690001999)) (node (lf 8389599345) (lf 990874387702579222) (lf 8389599345) (lf 8389599345)))) (node (node (node (lf 1351813) (lf 3547567) (lf 7231970441589584003104) (lf 1351813)) (node (lf 1400875) (lf 9150566940944269787182) (lf 1400875) (lf 1400875)) (node (lf 7047094345) (lf 1022407284762116108) (lf 7047094345) (lf 7047094345)) (node (lf 136904835915977) (lf 6493929531958414721038) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7600842263877932630150) (lf 3359091) (lf 8117540271112959230008) (lf 7600842263877932630150)) (node (lf 7010555477762724118670) (lf 117660227125306) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62127843434573) (lf 124809334456346) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449731119) (lf 972858889278275604) (lf 7449731119) (lf 7449731119))) (node (node (lf 14563877013) (lf 12214902838) (lf 14563877013) (lf 14563877013)) (node (lf 101717107957911) (lf 126458467762266) (lf 101717107957911) (lf 101717107957911)) (node (lf 1008925627905540248) (lf 138001460740158) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8121147449) (lf 990873288190951444) (lf 8121147449) (lf 8121147449))) (node (node (lf 123156108083344) (lf 123154228707424) (lf 123156108083344) (lf 123156108083344)) (node (lf 138551150149804) (lf 9371927887421373104206) (lf 138551150149804) (lf 138551150149804)) (node (lf 1843297) (lf 855760899175301132) (lf 1843297) (lf 1843297)) (node (lf 3227913) (lf 90166262005786) (lf 3227913) (lf 3227913)))) (node (node (node (lf 598033) (lf 3490127) (lf 990879885126402080) (lf 598033)) (node (lf 26941055082509) (lf 117659824472116) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980291) (lf 1130507969604599822) (lf 13758980291) (lf 13758980291)) (node (lf 909387) (lf 6125039686479826386958) (lf 909387) (lf 909387))) (node (node (lf 11879456911) (lf 3539325) (lf 107758448410692) (lf 11879456911)) (node (lf 797232803100295312) (lf 8265123232001670463546) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14698602707) (lf 1130524463487221792) (lf 14698602707) (lf 14698602707)) (node (lf 958563) (lf 6789140490831622602772) (lf 958563) (lf 958563))) (node (node (lf 6241345549) (lf 13825515598) (lf 6241345549) (lf 6241345549)) (node (lf 11511025036863824265240) (lf 15435956326) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332555817037) (lf 127558583386192) (lf 53332555817037) (lf 53332555817037)) (node (lf 1040507) (lf 8117288050842128351254) (lf 1040507) (lf 1040507))) (node (node (lf 88255274378863047984037892) (lf 112161729380396) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 105015844192430) (lf 1117018059967332436) (lf 105015844192430) (lf 105015844192430)) (node (lf 15101296800) (lf 6493992581253686394892) (lf 15101296800) (lf 15101296800)) (node (lf 3293463) (lf 101161378447386) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1384601) (lf 3211609) (lf 6936768496512700645414) (lf 1384601)) (node (lf 103915460010125) (lf 1144013269855010868) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939109294114947084) (lf 1022425976996937748) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1859755) (lf 828740403070435342) (lf 1859755) (lf 1859755))) (node (node (lf 83418980840614172431630340) (lf 11543085063) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12550824083) (lf 13691125836) (lf 12550824083) (lf 12550824083)) (node (lf 52232775721031) (lf 1022420480646676518) (lf 52232775721031) (lf 52232775721031)) (node (lf 1859763) (lf 7969786154746709934100) (lf 1859763) (lf 1859763))) (node (node (lf 2214813711) (lf 15435874309) (lf 2214813711) (lf 2214813711)) (node (lf 94905178124558541550665770) (lf 8265123241897275113548) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6241820749) (lf 7305550241306580729868) (lf 6241820749) (lf 6241820749)) (node (lf 9335178535360133824700) (lf 828744801116946454) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88858040197222780681601030) (lf 9371954890327439704108) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926090784102505085681668) (lf 9298167939321234718810) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 134705812644037) (lf 7010609501709550452748) (lf 134705812644037) (lf 134705812644037)) (node (lf 3440941) (lf 107758448312346) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1335435) (lf 3211577) (lf 7305703374689027883040) (lf 1335435)) (node (lf 7046897705) (lf 136351119769646) (lf 7046897705) (lf 7046897705)) (node (lf 8486466154191170060422) (lf 9372063007504822370404) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908841) (lf 5903624714399380570126) (lf 1908841) (lf 1908841))) (node (node (lf 918828891447050372) (lf 3424615) (lf 8560172052492199690288) (lf 918828891447050372)) (node (lf 97318524510351) (lf 119858981978166) (lf 97318524510351) (lf 97318524510351)) (node (lf 100949364644900102929465414) (lf 124805710135322) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980484269) (lf 7010438369321756573716) (lf 16980484269) (lf 16980484269))) (node (node (lf 2214797333) (lf 12080021509) (lf 2214797333) (lf 2214797333)) (node (lf 9002857885867424759956) (lf 16643981396) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103971162662587912732344344) (lf 990893081346408504) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8523817079) (lf 855765299369590804) (lf 8523817079) (lf 8523817079))) (node (node (lf 10551960982613844508686) (lf 1117004866700378188) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 68723570810925) (lf 1135020364117213262) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510338127) (lf 6493929530858903093260) (lf 6510338127) (lf 6510338127)) (node (lf 14167666970339759226976) (lf 792721498568917018) (lf 14167666970339759226976) (lf 14167666970339759226976)))) (node (node (node (lf 319495) (lf 3342661) (lf 8560136014899087638560) (lf 319495)) (node (lf 11745468587) (lf 1116988373153480750) (lf 11745468587) (lf 11745468587)) (node (lf 15638012103) (lf 1022425976460066828) (lf 15638012103) (lf 15638012103)) (node (lf 1117020816129425608) (lf 8117243010447808053262) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1140973581) (lf 3506547) (lf 855787289602146364) (lf 1140973581)) (node (lf 8781505959783715618958) (lf 126456320278586) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62128917192781) (lf 127558583386138) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718415) (lf 6051252713483388846100) (lf 17114718415) (lf 17114718415))) (node (node (lf 483355) (lf 12483338298) (lf 483355) (lf 483355)) (node (lf 105015642841239) (lf 139652607492186) (lf 105015642841239) (lf 105015642841239)) (node (lf 1794139) (lf 1022435875822960708) (lf 1794139) (lf 1794139)) (node (lf 8120901689) (lf 846759197344481302) (lf 8120901689) (lf 8120901689))) (node (node (lf 11208532131) (lf 126452763590758) (lf 11208532131) (lf 11208532131)) (node (lf 69823216705591) (lf 1117005965339525198) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510338129) (lf 76972122390540) (lf 6510338129) (lf 6510338129)) (node (lf 3195149) (lf 828759092217905178) (lf 3195149) (lf 3195149)))) (node (node (node (lf 79791760605869320014184452) (lf 3260753) (lf 972865486751203360) (lf 79791760605869320014184452)) (node (lf 90673421238059478307651596) (lf 126455917625396) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698537163) (lf 1022438071222370318) (lf 14698537163) (lf 14698537163)) (node (lf 614443) (lf 720654011073822734) (lf 614443) (lf 614443))) (node (node (lf 792721505079378060) (lf 3441023) (lf 8560280149878373056580) (lf 792721505079378060)) (node (lf 1466419) (lf 9150611983537613340730) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 1022408385884373028) (lf 14698569875) (lf 14698569875)) (node (lf 974931) (lf 7969732111551181389844) (lf 974931) (lf 974931))) (node (node (lf 6241394709) (lf 14362001413) (lf 6241394709) (lf 6241394709)) (node (lf 101717107974297) (lf 16643981424) (lf 101717107974297) (lf 101717107974297)) (node (lf 68725718605909) (lf 124809334472796) (lf 68725718605909) (lf 68725718605909)) (node (lf 2089211) (lf 6494001593950499291158) (lf 2089211) (lf 2089211))) (node (node (lf 125906229436579) (lf 119858310889516) (lf 125906229436579) (lf 125906229436579)) (node (lf 139650796011694) (lf 1135043453861691476) (lf 139650796011694) (lf 139650796011694)) (node (lf 843875) (lf 7010510422517748121612) (lf 843875) (lf 843875)) (node (lf 3490077) (lf 103359462211610) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1006739467) (lf 3359067) (lf 891803991053746214) (lf 1006739467)) (node (lf 8707709976289488486564) (lf 981883682330198068) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 112713566560397) (lf 1022438071625023508) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224444023323630321834) (lf 855762000834707470) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 98966248267908) (lf 981879285692973100) (lf 98966248267908) (lf 98966248267908)) (node (lf 31339638464533) (lf 13825114190) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151174) (lf 1044959919260631078) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8389599349) (lf 6936804515414115024916) (lf 8389599349) (lf 8389599349))) (node (node (lf 4228128791) (lf 1089648) (lf 4228128791) (lf 4228128791)) (node (lf 94905178124557991190806554) (lf 9371927886321861476428) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 139103322218715) (lf 639588119208902668) (lf 139103322218715) (lf 139103322218715)) (node (lf 8523604031) (lf 7969840199041750106134) (lf 8523604031) (lf 8523604031))) (node (node (lf 127005875364007) (lf 9372062976718496792620) (lf 127005875364007) (lf 127005875364007)) (node (lf 125907840311491) (lf 9150621008329054142554) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074085041039229124) (lf 8117414146134136815628) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3408175) (lf 6308888602) (lf 3408175) (lf 3408175)))))))
set_option maxRecDepth 524288 in
private def p31232 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x447a90bcf9f1d82053c6e15107847a441a90ac4d30b4a150a42ac8b510a9484e7d38dc7029e3e8a7d3c14702b636d26e5c035006600e47648dcb029e3e9a282c5050df5483638b920ca4231d6c11e83bb06ed225e44b88b510251fde44a88c50fed483e401882ea26744cc374520d806a00dc173920c90031ac439781f510020a6a906c3610641482e14f82a7071d4826034806d05a5481e3398280a40b0bbc1a15203916a225a900c3c507962a523dbc8c30f6e017a8f4c4c723d2017a8f6c05f23da07528ffc895118a23428fec2a1040547c68f991f10e9d21d643a87d1918e1f428fdc53300f947c609c91f09173233c45c86e8a3f347e44e98395139147e61cc839f14951f2e46487ca97db0fd45784b71886214922acc55916e12dde5e5857516ed2dc62b1855f16e12f965f2858f0b22164c5d64be597ca2ee42d18bec97cb16942d48ba497472ebc2d78be497032fac2cb8bb68b3316642ce8ba28ad32d2c59985a5164d155e2b48557170215745e845578aaa155c5ba456997ee2df42b48bcea3ef04c408551f58e4e1cbc557481b918a206a8f2c70f1177231445d86e8a32346448f28be8a32316942d78bb48c1b1cb427f91910c19216e42d87bf91921efa8f9c13b23e3037403e51ef90ca13ba0ebc05f03ae47b63f587b4a3d714943dcc05f0f7221ea8f4d1e90f6d21e6264887923d3230c42e47ed91861fb28f3c13d00f9221e39485a509a6150c443888f106223841bd86590f0147962d48baaa3c70dec8ed8548a3c3135c1f5841aa3bf0bdc17a919aa3bb1d641728145221e150c8edc833106e22223c2c75f0d721e12198c731066121be462886e90af223c42b513d8eb6050c2b2913ca3b320dc41951d7903a228645a88a0a31719848c5882ea3131d6c1df9188a3ab1d6c17283bd06ed474e89488caa3a301ec16e51c78ec6471a8e7c1ff0575473606b80b4a39719d437a854e8663040c19851c9881a18328e3c3870dde1dc2892c5710d2a024489251c5829a057c75851c381220fd423c51c188aa12228dfc44300f946f617a82f7233946ee3dc805e9043230c41048ab9156233c4294825911620928dcc4d30a01233630986448f631ec43fa48ad915a19823d4c7a9119946de124867ea36b466c33f51b1a36221ba8d9c76307a61b043c4487f91b621fa29cc07500f206c229ac0a71d250b6629a80790a710b5616c807305a946c646288dea35f118422e8028a35b106425546118bbe18428d5c5e30d76106430e51a987aa1e128d3c22704421802454c7b1115219828d2c661052e22ac46787fea3471da48d0c6611196236c45450f5910e43d489b47ad8f5a221a8cfc8cf1101467623284630051466e22d84570051449e8938880a3330ea434f827ea32f188430751958bca179c014519391a6213e45a884ea22b160c88a489f8d1212dc224809108ed201e267855d0a811ebe3d788069003183c40088c5113d0db61b68660a323228445a8870a31f036c16d518d8cc222148c5c8b5115946261728376a30f12ec14e865f0945461611e82e506fd460e43f88db109142ae36a86cf2155460643f88db1195200e45a8802a2ff02ec05c801d00e204328bec2010d7a0812411c35b00be208c3dcc8b30f7145ee17986fb01da0d128bcc037044206fc0f5432586760da218dc31b0dde0c9204cc03304e202628bbc4d70a95039e07480e70df545d61748386a2e70b9c1a25171806a1c5c07f516f8df2142a30ac5e30c2a19fa8b6c71d063d45ae0df81e8a2d30c7c18d87170e3a08b4322516780920fa422a841aa2cb088c110827ea2c71aec22a867ea2b308fc8ac516187ae1b041ed515f84360d5a8aec23f0d42116433f515b827206ba8acc6bd0575455e024843f00f945561b7863503d5416e36886d520b5454e13882dca2a3178c3af86faa29f09dc8a4514d86e20da438b8322a29703640d75149806602623f5c8c90fd545161109144a28f04e40db5145808e06fc1024841918e2102415c82b119e1f928a1c755228215141bc887f0db61ec44658768a2831d5441488310f621eb446588870a86151436c864f0ed144fe1e080a7033d44863ad844d028644843d8882910fe44f61be86e70a8d44863ed8849224205c289dc1d3073a1eaa89cc75d0d2e1c643b851378eae1cac1e58780a26b44d43b488cb0f6220a445b83770cba1ba289ac64d0ca21ba41bb913391762314416513181ca03f2897c757078a444c88687808f5715dc1fa870d012217742f888950f561fdc42691090cbe11e2896c0710a6d22be42886610f5a22ba895c6c3096544a646d8828a24f1ea446e5125896a448e2248476a1e343c42a851098d2a4422882c5dd0e1e1a3c88251218b9a11da88fc2e90645447643f84cf07ea1ec443284eca23717842ff51198ec211642a751178eba1a7422c87770dda153a88ac69d0ee9444e3ab83c5027e0e5c11d837aa22311043a5510f828a0dfa881c7612205443646e910b919e20aa884c09104c1441e1718376a20b074c2f8510388be440626b8550a1ff198446e836d919e22aa1b5c36d00ee0daa87ec2e506f943ee3ac84cf0abe150287cc3e308761c5420250f78eb205141bd48d991b6236287ac7ad11c143ce2b484eca1e3137426f8028836b178c35e81ff0c3906ce0d9807103691906038807705b918fe31f807b0c81) (ReplayFast.packedGroup 6 0xb2a8fec62321df1a348fe50bb8e7e1cec85d50b9a1de42e2936c55d24da201a954c5830bad4a9e0f2831ca54b23748cf8806a30346043b452a38d261da2879c3f50a2e133438690f2a5431c5c18f529f820a1f443d9529d8e32446a94dc69d0edd4a66334876ea52f115425552958d821e0a949c6c10f114a462f6928f89da4a364358898a517161c3b752898d3a16043b75285847a4a12943c45f0afe153a942c39b0ed2474c1bd527b88a249ec87d52838d3a1dc2877c73d21dd4a062268540a4ff15f42a7527d8ce21e0a93dc88510aa128a8d1c755047a0e6c8d152798e261d3293bc2310c8549d6267927188a21502936c4ed24a3219c44152498f76203416652158a22142c26d810aa417135c2a751fd87ea17b28f1c68b0ed1477611e837ea3931afc3c151ad81ae02e28d4c239112912b633884aca30b0f8c20f436d86da22728bfc1251045201e2268806a2ab1aec8d651218aca44828a9c04124e944f60209270a26b1d6c8f1510f84564552883c755226943f6021926ca1e31784928460d8bbe18327d3c44d227923b61de91dc910f1d6c44348eb8ec243c22ffc5e10bfd20062ef880091b71cb48e447ab8d2a1eaa467c75b221d23263af91a8918f057c92448c58ec6482a461c15d1f4d23063ad9106917f011c8fe48b58eae4852192c12f064922ce022917e915b0eec8c248078eb2201a07fc03301fd226e06d915286f71d6c1bd45ed8bba17b20eac02f03a90fe601883f887ef00c41fb43fb80620fea049c02b0125041601e810481ef00b407b40a9807602a20fbc03f03ed0ff601883fc83b300bc0ec48938eb643f2208c0410821104e0208412881f0104207460f8bbe183a425c8cf1095223e46788928f7b236c3de485f91b6226a40cc8db10311f8e46d87e2907b22cc41e47ef91661fba422c8b310bd20de45988448fe7230c3f94817906e205a3fec8370ff91fa641b87e88fc320dc3f04873911e21ca435c88f10d5214644788508fcf223c3f347df911e1f7a44ac8b511592046462881090cf2314433483f918a225241ac835107d21f641a887c90c720d443148a7906a23b2423c835108d222e44588a6901b222c40647f191161fc245ec88b11d520ee464883a801f231c00746e991821ba245bc8bf0dd122c645e86e88f7b22dc37446619162198202fc7bd00bd1eee3dd805e8f6b1ed402f47b38f66017a419c833106e238c3c051978d4a177c8cb48818b5a0f140a283790dce1d5c1bd865f0dc219643c088dd119e22042a443778eb60dda1bfc75b06fd0de63ad837886fb1d6c1be47698eaa1da23c0c7570f0115163ac85448a931d642a445418eb215022a1c7590a85151e3ac85468bdf17742f745f18bba17c289dc6952275496e024925aa4af010c92b51f7808a47da8e6c0432399478602491e0a2fb011c8be409981b602628d3c5e1234d46661219198a22b1d7488a51018ec244028bbc76122ed45d63b19174a2d708848b54201808e0802101c0470405081602382048413011c104441f8092107a211c04908451076024841c8837012420d4421809210823c3c75f0f0d1e0e3af87828f131d7c3c44207808e081a0f4c03703d115363b0854c8a971d842a5438f8ec60e3a2a8c7610aa1153e3b0854ea22f160488b47738eba1dca04fc033013d026e019809a8393179c0e443ed8bca0fb207ec03501f903e601a80f8816f010c05b40bb808602ea30ec5e30c3944c601a9130821b0114086410f808a043a089c0450225044602281108173010c05c40b3808602ca05ac04301690276019809c814300cc05040fb806a03ea085c0450215472e01a80fe8c03178430046058bc2181230dc5e30c3518662f186188c2f178c30b41e7806e079a0f7c03703dd07ae01b81ea83db00dc0f644038072100a200c0390801101e01c8406880b00e42024409807210221c3c763070d0e263b1838887171d8c1c5438d8ec60e32301c5e10c05181e2f086068eef1d743bb47758eba1dd23b8c75d0ee11dbe3ae876ea1f31d848e548ab807243e23d3c8ab0cc1003e3d3800ea4eb0344938527381a2208a938c42923d149be50e81f516ad49b6059808724d7022433f50818da21b54840526996c2288416289e8a4cf107c2f283eb0df549966ce8e99029e3cea931c677049e0934930c6fb24bf136426d8028a4bb41dc841832d1ec9496e1f4841ca4b31bac3a55257811202d292ac7150bc218043a6822b2485494e2da85b31755097634781d304b9492e92580490a2149462f3867703d60a02927c449096a128a91dc365247517fe38a91110bfd4936376874ea497144428683eb0839489e7028f1d02b6411a8fdc13b03712df629891fa96eb489c5ba856116f949260a3815b1b79491e098812f0e9d491637792438e961d3409e8368a48314cc2ec523f88aa12ba91ec52f0a2148ee1b1807ca4732d6c2068b2ea46f48dc0af81631b2d48de79b815b1c3148d66e48ec702d2411a919c5310bb141068208e5d0932410a918c045008e0d2a917ce451ada053c70f522d8aee0fd4704522b9caa38bc0a78d7ea4533eb47ab81891cc1489e2bb8565179d38267908ff5029e3822912c1a91691488e2ef86b10e5e07d430748298242208a3d8c7b11051488637685070e9d1fe645a87f8a43f114487d521d829e326290dc40d1a99486601a80370e2e)) (q (ReplayFast.packedGroup 6 0x4bd420083e30a1551869018884a8bf17b4239945d90a22262888c40908864442a2dc22d03dd51662218408a8af0b843de5455869a14543a754538ebe514617386faa89f06fc100544d8c5617b2a25c6210bd951261b09172a6731a6c99c5447a88604c408691f70a0e0cfca2054458bca10942f08d4d080a109c6a1544381d603b4a20c7430df5041e011801d020e4f6aa16c0e7285950fe20f841b22ce4ee2087c10f287b03b407586faa8770204069914901364fd4059862988aa1b0c31454398d7a0ae2a1bc4e901c603daa1ac6630ce21232a19c61d0c85124e2498669091550c624384810cfd50be17a824d071950b609980f8a85707441fd54298e3a181aa13c8470fb112c627483e107ed12b625684b0a84b010401e8f8ca75701dc9d5542385b608bc1188752a84308bc16d541f887e1082a0ec6bf247d506e3318671091d18a6350936683af00bc314862103ad50663a48646a82f01ec16d541585ce0d0aa09c6bd03fe1862a08c69f0e361ddaa07c217005e00f408d91baa81b08cc22287490c91502e09180e309f60412a04c1c303d50c66116802301ce0c64a03c5f903d5501627a8536a80717ec202540187c6461431a8404a7ff1e2c3c98b48a7fb0f8c20053fb8f322da29fcc07f01514fde2fb8404a7eb020406980b4a7e71bdc1a353f188be15429f7c22903d546fe01c91be801746ec02f87d5108e0414005840ea7db135c28653eb89c21bea53ac70d0e1e1c0453a53e9a26623029f3c0c3018240829f2c135061e0dca9f1c0cf018a396284dc435085e426a9f0c02d006200bc76d53df886a355a9eec88b10c11fc63f887baa7b7497c28652e38e164b8a8c2c43b23094f660dd81d484df09bc0f453d787260e744e953d5854e4f4e06b82d2a7a30f0411e913f10560dea9e7c78f16c14f2612193c927394f1607e824327894e363b1938ca79b04dc8e553cb97ba2e4c5478c1b227627f29e4c6ef07194f1e9c28b60a7530bbc9d453c585ee0e329e1c51701ea133427753c181b202829dfc12d02214ef606a80b8a7771aec0fe861ca7731aec33f53b781a602829dac3cd0d6a1e029d9c1891cb94ec638d83a705d21dc4335838ca75f03d4181533385c24cca9d6c2ef068929ee5e380f514f54cfe384933ea5470e8c38492a2a7330bbc1e8939927354d6e346935aa75701c416d53a9879e4e9e124838ea74b113423c53a381ea13ca43ac8750a414e8643f87daa73f1c4c3a5539d8d3e0ea43b8485b8196132442d8092a5430d84950539b87a21e229ccc673071d4e5e11e90f6a72b0e9c5305393878a2b029c8c69f0ee14e3e3c98b5ea71b0bbc37d538b8b8e11ca975c51525d54e2607a8a60a6df1c5c9b7538783960fbc30353858f1e2d129c1c07101f14e0635d84190c2d4dfe2228648a6fb074c38785eea6f70b8445d53798cbe0dfa9bbc39511814a8617392a0a6eb1c6c3b848c98d8223229b9c7130e9d4dc639088ba919f0f0411e88cea6df0d843a7536d8ca21da29b5c23f05794da638e86faa6cf08fc33f5365828a0df29b1c53f0b114d8620684a4a6bf05049aec4cf0a854d6e1fa85f0a6b30794191535788a21adc2525355814e2c2a9a9c79916bd43d617283bd21e94a9e38e92a6a6a3498c1c6534f88aa45529a6c7150c354d2e32d8540a66b1c2c3499334a693020401453478d5a4ccc46f9136a68b050c44352d38e164b4a9a1c39b228222029a0c6b3226d4bde38a92f6a67f1a443b4533d8a32140299dc12b021543d644487ad23b223844678659226d23b60a288ed0a86196487a533983ca180299bc72b11061eb445d88e10ca644da8ebd1d7065d4cd61cf8768a667177c39788baa6630ef457151a98d6e46a2997c4830cfd475611d839923a94cb605386b705314cae3de88caa65301ec03b853ca49f029c35b924ea5b74b6c28053278cfa0a0a992c1030e6246e2991c451014e1adc251532182620442570c0d909192a369908a8d07262b82990c3a10736293298fc8170dd14c761128206a63704ec29e8075036d4c6609c8370a62f04fc1bc531585d20c7a989c12d021513fe26684fea623079434d8606a61f01c429e530d84760dea985c6c30cfd4c2626684eca60f090c1c3530585d21bea981c38d04920f7a980c08701754bfe1219174a5fb020c8a452fb827201f293fc45924fd4be62b2854482e31f7c0b852f78c6a1d2a97ac3e708014bce35c8782a5e31c4445d51b1a3621402977c3f50d1a2214976d2030bd94bae30f874a8c3718d430d52e98f5a150a96fc0f502dd186e30b861b0cc61af48d392df04014b9e35e8616a5cb070c0f352e381ea0e8427992e18ed221ac46a52df837e180296ec84f10d14a1609f9284a5b721cc45b52d98b064a6a96bc5310c6e1d2a96ad1db11010fe641d83f8a5a70e843b452d187ee20d402f44ff8a3213fa967c6970e321dba966c43d087e1d2a2ffc63b0bfd4b2e3ab83c505c61e0445c88dca5931eb445b529d8d2e4a72936c3f524d94b1e3899279258b11143a752c3874e0f5a8d1c44923454b0695e874aa57f04bc0855215a42a009420e52bd8466190a95dc2330c8d4ae61178368a56f1144269889d1146467c42b88730a9212940c48502a1f7467c87d52b590de220a959c80d0f754ac61248386a55f0f144198880a55b0b8c1bc52ab81ce03ea165c7bb101a) (ReplayFast.packedGroup 6 0x178c2f38d35295606e403c8077026607ac32290f114b530260e881ab0bc2178c6058b42889753040e881ab0e660eac2f085e30d3e112ca678cdd299630243158c0ca997530434f83ab089606ac39994cf19ba0744a6554cf8bc2178c119864500f20dcaa65c5e11815531e2f085e7297d302e311862718155316894880ea98353040e881ab0bc2178c5a08b430c46530c624827124362d12a61c149197d53060d587330bc2178c31f54bd803a026aa5acca5193a0bfc63254a1907a1f52959c0cd249148c6020803d191d42062ad8b14844b08940ebc73b0e7a346a0e8c1ab0e660eac2f085e30d3e07442258d35295647ec0dc807900ee19140eb82259a421cfc6ae41d78bc6075c3ce8b5683af17843118627169d07460d587330bc2178c31f81d119ba1e740eb41d18e66178c2f0863f298207442f085e303af2d5c3118b4e83a317842f186270c562d320d5c3ab0d3e074495994c5294206ac0eb84450359075e1d5869f256648c4a6294a103a20ea42f094bb03ae00cc01a8971299616044a8895b07ea0892679c37d1247197c2a341d787561bac959869f03a25314a5081ab03ae1d3c9e6923b124633cc52a9081296d4a46a5b8cc319a21b54530523b8bc2179c11681eaa10317842f18643045a52f417f85cd1a31248e1d586eb25661a7c0e894c5294206ac0eb874f279a248c679d23b18cd248e959869f07560744a6294a1035652bc49149758d1a0fd4948492381ea248c03e823114c206a466186d519a10896a618ccc83af1d240d6d4a9296906ae34f83ab25665314a5081d10bc2178c37582510e9a25d403d820b044a08bc11594bb298e52f4a6194c10bd625cc5a78b4d035606b40eb81bb210233ca4bac3ab0dd64acc3a593cd0d3e5314a50897503a1533607a83f518e9532e49f896502863264632815b186553260a18cbe92eb1bac92185e10bce07ac3a589750882531ca5e94c3298217ac52e8b1901ea48ee2e68c7892eb1bac3a685e12976531ca5e94c3298217ac4ba89712475531e2f08cc119a2531c66654c5875617842f185e70d3e01d40398069295607aca5d94c5198233446668643298f33742f586cf169d53160e885c10b9a3552a61c5cd1a7953062e68d56a97b173467554bb8bc2179420254b599a2171c669488b91161eeaa50cd35294152a62e585cd1aa14ace0e894a516ce06cc0d485a119b148c6375869f0edd43c66788c8305fe348269ac06900d606e24b5c1352395259e46e910b06f112ce2f085e300ce019432141d1968e0744a54444b889604e403481b883a343c413884b3296a1a7c1d5866d0cee17842f181d124f24b1c3218227057253020e8ca5b04e209dc4b482510896178c5a185e1168225ac4b38b450c4217842f1921b0e924af421281d1078a341a0e8c6d519a233ac69a8d51019a0f0c0e8812725660b2290dcd570daa3442878c9690d3e0eac2f085e321e201d403c92c7136a52845a08b43168a188490d8cdd1892472c0ad8c82a4371d242f18b430cda19d437a850b09562c9c4d0921b160943c625994b507561a7c91890f112da52ea878c9690bc2178c03990f124ee2d045a18b45142e18841e18d38a97748c4a5a84b312d219dc37b85e30bce1a7ca5e8ba52982080ca5d54c1a4f212cca5a86f7044e52ee1a194ba974b04f403e822f174952f64b485e30bce1bac92c874f046648ec10194bb8bc62d0c50b8aa1078607d467c54a18dd6112c966d1fb0e9d48c625983ab0dee17842f186eb0d3e52841679277248648c44b492cca94319b433b85e1050245e415c52cd8bc2178c168923b24ee49e25d2c22b050126a6101834689670ee4a5a83ab072219b433a84b3297601d403c807b258e06e4192834d135226d425589a1297926d637592cc93531bd4296850c934316cc2da8ba4896719b433a86f50bc601140218049136a144c25989a929422682a5dc69f0ef20ea41d585e10bc60f741ed94c124f252ec32154c18bc2179c19c836303d65304168896924755306336867705020aec01980d3247552fe11581eaa97b17842f18cd91682296c5a1870f05c61c9c356878111be2374408910b0606051c1bc4ba38ef22f945d154bba4f20eac03b823114b62d148e594b918d61b5463c54b981ea2c5aa5bccc519820bfc63354b587522aeaa59cd4d1ab613ec64a444ba956451a1f8c68d07e2112c23c51538932454aa58c23306d152be2f085e3295b01e403b8642a95701cc06e80d921e152a6a528b4aa94f1bac3b754a58cda1e0aa51c88923b20de2a50c5af2435527e35f8788a6731c7499c48cd887e233243ac36906e60c9c399887502091ee63dc851ea93b10ac1f084e90826148441b887aa9371a6c88d48cd844e2332a4cc3e30809525e22f84aea92b089410254938c261d2aa48c1bf03cd523e06d9148a91b181c116911aa9171a84142544d8e025132a44c0db0919521e22c857d0a9946f637c91bc849f19f4126824f11d5521606e91faa9070fd4a2f5481845607baa3fc713273951f61d3937491b7177c46d547b825a0432a3cc2e10e621ef2a3bd333110551b620c938128da144c30e91f7044e008c10054758e264a22a39c1031eb151c642f88caa37b46f42a8546f89ae142aa36c4190a1551ae34d8282a2c7178c8b1546985da039c191438785de0e1aa33c73b09d9519645487f4a8c7))) (q (q (ReplayFast.packedGroup 6 0x18d43a4863b211a107c274908909f621d2258c20b1a063414a8684b121060cf483b8213041a424ca839066896312c46818d050422085c10f907720ce542c849550d84165444841812f2a1a0da2a8ac4672a27036404d5511843e424c1058023042241dc10286132112009410b90671a063414a1e94d92806421c1f082f90c120394776805d00b20384a88908d09d203dc3e48841082613dc8485511842e419c10f90931a063414105821120ee50f4a6c87170bf24dfaa85d4d9287912c6072950d01d60c7c38e950b21261c5c17c84b11dd9543e0a3901a8963082c2588648aa1b542c849820b1a063414a86833d20ee541c1069066aa1b04bca85909301ca03ac1058d031a0a541c8a65501aa0239aaa85c0ed1a06341410c821f20ce0c2c8415509816a39aa258c05d00b2038400e8075087e111422190892116423484384e901ee1f3441e84b108ce11b404d8de4aa0f03b4011943d0616501a9b4c2e726d154161f1843b0801540e2208536aa030ac484254ffa87a0432a7ec33f0df553ee6818d0502fa53e6a1d8e6aa9ef0204069809a86670ccc37d54f584660dcaa79c013003601f200cc011003201f2a75d4eb01f153c607380f886170c4c18586faa9df01c4039833306120da2a76c0fb29d745c407352d180820f8496854e98c8208fc9d554e7861607aaa72c2330c89538e18a86faa9c31aec30c54df8106021433f54038886500aa48c221292150461f0860b08212dde03f846d01252dbe06991488adf00cc06c807c8ab30eaca0845578ab2155c5bb856b0ade2dba2acc5590aad2dd65ba94dd8af2159c2bd8b6e8557129c254867e853f0a7c155867e84c7095c049425b84b6194413154db887e184c92d54d98bf245e2896c0752259535e10194d5803e02ca001c8372376000c20754d38546080c00f80b6a9a300c421891baa99f0c544b548c39186360c0a58d8c83571a7c37581ab0ee130ee61d8161029630caa66c5ef111f223c44e5165a2ca22fc1a28204a9972d043108b42a9930d84a63544595760efc5504c6f8fe2338c68a830118dd31760608c5c969b189c5a64b8d8c422e32667cccf1a8a10bc6ab53d986024f629f0c33d040947b60698081016530ee653814918750a1601b80330509353e2f085e727dd33be09b853c99d303440618c5c99cb04ac07280f88fe31fc463882fb18d11fc617e82ff19c907663f881d8999f10dc2198d3c837706ec8f64cc5998a05740a58c64998b31c40a38ca69907031c0678c4098fb12142034c5b805a00c463a4a7b81ae0a9c16d41d183a230ec0ad8c7083a305740e8488b86724daa188c311298d075e04080b683a3058461741ab83ae074409e8c7d0756531c0d5866d0cea19dc2f085e30bca1bac34f876f25b215fc9e684070f06222ca6790f129560dcc032806d174a026c04084af083a320c5b58bbb14f63364605c14719752eee6668147195d2dae6628cd094f717846a78a7b16d6125c24d8c5a94f72fec2d68c1a9117531c2f085e5080e4f8433686750bc614c42948749083e12ac641888b198233746668cd919a25324667488b823e17942f185290a62107c3a485e1080e531c2db888b1a8a339c6a18d3d1a76086406786cf1815222e33686750bca178c2948531083e12ac3a494c70bc2222c6788cef19d633a4367849716d62eea445c66d0cea17942f185290a62107c25587490e66222c53d8d4f1aae1b44685827102b631026a7c6cf2436353c1388497189211b45744a7b9aca1b3c6aa488b823e19b433a84ab14f6532c6b294451a9a355410c85eb0c660104067888aa9971784a6585eb1aae2dac24b8d4e96d72dac1fa8b9ca9972fec2d18bba990719b433a84ab0bc2320c6348c75190231e463b94c98bd6125c3678bba83a331f40e854ab80e601c41b950f180f201ec1b94ced9abe053465d4c7d8d3e0eaca55915b03ad112e27b8b9883af06ac375869f0896075c2e8876e83af075c22581ab07561bac96c9291299217842f284071a7e31f4375874f1a6a43c417f8225247633b2a64d2910dd61d3c39f90f0a98304b40d754ab80d252aa948c133239534661bc8cb182de1f7c418444b8896075e0d583ab0dd64b646588d210e9a17842f284071a2e178c69a8d1901ea31bc9e681d716be2d448a9c62116b134662f085e3163e2c643118b1a99631bac96c85e10bca101c68b85e30c7e52bc96391cb24ee31bc69a8d011a3203d436a8b1c889732c422581ab075217842f286eb0d3e1cf43b792d90e9a15fc2038b5115862cec57c8b1f02860fd465750f18bc217942038b5114c62be4a668b1e9963112c0d583a9075617842f286eb0d3e33743b792d90afe101c6a28cb1190634d4878827702b6312269aca5514ba0fd45284cb18dd61d349e682251586532459d444b88960eac0d585e10bc61bac34f92d9297618fc91d86eb0e9e4f349f085e50bc614a420f85b70cee17843219277252201cc1058281024a026c0408d35196233160a38cb2996304940a38ca3189a3314658513d8daa338269acc7918d631dc6258cc58daa454a605c497227930260ad8c36889711140e8c5d903570eac2f085e30d3e06ac39981d12982112c6048c0b198a337469a8645088a1cfc6694d35875601dc8e594c10d3e0eac0d581d1089630246058cdd247652dc52d4c0d88521ed2605c7330bc2) (ReplayFast.packedGroup 6 0x1760eb805d1dda008c6818d05088a03a48438357063207ac1768313063e1c5c3244357864e040400d8013004602f403e813d0276420c92e901b06560804060950086330f841938117007a0404016805900461ecc420831906ae081430b925c86af11143048635082613d429d4319864e040409e908324ba0cac1028201210a182415884111cd6126484541d7884e03a4843405d9dda045c016805d211a03a484381d709fa42420ebc51f069e420c1f08445007a0164070801b0026008c08283190fae1f543048825106e46ec20780bd092a01f409d901b018e03046f28e6b03ae2a741ab835b11920be459881eb0f1644e491c451f888a00f402c80e10036004c27a81050faa46ec05e807d027612c680d80cf21150d3e222803d00b2038409e94f32a2202f427a929e86330414a13841286270bb400e801b0026008ca88831324c103a6012940280bb008c012952328161f4c3e5811703e650dc2f482f903d50166011820b00ba12c47b280e92106085c10f90672126016421f844508864224846908706323bb428f82f9069e07ac2f481f2863303a4841821f2126085c8338d031a0a0c621aac497212101660749083043e424c10b90671a06341418c8058862b3794236908a80b303a4841821f2126085c833821120ee082c0118315280e0164102820301d2420c108907709623d946818d0522f63f0415892ba83e713a41f0940b29420fea02cc02501d2420c10b9067043e424ca0190871dda084483b84b11eca01643048613211207cc846851f09f60d54a4e41f381d2420c10b9067043e424c011820b062a07ac31a8eed03e614ec09d88cc83e703a4841821f2126085c8338023041607ac2fa940703ce084483b84b11eca007400d80131a06341492f81f305063f040ba901b0a4b04ec2b7431581d2420c10f909304160bb418f87170e3a19220f9c023047e080417986fa81d30c542588f6504160094292908903e60be417685bb01d23bb42fb83232806421c28f908d027a185e3a483708bef03a477685bb03e60be4292908909623d94012871d2a4a421c28f940d211903a60f982ed1a06341407494e28a3f13ec02e8059286e13a43e487cd0f9e210441e887d2a32147a2ddc525062a008c2dd447f803a45220f9c525062a082c01180251a0634142fb81f321260864109906720ee079c0f5949b040a08048be869b0c3608fc1b782830cfe01e423f840083e717dc2929089062a12c47b2805d0416008c0128d031a0a210c84684fb0c2e17a4887820520ee08348339403210e0f840738eed09d20fec41c88410fa2104c0f9940aa21f0c5430d836a8c2f12c47b2820b004600946818d0503d6419c1069077040a18240738eed0c2e549a421c13d0e920dba30bc3e100ba13ec20988430f9620eca1545f78a4a0c5401185bb0e8a0daa2ddc20b2126084c83b820522fa185a292c20b004617dc88790930432419c29287150e2e07aa292c20b062a008c8879093042641dc100821920ce4fdc6818d0501ce14940f381eb29361a6c11f843b2a0a0a0c04b94f28a4b3bb42fb820b062a008c8879093042641dc100821920ce4fdc39984b11eca00946818d0505f20c2c26d8fc10a4a423421e93688a4b12c47b2805d00b24f6c21d9087211613a4a1b87cf10fa14942dd9090a7b712c47b2820b004a4da6a79841b015e4aee0c48e6aa21f4fdc2fb8733062a12c47b2805d00b2082c0098023004a340c682843f0e8a1d2495d80e7211a41dc776820d20ce500c84384e927b6443c17c94370f9e21f49b48520a7b712c400e801b0026008c01293db083d4fde09a813926333bb4466c8cd20354aee3098204919b051c7e045f7862a082c2fb92bb1dda4c64466901aa6d312c4a858f64a577340c68280e6919b12c431d8f648bef0c542fb836a90eb0604848463b82b653ec6f245f78dda340c682830b0e3a419c106821920ee23348494315803a006c0098023004a340c68282f30c76419c106821920ee424c18a8613087e547c92f86fb0e8a4aea18ac63b20ce086484984b11eca017402c820b01c2340c6829089062a0d941b087450e92039c8468eed09f621d427485f7210d0c56844863b20ce086484982f3064e12c47b2805d00b2082c070801d0036004c01180251a06341418a813d088a544427a925f020a1bec3ea93f7106e421c1f084130c1219149b494f4862b422418a908caa3301741f0840f07ee12d4845431581c212c47b2832700b213ec08287d310761f2c31d90670432424c18a85f7210e0f84a90942b80ba0164a1b84e9285517de0128d031a0a110c20285f701ce3bb4a8c8fc0a8d3053c6f243158c76419c10c909309623d9402c80251a06341417c94690e3a0c5477694372a4f421ca92c4430809548ea019086aa4325ac776551f887e107a31dc63b2126084c83b8339210a12c47b2818b1f81526e0f3949b03d5547636784c8aa37423ca8bc14f2a2e3792a8cc01d028e053c0a9901b1bca423ca8bc0d92a1f121404d463baa1e18eaa88c13d0e925442a87cd031a0a0c647768327004a0be4185836106be136ca0190872a1e4234a88c4450a75543e2588f6500b20384a1b87c90fa25436082950b89f2424231dcd031a0a0c6477682f30416008c0f585f90bf61bec84384db1f8218ec09c950e8c7712c47b2805d00b2082c070802506e6)) (q (ReplayFast.packedGroup 6 0xa28f3c1fd0391475e26e84630a9d471e1198648a3772b3c0a18bcc870f4e6c3398386a2fb188c911516d836a504c20dc43f083545ae26b927ea2d30bbc1c651678d42522c9f78282a2af1d5c35a823d07862254417888506fe1b9c2a3438b858a08e4a32825e8107027c041838aa21f1a7c12191c6a1eb1a0c31094cd213542ee2d68bcca1731cbc0fa91d721371884911509185c60e4c98b4001807a0002846c76326a142262d592b6a10f1d5c99b50858eae4d1a841c76324c510ae024926688231c2420841f3885607ca083c06b020d23b62d688eca0ef16b4957501b8e1a49b27b2d0bb21711f2617287c884c703241314b77818a2dda6f2c20d27b1341606b94d29a0708cca0c4bf78f2a4f3a5e8c44328012f2e2d690f496df167c9274563887e158a143c45b050d2a7611594e691b71a0ca2648cd86c2505245fc6af11b522b61d493c8913702fc9fc48758af24a8a137c22904dd210e06293e6908303449f1483d8b6a4d0241cc223117d20de3ad88ac81ff04cc07f4835845e226a001c0d300051fbe0408b6e8faf0884a2747d5887652623e8c44129751f3e38e93108f9700dc8b547c984760efc1bb438787a20e1a262c2ed09891f062d593228f67050c2a2463b87564dd230dd1db06f9185e89387808c1b111429e444b893a112a304c22f23cd17e611481e6801704d4a6794f0800702049fa86c301650006005800300021f5408245f78e2a18022ddc24b056649aa2b1c6130839148633484ae8a3f14a428842af855e19fa13fc6630ce609fa262c2eb005112c6348844d0ac611ca245c7632609104e17582ed235d10462ba930887fb112423943f78e264b621f2d2d305c24caa1b7c5112442142a1adc35b175a16ac5f5435b8b62169c5db42bf826606ba15bc2bf0ce60ada14cc6ab05310d5e2ef86a5115109f613e848886ab07740e4434f8916123c34c949886330bbc95843158d06512a189c6ef068903a62ad80e886172f2c2bc8bf6850f0254122808a84fb1a848a4849284d31bb43a541b1881a188c30640e98ace15845e840e1825e0cec085405ba37621ec2914059895a4614a8291670d7612ba02ac4012a0a0f94255400d80aa3d940728eed1f82003403b8073028e06bc80d405590ea406c006801b80ee01cc0d7400d801a03940d8400d803a3bb47e0931900aa423400684e9210e139ca8d400da632016c0d88fc1001a424c02a908d0872006c776802d00b2038400e80231a063414074814f02a601d46f2908f2a2650eca8784671cd6421c01d91bb0f6a1f3441d826901ed016e6818d0500b6422a134c3fd05f217a42f581eb20cd016e065805a83633d94848818d1f81015677680551199016e06294f91bc901567768fc128d23f0409d80d902a6423c2e881b080373bb47e094691dda045c7b281212106048c846811f2036015402d8115001a424c00e801b004615bc21e84412112421c84583552a2a09a442088590d9e1312134c3e12822104483b860927c104f617f835c80bb04f4a7a400d9dda0034466805d014b37940a78fc080bb007400d80d90136017484684e909ce421c242908e80bb1114292400d9dda02940748f6506ae3bb4052805d20ce00347e041d784fa19ac143400d81d23d9408b8059003a006c0a781531bca423c2b780d92292026ca8b813b02720944233908b210e4234841909b05fe50dc3e687ef107a075400683f681d3006c7e08147029e406c6f2812d0add029603a8425087e11142219089211642348438123005a016400e8d031a0a3f040a78de52876026c735846706150176776802d00b2007400d8d031a0a01747b28fc1014a03a480d812d03ae09a40a781531bca423c2b780d92876026ca8b843f1cd6119c845908721120c2e06292d084d304b40128d031a0a500c84384e909d642348479443088a174429e41d79a0634140909507210503a67e081471dd9029607480a5210d0176074908700ba0296217908a80bb017484480e9210e10fc7768117007a00b402c801b004602940eb8071017a1edc3e0826910ea406c2b780d51bca422c7358b7704a2079c0f482ed22d909a600e801b0026008c6818d050e920d3ca88832724be0c2c1b741d78026455c09d88752035029602e908901d2421c21f8eed0046423427481d70bd20c640f380a521060d6c2fa85e909d210fc08b803d005a0164070801d004a340c682831507fa20e441d88350fa221dc3da87cf286e0c4c134809b287e13d408283530a410c4e1898de4862b0074233809b06290d6e2748117007a00b402c801b017a017c41a83fd06b60d5e31d901a814b17a421f8117007a00b402c801b014a017c41a83fd08ce0d5c466835b80e215bc18a4357803a004c8ab809b027237940ad901a8633075c2fc85e91dda017484480e9210e13a408b803d005a016400e801305f20bb40f29437063e1f3441e91bb07fa02f42339157013a04e46f280c72035075e02e908901d2421c21f8eed022e00f4080802d00b2038401181eb05f20bb4a1b87c90f9a1f448dd80a522d2184c92e950c814b004c05e9157027212c202eceed004a075c02e908d014a548a189c0cb2115029627d8117007a00b402c801d00460f842748313286e0be40f585e907f620e441d8841014a1ed2189c4fb007a016400e87c90f9a21048dd80a5881e02f424a80a52a11) (q (ReplayFast.packedGroup 6 0x1acc09f83c50b6a259c3c054c585c608ec0e9837d298a0c12ad8c4590b02551c9444ed983a60e7476c55af91ba1e028d3d1a7068d56b626b938ca3df1c0c26685190f7a47ba952c5ad254a4ed2ad5c8bb2b53220c2a0525189de49442a055a78f222d12a33c3f528ce43baad1c71b0ee54a36ad18b48a31b4634a4e441187ea43bc9468410ab4b0f4455d55a1828a157c87b883123b21eb446b95a0ab471e5c5a2553d88a254f2ad0c7690c9e4c12acfc4cf01ea1c0c171814307261ce42a3865f0cb644cc1be559d8ce60a0aaccc0f52b31566e37c92a708c61542accc8d110ce13ba1ffc3ff07d9493e8eb924f0a9d565e18c8629076d07ee0fd91ccab2b0b8c11e837c8e730b8c381888311121eb4433881123b213bc181837d0e72197445b559388b2482aac8c87f26b954463418894a6cb44a49b24d05844634129cbc2c50ffd4d6611182d6a6730f049cb52a785e254421afc2e726724a9c9ac802506be03e2ac7c71b0d3e0eac3b8558d83565602ac5c7830ce24402ac4c78722c21e0a8d0c5df0d5e4682ac3d27d24155576aae9100ab0b1d8426b9582864700dc01a8322ab071c6ca2855818e36514a92ec12b24b946962ef86b103ea4692308c1f50c2155fe2d49274a697467c9a548b98eb6442c45c557d8bc21c649c65271a24e49c2abdc13f1f492ebeabd85b50b5a2ebaabdcbf90b562ee2abcc43f0a21505e03a9416aaef1d7c360915caaeb1a74a3e55738e364a22aabd4c521214f4609f93d0aaa3555c1c748b9aaa222e2ab8c455091955be9ac800b254d55b60b38dacaad70bbc1e883a9260d1ff63fe8888a9eb183422294f4a8af1c94a2b55638aaa558a9b3c69f03564d9aab4c441081122be45783fcaacf1c6434b8606aacb00e401b8606a51f1c0c1fa928f11b5558e2c89274a037133c80d537ba6f6220a68ec2e11a39528626694a0a67b133499e5561837e0a02aafc84f08e553ee08484db01dd4dc62ef9370a8530794a1494fb26b15576176955b8cea1beaa9dc2e50e1254eaaacc43900b5555e12183b6a8d351a41be42ed85d60bb2aaac1430a8d554e3848755299f1334a6755518cba1b941bb553b899a54eaaa7c52927d955362af935ca60b157c982554b8e2a49aaaa4c4370f6d551e376854eaa8b053c6e8554387ea4332aa0c6c3095d54fe0c48e92a3471a4435b91a2aa7b1adc44a553b8e62441aa9cc04700921872a9bc67d050154d62af9530aa6701ec10155318b5649d2a4ec4cf2939183e35286270e42183aa97c02d006213caa96c6990c05533e2ef94cea97b01c4a5e40e781ce03f28cec2f1233954ae22f854caa5312dc1fe46c787ea1c342ee844d0aba1a1c901884f112a43bc3638472aa4f03f4776545da8ba545aa91c4ed10d622daa90c1432a12546e8ed837aaa33135c37d55178aba4e92a8ac02707fe49aaa88c2f30051543632f837caa171b0c22f867e91b70fd446d550982864c22930c1ff068d40dea09926103693c3e81b815b1e1d33ce43f912919e5541e00e80f8aa031f840b754fb87de03c427954f980f253d603b8648a7434c249d081728c37186c98454e7905a538e2a3865b1175534e267814327ee4c22a67c72d1175533635c8618a943146427753f78eb6220c44488bb23b219741bf53098aba4fda859c145226942262069089117d3c068598f01261152762288546a0cb419473281971eb50d3e249843b069d523601b803303ad1806a14948d0c0152661f3948ca67b1c8c99e53398f9e4ce4a46c44308012e1e3438683170d522e22a848ea6b31c749ac54698dca22522f8c55d0be14dee392937aa8cb52ac8ad425f81221a5412f544f80ee01c41694eef889211e26f3ceef1f86053c6f3544da04e3e7c0c68f4a8fff4cb4a0a919f0ffd512e34a8894a873396c7a78197207942ce98484e709d642caa1bd42b1f02061471c542b830205f473d4f019e021394782542782a23e82a0cc24305d20e941c652ff874a4bfaa0ac4cf0b5611442a454118b56201aa05c689235146f612791bd0719501e2a5854d0df219f41c64c23985630643118c22a80318ac61253f99df23f2c0a78deca74f0f4c9d345f18e1a0fd42f893f7899e4f9a9f7d3ab26554f9e2268546a7c7537c04d53518aba4d429f0c7bd112117c6a3085f0a7b7036c05053d9845e0dc29e7c44108094da634e91c0a6a31c34341862b099e0fd422685ed28c2151a91ad35126d2057c91a4319879e0c620f3d26b03ce1002981d30307114f2602f886309854dd603a8079035d48d69b481531f3d489e913923502be058c6c753699d5605347605351a04a3be40a38fca9be73c1c7ea814f1be54d1e8c68546a68304c408653378c824cae06e81aea64707fca1c4d1f84620b7268ecd1f1a3a1ef260bc627182d4c4603a91d0a61342dc78384e921694c162678546a563541488d843f25614b4607a8a8ea39b0ae48e682c0a2df45bc8fb8512a5770bd41c752b783f60ada958d48d0c8e446a0f3d26b00f6110c0f351a7a34e080a0f3c1e70c014abe344825ea547035c16e526d849e46f41c7526b8c0e52340f3526791421842330c44d0cc222548ec88851f4d498e3d68544a4c308cc21f8648a2db200c40e434b83fe45b41a58343004a04bc086525d81ca04328cec24703f607222f7c68b0e0e17ba176c6f905da46742a8524f88ca) (ReplayFast.packedGroup 6 0x2dce17283bd262d186e11d861a935f298450282c513911ce61de8738935b0b94908496d96aa18ac5b14923968a100e2c98b3887c70f8c201477da216467c3be48b98d6625b240dc7610bc61af48ae477da6f21522318c75b04761a2444a444f8eba113a007c00f25d90fc69bd85a924e107368cf8544801f003c3c8839707262794ac78a60801f22e489c87910f26073438d87710ee61a0434f869d0aa62d144f2857f001d0736399832706d622e43c883bf0ef20dd4530835307b642b2007c7910f9220c43d6800f179a1df45b9400f8e061f2441887ad105a1c94172875b29c61c0c3e4882d10ce20bc42792030f221e4c5bc89ad17f626bc1fa87ab103602448778923039a0fc423c847b0c62003a9b5c6c326d5555e2d98be891c7476447188310f5a134c2d287810cae1522891c0910d2a448a45fc627117d551e2bf8b16a9cf4b3c5a748b98f2222e458e477d8aca050c226877d0dc6151a3bec14304761d6c22686950cc21df42a254d3a7ee151aa08c14327cf15949f348b991724bb63c5912b8f222d82458c8b10e764bb245cc8b90e060efc39282e50f261e441af8b3922561c6c96c94d315ed44ae45c879116721c943ad924f14c122e645c879306be15fca9548b9a2561c0c1c883bf0e4a0b943c88b0b1672133c45c512b8722539c1d594110afe1e44ab992cf16162d3c4f28af70d6617743e4912b105d539ea73869f282215fc3b786ed0a95538e267814329c54a16aab9284aa4715fc94c54e786ea0eb2a35c4190a2550a62d78b24a8231e4c18148b991721acc2d495aea6f71acc2d48780a533152c2a686ed25314d5e35985af0f014a1638182e52851206e11d928510354a3611f82ba82e305c441852858f62097a8f7c8a12445445e28a85d890b317741fa952290a3090ca354819814e16d473f435f86be0c0c55047ff8af24a12181c85107721c0c42c928d0ffe0f4c50b911707220e9c52d835305c203d41818813101e228440c91ef29cd4bbe0539356a22f1ffcada911716664a3489c8b410bba1c0c2d5937b15e2406ca08873b25dd445e94691391682216442887ff07a6445aa73d2f316854dee267875910b24a34381869d28fa158452d937b2a6152860a09308a93f0ba49815117a22e285c9798af110be2d0aa34c23d072e024416283770f624aba42cc7ff06be5622268d3ff1695131e11e9396889f1b0c9b3400f89a20344224844f001e216426348c1a2522302a33c3912271512eaa3876ea8530d4c447c0f507260c0a42fd17d111e217a491c70328cd1ce61728759028a1ce4a738922a82b03ac0895397a3a60dda8eac39923aa474e8e98768a70f21d40a0959111954ad638194a0a10f16b484352b181ea3cda843d0870a854a3e20b83eca4cf00e4019849090370e5c3e4432f83ea20b440d832ea49f1584acf51fda4ce21c28dcc4d70aa246e48bb51ef8e4a47ba419c83306fd47be0fa92230e7a0cba8dcc4590b1945d62bc839b2a75248e491837ea2a3040c2d3814123724ad42a1512b8eb608ec4b64c7b88b21604905496d8892512a46dc45f2255217e38191fc90a31e1c3ff460f83ea183a39cc3bd05ca05149fb46e9874e45d4335947c86bf569c1af463b89de1d04183435f86be2142278c8bb0f5a196c2a3435f89e20d7c267875914b6050c07a85610726567c39c87210e4650542a38b43164e2c14223915489e31ffc37483b906be050c278928d07aa285c11e8b4526a22bc434e91c90c762c149cb89e08dd313c437487ffab4e2d2a374c35f0ac2050c2ee8759293e2d145828683293a1aa42288885112a08f44648a1689e31c0c946835f2b4e0b9c5a08b4b028613c41dc83d5142e08f45a286e913c20b143ff95b48dd317843ae83ab2add13c634b85610286133c3ac949f168a2c14a4e86a908a22214441888910ce47641c389e1075650a21c3c39704761a24a34435f968a1e4494686e9070e13c45a2835f0c561a0c5a58abb14b62c9cad2949f2ad62c144f0937d1122217c45f878516850e1e5a58abb074e0e1a374c8db0eb613c45a2835f0c561a0c2ee8b33251a1c0c5a58a5b164e03d41c982e3099a1c8c44b86e923de27848ec857703562bc4abb8a170782230246dd28d0e3613c41af8b33168a2c9c266851925122bc42bb928e89e32d143c884f110a32d2cad28786902f1f2c1a344f18eb62d141af862b0d0617a42ee8b33251a1ccc5a588c9142e08f435584f114b60e4c171878707720ddc4179203112a236c223920b0b022bc23fbc683058a4df43fb825c89e3232450b84d705ce1c6cac2958d22a2278416a863f058a34421afc851168a2d04ad99581251a2ccc1af8a5b05c60e4c07a875b0e3225b44b481ab0d3e1d74381873301ce493c59382d9099a14643918c7b0dd21ef440b8865060a4e1c278524f8e3206ac34f875d09ae1bec17982f1249e16043c392f3067e4ac4289435f8ab20eac2c0835e90a32144ad9cb33168a4a343998b411576178438c86972b5a2c9c16c851928fa296c07a95811576178438c95ad164e1d74ad2949f01ce2c142d88f3290a30dd49468b4110a20eb489c4851968a2144ac0c791169521464f0839704761784599928d168a1a2434b87192b021374ad98af10c0215dc04881cb04c21fec428889f2b6b472458255b396664a24946489783a64df444b830492cf))))) (q (q (q (ReplayFast.packedGroup 6 0x54d422888852352279c97f83b9033d212e293958d0e2e46cc56147ff8e2e287a293d58d06ea562438b8b1f183212f429383c10d161bf43ff45278a4e306425e868b07fa563438b86fd0dda212c51788c9147249fc51b4a2f8abe54d43d688d507361da2425c717119228ba293c4bd0e2e149c3cd8bd88a4f12f460c868b0e2e1bf4293879b147e17be1e087fe8a4f2324ac644bd8e2e1c6c5b244b18eb60b94081873125b51286396908887fb563438b871b07fa128494a8a4489431c6c38b83fd1832563438e86ed094247245e144a198561aac5ef8b9507ea1a0c25b8449014e12c45b784a3094230442d8840b17e6142c97985270c7e3094204862121b112c6429884b0aee54a21fec3fd096112e62bd91a289631c5c58f43fd8af256348e484b9096230643458717097a2ecc5bd84b707ea0ff4426883f21de18849798bfe897b563437687830ce2154225cc71716bd12c660c868b2b1a1c5c37e84cf0abe12c45c783f50972221444187ad109e219c46a951709e6059c3b444b9aa6a47245df44b198321c5c25c88852406213c2588af889731c5ca9a81a7a3922c320cfc1410d5654d42d580a7110a22249c3927b2406200c3f486cf0daa12f425c819f0bde0a6c0d381baab1b1c5c5b351ff8aea43bc8ff8768ab0b1e6c5a344b187ea43bc36784b0ab07442c3d4936d06f54e1e2af938698331c5c38e8c1916a1560621f822d0c9155de22c8550a8db1aeca364c19aaee1c743cb8b4e916b1e4460c46178b4a185c45a55778e361c745a95573967618ac59a556f963a2c643158b1eaaa7159c58a54578c4e188460e53e5957a2ad480d8ab0a78b39048d68f910daa3dca9c5c07900ee11e6321875284a7094c23c537b900e2214427844d07ea1a349c5901aa56b16549af51258d7e12aa783c4ab1a3b10f420f4d1382823eba636c24726cd22c625b85ab1ffd129642a84a4837708340dd4815a87a042a409c7130edd1f363a385070df51ef6a7693e481ef1f3407b40fb813e02849ed93c1003a01c407d92348e4b036c16e41e78042007c0f345dba1de0fd4a2e400f8e4a176c4ca8993001e46f456347258bb64dec5b487252b461c945918b3f0ac2176c0078ac70e660c9c1b588b114ce42c407a839d1e0e4f144f5472596464dec5b4800f158e1c9407a93b114cd1c969bd8b69001e2b1c39293b126f62da40078ac714ce0e7445689ea8e4b2c8c59f84cf0eb2176c381937b16d2003c5638733064e1c9443287bd27620dac5338d1328ad1ef62ed937b16d2003c563834d11620ba438d831d03961ef4aba8afc8f7b21a49018b2326b6554a392cb23099e15842ed870326f62da427784f30a3a2d2c2c18afd07ea554a2edcb230e064dec5b4800f158e1d8c3928733064e0e441d3836b1162299c17080f5275e203c4098b3f0eb2158426787bd1a3a176c636876b01cd204e1c88b23001e2b1c9bd8b69074e299c38188b105c24ebc40a886b1026213c07a83a913d655bc57e8577256a2cc48818b11224a2d2c2bf9176aadf4decad88b6886db0db4911556b83ea2d72aa9d13916a934763928733064e0dac4588d1d14cd54565ae938116614c2e124930a801f0c0c0078b22a74b15949d2550b889a2252a71c39514cd517e3ae9582a6fb1a64a8a52bb849a4aea9b3c7612a15041e0318106a6af1ca49ab535b8e1a4d6a8f3c75d26cd43be38690ee970f1a145c3510f85e2479a681c68f26f92e2e1d4910e953b1114681485983862a721f2c70b07c9186e226945e865f01cc32443038e062164a71832f0af20e6c94a92f305ca0c0c348876911a2232c89489ad1426554c50d432fa9c6562c30d4303a9c61e1c1dc8859252a4bcc3cb8303171628941cd832ea9c72164007937b8f2e2d8a9b8c393072e273291bd23720c23b440b48dd2865f1c9419751efa3922c22197c9ad065e20bc39e91ee90b34dec42c432f85ca0cbc4d6518b8afe1ce493e944aa16b0fd45aa48598c360c0c007872505ca1d6c5b48afd250a15dc1af857f259e475c2038b5507ea216426690b50e361dbc334920b166142d6399832711620dac85a461ba316186c3cb8b38a3171c9438194e30c351ce633187828c3755ac39c861b06061d6c9b886e316722bbc34391c9252a1e0c5818a150d46112411e918b13594dc6ab587390c361c0c172875b16e620b49b892f3166d55ae39c8393072e2cf452c958f13bd1ce63928703099e158439c5379ab1e294230dd3790606003c39282e5167e2da457e882b14ce563c0a1861b13d54de6181800f0e4a0b943ad8391167e2da457e84cf0aba44e442c8b5491630d4c53348598e06177442c83f50d1a22c2942c79d16c5493e3ce8b6086070c0c1de928490571d6c9274303a6f60c0c0078a6689e306a409f859f106e20ac89f4303a6f64de4181879909e14de69bd9379001e55ac59f8579073645ac1de953b166155ae381872529c7133c2af8738a6f34de49bdc375064e562245dc883111222ec8ec865d06f913c600784f116d255cc59f44f1860615542678703001e1c94172875b16d21c6cac7869d0ee2050c4f583910476224c41684f110614de6976800f16d1475634991d4a62f15842bb8aee97d315845f4530f8e364a6a976c71b25b149c626784cd17d548462bc857715f5457634b9564a15b117c8aa4bcd80ea4c3a457c449115d) (ReplayFast.packedGroup 6 0x14a4a8f95b910264b642bf84ab167e2d545918b3115fa2c442d1901aab73178c2f285e10c7e1bac3a785292a3e549428a861f0cda19d4adc84ab16ba2cc42088b110afa103459f85a31a9956e628a86750bc21994244841196aa2da45918b3115fa1c1c20850b58bc2178c6fcc07500e6190a60bc5e30bca37e2112cb630bc21bac60f874d182e49ec5b38b4b044a4b643e88b2315fa42d46a24c178bc6305aadbc5e10bc62d543108b5c984f288c16289ea982f305c3158621184d305e2f085e3182d307e9688bde982f305c60f527b8f3a49eaadac5e10bce09b411481e8ab672d9c3cb8b68ab5f17440d955a7891e101aad2cccd187a0524657559f8e9e111493b5273843649caac8c50909554b162f085e30dd618fc11392c4ab1b111432152c5a58a190a968c6eb0e990d7e1af8b46a1c74b445ee47f784721fda548ca9101ea2f8282ed05d0b9a172c871505da0ba171c82b555d9646556e07a8a66a7ff2a44544862315154e7e294939ea7f72a4c07a8be297bf2da45b1879716cd2f4e5498797152112c63c584b097672ecc5ef435f86be2f4a3c7c7932aa113463c784d1168d1e3e9fd8b650f1e2d9a9fdd3ff27f555461af8b1691d3177c35788e8979f15cc074856d179d54f60468172a10354d48408b16aa6b15b42b08b32aa53285416289deaa332d143c68b48aa2355441c4545d804e07f420e45218cc61482a05c78d12fd4fde1af89a28bef1a6c31a85f68887110c02a53bba54e1bea9cbc09113a54e1e0488dbea65b135c996533da816221294dc71325354cee21e84aaa61b1af40ff83e923cd4be65608ac50f2e2b0a4aec95d16c64c3497c532d808a0124289530d8b6a440c58552f992ba4bc65b185b316554b6e35091c0a56b0bc437d495da3922c2c2d8958b1655256e4ad895d00f94ac6072933aa4f71e545b352678cfa19ac93352698b2a168460250bda17a38140b38f1c82e30e5c04881712421493e25a8f2c8b2f165c25a90e4a2db0cc48b6829ca4230e5c986520f889a4be214dc80305390a5614d865905290a5e3588296a3fb1a4c1d18768a3bb056c6fb48e382ee39fa3bec5a509a6238c3be837f11ba468e32c8780a31b1154aa0517d85c61c2c9cb513f8e5216cc3c051338ec2556c2a85107833e1d8426b955ca1ef1c9c3c050f5899e4bc260cc5ab0a8930462ee9510977f08f4996920f21ed2e3e37186d70dba1b94883447b847a2e3a23ac47b0c9e11d230ec5e30bc2191220dc8d32406340a1f4c61d0c320fa420d4297877626b40fa920f052d2e5611681e8970321fc46c85450a86195c36f878095471c4407a8304915f15ec34892d2913b1d84a8c48718ac24ac23f6c19f006e00d4190471b97ca2e02007c00f155506c60d88aa284ff0e9c89c41b186062afa0cfc7ed033e2e5438d91c9161d067e3f6819f177e09fc28c84cd172a306438d889d0b621abc0d847ed833e1fb43cb8871172a232460c868b177e1bf456085ef143921c69cc8b948fdb2e548e4819f0fda1e5c4578b0b04fe040c5df8b95033e30642d8933d10e2228460891b3143a1e0c8be86b916ad30465df913f033d22be0cf87ed0f2e2a923f6cb9523922efc13f84cd033e146460c871b161e1fb42d886b7036222769798b5a90bf15b495a47b78c56188c5ab45358b5614d23ccd13f154909fe5ca819f177e09fc3cc835f25e61e5c8c688af18321bb4552913316ae45f442f889d15ee467c93f9535167109fe5ca91c9231a0a24457819f18321c6c37e8c110c561e1c979878307721edc5548b0f16b6029c87a880103960b0c93483a504fd1ede0cf8bbf115e1c6c3db518d915e2e540cf87ed0f2e4a5450e513f86062b023f6cbbf172a067c38d8a2123661ede56283031551001e10a82c910161fb43db800703a922be4578b95227e0f540cf918d172a0f440cf879718321a2c5df86fd0bde2b020ddc03f037546363cb8a1ca3131e5c56051338f2e2f668e48b0a915f2e540cf8bbf22660d7c8e4913f07aa0f4460c85dd0e361bb45628a21161e1d6c11e86b716c21a0c51f8b3d24fe2f641fa84b7242222ba51fc75b147d450e3cb8b2aa27f1e1c5ca5133833e1e640cf871b249d152626981450a9142268448548947f16ac0a28451147e20bc44288cf919e1b9c2a447e5828a114489f87e5233e442c2a486e723b944ae8e48afe977f2efc58e508991121fa40d14bbf833e1e5c5df4df9887e10725cac19f1bf21e5c5ca8b628b9f15b40d485ce86fb04fc1be4f0fa3fe2bf2474c451231913fe39184fe908b21144744df98e362e545b44bb78b3e2eda615cf0f1bf1304638d8b60952b04b428643c987860f2454a4bff8a3a0d7a5cac19f0e362e548954bf3900e406c442873b240643ba5eccafb22d62cba5dfc71b16412ece3c88bda972b1e2c0cf4b8f87820dea5bdc5ab1471094e32f825296df0f141bd4a45a8d610648aa93bb021246ba253c67d094e0b0251fc23d2a7928e690f855f230128de9fb8548945f159c1cd9142931316547d7484b899e0fd42ae84f28fff0fd4a2e935a8e2f04040f88527a3fa140a25ec75705ca44cc8c4419f897a067c38b84b18f1a2d7a0cfc717033e2c348e4958c87fb133428b84b0833f1c5c5af85270e2e2b0c25e879b07fa12f442587ff18321a2c3aa85dd0e2e0be43768989163e26145a3927f1676)) (q (ReplayFast.packedGroup 6 0x1bac222874f0c7d10ce2f085e324ed10b606e8211069a07c401f85e10bce00dc114826f07b230f4099802b0866208c212842d00fa4fcc49d4433819634f2216c4250dd610b46a2861d0e9e168c69e84291a7510b62128433085a168c69d43d98dee1bacada831f1a9d0ca619487330c3a111439f8d3e86ef09c416a43518102523a194c73d1a890c760408098857319b4112cd430f121dfc07241bb896222d460e412b8c4618845af40e5ab7e03941e38a23025603941dc82250cda19dc0dd8625057106ee1a8812bab7e03941dc81bb044a19b433b86eb035604ac56383bb001e288c3a6831d0c8a0ae2095c5e70356178407283b90dd207b437595bf03760894007812b0e9a187c6718cf106520c7466f40e5844a2aac072837706a1006633a86652912123400c809886a306ec5ef85e10bc61bacacf874c81cb0f64072822513220f6c34740e5844a0f640dd835106ee039453383a513d6182c33686770dee17842f386eb063a2e5485a94af05760c840d787ef2562225c919499186ee187c3054897998205d40a48c308fe3035415f4625863a182e0dd8c1e86a30d4437a86f70dd605048998b3e86a30be433b866d07b20ddc07281bb044a17842f185e70c1644c43f882bb040a0c740398077041632946268ca3197e0d4401d83b7035e56dc5ae8b5504a23264312899125651fc665582b11909182e17c87f12476182c65f47f1837652d2347c66d0cee0ae418e8d388c17187c64f43d9984e288a1bbc0e5044a06ac30583a706ee0f6420882d51a0d0dde34780e50c160e9c0d58391037617842f18b5d16aa27ac5638b630e5e08ec1728377105e22848cb81f10fe20894336867707b60ae23f8c64524f11a3e112800e8c8b42d468f460b8356178407283910376089453382e116aa003c4f5870f0d1e49e430f955d112d0c762f185e7044e0812072d5c30c8a0394691412b94ce4b145aa40e58cee1bdc1c681bb044a1bdc375812b19120394958831e81cb0394533412b81ca06ec68a82250dee17842f185e70dd60cb467b8205228a089c18e8d310e9a4ffa072c1bb044a178c2f3812b19ee081410482b1228a01dc62a8c6f01ca32240c48ca681cb0394085412b837634541a982f9044a17842f3832d1912182c0858077025607ac3f8460b85f206ec68a85e10bc6179c2f286eb01ca1fc4653923b03d634c403d860b1a4e107420f85a322061d44602814515c919163228d289aa30e841c98ae69a5333e40d58a67073a27aa67cca6707422da2322c1bb0dee17842f386eb063a327c5ca81ab0c89327e112800f03764b42642cc9f190a0cb46524c278bc6179c1128289041255ac1ef8cf893ff1cfc4ff4be197c62f743cb8be08823309c5b143718bc2179437592d9080d06ee20894bb082208940dd86eb00f201ec220874b06e110e66948439086e3542694d3df1ab910ce21984391a7d34362f185e7292933ae0d48b4a98e3107469d4c5b96c656e45a54c1b861e25aa208cc1b082206ec33a85e10cca178c5aa8b5d16c618846a28d31106a2c8c24683f515f9306e0dd85e10bc62d545ae8b630c42486a5c3c57916d1191633b86f70c8926d68fc8b68801f003c5b344118dd60e4437b86650ee219dc32241bb8cee1bdc33286eb03761dc42088645871a1306563839b16d1104632287490bc2178c95e89b5037610446948d270dea33942878c8909f62cc2208c645037608cc11294af096642d48df87490dee453459185e10bce13042088d0d04de19d4332848d0bc22d5457e83f518ea059c61e441188222d8a260cd291a4a13a463844118daa10420ddc233044a52bc1b482f90bc2178c95e8425096642d48df86450e92179c102861f0cea19941c8830f061a52dc16e883504a206ac2468b2318362e1c0dd84c119d62e5a60dcc1b185a2e4c610c70d23fd06ee2f08b87098230845cb83f51a7e06ec69e44c18e123c3c5aa41bb98b617846108b9709820fd467d8c75024606eaa5bc4b3216a08cca5791bf0c8a08941b4830f0e922d8c20886d51a1a2c8a208cd511a7a104463c4d0da96e3432ab5d56b1555570e2f18b5c81c304bca7980e0ab8317842f192bcab7f089455546458bc6178411982250c8a01e41b8436399ca0d8aadec0db00324522addc4450c39487690e95b382b60524632461d84621872675cceb186e11b467354e3a9c62b1a8ffc68b23fd330661a8cc304ae3302a64c1e9061a0a0a919cc9d1946095c619521da43a319a89ec2bb07b930662e08bae932b114460c45a38bc61794284841e882313a459143638dee178c2f3834510724fca112c5a3044a2d8c2f086650dd62d54adb868306c60d84ad981ab13d64bb43b78afd0afe2c8c04885db167d0d8e1128b63227a06acad983632b6e26544c985a30cea1784332923324b214545be85290fa21044a44921aa46708942f085e3257a42d45b1913d035656cc1b285a3035e48ca89eca67298e56dc2f08b5513d6074c6788233216a0b7489e8ceaa96f31ac2748d088b4708945b185e116aa2d2cadb85a324f61e6c1b094c916d2299c67881ab258b074c4f545a3969617842f1863f0e9242d48a381ac844b1bdc2f085e30dd6089431f94af216a1d3c9628445068e190c11685a3036e2d2c672832114ce06a4a5b55b98f362da22d1c5e30bc218fc375874f0a2a19b433a86650bca) (ReplayFast.packedGroup 6 0x39042548f9101ae01cc03a803f1ec6509464b8c950c2a0aaca2e85ba8c2b00ec72084a901ae3e44039803f1ec650940e285bb8406184c3be44a98076390401f8f63284a325c64a85bb0c2a12a487e477d9ee63e6436989808c2b02dc010801f010e022430a9533083916ee01d8e41007e3d8ca128c97192a0ab42dd82ab01691ba63678f908c8b0a34164460b944617261e28a088a730cec8b0878307b5143e8e492f3084110e69e6819f29e10f663ae876307610d8e17980ee84cf099c97e431d8d1a520a188c58d2aee1622185c30b21ae1264869430b893a126c868421d8a9e2dd2074cbcf01d20c2a109c5510b1507466748c53018a342a0ddc0330bce179418e412b8e560b943be4127854e02ca070c0e10fa203842f085e52a4a03840dd85e10bca31f40958311024e0d8c10c8213041608741ec81d12b6a302463443d98cee178433285e719c25324a634311824e084c07081bb025617842f28c7d07b20c4410c8c3702923272093c0e1037604ac2f085e5024e31f462181491969049e09581a5035a03842f085e5024e119c203412781c206ec09585c9037610e410983630a1e182c0958127069a1dfc29c864500be218c0a4951d19651916305812b024e0d3429c805f10c654746204539805a00bc0158539185d182e524889b2461172605e860b19060204a87450f8fa603821b1c36307b32b84624436381c21ba40dd421381c206ec2f085e5042619141b18c7d18910d8e07081bb0426191437587510256264421c85e10bca101c3ea8467090a30fc6218c41187201043a085c9019e0d8c6728c2f005a2b921b1cc3f0082310c37a850f186213ec4d5805a842719dc37b85e10cca178c2f3820b06c6087410f8219042634046718cf503d256d41ec8ce522c90d8e10585e30bce348410d8211042e344467f8cf1040a0d8c1ec46458c8a2b86a61812a8c8b1914095899108722b8409580c7005603842f081490faa17842f2840708ce32cc57280412462339463b4ae580be218ca8e4ae182b604aa3e9c5e10fa91916a54812a8a7330dc1888c38837703842f085e50cca06ec33a95a6837706ec09585390c4b32dc0a38c7e8a7305340af8c6483771f4c8e581bb02560c3c570814d029634aa0ddc12b0c8a14e40a681ba8a7304ac32286eb0ea2038465f8cb3196e14e40b28b5f194e1b4c6518099003a1892570ccb702ca329a3e9c7d301c1191632280e09493010401f8cfc9323049c0928d1a8c17033c62e4539996a32fc3a08ca48a1715e45f4412b81c204ac30543718e7a2d7a095c0e1025614e4a5d412b81c21f4433686750dea17842f283710f0603943229259080e1f5493f850b095604aa212c6cf243506ee92c8d531ac610946ac412b8bc2178c0dd84b12322356c6b2873b0256309249dc73b16bd22d63368675095d226e19e8d0c912f1334279482381b20afa3e1c0d90f85182e3e886450c151f4e03c94ba8f8704ec0d7477f81c21ba62f085e518f916662cc8ba28c3b18746aa84991a991a3ea59868f09ee13e4647468f9a9613f464846458bc21794a92460b99ba334c66886eb0c151896a5d807901f1187624d849d1a91168e21e85a281c3038463a8ce5195e350c0c68c8c8c171d2c212c73b0d9e2d7a18ec04326910b2ea83914885732fdca8c422595c206e20f8c665294d03865dd81b303e234240708d170dd608946a08153195d08962e88d3d1a7e1d3c36a873f16bd07c60708d17024219b42f185e7177607c467d88390449083614083ac81c303843f5802d041a33ec01f82b9063a3424107860b199a047c1658289051a31648f6860b2b490b2e69e86d5084a0b2a305d15b01b230f40a78cae886703648ad435181aa456a18ec43306a20c7462c80db195e456c0bb8ccc863b10b4666860b063a0574692460b885a33341a8c15b18790ae669e85e10bce034406280cb1a12316461e831d04de0d446928ce704a23792070c0e1041b343419e8339191a0ae469940e181e200b467d803f0c1603846468117041a10943da8d3d019630f437b85e10bce034406280cf1a123164666822f04de0c7409c914c884b10942f085e30c8a34f215cc1991a85038630587c3025e0ae469986250d1e3424374861d187a038462c82a701660074085461d8d1e3424117812f0c1603c437b85e10bce09bc41a914c81c31f0c15c8d330c4a1a3c68480e1084a04bc30593d919f600fc01680bf022214b469f81230c390386374822f01c11ba62f185e500ea035c06d8c591a7a30f444d8495093231c2347ccfb007e00b433686770bc61794161820f0d1e0aec374877f00ea02bc06a841d199a34f469d811f18191dfe097860b0cee19b4161868f0576042c00e80b502221ba467d820f007e00b43bf8d3f02461ed421a8d3c8eff19b433a95908dd3034469e468f857234cc305866d0f060f7a322c435199e34fc3a494e48c4b0ae4699860b294a0a241ef42b987720ae230ec20d0f69182e336860b067608961128d328653032c3da420d8bc2179c106820f19ce3424ada826f065230f2305c3270fa6323408b80e3020a350c27a85e30bca13e427e8d3f1a3a34ea219cccd085b04e4995432982ce34920f8c0dd03e20cb4a608c8c83e30ca406e81f1085a10cc0d78ce7069a1bdc375813b026604b43a88c7506424fcc17f8a48886710cc1a685e10bc6))) (q (q (ReplayFast.packedGroup 6 0x244c3248291121e160c97682a31222242c16b88ef0ac203d41598ef88523013c48b82371236462c48989110c561a0c01a803926a2176c1fa814f1e4909e613c8237138a462c4d88051006a00e4036806f16be192434189a70e1a1584148958f126203d4151899f07ea11344258f2510d21b3caaf42a38d3e013c0348033006e01b42c1926711350a4613c8237138a462c4d88b5f134e1584036806f00a219240278069006e00e416b8907058a0a444cf8583054642742f5906a852300cc01c82aa84f309e411b899305224bb423483f512a111a603482912b1e013c03682d700de0144324804f00d2004400a803900da472405b92f30406186c83e909f051a3a1a148c051097a0fd4346804f00d200d40198011002a00e4036806f0c92472405b92f30406186c8778f251a8e383474390d920fa2244374881f08d20a441ab461b8c56188c4df44bd8f0625443388663006600e42c1849087931d6433042a3806a00cc6f88efd02d242a211bc97f009e2434a05898d0f2a1e4425e82372b1e261c4b488f507ee0a8c9068951127e24dc1e482e528d112f6027806900da0b6a11bc7950f2201ac0348033006e01b40378909097a1a7ca46919905020e444c38969127e08dc1fb88130786256c4a8857f2a42259225ec0510f2a1e44a0580350072241c25e88f112020fdc341870f11fa23e407a857707ea1f4c778857f0da21b5430d88fe9213014401a8037058a24244d9892903a63b5407a89a29213014401a8037121226f449881d31daa03d44d3490980a200cc01c83f7121224ac0e9892705562492495c035006624ac4d2899901ea02446c44909806a00cc01b8dd71daa02443e4c7c9132d241625f9068920711bc84c48fb8e261dc247bc037007254b245cc04f00d200cc01b806d0d42090c44dc2db0501218e027890c908f0b84301481f81ea24b23e4c0f512491ba607a892e897b24240288902881f09241e79322809f09e4374840f006a00e442380510e2625c425e88f5009e563c34f897f127e2484409879501ea25a496c857f12a225941fa881e897b211c374840f097a25441fb89690f2a25fa25ec863097a1f2449b4863908e01444b886e904f20e4489d83971242486449f47c984f2211c02889710dd2483443144bd913624fc11d8279108e01444b883f501c21c342ee86e90e26103c3ab806b00d200d401980390e561f2425e882f099613342679203117225844b290ef220a255c30f8921250e227493c81b9061230aa44dc279108e01444b886e90546218e89d8920908f103ca05898c903f050c75948098d2a470a3f6c05112e11ba637489868fa700d401c87d307ea03d479047d3806a00cc481809101ea36523bfc2a1068d1df601a803720ea13a477146e992fe1e442074615807a4a7a301c5dd23c917f67668dcf029e3eaa2f9c8c92b1116ee0c881891eb112a6731818d1c6510ee7d293b31ea1103e94a899287f3166ca3943e3a946150a164cecf2a8a3eb2160c39d02865312159c035006600dc6ca82571dc10ab6350828085570fd40488de885470e9c90c42859b1a3b140a48eae84f301ac034806d00de256a12ac94900a2253204ec2e70fd9013e1d4804e81271c344ba405f806e00e434c95650c061c543234053833e0b9c44e40518e324572027c23f0d3e0a12026c047008619f433882c0800f0f8402f8847280a103a002c03f007650947b18e41055600140038dab009a013c34c87cb00963d747cc80510b763dca028c0d726b1013e7c8804f1f321ba4028404f809e01340038dab000a0aac01d8e41007e3d8c11385f30bea3e2c7ae846d11f6095c9e98f7280a301340038dab120a02444ce404f809a001c6d5803f1ec650943e5804b1eba3e6437489bb133a17ac15683e31f1501360038dab055600fc7b194250d421a6c0258f99009a0ab4374899c809b0aac34d86a1284a0f8c7c58f91284a00fc7b182ab0d36012c7cc86a1000e36ac374846d1339001e155803f1ec6509400386a104f21a6c7ae804b1f321ba415989ba8097089c21f86130c85001e01d87ef1c81001601d8e41000a36ac069804c800b0014128804b000e0c9c01d8e41007e3d8c1518f7305560024027805304ae3d74a4887cb05f20c342f485fd1eee3e2c8af881f01220fe2026c00504a200ec72080812291001602582ab007639040028dab01a6020413d82550139001601d8e41007e3d8c1518f73051200140268051059220243df8093284a3e44156846708da4ff47c542ad88763e442368f8a80973e040258dab02aa3d22025c03f1ec600ec72082a31ee6012ca7b8255807e3d8c01d8e4105463dcc15586a11f221b54482404b855600ec720803f1ec6094412a82591eba36ac3e58699276d001e25482ab0d3e1a6c3508251007e3d8c15691451eba00ec72082a31ee60a24025804d009e014c49c8981000e25cc4bd898f12a61cbc4579471232d12a601f8f63055a45147ae803b1c820a8c7b988f704ae1fbc6d542b38bd63e2c21d83e2855b509401f8f630c263e6401d8e4105463dcc3688980855700ec720803f1ec6509464b8c95095201d415582ad05620acc0578f850cfe536c92d8f9928261e143748aa50796270a155c03b1c8212a40698dab01ae3dcc039803f1ec650941558201040e1f5c0e286131eba0a047cc85bb84ae1ba448242ab8076) (ReplayFast.packedGroup 6 0x11ee3ac86c688931c7430044398af24b8a1f0c011088a08c48f943bb8bf60f9ca9243af873e184c215439f833e53621ccc5a10b3e2c42190c3a307422722172c3a706310b1e008872716ae1cac55282ef0e522cac38f8b5f0dba1b7c16387630b261d5c4c18bf70ef61c4c84182e508a211345858af70d3a458a172c713163a15542a08885111222543f086810ee20e440a082e4858f16dc29f82c71582164c2ad8321154a1cac1708b1d0cbe19743ac84cf21ea56a2190cb45271e0ae4a3f89e504724ea450e431b8e224f0a172c1a925be2c72163c23b047a279450e8923168a2ce49c28b610d3e156c163888923b20b5c1c883a911022b0216bc7930ee21c4c5af42c783561d741638af70c522c2cabf8b1c858f11340a08544855704fc23d42a38e261dda14bc1771c7d0a4e747817d1f21000e94b84ad0006506a148c80728c243ba12ac13729d633ba11bc19f064106dea5581b6838300448bd91b4816f0f8421383fa816301d40398646811f00443a5924d04664bea045c42f086e4352037c137087101b61b0819f05de4a8419083a50f9501ae04782c704b501a600886f323be46da028c6a1048a0254140404f86760c940cf88148073092c058808a806f1a7c0eb8283038207aa01ac01100fa1824118874c80670d1441c834680271c242af9181260900460288033002608dc027920d002225fc4c9890d126e0b941dd8035069a42e431140358022013c4868013241a24dc11b899312fe00cc01a803706360e444d6882f1142426c3114011802224fa019c011127e004c01c80330f9e25c2019c8f50066014616b8986806701441cc8013241a00440cf8037007225c43028635052e25fa008c23713260044009819f006a00dc88f804f074a243430d88f48023004c027819f006a00dc88f83a5241201ac0348011016606bc8e4890d12ae029c72c8035006635c40ad8e2280bf39641499014802f366c0be8d6a802b08e41cb825f0f6226b2009c013131a005c4a8825511ea013c4868921073e095402f861f11ee013c034806d05b60a440098015006e25fc16289710c42074c4bc90670d7253343c483af07a2080202fc97f10c602dc00b8921002601b4037898d12a2095447a839f0556017c31a8797130d0956027806900da0b6c00988b90762523205bc0b70772013c034806d05b6005c4908013006600dc4bf898d12a21a1447b8971054623d445c86a1050224fc93382e30aa609e205bc04f121a0054036804f05221e14101806905b6005c0088255016e00cc01b897f097a0b144a8844911e912f673a9097052641e2224c7890d42481a16bc97f00261e5c4c642798e160e54263401784aa255c43184bd11ea01a4027806d097a0b5c03782550522004405b8017007208e4979841d04f21124330861b214e1ba624e90a08cc300cc01b8d791cce095c73844498d2a11244908013096e11ac4e089bf0eaa1c2c1cf91a10ed1186e162897e897b0a443c1866309790c8e33e848c84ab08dc8e48992841b1e6c9a9409d87a24812028c98d0027004c490958f11ea218c0cf809d06460a443b886630f120ee434e82df006a00dc88f897f12a251a449f4013841a0be40098069013a1c4c3b8869d009e01b434f82d700a200dc486897112fe23d44a881d3058a2412009c069013a013c03687130ee21a7c16b8733002624544db89091201083612a820d006600dc330861b0602059c6ec466185f201ac03683728c37004c035806f0a7a0954034803500da3c144c38bff12b50956106801300d600d401b803900de0bec17e8edb04aa14f430d8edf0e7e16f43be89a684ab00e401a80371db600cc6c3809d009e01a403687130ee21a7c34e82d71dba3b5423686d51335083604e8051009e01a401b806d04aa1c4c3b8869f05ae24344b8897f11ea074c1629066813b0274106461ba7ee26e2106c20d074e24fa04ec3910522013c04e861f0c36243449b89ad105e22849118623a5e625e230dc20d00a201b4037920d0c9102764bf820d04aa483414883ab013a0e9c1c88297809e243447a82c5052d17ae0ad81471b610276027801500da1e14a66820106720272106c20d04ab09544bf44bd809e01a4019803700da19cc44d44698ede1a7c1d6430b8e721dba14bc04f121a25e449f8937047a0a5a12ac013130e1e744b4420d87220a44028806d0e2608349ce82550d724e6c921861f0557013c4868971124223d43fb897e84ab0834389829100a201b4037825507a2190c92142558f0e0a42106c30b0e260e4410683ad03561a7c3b7855300d601a400981b708d251d412a82ab035225a2155c035006604fc6e58ea91b5a0aac7d4425580261d9412a8947128625140d483f51b9511a63898921127e01ac0348013036e004402780b30eba25944b481a905c60ee401a803700da05147cd83791d52391417f88311f421eb419283331e76132c0cb8542841b01b40278069052200cc01b878905b6198c339820c86171c4c036924300a201bc32192f305210ace31587f6855711b43e442a3809e01a401b806d04a20b140e982d720d90a4611b899284f30c2c7418e85092e3a02009c237132609e40288013002e01b4037918b25e6190c9cf84e124f21c4c3ae87830f0e198c336877106661bec184924484f31fb40288237009e01a401a806d00de09e448d89192316)) (q (ReplayFast.packedGroup 6 0x6a40b84349808a011c1a4438781221a2411d844d2a12050c4428889109e1fe48ec847704be1b2c1c349658ac219824b1c047044e01f24b0c1a910be0504a80888886fb06a409f8cb106f9257e98f8aa28cc30b8c267814319e619821bdc1430726498c1bd495b8e1a447498449598e261dcc4abd2830b0d1e0646c8780882b106420a92c092ab059c0b08ed0925b1c343888a88802b0b1400a491b9236372481a81671d8d246e496815d123525462e685cb21c925367008f1702b640f24a5c94b0daa1b44800494b9f8e1b3c7e749498da2429a498c3971261251e2d0859b0b2a2faa4a2d5790e95250e1e583cd14050806a6a82009283167c2cd8bac927f16844d0459997ca166249ec3f51d910c6e0a1831a927324e42e585cd219d24e682285c7208524de7a4817d1ca91c6e03d80770a6d16662cc871b17f124c611d8695079124be0a08604858303d4160492da3ba3c323e5c8cd0f96247a495c0bb0172007c03982009253067c1b0874c924f040c84449258e264a0a491c02700461382490c07106d1247e1738361046d24763108d028c231ac4308491b9d8e05846c745198eb24d1a049c4cd0a32024a48bce8503123fda488c22d046608da485c0af05a24a3244cca75150e1c445eb435584820d523d9c55b0f6521ae48588992316285444c890b0bd221ac50692ed140a4454508862b12220ea4504882b0e424bcc50d49118ac247245078a05138e340c448887f2a6122663ce8a1690d72864508862b26a243bc2ed889910d6053c3be490b8f22288a329c6570ca656aa240c6690ce21204a6f951291fb2bdc1628a0c8ff716b42a143f18f1a2d5a1c2c5e10e2a1bea18dc2c70b264ba2148c29125d6406a16bc44d0aca1502163cbf711c2164c16387810cb21e4c3ca8b5f05ae1fec418871310261dcc34f869d29ce279457b838507220c6c0e99108858f1e4c3ca8b5f05ae20c43708bf70e261dcc1f8831b058e2b023eac6350e2a1d321f8c39102860de21bdc14306f50e160a1921085af0b5c1bfc79516390dee470883106f21b9c1bd42d782820b5a18dd39515810b5e2db853f0b120b5c29f85930aa62e04432837f112e16dc2c387630f2a1dac3b683a70faa0fc48b183851306298447e831b16550fc616b84cf0aa60dfc44b8795074e2c2c53082c707e123ce0ff83cf2399225e3ca8ac085af1e542c982d70b6e4d8a3eac8e10b261f4c3ca8b568fa71ab487b437f8b26154c26788e110620dec1c8837f0d4e16dc15c859305af44e416b869d169e1f4c57b437f8aa6133c2c988e110620dec1c885b70a7e1e04370837f0476162489c87950b260b5c34f869d13f21f4c4f6437b87c60dec37091a28cc32194407871101ea131ca2a84ee800719843ea8002909b546ca4e47dd8d7654e48d581fd0f7a23fc23091548f7b1aeca9c890a8ef71d64a8546db813e028400e93828db300ac0178031005a3b846c384851db50d5e1ab86d90ef6159c36d89590e124b843ee46d986ae1b643bdc3a107360e8c48f893d283223ca36cc35712b2258c38485790ef6253c34886d90ed2255446888672a5e132c9f8477b92b215e43848031005a45ac4af889710ce23443b486db8d0a25f236cc6910f7a464c3b4435792ee262c4c2871307ee0d5c4ac88f30d3e563ca3f88130ee2154c2bf86d912c517fe2ff92f48db30e4436c8941123a1c4448b868712951b66015802d02861b6436d817286af25641fb8713005e25f44a7835712c615fc967877312de0e443d543578d1200ac01780310eb215743bd844d2a2e25bc42688492272219c1ab891104761c4449e83a7123d246634a93a4922f15dc0158031274a4b7448849138b66040c8d88912922b1d5426792c9243d244e2d991368fbb157c48847db87360aaa36dc7dd099e219ca9746d98db61b64015802d028605cc67987da9223133ca9747bd805600c4777412f826a1ef2027c12f009d00460089106921f00449dd490d802249b2485c0111489242600891bc920f004495349058022566a176c01105d9104e0088412898b0044262424f8022093a481c01117492406008908c91ff004492f48fd8022420a47cc01116f923de00891f091eb00448f948f1802246ba477c011233523ae0089194917300444754029802200a203ec01100f9228635a86169137226c45090a508da4272450c4711205226e6f68deb08d637a2213c063035d001e21380068e0f1c1c8f14895840e4c741138752911f1b0435c820290c7050c51743fd8b360ff21c5c6ab0715212e3ac90f4836f04e40db464581861912160c70f058109e61718278907312c45d9481f872a45f240cc3c1177d1ffe37c916e8fcb0f043f2471b8b6e1c6a3f6c70916f5094e32882528c2f1ca430b47d38aaa4dea3e7c709147117be38485ee8c271cc4309431b8ada0c6a3e4c6f100dd1ec63b1930a8b930f342e443e98ce20fa23c2c5e725691df6386884a894f1b0c25344a18d5e12822edc68d0bb51dee34687fe8eef169c992471d8f264a12263c711098d17c634685f08073118401c412781ae049a363c4d9251d19862c193688cbb0bcca7d4623833e4c52245c19f0915186e0cf9452863f067c18f4005807a00121c3c75b070d0e2e344838a87cb1d541f2461389a64542304c7092b4118162b293a08c030f3440c44c785c6223a25ec711275d) (q (ReplayFast.packedGroup 6 0x10ea543ca871cbd23ae07788ea975b18ac8a94ba5919247b243bc87702ea05ec7c8403f807a00fa5d1c1851c612e5625784ad08ba107a43bcfff03023d12420c0cd108110ee21d88771c8a065479d4b81938a2102421cf3d02f63dca0bfc17502fe06047f8411f823e210a5bec2150436403a4e2c0d113892dee2f386fa94bf29743108a5e807f00fc01d8e34808f011c111807c92a325447e181951e7925460c781891ecd17062e08950822f048408f81171e9925ce021897296ef37343678dd496e33ad43678ebc90f721dc43d818302fe38c2572c8c923924ef2157d161055e0f5a570c0bf019639c256bc6cf1ee92a8e30d9588818f37c43678dea8183030406380cb018a35b2063cdcd017e397a060c0c7019e03046bc4a899f621b3c7d44a038b76280a543cf55032e416253acecb0d9e3b4a421c12502323a72069c04301a601f2420c843108239c24ddd0210d9e40a24dbcefd0d9e3bd2117c9bb136e386a114c229045e08da524cefb1c4612747794a05940a1e5cac24a458cce19e424748fd91fa275a51cc9e7058a287a0bececb1d4605f47154a2f97be12c43c88b6494373b2c75a81771c550ae615c8c5a941b1af4a9c4a0596921e745b24a039c3a3aa40be8e9693f312dc58249c58186397a4e1ce51138305f47a249bf91924c824dec18502fa3e624ddc17d03063a7a4dcc9e1058a285a4dbc17f1c4d26ce145828f1c4126c636a8e12935b1b5479749a78e2a446a4d2c13b2a05268e378812d027614324c3c595176d26163b085889307199433a848c809f013c3b1875f07b508468198211202d244e10f9548827b085c09e47ff8e52244a17bc2f70ffd230e14281611185245e013926a91cb05440aa8d84850b484c142487b9e823e940be8e4c90ef21dc0c78179031638ca43bc43b02ee05d471d484d8a0e53f22ddc2330b7605d40bd8e409077366c6b581971b7d1e7e11e884c895326144c34233846616ec25442339c8a3cec0f9c1971f5d04be0d48a5a816f17044c140098e26000496c81b28003472494a8787277a1c4c3ae80090e9e04e43c1866d29e21d2c119804f0cc61dc497980b7136626b40978001035e14e46fc94ef06d217a44d5832710761e7c6ba8d671ad235dc0f98d7a8f3f11b43cf483b8bf61b5457b479f9c9e053c71445fb9ae2388c0a78e48825f0024097453986c24b0a097c7130e9e1d2c1198139025e09443c187870cc61dc44d28361137104be38981b30eba14e43a781390f0619b4a7886630ee24bcc05b87870e9604bc0d78df929de26ec2f489ab064e028c0cb8189122e3aec7fc81f3200914e638985d10615112e22581971bdd112e0a781971f990fee6f18eeb029e3efa097c713025e26dc1fd914725990fee38985d1136104be389812f061507767b88d9f02d23a6a097c12f01ba0364039807500021c4c39987790eca1d740d985b72392462c2e887830f0e4bcc3a789bb016e19b4027800b0666144497a81dd0daa3da474d84e91edd07763cf88e50f7e077424d8ba70b4e2ec20eecf8b16ee36aa097c001001206cc03a87130e9e1d2cae080dd00e61d748e4918b0f0e4bcc4dd804f016e0f44288812f0daa3dbc7b5844b1ee504be8dd8b9d09363d22000c001001356bc4db400180021c4c3a580090c6a02de389874b087e1d3c11995c10eba47243c3850f009e492a004c7130e9610fc3a792f3257900064d98713134e268c389874f0e9608cc3ae830d298e000442c81eb0df6009c0118009064a1e1a004c1b32316147c2704001937a0ea4389874f02721d2c119830d06d2232419394c70eba04bc4d687330bd218d42fd81dd040606cc2db878722b614e405e80d5137e00247948f2d1dd23bd47158f271d4610c427c849d041e0474000400980123a2c87281971f1d002609184e908622dc443b887b10760fec05b800920fe428410794d0937f3fcc7c481891d0526f6389874f061a04e43a58233134a1e1a4d9c0d91365269e4d689a693771c4c3a7874b027252c44d189b9874e56224dbc713061526ce38989b1a2b61d3a4d6c713085a1d3a4d5d4990df5269e389874f0e9608cc09c87830f0e198c3398771050226941b0947d22c126961b483d10759268e39c8770866307d42d8840d066126861dc9292933f14a42ec499d8e224e8a4cdc19f0bc6514240ec3a9222904ae0a2812a8e0f134c2d385428d3708fc2f0869b0cfd01a637b806887e316b42af8709103a266c3d688d511c21da438387d30c9644fc1f8878d0eca12c415c8b2b169e14a497b499b8b5a157c9af481d8f1a0f341e283cb154a28749d48ac0894b1af48f34331814e1adc198916d103a197c2524999a87a51ea4cbc13b0a6d16ee0bb85ba83871784303954b0046070c9f549939c923e7c0be8f3c9323236489f498fa122443489f498d8e5216cc897498b9d623e940ad8db688eb0fd444887f5109243bc23a82530da64aba102d0471e3a051c7f741c7838e0812080c101245205d40be8e52930f3ebc2e68ffe930b16fc2e08fa886f711341bd49838b9a3cb24bfcfd71d760bfc7db497b829a051c79b49799ff617347d549779fd23fac2368db692eb053c0a48ec692e7035c03e4971827e050456b4569928e15a24b7cd971bea0bfc6ee496992d238646cb81531b7d25a64b4900702d23aea4b4c14f02ae3cda365c571027e) (ReplayFast.packedGroup 6 0x3172225c6d50bd5077600087830cda067c461867123924a549de85d10a9a2dd40ee401780020e9c2c689b68003472424e878700021e0ca1a8ce708960d6450182330b76056c00b449d80021e0c24e8359050912763c18001286a1274a0d929523921e1c41d88e7225a0fdc1d848e7a3924a5405c483b8ebe0e0405c80bb225a008400e857d19f64f3a24ec44b0f0600041ac89c288971d7c098810d004a03b40758c8c86b319c4331810f134a1232087c5d12835000608787130f0619c437685510002162c5ba82c880031e0c338810f0dda1c4c2a8874302764cac00041f3893a3a32000c0010ba22dd465f410f9962043c2e88285195e32c408787650ba216dc3c1866d252a1e1c3bc8beb19820b54136844b115a035c46183d703e61d245bb83591076056c5b843598d9e30ca0f9c3270e66045c0f98c530f46239c50185bb104233dc1ac4c5398a605240a38d8a83e748bc932818903e53306658810f0ba23172657ccb1021e174429887830ce2162c2a892f525e61e0c331929507620edc9cc8c5d0a664ae4136844b0e9a181c6fc4c5d97d61b54657410f9962175c08787830cc6204c338854d16ea32c4299932b18ba3272225c5330a6233ba087ccb10bae1e0c33188130ce215345ba8cb10a6619b48e492950ebe4ef41d89399021e4cac0eecc9d19821b540ee844b0bf532c68e4912d0e361e0c3368671252a26dc2c680091962230c638c0b913852fae5f58eb518e23ea25f5cbeb18e205246c84beb97d63b2a4dbd12d0f0619c4331854d102647ec4db4d0b8b7e1612421c843289934260d989b69a0f0e5c1cd89e89a032c843cb8b1e99ff33fc4dd4cd399a63db267fc0c702b626b267ec6cf0daa424a646c385279d31e637594af0e990cc61e3833095133234821416b82d632440a98fa2892709c463c448f89261a74967848f08ae101253aca8914ea054481f86cf207109ae350826b0cfd32be2f5921691cb26ec4a58caf028e239267dc4e1070923ae25988ea99ef056c17f8dae918f231c164814d02c6360a660cf2b0daa3be2655c16902d636d25c0c6a1050521064208b8093832a1c6558177138132ae72881751c7927e64fc8f451ca206547f549f993f232ac71e49f9831e06247c149978e264e422c2c9f915e100064cb8001088a16146604cf58e9a0ccc9214cf381b6463c678c065006933be01a806505b533a6389877298bb1b5462e4ce7854e46b2671c9bb1296053465f4c39987a30e481d4cdf81b600d256bc6d515ad26c60a581471e31031e06386d11361334e3688f9296ef2ddc544814f14e926de2ab82c8935b26dc36889ac84f7026c13d94de999f32fc6a994409983155c65fccd3199d270e4c98cdf197e33044e14ce184e24f6a669c6d519a532c616e82db0d82479a62cc5e30bc256346524297996206c60d8829718b106c682b81b11d95337e36a899299a71b3c8544ccfa14a1b448744ccd845a4b92660c17702ea1b5471e4cbf8daa2a1a4c9c993197e05dc0ba8e36997f39640c48f4a996b035c01a4c85874e14e46424c7985aa46cc1d948e5936e1b4c4d642c991ca0b2262ccffd1e56051c82b4b6b96d631e214bc15f029a3ad2080cc5902020a5c9144cb18daa48d2657c94b1376327c0a386d11e5d32ae0c58e7c994f18e403e4ca5a43610943688d0a993f3f1c77a8147204132767958e0f029e3ff24ddd05b1375325680381751f2d32460af8165029a3aba647c48b17d115562b5855516793236701815b1e3531766f6908f02aa3f2a4dec9bd18ba390a644c1df13510c8e3358322990b0f5c48f82e7102d320e3e8932e98fb1f442444c3f82ba3f9a61ecc3d187e37fc0a48fe298ef05640b68dac98eb258c15880de987b052c0b28c3c98ab495c2a84bbf98662efc75e45eb98aa17ac0a48d88977f056c6e046e98dd239c243dcbbf10f531c60a3815b1b7112263328675091123ae37b86f511d531be0a88fac8363054c7d4406783622c6a031c06700c614da35fc2a105b5107e35f933b083d26a646489a898bb060474a407b80f63172634c07500e214ea632c4450c8e317603b853a98b304047a34c1fa82e4eac29d488f837e223a421c843030205d47e648e5918e3ae40a48d94918704c460f428591860a14472956d1d5131562f58eaa98a736cc0ad8eac988706a455d4c33828e05246cc4c2fa43a30d4ad98c2f028e30ca61fc163029a36d24b9c23112e530f60b08dbc987337440aa8fac986f37340b49056986333546638159193130ae145828f1cad309e6c881631e5530961c983a11589071e11181c6983f1d7ca7f427d84fa026a60ecf11028e3f7a60ac669264d3036331959c970718ac3138b82981340240a38f38823f057c0a68ebc822f047c08b4c059da637540a78fb097f310f42104beb829e37325f4c13725552866350848e90d721ac50c4be58cd254da460ca0f058a27622f6c70f0bda23044484301a4722c3a17dc2fb06023c4417f907085fb416472f849d20a10bee18082fd05f63b725ebd45728023052180d06f1e060c048574bcf84da0b525d6c69724d52deea4d940916f52d4610d82151dad045e08b8e9902363b0a5a6cbad169a2d425dfc9bd1d2a061c0c08f86883f107c8924bbb9f5241640c68f54976f50ac7be4bb3897612fc574487b9cca3d6c0ca904a811710a4045443b90f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x178c4b1866d153a038401886770b4633943c181b9185e1fbc15d800715c202da17ec79509762c42020c1b3008108ce8ac83ac83bb379c36a8feb1c06053c78d417d815a03aa043c95116f901463338679091901060208051088a183403b864725e61e3a003c841000e1b54765902f20a20bf4043904c800f40647609027203e40748108121092e001a069cabb1666198458b40b7895a02dc1f38b0480a3014402087430a5e03ac06980450a0e161c3b0889d0aa2205406fc4651209034e02880eb01a6270ca7b8c5c810f048400340658b7608cc49b8181174501460438041088a019432187430a5e03ac0ee80450a0e142403e8311269e1d745c18b8d102a1beca0483ad036a025c02880bb01bd0196020874303ba141c116806501d6034c29783110eba2e0ca218b8d102a1bec1d682f100a223bc1f6848518b902de2548147016d034e0be8b77130902ae22a9256810f01043a18749088a03ac31e86350d320774283850914060ffc043852f01a602aa0eec87703b9182e1438cbd030a313a143c17702f6318a0eec8430daa2eea0e0c14503b902b68dc85888157141c29783110eba2e0c5c6860b050e0eb2043c52f008a01f428380df06221d7430580ad0a0e14bc42688150c161e1405580870d8a0702501ca030f0d2a463ce879515212e160a7894a808306cc5c240078082001a56bcad719a50fb6283850907da182a3e6c7cd19b6326c0c98cca88d355445a340eb88d206cc07581370c1a338a234c0eb0366281496794f508d121de42186d510ed2e164dd894b02f62522501c75f138b04c4426d43d109a042a404c5771011231ea1b94388f7b1ef4a3646bf8e66280a1dfc1a5118d088e11186be82570efc09542f785de0bda027c33b009d04f6090813c928316844a0495b8aba256a447c5ab25dd1f962d494288c8b083c32246c78b561f9202ec74900b9120606689c488af19e424043ff88ae0ffa008d32d00210886110888e8693117436341c186920702474c75911d12df67368e37031639223e6c7cd02f6061c65647cd9a6e05e465e42978e8e14bc3e68337102903ae14b8b7d170a0a5c5be8bb30ebe472407586f70dea31f42c28557199d03ae14b80eb17670a5c5be82b8973f06147294b9ba4022aaa14bc1b3052d104e2568505095e01242094987975e16844c34b8da71a20525c2d5870571182e2978b848b93182c2e483c1158d2e1602288150a0e243a135d4df04d52e0e3ae852f102a141ca2f42cb826e4f341d582ca96fb07c45bbc75d00dd2dc611681c895c310443ca89b88883327424d849c80ab110402a4adb889e0eb23c7d27b06bf2d1c3c7835e94eb18d49be841c8a0b12b445a850494bf0a346ef4a49aa56495c2a6426b84d645224a4d0ab129243aa4dfc9bf197d280e3c8800e841308242bc8567173526fe4d68169018d11ae23590e71c3211b486e49bd96fa403410b901883d309dc8a7807303d107ce5c181f291cf4fd48f694f70fde115422744718bca178c33a866d1e0d11be4d288c311ce50ea235c46f1c1611ac708446f88de11c486b49b7a2d20f7a461c8c3136e05340b18dbe936f3ebc0ab8dd2859f0b44167807c82cb26dc4de8faf02ca401a4dec14b02b241824dbd03d1fca0534864416b936e05ac4de8ecf02963ae24decc9102b23aa20b5c9b702d6057463749b7936e3b146488f14936f05ac81d81471fc525ee4db897b1f5e054c768497b92f6057c75d49b7a00e3cdc0a39060934b33b466c48e799b635840a68cbc91873864803814920c120ee41d814b02ca32e241dcd2d029a32a2414cd2b029632da2c2cbb30b090b2616488c7105236b40b48ea89053055c0a98d848bd717ac61b8eca8bd7309c0ad815f1c1d14e6016882889c31a0c34489e2893b38b46be814f1ca50d9e0a98caa86b30d6464a817b03023d1a1accfad1eae0634830426f9b5a36740c68dd2846b04fc0a08ada83e72e345c241e183e643820bec13729d500063c180010cda03ae3af806e800305f44df8001183e00041ac849c800300040be813106b2043407580ed003a008c979875f0f060e1433694431186067c3a388e5013209bc27086cf046905f60008367252a0ddc8f680db06b20b6c11881e10d9e2a1c0be815d176d138653a89b1187e2dc224ed2f318ca2392234c9bb135a057c65f43e7993e29240a38fcd093639221f1cc0920c50d9e8e4800127ea270c1acc7c300010bee1d983b104ee08da11ac2fb14bd08265cf85611769078e4d68cbf02a6252a0f0c9bd20c9000600081e1252a307a0f0d2f30002319467f8001027631a40d7406381922b8200bc469076100060008783002e4a84ac4867305d20e3200bd1c90f0619b40008017286a11041ac929525e6018c16a81e10a660fdc1d9939909160ba4a4383e709c24f3c011801d041202ec0f180df29e5078e488836703c608d20f0d29500c60b548e487830cda00040cf88c3002e0d648968c7083bb133c1f140638f061e1c0008017286a1104339866325e64a541d281dd179e247c1eb401780024a543c38017179e0b5448f83a507ad005e3c1800100c6005c97986630ce614c40ee83b3001231720eec19f05020c340f081e50c861d32031c71b00c6005c000819f0f0619b494a878725e626dc2c685872b1e0bb446185392b1232146448236802f00041d3801703ba) (ReplayFast.packedGroup 6 0x19c422c93e28a5f3e8c0c68f4e8927124c29790488c7b13e427b8f528bf3150c7d281991e7517d672d81911f45045e5028116896b161458584b515ed17ae07083ef130517165a68b4f0f6e2d7a108c2111ca6062c71f45558aaa17aa2e0c5c50b86062c72041c3922e070a2aac5c10aa917ae2e0905f0b7e415229ec5cb0a7917160c785c2892714bc24945c39cfe3fc40c48f84868b1dfc1a245bb8dde0d1a08ec11d024604a474e422fa4f608ba2d1c3c5156105e62d1817911c5168e7f881831ca914be297817f1e92061c7a0459d8e8a1bea2aac5c70b7a41622a1c18d03263d4229ec5c71f5114be0bc81751f0914b63a9874f0e2a516228ecdc702ae3e8a28dc6a71319124e7d7818b1eb1034e069849283bf17d40ef91a68a273544527839b152512ce361869a894f15cc2b68a30865f01d41974493a6622a92069c3cb154900660698018891b067ca28447d96e250ca20bc66b0575104e5a08bed162d100e389938c87cf0f9c589851d16590ffe9eb839713910fb63ca8a6087cf146c28b8b1e87572d241d189e0869315e458b42cb85964172190c32113d20e7453242fd9a0e274c1d18ac48483090401442cb8b72170c2e2905e854b2d2455d839514b50a7e65d8cd902ee318214dc7ef013e0214257429784622d7a149cac102862ce2147cf1d1fde053c702426584ca3b446e9814f1f5d0a2e7088f2d029e3ffa139c27305260a2c1478d6e8527297c6b9427384e6053c149828b051e391a149ce4d051a3ee2139c9b31dce0a34713426584ca3aec0a48d9684cb056c0a38dbe84631e6458e422f8e3a2d7a112cf972a7e401a108c18f032a3d1a0e3ca9906a6294a08bc20d16c100d601a81170cea1bd42a841b981c217840becb1d169e0fd457b4117822e00d40f88007168a14bc01a86650cea14b4a5d8587044a19b4003817d0f0603920bec1a90806336208bc007168a00d4336878317ee0392021c0450086019202ac4cf24a100d601a8007168900d601a811702fa562c1d3800700a905f601a80072b162c7408b8035000e46cc0be4055872201520bed1c902fa0e449cc878325e61e1c55286a307722d8459c8b0b16ae28743e7921f014e07d4328829b110905f62ca859f1761045e08b80071639045e01a958b006a045c003871323920e4418592950f0e154c1dc8ac116722c2c50e81450f3d045e003811703722c7208bc03502fa49f408b41b9806a001c1c88ac10aaa2d8459c81450b2a1c24267854322821eb499c88d5143a1da436086510f120ee4304411789ae045a0bec4592201045e2c6854e81d704fc7d7408181ea34d201ac035265a0204389889d01d61d7403782ed0e26001c9448b1d14c203d457b8b4522062c2c2ce924e806b03ac0408007072200d41d38055963a2ce45a28a612a6a015201ac007163a2b0459c8b452a6a0f1401a40eb800e2d8a040c0070101034e56083c3143902069e38c5a80ab03d44b04035899e0c6a00ccae30782290a003c007006a006450281ab01d5006601a866d0f06001c01a852d0a5e006407285e10bc614b493b852f0dd6082c45a87950b0a532c6ab401981c20fbc33a86650dd652246788018807f3374a618c48806b00fc8e4878f010205f4389852f0a5a00fc3ae8007006a1b0c02a834904161b0c28284ad082612bc37c80490832118448782cf038e0eb41c084a6806b001c0be8713006a0b54139876e8103045c01ac03f02fa1d74003876d006a03ac04082650c524d9c2c34035800e14bc296817d0ed6082c3ae806f0eda521401f81b90a0a12b46798bcf05aa1be402485090832105c1d583a9006a01cc06984010c0e49dc67a887b0b921b3c54440d3800e05f43ae876b007e1db40dc858105aa0ea41d58553072208440698a5a84231e545918ac7167e198453341b98d8606e42c3845f053e525a0dcc455053e463205bc23d079100fe003803f01024a543c7403f82fa1d74037803f000e521408b8ce1016d045e94d817c807f001c01f8081252a00fc3c740c1a4ae0a7a040d3ab282e14f201fc007290a14bc296817d0ed6082c01f92790eba0a5c032403f82fa00fc003875d00de5214670858517d500fe003852f0a5a05f43b5820b290a00fc1658b83087501a6a228b4a807f05f43b580070a5e14b4105875d290a00fc1498786807f05f43b5928908ce1d2400382310a5e14b4105875d00de1db42a9948505960204034927707ce2e2c12492bb2b7a29d42fc926b05ee1b6423e83851906141c152803f022e03040dc82fd175e08bc82982111cc610a424c93c8845f04bc117815b12dd0f9e040817d000e52143b5852f0a5a082c1d682cf008a10ea034c6bd141a0b3c1d6824900d20e3a040c17d0eba001ca42876b0a5e14b4105806f05aa33cc1d485c900ca02044c58509027e05040bb904115910b2e003852f0a5a05f43b5820b0eba5214149c9c500c9082e0218cb483732a1c60c829282fb46e42c4800705721d7c3c1849300de506c68440eb8c822f348e8853c816f48dc68585ea810335cc713815b1cb901062df90568063064472e400780823294020817d035603aca5790b50372001c2c380a1220616146598c4102923342003c17d008242d43e880070dea144c60b80310596260a018d0b5295e06e44758c2f010222d2003c04102fa06ac22294af216a12cc03e820b0fa2)) (q (ReplayFast.packedGroup 6 0x307413e8433008a33944d281d106b109f6219804519ca308a0f4c6db0356162a022c0450bae19d437a80450a9e10cc29480e107de199406c8813091209f4a7b8b75003a317c6af9341032e324a0e8c6750dea153c29480e107de19b43328783102603945ba87e523820822022c4330cda1e0c072852908e2174437a86f70dd644cc36c93f516d601143a68835084a16bc14f4045886614a42f185e51a3a19b43c180e50dee1bac37a91330b6e306423893f5183e03842e88b6b085e119c36c85310a6617842f38749184a01140868cdf003a30140e881e9216a26f4261914910c2094440686d5059930962198c238ba214a42388c21a7ea019260fc61d0fca318260cc4330ba21b6437b86eb0dea44cc07085e10b16338460c807318b205f260ec0d904f910ce375874f0866176236cc6d9198a32640a88c6698330fdc0d580a0974730ec5d18c3502aa326241dc6750dea15445ba8cb7188a053c63f425f872e097a0acc83b19ae326c0ac8cc8982b387c0b38d6c8e4b08a43924b83828204fc55c4303961a0c0c5594a0393d62cfc5638a0315f92a2670a8a89200525e63b180e68a7b14f44bc493b8da224ea5bbcb831cb5055e1b38d8d02ae3aba5a8d31916ee052c0ae8eaa937b26f410d8b51042a051c7d94c098bc61d8422f93b893f3001c0004087810e1b544fc4bd7935a2d7c39dc73b0e7e2f5a602cc6b1986051c651494599fa4314368908a811f14445dd850d009225140474b7d8f22298a43cc43510f22df22e3d0230b8e40822e5cef70b963b0201bd139006d2fde48b8b2297bf160c34e948a971f37d47eb814f1e111cee782873b1e152e163c1822e940b15542344901971e2e12405c52926e50d7e38988fb006a1d3a117c22f06bd148e39f85228bfb144402489008bef2f7c25885f6822f281408b8b4482b7056c2fe47f38fe6202a5dfcbbf18092fb65f585c70b9a17f25ebc73d1e692f3e75081471e852f0e06d826727c507160e2956088ff472c07e807108fd24062868bbb0df224020b6c16d02b2360a5dec71f0e562a9a5c7cb8f02ba509a328c6750ca128e651c8b5e97771bb42864ac99bfe2b247f14ba99e7243b427490de82d337cc0b4815702a6362a0b4cdb302d23ab228ecc39187a31dc28e44979f4a054c76341e1892e0782017c02d005e3afa24bc49709363a223a0c7412ab1056e0ad8d9302923ada0adc15b028e36ea5bbcb771f3d1d0e3a18ba8976f126c24b8e6e934f18d44d34bb3a06a3f6c0a38f0c8c6f18dc6534baf9fc237f40a78f129753307481c4ba39876331a5c7cead02963b0a5c6cfdf1e22053c6fd4b7782a23b023bfc1ab16ed1d0e3a1814b02ba3ad23a1cfa902a23b2a2c2c77f0e8512d625a85848f7310d43dc41c7838e2c325c2cfd11dfe051c8154b839c4a051c7254107a39603f49e6810696fb10d42914b7784861a7c6068c150cfd2dc686384fb1f012b867f28f17029e3802133c0db04ce50c2564c14f1e2924860398920814b02947764a9d826653b2544c14f1e612a1e390882a94eb000400485548f271e4c5314a5f81fa137c88c4a31a3062022506cb11081a2d72501c3970476024434a912093d32bac04889da87ff4f5c1ff8a4a938b54a459c40b78d5602da4afcc2514960e6c53243a392be0e8c1d089cc89fb13dc27e8f7e9387051c71649b98f222be2471c8e31615134e26984cf16250d4e52a8b1f06a62a6a4d9cb03096e2bba4d8d1cb12d631e4073498b858a28422d7c5af0b5216945d345af976216bc5f3498592ea16a44c1c5a5160105364c1898502c605346d849859f9605246f649839f3e40940ab8dc292eb50a4581496f9b623f142368fc687170244226838a92cb1e3450e496394b22a7c1a98b3a908f1cc442348b796721e5c59d470b94ce4b4c3428b6283871c540e146938d2646a2326c8d50e164b4c32688b6921f1c441ce890e92bf2a4c1ce8a00929b03d402a47f5953e253458a425f8476097c3fa887f22523e9a498c44d12620e5c2a3495590d628721c3c561070d25461628a1290d721ac50f494d86062cea49bc0090bb1245e3c88b1e921f17740e9895e870f0e5c1c349058726259200bc713002d238e3c88b0c8a8f1b5c2a34639aa3e12b230ccbd7184507e60fc86390c3115ee2bc857b15d51e6626688e28a8f1b8c36e86e50f32151a475c78b1675238e3ad82e30e224fa246fc78b15f123363c58ba891772c443c58b0c90f730845de44b9873615ec25c4877a186430427c8f7a85af221416b484da6de01bc950484b881a1c5a420c78d165517de5178b6083cb07942fb47d18f1a2ce23e7cbc10f222f0a38bc72d119a1c5ca2443e58e620f923dbc8df11ba4d2c425479f873a1fda026c46508c60134014431d8e1a0c723ccc75b1175005e00b8ce88f0b0c442a542f598a60bd225ccb8f09711dfe3bf814b02a23b4a3bfcebd02ba3ec23a1cfe7136240fa319c4370c664f74264471d8ec6323a312c62519a91b666628cc68d830e6c34287090ed11a6e4dc8b4485d7262c4ba8dc9028e363a0edc3b107660bac0ed823685eb3b0c6e2814f1f4109364a689551ba605746cb41c9849a0bd40e446999f9a37bc0a78efa8b0b16145a246778dda1d32333cfdb1e1a053c6fb4487a1961cf4858427b890e09ec0504487890e09aa330c9ad170a031a328c7610cd2) (ReplayFast.packedGroup 6 0x2c6c57581cd0fa52b3e8c48ac295471fd455c436da34a1b441b645ffaa9617fc1c24279945a29cc13c8ace8533029c40188550f821b5414c4a9d8b4e16ac5cc49bda2b2492a4d5c1450e120b8c1ca87690026232c32f93648d2b022433f41c38eba1a5c0e146878d0e1a544f249a5a53a05f24ccd3b5047243fa4c7c5ad1a25261617180f51a31176e31585da92f31784364825e90ef16b45f9460b82b6182c13244fd90ee13f45b8463d83d23f92305c4f909ee2f3c31e42878c160a1c66d49618b6616d45804951833e1d3c184881485472cc42d88b1082930a8c217925d02910db62ef823d06d90046008897884cf0044133493180222f0a48cc011153909ee008827a8e3b004438e484d802221322cec0110b39245600894fc919b0044636448d80221232201c011080509ae008826a916b0044a7f489d80224f8a430c01117d121160088aa2907700444d542af80220aba027c011009d20a6008899888af004422b47b180221ec23e4c0110f910956008825480a70044029406f802201ba40ac01111392036008881481cf004407347fb802256b2314c0110c511ede00893668917004424547a5802253c2199c01106651cb6008943c8e4b0044a1d470b802250b237dc011287d186e008861a8def0044a2346f5802250c2375c01128811b66008938c8cff004433f46cf80221bea360c78d04fa1a3e530866d87420fc22f5c66d0bd519d60a089948cdb1eb446a870a8c17182c64d4665961a1e5c58546558f4a21142644653aa7a55c231cc1410ff518960a093428c3b169c2f5461980221d8cacb45eb828217aa2fcc68525a6299a2f5d54d0e0e2f222f3c7b7226d179646a81f08bc7103482945e1828624c22d7c0911231009e010802708c622e20c3c1871235150e07e91cb004a16ba126c24d0a85171660185a717e116be03c840082cb1b9c0b24599850a53dc5bb44ff90e613fa2abd4f7013e0284032801d00e204322a1cbf50b4e301a297c141167d149e4278808839b237422681cc89bb0f149a244c3970632f2060d1ad0022035c060424d8b5a555a05acce5239603f4038801d09be4fc405a8064830f061c1264491963e03d45314489830a2dda238c45f2a8110ce1cd8ac0885f0a8c132442591ca10942c28ce1177d109636788e50e8633845f543af92a227720f4c52f02f6060479f417f892607a42fc817f1e8105267a48dab02923d62005c0110015061e0c3819b182a396a166c45f27e212bc29084dd0ce60b320bcc1870bf100c601881790326061c0cd8e4482f300c40bc8faf031e398a018c3af084a00c47d2442582f6061472643af82f24122151d4f7054601921afc01129fa0f6a06fc0df0aa10c6e377874e84eb09d49ed42cd981218e2151c111297a044a150cb23053f2c8413ec78d163908b657e821d95f61e3457b41f990160d7a0f8c5790d8107a60bd854283771af40fc41b9854231d2001c583000506b632a865283571c2448a41658e5a149a077c43f075d03962ad831a81c30f144c7403f8ab62582008c011007e0592008c03f03e200fc00886750dea0872008c03f0cda1e0c0f880e50022178c2f0863f007e06b46b1403f807e19b43c18011045d00fe07085d101de06ac00895bb0bc2178c2e2803e835b12c430c41ab8022178c2f0863f194a17ac0dc40ef81de19b43c180110cca1bac3b885f681df0384336878300221bd437b86eb01de44cc0f485830bed03be37b80ef19c209c42c18725076d03be00885e30bc218fc65285d101de1fbc45a81ab161503be336878301dd06ae5b581ad093609f2077c011035617da070c0ef0356160c2ec9337002203842f085e30c7e32940be40ef81de17ac33a86f5042503be07781bb0bb103be2ec882301dd06ee096914a81df1bd4286866d0f06039433a86f70bc617942a880ef037622d4211868f183e00444668baa82cb03841f78488808b1c6c16e40358a5200d2008c011008a06ca03ac0350a6d004603a804501c20fbc3328165006a004424482a321f210ba008c075008a059401a822d174604dc8e582cd0dd61d3414f80110b1105960b28425174510be61885571051059621286f70dd61bd403a822d226611c416680450cda1d343c1829f0b3216240b244258dd608b41668c1b0e990b3603a80450e92111411681370a6e01d402286f50dee1994375835f006a44cc1888424845b01d4336878301ca011411680350db108b6238893f035b33646058c8081d308b4ac640758dd61d3c03a80e90dea1bdc3759133059a2e8c0d680450cda1bac3c1874f061e041c2b440e98dd61d3c07481ad0dea011414f831081d306b4022866521f2306c61882a301d220a2212c0e9105230c214fc6650dd606ac23f830f0ee106b6375874f035a01d614f80752b82496214fc045228d06b602286f50dee1bac6179133053e16240d681ab0fde1d2c45a827d182e1874582429f808a43e4840862484fb313462881471895011607083ef0cea1bd437b86650dd6011414f827d19ca44cc21285d10922204c5ba8d5f1926063465b44258dee1bac37a827d226614a4022866d059a1e0c238898501c90b3666c8cbb0292311a14fc04501c20fbc33a8665053e1244409883a853f011413e85d1185d09f62ec86eb0e9e1d2c85a915a83a30c34140404581c20fbc33a84330a66011407c801d04fa))) (q (q (ReplayFast.packedGroup 6 0x4bcc8e480490afa0bea024c049004e108a17dc13f1fba3f9417d84f70ba23f82264c711299d130e93e854c89831ad489f449397f2507c3a542a58722265c1524485832606347bc444b8b462bf2217c71925b21a5c4d392d70c6a4bd4abe925488533394430850c883f0ba41d39302866f0cdc286436f806a25420d1c711099e1cac17081a286af3e040ba903c867f0504599407b80ca339403d41619f5e3f940ae81611d7636fc672872500c90bee31e8fa31fca33940c28598858f15942f0429f886a04a43dd429d979a00d4896427d8e9e22ac1b740f781c6503c17f80f681cb050c07282c70dbe1b9c3d687b30cbe195c41942798aea4cfa13acce500c9099e1e583bd158d09068f0854a846347245ce421f8e5a47da10ec1450b561144467420f800217620f6c5290001077e498826704e9076e92388b483731d5434941ad8e5a044a0d1c1ad0bcd046689c939113c502ee9808695017503362d584510d6e029c99c823d0782051440c86c7105e20c489a80cd100621543f384d5053a223c3e081a3041e10a408c861482ef2b0c3c88ac682932bdc4dc800115f904962b28978819f07b400f809e817328844b28a430f1a288a059c2450481017e615805e80f701ec7688e1f03223aa203dc07b1c5e05dc75d407b830a05ec70e402180f602cc00c85d900022d7c37f878707724e6446491c9004215f43328acf15ee12e450e402181724e649798787000223243af876518d201bc0108065116e0cfc19d843304ca050417d8fe4817300048e486650b622caa059c0190eca17da045c13f02822b72044d497095a1aec68e407b8bb2022400c800100f614549908553154a022c5af92f3165608c408191b312ba081c9378f628113176400c8515011202cc3b0806e816700642ec8515011215f4217800f0f1616cc596408b96be22dc30991428113154c00788eb0f162a9c3098b2c804302e405980210112107a036c17f167e16cc59240519306171200cc0cf0bb201440a480190a5214cc3b1806f00da154c045878d0aa61d8c037806d01164e642fc88cb10fe2cc430e8b3e81174e640458c0317e2169c2f5408b8d821f42036c76306c201b200cc149019e176429485150aa6022c1b093cd0032000434284c31646538c0dc40198bb2033c0458361279a1d941d887470292014429985290aa6077c00c875f239222d46108284811705243b285d900a2033c299852903b64f3404580010d0a130c5918ac70bde288a045c5d90eca14a42988533019e01440a4858b03b64f341d887330b6e154c54681df00324724979850f06ae1e1c1dc875f08ce1ccc2a98901050a1d0c9fa848516ee00ec062821d0b0a022c10f84c90c6621743458913024a3b140798278843b1bdc03241db83b61d7c1ee87cc83b701bc0ed41df8ef21694225414980a2033c2ec85330a5214542a987610afa01bc14f939903be1d241b084250291077e0ef85530a2a1d84037806d273219520efc5530a2a1d84037806d0f1a4e640a4c1490ffe2f720a4c27d0eca210410e84cd02922982036c2ef033e24a4036891f116a1f540ef429f819e1764299876100de014429485150eca13041b083b1092615f414f8616898314cc3b0806f0afa14a428a87650982076c1d88617092747243c186710ec20a142a893f50dda124a30bc5530ca9076e0cf82e71252258442688b512220f740ed92f3135113063b0877907ba258414fc78d0eca189414f4051819e176429985310a521ddc9d488c90a2a1d942a9805106c24f3426184c10ed1130e3c687650c2e0a7a028c7650b16232428a855309861304028876996c61a1459181b98e1249c43b488d110ce556c277405191921d94260851505ce06e45b1868516461c24938876911a2219c27684ef07de03c402882fb2541130e3b2829f09864f343c686178eca0ec454689830c2d130e3b281b90f1a260c26141b980de06e23bbc0cf0bb2232429985310a5214542a987610afa01bc9d4877710c60d8432a486391921d940dc865596462cc457e865514cd1ffe5f88b930caa2a3a3bbc76100de1d943ff83610eed1ffe3b0876503721dde14f878d0c4b1d941d88a8d12ba185e9c48f168373067c173892912c2213445a82fb03710066571801917ba290c1cd85ef047a1a443048b930afa300a2d2c0190b4a14fc56989830c4916962d281410c2e2284325865710c6282a225cad917ce28d41cd87290b660aac88693b4819f112c2ec8529019e000428a87770aa61e345988613167d1dde3c68aaa889715f42ec8529019e00044ba878d16461e34990800115562cc4266810308960f7c486444b8eee14542a98afd0896052453347778ec601ba225c06505d253dc5f59265118a112a32ac4cd02931c24acc88ae819f17640a4852926422a9429885290a2a1ccc3b285b70aa6162c23387770ef247242878b2b02061ffc7ac8f911f1a033c21486548fff169c2d88bb08eef2c6c59c8b21108216cc3bb41498bb225742be852916562a9408181488eef13343bb87ff10da195c87d4b218c262f1a58dcbf10c26300a4c1c5ad0b662f9a4bad5890bb214a41ed932102f125860cf88b5289106e60dc83468fcb3f9478b8147207901b6177819f06c201b445a8346892722d4032417f8b5a169c5984179892605e40bf42a392c20a8a1adc35b12ea0d6c3f28982839b) (ReplayFast.packedGroup 6 0x752217c9b915f9053691a814d22621fbc4c943fb8e7251f212dcb1d039b22b400fd3b1003e07341a6825b27320d4a12dc2d726e6256401a8000839b096c58c801f0e3207342378b1725b20d949cc836b23660b5424b825d9f7e3bac1fd8147278240620e6d139003e00248d982d705aa125c58b89f90352171a00fcb23122e096c58c8b1504ba2c8c00f8795162d007e34b87130eba0fdc967842f1362154c00f8a9b079616b40a081cc803f0bbc9d485ff05aa125c00f809f0b5a1a62230c795164509761d391391632096e12d8b2308ee2c5c58a93b12366097216bc00903da176212ec6830bd217743ac89db14221aac11c825d2ade295423087f711220e4445491150ca909761fb91c90c66097457584d3153a0b5a24bc98b13b511de12d8b1508ee2c8a12ec7f90d0617748d98a110d5608e4162877b15d61a74492947d0722097452a447793b61a0c2ee875923662844355823923922bfc25d84510f4e1f02237c79d163d096e3ca825a88ab11543d8446193b6340c52a425b962e245c3418b1507ee2bac22693b104b6276c52a80910aca16b41a188852406213c68186d308ed096e57589db14aa02441ce81d304b616b43fe834287f32d7c1fc846114fe29a44e58a85099e11340a08a3127cd118607a846113c62fec2d6839d1e2d118607a8ed913e621dc4f643f993de29cc5ea90bb073a074c83941a38b5a068a1f1c7030e0a1c045384365a79a4a442ec43438282483a19ac50d0df20d1a168c6910fd9044608883f884eb05042b38706848b03d475d41dd812a03841fb8aab0f2a2a82070c095001e025407086a70d7e08bc97692d914c644545de8aa715861bb41c882e112ce41dc47192870fe9038640e822e812f0e4c9564095812a4aa40704095ab6203842c1958f07ee119c04a80970f222df44718b3b0b524a444388b1e823f0f1456140eb86ca0cd416782b681c3119c04a958f02920774117409982a240f204ad5b1012e0384075808b012a261c0d98ceb1f5d025604b80e101d60fdcac78583012a022c948809915ba293c568856101ea3ae204ccb6714ce2c8c59f8a8716b9025604b80e101d6022c2c183f70eba4454967863f012a01bc2ea40958592025404c92350da20f8c08f8fb083fb11bc13a897a81d71a7c3ae83a904860c64362942f273a067c38c91670dea1dd2070c09701c256c40758987029206cc62180ff81163eba075c0e1103a2b1a070c0e12b1e299a070c09701c203ac40d82f9072608bc07f837507ba45ac2c18a5f164603d46398b6714462cc4391879881d7025c07540ff86ea1722075c2f901c208bc96c86ef0b064b3c88a837501d60d6c083865d01fe0f7412281fd2956456c2e4820483fb19741a181fd0b8a28640f180950131091619794f9035e175a07fc23f036a504c2529581221e1712075c13f05f203ac98681b5282640dc083958112fd03ae1ba83dd0b923fc2070c39307ee06cc5a58399162206a407093d11036288a070c98701d5025e07080ff012e09145a5426b87ba3e92122c0970eba18a40d9814907ba17240d4957b158d03fe07080970292038404b80ff2b1e0772102c205238a125a0f9cfa502a23b1a0eec7130f2a4a2455d8a5b162e241459940ff8f1e025e88a875d17be1a7c22a809704d61aec04a80990b06563c1fb92cf0c7e078c07f8ce281c3563c45680e0829351fc11740e181c21a7c3ae896b02921c4c38c90f12956471c8ad81dd048a40dc0f98bbe848b0f742e492270ed6246a0eed4ab22b61c940ee83dd00610526070869f0eba052439281dd07ba09148ad8030848b1c9406c803083bb1b0c44e82d1111619920a4c0e112d61a7c3ae81dd0d8611840a4844b05d5052614282c90d86091411f87b706720ccc3328c5d04da467430385870bb20524298860c8ccb1b0c48544618272456c99580d511164a320eec3dd0b920bac09c932b03b903869bc8afd0d4e1e44070947f15f1038634f8ab115f207e40708aec86fb08f41c982e306f9091612284610cfd197e9ae85450cab1134575463d8bc2113a31bc5ad167100ce3779261006518d63908b5c836f4c6c0db90b68c6714a449b4419804e107203ec41900f9189626f93f085f7090c1d489b71715010e02182fa8167010c05940218086008200cc0430031037e02180de804f010c013461d808618da167c043059d1496021852487c3010c1f0461780862432309c04312111846021890685db010c176456f808615ba127c043049d183602189028c0f010c47f45f9808623e22f5c04311ed179e02188f48bc3010c47845c5808623ba2d2c043117100a602180288b470b2c23444279b5606246bf40619ffe1b547e6404380c2109c0214195832a3d2218fc06f063d16661d4838c8b0b3e540c48e9089331264851457586761cb495f44f78e5e184226ac4d70ec20e12268c8df15f912ae2da85ab180d110e3e78bc480fb01f4255946b02624e0430686bb08864e02255d3810d7612ac30684438e921e0c22144ab8a0e1bb435d90ad247a12ac9a786690f064a2c2684443895619a40fc82b880fb1f749c084452356089c35d95390a524a5c295937f00fa12ac25684430cd202bc3de87d70dda181a24cce730932429a262c79d08d10bee0cf84c50d9d0126ac58b2f25e6130c1d8895f2392012417d8abf159610342d890c285f7)) (q (ReplayFast.packedGroup 6 0x2fc0718217020a1f6443e813b151204e40b481671592015c1008202842f0b2409d8a89025a089c7a3420180ee086c10b8fcb04023ed202bc5b700ae148a101c115059204b47a38eb91b7a02fc071813b151200ac30a84351ff9080613692a282170354a6040bf811a03c4100849d017e042a100c0f1011a053c16480d5064e006c0d7915b025a05a47a3832d06563eec14782b10401042e193814f197203c4046816715920b2424e810b151225a40cb844103363d1c147804f277e142410f8169006a12b40cf81c6821703c4046814f064e0ca42db849d00fe00ec16483190662042c1018f46821703c404682c926ea048c0a7802d025a013c085932b02d2009464e93f904361d0418a87b920121efc2748e090802500c23382631f690cc624e828f0336401a194c1b305910c6627a832702064efc7a3422789f2401a101c197200d07ae48c946480e7255c2c4404f809e01cc8ad40ef837e089c10186f903d6524421f80ef07d6107426d85e109650c56091802d086a0ca217ec5d123f50b7678f8ebb03163a9a114c22905b90a9659385b3169505360d9814d02f2339415282ea8583034429c810300b50aae74f814f1b450a963928030829b1d8c3b0814c83e7170c0aec15d0322063471d415d9c9a065c7a0414b83e6052c0ae8eb084332d2c1e683c50796285c55d93a9154106f685e849d1592063c6de81671d7105364b88cac802711a4ac5821905120b048e4833f16660534009869b2b1e005c1528553160a265455d888923b20aaa009c7130012472414480131f3e46b472280a71609004e6218b050026206434081bc829b086416091c900120cfc5998759051251fc34d82d5276232840a68b050aa62d144f08451267a2652160cb4923922d143428219162e17bc55d8b33160a1fb41d083ab2832296a10cd295142d06f61c8839b0ee22d220b2c947118505160a185650d0e11340b28397138e0514208915707861b8c36b86dd0dca534a0a2c165072e27944e3837507fe067c17e83910d0e051408c4165816e0b1c0b286ab0d4e1aa451191c9141d059605b82c7143a1ad435b8bd9082102de2b2844d0286151c34389e5016e271a0a2c23d0d5611342b281430eb60dd42ee8c110792146441783ff099620dc30d89ce812b0cc408185b1081a0592009c3c108a216ac0a28a3f0dc61b5c36e86e5146d00360658b2314ce00340098b63037a1a0c04a84cf170e2da407a83a125a610e446a83ef02821fb43ef816f1622069400c92da837b0ae4009c095019614fc1fb801307222562009c0cb012a0fdc53382191645003604a800d0572032c34e8a6716460b0447d400d812a032c1fb801314ce2c8c07a83a305aa10441db800d2a4d02562fb801314ce025406541499d724024a7c91ca812b17a44aa8b63001e2d9c04a862b0f3e27aa009c1bd00264ea40074013802606f45338b2301960fdc0a4831905830e4410ccb4b007f03d401f41498196004c0de83f702921a7422a853f14ce2c8c26785e9125a1d6458884510ac2261c5558b5d28ee15020a4c0cb00261a740de845504921d7435e867f08b6086400781491621086635e824911e5052606581bd0492004c34e875d0d7a19fc5338b2307ee08640a48b6284330fdc5a541498d52111cab184bb0b2222149018855093e102c973861f1a0605244f541bd84322b1a009ca6704322c8c26780cb05822b8c57386830abe0c540de86a11aa203d49698439002623541f784510fbe194c56641bd95ce157c34184cf0eb227544da9335037a004c468861f0c42114455f8acd28264e0454b884715a90c5629f808a8583299c59185e9125a0b045b4868b0282157c267831501ea4b4c1d0803f11a223545dc88670fbe13bc0b78515076b06942ec431588a20e8400942c18ec6299c59184cf0bd224b406585dd0eb218a41608315185a280455782e1076a30a448e91f527c10ed63b186291402133c2ee8759076a187c681889128f24d3c5fa43b585c21d8c3148a01099e1d649c08bf50e62243a18ac7590bd22c8c49684cf14ce0b0406583150abe4cd446888d324060ed40de861f1556211ca8a43b5923a4ccc55643158abe115434087630c52133c2f4892d0eb2274496988d1108e4ccc4f8934f13f50b0630c80ca843311dc0a28b23099e17a449680cb0ac24dc418a83b505c603d41608219007e27dc407886507ee12f44ff84ee876b11dc547831526e20dd41d680cb0d3a2c8c88a88fb15062a4401f431588ee4dc4591856106ea05142f4892d019611cc1da846f1fca16ac2d3841b151e2a4c5e98a6f14fa27348fe934f0a52041c4698a8b1fc23abc90184e90629106e2b082c113fa106c500447786ea051459180cb0ac211dc2898473076211bc53380f506ca3aba23bca6701ea0e4c01f8b6316960fdc070421990fe44a4a86821888e70dd4289885f007e1eb487185e527f511be5418c0f1826106e34189aa81972c8c57e83f50196106c21bc88310ce094a20dd4a115f9094e26785611339086626785612aa907562d38548837b106c99a40cb94d629dc06590ef08de2242065ca6b14ee032c44294a0819717a453b892d0d1a15741fa844d126624d4901884f26b611cca8b8219019610dc12981bd0fd61ed40ea886508df21fca50425394ee11ec54741d5899e15741fa877d024613b20dec1bd04a6) (q (ReplayFast.packedGroup 6 0x3e7414681f70fe6191202fc33b067a081402f82b7142101060178aeb25362c54020855b08d21d740af817705921c9403d4033802a00bc575929b162a01042ad846902821a743ba875d0066058c03e83bf17be36c489880c100c901f63928271246a44c44c94033802a00bc575929b162a050434e876f0eea1d747cf8271059244c400591cb01fa3e849d5802300660d4a020cb15008202040a080571ca606140fe4041802a2c540a0802f15d64a6c967801b26ea51947ea8b1f0e7a1924804402f802a4b3c3ae846700fa1a7c3ba88130596024c392827104ee00bc02080d926ea51943e181af01361024096808528962c542b281411ca63f2c7da8ff51d723f548018f47018610c407b4041836201f434f88130bae11a42b8804120c1020658a81411f5900be03e869f0eea024c13b82710eba1c9416581b11026094423392cf0aee02047678e61204a00bc80880f301ea00ec061821503b2413cab4822883b30fd41f981d8810315dc03e869f0eea024c16583a908ce005496780d926ea026c204808528962e0c7fa80811d7105f607a8a5c81274b3c03e869f10261dd41d482cb002a0b2400d937528ca05a41b7817d0aca024a0bed2cf00fa1a7c409877507520b2c00a82c900364dd4a32816906de05f41858a8886df119c2048577245a38240be8a8909d21cfc75c813f15bd05f623384091c120b242f38c9d11361b540be42cb80fa1a7c40980150eba4a44165430b8e7e2c7a165c06f045317542d141b180fa1a7c40980fb035211a207dc1a50bad01f603e81a508ce0054967822908fe03ec0d886d513ca29845a7913b163908a603e81a504520b2215ed13b162d08a603e81a9002a1d7411484690e26039a114c1a502ef00549e685d480fb01f42b2857701274a6458a407d88ce0054967807d011a02444f1809326ea4a44204922d13b5033e3ca89ea8127005403e808d00ae0b24898810080fb119c00a807d0126374407d86d520ad024e9e093371bda1b54707407d88ce0054967807d002a4b3c53089e503a62d3a03ec07d2782006c0f78dda80fb37440679010802b024c00a819f0ede19a4ad18391074e4c3c2ac92cf15ee2d3c4f28ac100fa2ce439c920b16c62cac889898d163a20bc32b852680fb2b044f2856504be0b1c0a2929516c61ab43598b571616049403e85d2824b2b0426e8b2a8127067c3b786632b460e441d3930f0ab24b3c049812502ee08a44e98abd15722b1c2ee9295065a2822114c559261e067c3b78663012604940bb8229162a276c591825f252a0512114c559261e568c1d38391033e1dbc3318093024a05dc2bb80b7167e08a446482d5138a2e0c7e542298ab24c3cad183a70722067c3b78663012604940bb80b713be02449678b350aee1eac23a912904762a7c5c18892816f0e1ca8489eb016e222446491d916e6273a0bbc78315f90496049819f2b460e441d3930f0ab24b3c3538b83029a04944f189db13be4d442d6829113cd04965c18091024a2ad455e8ab90aee17c4984887f08e904960488125166a2c543d58577222644a423a414d8ef22ac45778aeb262e112c83b85ad0dc20702049c19f0ede19a4ad183a7261e156439c920b0126275c5588aed0a362bf2049d5a3074e067c3b7930f259e475c20387390ab2024c4f189d313b627ac1fa8577078a1e44866816513cd024ead183a7033e1dbc334920b261e4b3c8eb84070e720e442ac875d012605941d1814d16462d54555857707ea099c866414d8d4e05342bb8229131a05dc55e4229965205de9009542829b08a455a4093812615dc5fb409382ee05345918b5516ce2cc44b68092829b1a9c114814d131a2ca2114c98d1625053635380910f561e4423a811f13222cb2072c6a70e5241da00ac0152b460e9c96780e508d205340b2c75d07b60f74173836112524dbc03792c70dee2444930864281cb067c3b78663170a00541dc819f2b460e9c9878559259e1d740a683db01ca0b9c1b0936f00de247c0ed8816829b067c18540e586de03943ca8a0281cb2ce456080e516c500560cf876f0cc61e2400a95a3074e053403481b3261e3384165822902ca00d41174229833e1dbc33485592b46153c37c87c9053a08a20a6c559259e1d741d1822e802b08bc2ac92cf0eba0e8c0d995a3074e01a400a80d30352411c2dc9048802b1c4c3b983a70ede1a7c335866325360054034c069029900563ca8afd158e27ac5558571002a015c15e8a2287571d743af82b887474dbc03787ca863304e418c43a18e66131208dc3af165501268c5804881ef046c07b438b91d62cf2166d1030599052e0a58bb2806f563c01b438980ae1272120d52b048103962c980e486eb1d8c3bf43678cb6151a19fc7c90e39037e37c80de86630f8c44c432d8eb20e2a195c7550c990ca62458844863304ec9c5431586361bbc1f0874c837b1be41c4415782ae2b220b6c1bd06ce05b40ab42278116089c11a428f90722f8210bc2171f023f940c590be842f12147ed81991e7d06ee0dd861d0bf21d4a02bc057042e1c94131c7630ec22e0a113c78d0525085e02b8cb90e49080e03785d8840304cc0cf87a4817f1b540694057817e015c6728358820b00d43a740e38ec21c2a05fc7f100af25a4164805702160634752814f1b51015e16480d5035e0b240d98115059204b47a38eb91b7a) (ReplayFast.packedGroup 6 0x1fc05e9373014902f618d930307b602fa052c32102ee257a03fc1b3009e174c025804f249a1d4c18d932b26ea006c0d7856f002e4dcc1d883b704861d3c38a807f07be0e3a03fc3b1076e090c06a8df922b20e7c1568be50425017612d805996722d8c0d18a60809f005c0d780d526ea006c2b781b3265656bc29491cb009e01641ed83df0ec6092403f83b7070225a497886610dd601742a691d709be19c42328be5057606fc014407f87b605dc190815680b356bc0b6804f036656bc1d8861700b9013e0d995af067625a200bc1af01aa4dd400d856f0366012c995804f0eba1c4c1fb880b12321d3c41495af002e00bc9d683cf28fe23f419d8698809f472c0d780d526ea006c2b7804b2656013c03f95af0ea61d3c38a858b1bf20164a1a8323247e473c05281672455029605c8241014e082a02cc75304fa2f4402c81b506b61a64915828b0daa090203fc1b300bb25a414385d2809f013c189917705de184c1db8761004e15342a5866908ca1bb426f8829005207141a3404f8ec203540d985532b5e15f406f8753249a14b430f82cd0aa20e1422380bd014a4ea430983b717ca45e4071822d0542257436a80f7063a16d45aa404ba6564dd40d9801b035e0dcc158856f01aa0174ad7896b00fe012ca4380272a46100402780bd8bf61a64116819112dd013e0d9948726ea009c20095232b5e01fc05293a90c2e013c19c93ed017a038e91580e3051502f64ae8661059a0a8a052c3b112be2e3457086d512b901fe9ba88c90f0e4e643c191c900124bcc02786630ce60ec44af924b08420a0c05284fd0235012e0d995af01aa02f49ba807f0cba03ac077804b02461d7438983f7273e070c41d81eb0b92379a091c3b112be089c7e0404b817a0354075807f09ea06ccad787330b6e012c23385830762257c5c68baf044e1b5443c81231d5d012e2c595af01aa01fc07780bd01d619740d993750eba1c4c9cf81c3107607ac02540ef8df20cda025c7130eba1b3c02582731412172409f8fe91d623fb44bb84e915d5012e9cf87130eba0cf428f804b292603bcab341eb8e260adc0ff92b7067a492c6fc863d1759070e38980d526ea013c19c83dd03861dc41d686651379070e331841681d703ac03f81b32b5e1d8c9d482ef03861c4c1fb947f273e096c41d81eb082216b44e241eb8bf606447558fc909d23f120e1c07f03660bbc3b180eb2b5e4dd4a88858b009e17f428683b707061364350830b2ae2059e0fb820b0b5616d459f40eb80fe06ccad7873326ea1a64915828b0daa03ac9d482ef02ce544405c804f06720a347de81891ec5059e17787630aa61c4c1fb947f08064e7c12d883b138a23f426592811106219c0b38e0b1b2e13a470b416788da02444ce89ca81d713d42db82931d7640146df812310f2119c23694631fed01fe0d995af0b6e4dd4036869924560a2c36a81c305263aec65e90051b7e059c21a807f1fca0ec41d6871307ee09443a5882910b63d242368ff725ea541402c883b06663fe407584fb0585070e36a876327520bbc0f582410e260fdca3f874b1076096c4e288fd03860a445a74241a6aa02e20f5c2ef27521d8c256852103d619cc35d838f0856461419c87132ae2038a0f5c52105de4ea43b186d5247e12bc5ca867d08ba0e341c7830b0672269ca70874501c651fc12d8411138a046c47e872905224a9451e40e3845a02e41468de108da41ea02ec1af01aa4dd400d856f05620dcc995805d03d645c408380e30eba1d8c33786790ebe0f644af84af06b634ba02ec1b326ea25a419d831305de544419c805d049e184c013854d0a9609044ae83b70ce2119426f802906aa11f4330405d836625a419d8313273225a42e9805d0a521984028433b801233a4a9188130ba6148401a835a86270ec44af81568617174c20084050b06120c38a8385076e0a041dd874a85ff082c58542cb9cd61b5473c42c394662e9c3008bf0818f26b4063816712890ac600d8368817f029433380bf171908a62e981b283af2d7c4ae8f64839f2a7458a41c7838e16ac4b141b19eca25245af41778c26075c0d8824317020dd442881cf02ee0ac42e88228856305dc2eb824317020dd42c541cf86ea06c40e781d705720a1e294806c8033174400c4229845a55a423542238af6494a0ebc223048621440eb88590719088e0e7824306360e3210ac78d14cd082e587878d162103de587878d19f203da0fbcb6312ba18da0f1c8bb08850766531879117a5073e0d883750bed06c6606878282ef30343c183750571058e4c3826481330a1c0b0807b028e0262023c20b0b76035c023415f89a22bea065c0cb171103de5d0887b16d903ce5aa8b3f1646406c57e409b8aae0992049c3dd07b61b0c930834701022e52001c583259e000a042c0210bad020615894d680fb1c7c952405f8ac22532020c02f15d656c400a802f15d61a743ba825b075a00ce00a8033005e2bac94d946526ea006c58a8141259e0104ab786491fb101060178aeb25360054019929128ca1a743b786ef259e0d4c020932b01ba04b41898223068d01069ba801b163a19240f14033802a2c540a0802f15d61a743ba929b259e1d74019804100be002c0378fa106163eaa02fc251162a05043ae82c90e4a09dc7cd82151c8a3aa41618a5516320bfc0e78fa106d60c9c02f843b0672))))) (q (q (q (ReplayFast.packedGroup 6 0x272452a8a5114ba133c2b091150bba14641d682392366255202fc04900061e74234816d03aa050422881a72316017c4eb811715e646cc315879f10d5017e37e85830bae0104a32856100be1cfc7ea41d5a316277c5778a5925b244541ce8719075a55cc59a91b30fee28520d3d18b0b564bcc4ef8aef14b22cdc94a92d9073a189c50a87190fee2cd20b6c04900061e74234918b115a2e0c08b92d9222a160c38c8391006605b402b90071ca616ac0cd818514b2057455c416d80061584ab98aa314b22ae459a88c90eb60b8c3418a15078256542f6882d09c620440b68602822f2ac45288aef15d61c1422885ab00be1cd441540038092000c08b89e72b1e075457c80e1034e563c2488b1f14c644542c1881d23160e445618b8316760b8c2d585610382015c75c91310421075625b802f03aa15fc1b284911e5a16ac59d41d5968e06cc2cf811e822f000c0248117034f2d1c0d9859f0976047e0d49058822f045c59d85ab0282069c57c911525da0e4408f41a78b5615941a19183113d047e2c18b1f0922158493a85d711120694a8041178afe00bcad88af88007000c59d81a7045e548c0244003800616b458691c916cd000e08b8049161a2b0c0ec800315f211348e48b670d4e047c0ea8b2d06861eb45e588e1154e1f4c3ee8b5883ab0754893913e83b347241174117822e1d640248b0d16b24bcc1178b67115a000c35389e7085e1a2422681d927521f7451c82d5143e2cb46878729133107660ec8b66822f1d6402485df0d4a045c9cc822f115a2d9c58689e70e4e000c344842f089a266450f82e50d860a6c1b280910922365a08bcb0d0d4a012408b91b3045e000c007842f03b32a9c89b88dd233e0d0a08bca1f154e01241e391c907be22b451c82d5212901262fb80490f2e069c02487970bee045c0f09295143e07ac55387830d722d640fa807d03b216ac0538495028207ce7de892b1ca907860248797165a17dc000849503d62a9c0f08117020616c48d985d9143e4efc05393c483d707849cc85f683c3012434287970bee2b0c0f088c9143e17bc58f41e180921e5c5618aa703c22cb41de80490f2e45d458f41e180921e5c55386850eaa045c2fb878323921e1c94a807d0d461ae458683b9143e07645ac8451047a0db2024c1170bee078402481d90bee47245b28b0f252a288405387830d722d6c3138787077207ac97c93991552183c40088a30daa215c3e041eb83d620bc442821c83c317dc8e485f725e607820f5c23d053107865978b65161e2d6c18085b1117e340427f88a28093010c02993990091076645b8b3c81ef2ea407b90db09d63cd207bc4e701ed010e26b876103b2553c4cf812d2626009c00e8043002d0766a91958b0bed057e06a8c5481ef1394792407da2ee15fcac5807d2a9e28ba03ed1770afe057c09684d70aa211943b0807d01ed057e8b591770afe135c9f8958b0aa211949588761133e01f40af81d9096e078a0eccbeb0e4a0a3c0ec80f51435075e0d9855483a319cc1108d05050106562e081f3032a39520e3c18d032238fa0e2ce7703123dda0e1c057173e3eb20dfd26f154906d6339866303a20a0a0d8c507091906060c08d9a82ef4a4405a405d88ce01720b6c737098d05a60d489888073233401c85a482bb04fc4c241578366263a08ac037278200f2063cb3f1696299c1c8803f164500360068b5480ff0ee43c3404b8272012a03ec027008501762c3802e807b04b402e812d027204cc09d811500ee00f46c08da71b4235a401681b30b6e36946d5873f0326368c53d8d9f0436034436a8981086a016c2d891e8807b06340c581b3007a04e4099813b022a01dc2db8e171b2e38446fa8d7f1c0e00b421a873f00fa4f546f7821b058101f608a807704a229ec6f7821b01a21b54924405d831206446d5403780964cac9ba81b3003606bc2b780d5002e01fc8e580f702ae154cad785830afe00dc03e80c70c8e05740b4829700ba2a920b4c00f0246059e34c86d5051505760ff840f0465031e0d886610246438c5eb4037806e44e40f7832f018e0fe49e54157a6ea123c967802f065e26fc57b407d802e01fc995804b26ea006c2b791cb01ee06ccad785830afe01f40ab801b26ea0574323866116be438c39d415d801e038e0368b3f0fba038a0abc69905161b545b1407d82461a6414586d515ee2d7c50e8b3900fa2c72091c1230b5a2cea091c7910c6d03de03f80170bed03be0538a1e81d703ac0538a230f162882075cb110f162c3a071c5ab0b5a2c4206fc0f523d502fe1c58b3e817b05740cc819b032638c2052ce53032e3d1a03fc0a5239601fa052c01726564dd400d92f30c8e012c0d8856f014a02f4898894b031a2b5a052c01726564dd400d92f30c8e012c0d881d72396029205ed2f30c8e1982052c0a5017a03d45eb40bd962a16ac11840a594fe16ac8e48a6c80ff006c9ba932b002e4bcc323856f2b5e26fc03f848f013b00bc57b407fa6ea4cac00b801b25e6191c2b795af137e2d7c0d9804b0a764a54ac391c90f06043c03f8b75014a0ec404e8169038e25a2052c0a5090d005e0d780d526ea006c2b781b30096005c8e480092396013cad7852900021e0c287810f098625a45ba81e1161501fe979820727320c4a027c74f0ea61c549798df8802f472c027801726ea006c2b7804b2656) (ReplayFast.packedGroup 6 0x265c3538391029903ce057808702820fdc389853f00be1d74017856501ee05fc00b85d90a2a03cc09188ad04b6256c4f140f783ee267a043d58f25da03dc2ec80af0a7e017c9d88b8300364dd40d280150aa6067c3ae9337024a252c324816526de045440681af01aa021a092cb632726279457b8171158103de00a855325da02bc02f875d0a2a174407b93b1024714fc5c185ad02c20e4407493e481ef4bb4ac780af00be2bf45aa8b2307ea133c00a85530e1a256c276814310d24ec44e9884f0b5d03a62d6888123b6197a057d523015e2cec59f95230f222ce2057c0af2a46017c1fb80e927824dd407b80150ba210249d8936f07b62cfc5779201170625da07bc0e900364dd41fb871300be4a44204801701ed03a63ae87130bb214a429988b500be03a49d8816502f103a6a9180af0bb214a458a83f700be0d942ab80e917fa2a045bf913b13e903a60d38264815f1d74ac7869f115a048c3898813002e49044cf80af07ba22d40bc40af82461a7c409805f2a46563c38983f7002e17642989569133e49043ae823f059e02bc0ed80e900ca239c14040e98e261d7493c822b297e248c5bd40af82461a7c409805f2b1e1c4c00b85d90a624904167823f133e1d74a0681db00ca239c140917901d206ec25280af07d1005e2e88115002d048ea9180031671045609c874e81ef0054020804b006e04ec9b9864901ed034ea40945b0ced02de96a863880bf073489c81150d2e51f4ac78391259e15fc2c1805f01a62bf459f80b7158d034e5b1805fa59e0454ac781d503b21a5ca3e857f0b060a4c02f85d12782048c9b783db01a636dc7f880910b5a2de2091caf702464e1a02fd2cf022a07340ea81d922721a5ca3e83910afe160c2a981e1099e04944cf8af702462b04226823b00bd0786967811503aa07642bf8b3883b31a5ca3e92cf0afe160c2a986a703b2000c55c8aef170626341e28171164a06944cf41d98d2e51f4967857f03b21b545c185ad1ffd076635391390d2e51f41c892cf0afe160c5c1814d0b5a02446df8ce11f99075608a958f259e15fc4ef81152b1e27ac08a869728fa563c4e981152b1e4b3c2c189d7039a133c89c839125aa50420e6c1152b1e276c34b811528fa2ad4967857f162a160c57582c716461a9c58e411583fe4b3c2c186970e32079c04f857f03aa44e41d681cd06ca082c08a81d9012207820ecc9df03b2272208ac21114b203d408a8d8302f607aa108c1410b5a36fa105c58315fa04644f541ffa59e0d942bf9139075207fc5638ab917062ad452585ad048907fe89c83a903aa0e44967857f0b0607fc57e86a7029907fe967857f227207541b283910aa6082c1e281ff162a29542d6837a83ff0f1410881ff14b1084609f80f502ba3aec0d2806d041f267c001420b827e4b3c2bf913906ca0e442a98b23167e299c267950901ea220c75a860510ce11b44ce41f78096202a0eacb6303aa44e41c892cf0afe160c2a981f714d2293453f8a7303ff4b54a8441f7a7262b0457b8b390c6e0dea08ac1151d524f046c14115822a01ec4738d8483d73aec6cb81150fde01ea0f0ca5115de076607a81410b5a3aea0ead13907524b3c2bf825b0b06298459c8af7072203844f241a78b6616b459240e18122038207bcf0101ee000c1b8417d8aea076c910891482db06a459940678e521334033414989562ed42d68bc481c712645db86e881172cfc3c68b3c80fb2b1c3c68ac480cf1c44965405f878a42ca024c053008500ce0e9883f1022340c18383050c5e18b4170917e803f01f4107400380061e74234803308ce000c024805f0116038c033836502824bcc00f9139075a46cc16a894b0162028462e8145a6ea006c323401fa5e618fc5a6801f07fe0eb47f3401f86ca462c8d9801f05aa4d440be89ac80cf038c8c5846706ca019c8d9939905aa27141b5896304b9038e8c58467115a038c5c1836514b22c548e480f513663ad2071d18b115a2e0c45880e32392294a071d2f301c622b40a291c915650516415912a81c71c848f7408b80be00cc001879100921afc533814513d62c8c01780f50afe0d9459f88ad01162b1c75d882b01c618d20a2c05f00061e4401980490233299c0178091073a15fc5918b3f01c303d4497405f8066000c3c88049002a563c2bf805f13d62c8c59f8091070e176c563827f16a9017e00a857f2b1e067c23393b100ce017c4ed89d3028602dc9a883910231019e55188c923922e0c16a89c513663f1a02fd2f32b1e4ec402f9295272e2ad455f8a090bb6177c55e94670659017e02f80670d4a0b1a02fc8c9028a097a019c00300920e8401980152b1e4bb42a9857f085e2bbc4eb8aeb25e64ec43448af5156208ec0a191c911d22ba2019c04900061e742348791006610bc53380e125b2160c59189eb0e32175c07a8b5512da4dd400d929103a619240f78ee48067000c024879d08d2462c02f8033022f47245814033a31605b44568b83022e4b642c1871900664724583856114a618ac07a814882db045c96c91150e320e441d691c923662c1c52989d9056621aa08bd1c915d1017e02480030f3a11a40b681a703aa050402f92cf0b060d94575824514a1017e00180490f3a11a40b6805f25b229444eb8af3073a18ac3fb929512a9017e0b684e1000601243ce846903aa050422886a900be)) (q (ReplayFast.packedGroup 6 0x1d942db82b9047a472458583c10d6e167c0539377105e21542b9881f0c9e128c2e693d0804716dc1d58765057208340cf82e706c224a49b784450066014c011817d0a6e0d1c09b823704421e0a019c5b70f3608343b282b9075600cc494861f12fa0c9c59c91c925e62c2c5ab84a1019900ce9b7836105ce0e4418f40238ec2067c02981db28910046020800d006600445a38b670352008c0ab8b3a80470104006803300222d9c5a382f90b4206a40d980b5015d005e24b8b1c802300cc006805d0d2e44e496783910022005c0118b4b1576551c3ab82e3027e0f141bc882d102212f41a687d503f22d0c2648b2680470be40068011036600cc0d4803f158e2c8c09f80f5004500fe1bf81a900ba4b3c008855322720e4444b83c502b9008e75493cd0a79005e008805d259e154c89c8391001a0be40d98033018e2e0c01181a9002d008e0068abb1666086417185ad03822c5a008c00d05f2008c01f8b3302821c4c02e947f00ce16b412d80f500223aea01fc0230e260174a3f806722721e5412d8391007e2ce2011c71300ba51fc0338697001a0be40d9928903ce027c0118b17035227a404e402385f21c4c02e947f2512008c033800d036603d4058808701222782058c0f50e264a240068af1012306a42d08ed0810f03d417c871300ba51fc94480230d2e079c04f8033012202c4a828d97001a1c4c04382f7102902c638982f9001a4a74ab38ccd102a021c6cb409d8b42374a033d1390d2e003417c81b30066031c5a581a913d64a2457e8b2303ce024407a809f1b0a008e2a180fd00462eb202ec00d036600cc02e8b63168a06a42d08067072202742a980b128fe4e4c560815d163902c600682f9036601745a281a9169e00cc5b185a100ce02743b68713075a27940e9901301a652040f786d903f201dc55281111655027694d809c80cf265c4f2839d20790176006871300ba265c94180671682278415e8af080cf01744cb800d05f206cc38980330eba039c03380f508c1019e0d48ec5073a033a02ec00d05f206cc38980330eba039c02e80c7169606a45aa8b23251203d4888893d15f901763ca82f900661c4c3ae80e700ce02c401a874b0c3e00345a08b1701ea0304840805d16662bc40a0935d034622140ee92031a062782060c713001a4a2488884131e4502c63898105006a003405885a10b6a16b45828b33082a51ba058c713020a00d400680c7169651bc20a839880cf00340198067010f0a942cd85a11661019e00687130066021c944806716962d5457e8b23166243cc25f851710ce22342e74067801a1a9c3ca8b4115e22c5c59385dd2276019c4f0947f1575021e00682f9036600cc063826511ce00340d9807b0f2a52e2019c0330eba0be43898087136202c45c1800d00121c4c3ae87870f064724ac4866302fa01945d280c118ba032e2548b448163010400682f9010e02c4561813f168e06a41c982e3163e12442b6837d1a32268450f40b1801a1d74389800928ea4724073958b03b612d404dcbeb11ce2702043c2f9010e00ccac591c928fe51d400681b30aae12d405a8bea806701040194087801a010404d8b5f168a2ce4a3f808713c9026e00680410eba026c5a38013164e2ccc389947f236605040ed93990d360b5455081031e79026e04d8002815f1244768409b835246cca3f809b015e472446040af801a51fc8d982d50136045c2ca81b3204d026e00681b30082167c04d8b3b035251fc8d982d52a52409a04dc4510976167c2ad8141000615148d9947f110a21543e089c7010f0e7401f825a80831ccc006804108d101ae0068c7b239212d482c405f801a06dc81840418e6601042ca800300bd01060d4800d03661ccc02080031639017e4ae8b3880830be407a8bff1da24f3482f402f97063eba00bc5a11f5d0036006918b005e005c59c402f802e00bc006875d00821c4c1fb80090c661764920806f116a0994a7b806480832c74020809d16be1c0c2b084cf005e017cac781411ffe4d74441886700d603c436d84f31b7e11b457b406b801a4bcc5af870300d617641328515014213b405883ef134901ae2e893c1266e051480286991276402a02fca61005e0be407a836502823aea020c02f0b0601042b08141200d00be00b800d0b562f6200bc00305ae003601785830082005c05784cf005e00340438561028218e444487e10f224e2488a83910b0603ec0b74017802e00ca017c02f001a02bc0a085ad00d63f92017c00d015e021c2d680170a7e017c017825b14aa0e4c55a406b8722003400b8087015e14fc02f806b0752096c04d80cb0b5a201a065c0cb13c6038452e40cb9106219c442884f089a0fd440482531391026e267833115f229444eb8af30ac203d40e98639110a220c9018867102218ec681406b87220034057806b01962ac42b0809a819702bc043800d00d6133c29f805f0196292c55e83f5170610dc9f340cb815e0034035855d013714fc5c180e880d72bac55a8565028603a2006c087015e017c006403380062d7a017c00316be2bdc5f98b4e802f021c02f875d0e26039c1fb8733015e03cc1288033005e046400b85ad01ee026a019c14101962944575894f12a62bcc57b85ad0e1e0e7407a856103a6197c442888311121fe43f0806b006605ba079c08707ee02bc29f805f01e6032c4eb8af7115a) (ReplayFast.packedGroup 6 0x17403386cd0daa1b243f7848100120034162805f1706310c7d440678daa00240068b8302da3ea202fc3970476000c3998007002200542a987ef011a00343b2875d02860d9c4a58fa91ca23f7c02f882f10621fe431887df04c2114c2288173039602a4078891f0f8a1f1c41088bd027a3f4c18487490b3a14f42658aa111da1e8a02fc1430306484202ec009001a0a4c0654045802200540cf8009001a01ca01cc00d000e00e40d489e118860e5c004816d002200542a9800f007f2c5c26780b7007e2d2a01cc00d00122e0c0088dad008a017412b8f9b062e0c341648ea905ea154c090821b007211a40018169167100e61c88011033e0be400487650e6604141ae8827114e00e459c8ac10f422cac1e28886807300440cf81050e660e4402f8795007200440cf800d13f21d3a02fc009001a1d9455d87a316660394593405d800e00340048b8313c2001c004816913bd0116022800d00122562022c00700122e0c6d68fa304b2000c4f2402f8e26001c9ed80db1a3e1a7494188350ea607e4017403f801a1c4c0d980070eba4a54009869b05aa076c4214039801200342b481a901fd004600681b3007200440a08168802300240088a58806b00340048587002900ce0039310805f001c0068032800f563c4568006801f0034234400780ee00340d980070012004452c803914ae163c0174007800e1bbc9c8958f000e1bbc37c804500ee00340d980090752003c0098035002205a452c403580122e0a007c3a9001a06cc004800f04e200d44c38faf204e416436a8292806b003c473800d0366002401f936b00cd003e00681b3001e00fc1758083006a1722022c75d085100fe1ee83db006b113c17882f30bc1003e004800d02c5001e0078035001a563c03b81b300264bcc94a8007227218fc2aa800d26522f3416d89bb00222982003c00d001e06cc0098009075215540038293095100d600681b3001e004c4cb80350aa9003e02284db001e1d7403f400fab1e011426d800f0212041c1b1400f801a11a403b81b300121d741b5800f206600fc4c3926907524c1c12d8bff07be15b402f86290b0d003e0068077036600244b1898f001d00fe1b583db007e40b2022d58f01fa01ac022805d001a00242c381b3007e081202ec04500d6563c07e83db07ba0034004858703661a7c3ba805d0c7a467413b82c880bb00340d98009130e25ea022c06b2b1e01dc00681b300121d7402e83dd0c52011202ec06b2b1e01dc00681b30d3e00243ae822f11f600d402e86290b9209ac49c897080ff1c4c367406b84861662033c5c9170609aa02ec00d03660024022c987005d00e6006801114b500ce8968044801300e400695b1001200cc1cc84b50366047a020c7952b1e2792019c039001a56c40088a5b096a00ccac789e08067003401c80332b6201040048b4b00ba154c5828af10e26448c42488d9225220f49ab911315422c9c3fd8aba80bb0034008801514b50026020958b0eba1c4c0ed80092b62003401c805d096a2d1400093730016026a02ed5b100660174ac7806715ee27941fd86cb1581019e020958b14e9017601c95b12b1600445298a5114c2295452b80010a2e165a020c05d001a11a4033800d07ce0b640d9804080cf01740068469002201ac03f879300cd01fe006846900ba01ac0d9803300a606a4824841f07b501ae00681b3035201aa02ec00d08d2004401c83990b36167c5808a5309ae014c54c848b060644aa026c67f0496091c2d240338066184c02e40418352417a019c04d006601741d3807f0081017601983b90f0e020a020c041001d00ce00681b3009a00cc26b805c80670ee401987870c2e172203bc00d002204ba019c3b91192185c0268039001a1d7400880331336014c0d9802708d2108c4a080770352414c5068b3080ef00340d983c5157e2acc55b8c430bc500ce0198066809b0ee401c875d0e261e1c03b85c9010601342a880830b920ee401c84cb0df2135c1a5808716220ee41518b3116ba019c20686af0e2d021e1dc800d078a24fc0088ab3156e292c55f86b31095013633e867108ca118c0fd8611009a137c367408384ce2e6a03bc3b90c2d019e0088a6680830f2c0088a46807301dc02080670ed600340d9875d2206076c0bc803900ee019c8e4845f01060f6c1ee936f15b5020e020806727e201dc01c924d183609a43ae91030ed6076c013876d001a06cc2c08011074e093c1d48c090aae547c0ad82650c1616f453c403980ee1d74881804100ce1dac0ed800d03664724008829d0e36020c01c83dd074e0bec16989af108500e602080670eda160422f844f014200e2041c041001a019c03b875d22061dac0ed81b302f101e609888b480ef003488182d9010500e622f803880cf021c9d88087001a440c0338ce50366472431280f9026a0bb40bc807100ee01e4049408780ce189407e406780ce00340d9828480cf239c033802722060222033c067001a06cc473828480cf019c006808383ae11a2033c4712392019c041861307b9020e00681b3010617240a54083837a100a033d1c907be01042c0801100ce1724043808325fe250c5334087801a06cc0c34067801a06cc0a5405d801a0b645024041a392004400a800d14b60fb4533403f8022299c019c3c51495008e3cd802323922c2c2788aa480471e6c0118a61072a))) (q (q (ReplayFast.packedGroup 6 0x39c06680b7009e01445b1807701661f4439484cd0e12157c1f8839126de4a8428a80f124ba015427794490cae21941dc8780816703340598b62809f02dc595804f01724ea40668b63099a01dc25880b725e21c242bc810f154a040c394807714c20b84842832b16ae21cc281840b269a04445a7410f80ee15e426680cd16c602dc02792f1168a1c240878021022a47f44f283a5280d045655281030e52234443791170a01043e02780b900ee2a9408180cd16c60f2c39484cd016e4bc40d28613074a279443a88d1119621bc46c87e30a0620f40d0840b1616028c46d40b9819a043c05c41118bba1a2c1f2404f809e03345b180770e120f140738579073604fcac188dd227e196432591d316dd043e0668b6300ee0f3408780e70982237488587da821f03345b180b700ee043c420404f819a013a087c0cd16c60f3426088dd0f522d14a438af700ee09e41c88613158103360668b45016e01dc0878be70af24bcc5f78111273246cc8e4895d154a28cc5d381f5014e0454010801b277a081c734411580ae3a4a088c0b7021e2d140668be700ee2b4c94a8a330bde1a44a438aec821f4a5407c87830d4628748e48b0b25e601dc3c384330af20ee438485b1014e2b0409f95830bde214c327936116ad03e68e491b327324bcc07c40cd8f0e0ee426780e70b4e03349cc91b323922c2c5528a1d08a2029c0a08926819b039c3c383b900ee09d43d688d51582157c384839b0199039e05b8b2a819b4db430440b780ee02dc066866d01ce2982066c0cd16c502de0668b4501ce2ce426b8015133e02da073c0cd16c6039c03b8b45008615e455280cd0e122ce45b184cf02820fc4843839108660b7c98140cd968a4a548e492f3019a010c50e8b0b037e2ce405381410b5607ca066cb45252a28749cc8ac123922c2c4be8327008a1e1c1dc84f500ee1c2421984b9019a2bdc8b588b681cf2d1403b878b16be14a49b740b3896201da056c529002a012c926409f8042034a037c08b0f362d5a026ca1d0f36285a007c00f0de21c9404884df015a01340bc925d26822fb437886ed00dd013600786f10e4a024426f86ed015a013492e934117da01be0ed8468809b01a400786f10e4a024422c802709be1be4037804d016619fc04f805f055e0f7497991c903a2339c0da8346816702cc04f406f80d21a8404f40678e4a03bc0338284809b0ad402640678fe20e44392851d0fe2019c25487f100de1764007846900164932033c7f119ca1c940aa8066811b15ec073807d80fa15dc04641098cde19ec89e40db81b60124003408f81aa023a083c715033e176418c801b26ea0da423c41018dda154207fc5792aa503ceac980010ba5029611281c7014900fe01f81fd0322070a00bc1b30162005ca0c8763033e00349cc81ad01e5005e0cf80b1036650643b18617001a0f4400b81ad0fde019200bc1a905d250643b1819f274e0f4416a81ad1086005c08d85170b36417c19f8264808b1e1c294804481fb029c2cf918681f74ef42ec4045808a176207ccaa5143a2d5c585809583ea1ac404a40dd81ba508a017c2bf01aa036489685d10f92152c948925d005e0ca452280af00da089207bc0450f0d03d6136807281e746cc16a869b108503be0f483571fc9001e003814881d7001c0f140e9800e0bfa073c00704450396003822681c3001c11a40b9800e02e206dc00724a5034e003824c819f001c4af40ad800e02b2065c0070f09031e00384a68183001c10440bf800e544205bc0070bed02d6003850a8163001c8dc40af800e2dd2054c007244902860038b52813f001c1d9409d800e2aa204dc007144102460038588811b001c5f1408b800e2d6a044c0071475021e0038b0e80ff001c597407d800e2e5a03bc00716c101d60038b3c80e7001c1db406b800e2992034c0070b19019e137806702f60602033cdab02ea36fa02fc00707610176003858a809f001c03e8ac0808b017497991c9252a019c1eb804526de4dd400d805f24960c94027406780ba4bcc8e4939926ea017c9258071242a4c4a022c05d25e6472494a81a5008a51bc9ba8418808b000c022405fa6ea5304925405d8276452c00380670ba2561c29491c9252a4ef43c1810f00ba01a402f8a4080d31d9c45b8b0b0a6a2872033c5290005017602e805f16722c2ca6e853480bf001c5ed8b91178230042ae853480bb001c51a8a2b145a29041688a24808b2b0459c8b0b0d8e2872020d3ef003d00fe73081011ca633944e14039800e03ac0774035800e02fa019c007011500be1008364802b00dc2958a948023136437685110ac61d42007c0070621003615c8007800e00d40084007802255d400681b3000d00268028f33029e385a003c04500120054007800705aa4a540198007001a190403a801126de00341ed8068802b0024003800d05aa005494a822e802b0054003800d001200cc3208075005e2fb200ac009006600343ae82550aa9002602e80390022000c00a8009008200fc9b98045061e172c0a385c6807f00343ae89f900de2d42004c05d002a1e5401c8009167e2b1c0a18040802b004400a855300ba000c0038009001a278455d8b33072e00fa02ec039001200341498b4500833e7c2e68fc6807301740038011002a067c004800d00ce00e44f089d30082050c4f5853d13f201ca01cc0070072) (ReplayFast.packedGroup 6 0x4ec028834701021f74036924d002d0086000803906a200849d6803a8043000401c835122e5005e9f8815e801f098c65e800f0ec21d7c379876300024dd400d801700e2268c096813901260d6a00bc75f0ec60f6c01d86f1265606bc06a8077189e065c643400f8002003c69b8cbd031e062c631810b192d003e000800f032606440c68c8b0216315a007c001195a06640cd8c870216313a000c00f00021d843af8763001a008c1078021013e038465e4001801a176400685d7002e00040188065001a15f403d80f100a21bdc2128022802f0004032801f0076004c00b401f8262009a00bc05d000201940148017003e4d042568521247e009421e86730df500a6098803b004f067c02f88b4803f0034000807b01e2019401880172642027c9d4803504ca026437b802306ee2392000c0010406003200ec52900a10006000801780fa0032000c7250002005c033817900760e04028801d0046231462e401d82f200342ec80230a6214cc0098c5d07be011c06b9420802f000439282850076003403980510486005c2eb85d900464c849a086f700264ea400e80ed1166049c9f8809f1291005e0bc801f071d0006000800f8bae0032000c19f001a176403c8725000205e4006857d0bb2008c0018c5d084a14c40354001801a02142ec800f0002008a007c0d304c9003600783ab19ca005c051800d21021c940488388802f0034048800d0366420401f400f801a06cc048908106b1003600b855109be135c006810d0aa21bb49238050801b003c009800c801f005c0d980650a9a1d840078066802f06cc22f8761002e19c43348065009e02ea00bc08719ca116404480170076014c086947b00e219440344017804e1194014808908b2185c1a081c9002e06cc3098ce500e609dc03440898162044a043c0ed019501a603482c880ef186c0cf835f0682042201cc0bd032900d601a80eb028200e472a4075806e04b407f80a480df10b499581330c4501ae4b982a72755017e0cf81b1043d016610a806a809f4a54006403b80b200ec03a805f0122013a02cc03b00ea01dc067805f009e01640779131010e1d7c03787250911021e04f807d841e008a03bc03b00ee017c1424077807644c4067807700be07a203bc05f00b300ec067903d0076033c3f2803b279a176402c404f8076033c28e816b02b244c439288c68077033c03b804f00be00ec995812d00fa392c0c68e3880fb06440cb8f3e8077033c02f804f0096021c01d8191032e3f447e08f3f0436030c8988eaf005a04847ef849b0b7e1b548f4843500fa3f82043c0cf00be01dc1658022809f033c0278077019e017c73d81891f0201fe096803680ef008c03f80d505fa012c0678003249a021c027804b00fe035417e8003249a01dc9de815f252a0d6c056898680ef01dc025807f01aa0bf4001831b239206cc00d9375015a53040494087810e4fc48e480e4810f4ef40af929501c901fe114807d827600da03bc0cf00be00dc096821680b306a402c80a880eb1d840bb805f019e0a14392809916ee0614037c1e90bea44c4392828480b32aec011813f00b21e1c1dc8a5b012e476446b81f1162d01665a5878d0045013e02f8fe4809b15ec03e40458026562200fc2ef2829004e026804f00461e1c8e493990026562c00f87830c260004979802700364dd433186710202000c3a5874f0c86012c18684488027004c1e98075008901363c383d30099013e8d9804f009b004c026404f80b2013c011405980ee4724022c013004601fc03780870282022444487e9142e283c3c393990b560ee450380450002284c0818058808b011401140898026008c33a82751452011451340878026285203fc013013501160228002809b013404d4077802601dc8d98023009e031c1a4808880ef004c8d98075942a159c04d405587a20bbc05f40419ee63f340c48e728027014400991c905121e1c01181ed008a0f4402a8b011532040c03a801f00824bcc9df8895161207d47b086d51ebd01d602291c91602040c011808703da1e1c1dc8b030b4e09d40a088890fd201661da819c80ab01443c380a700264724144802303da03ec02283d125e6176408380dd0e9e124c071915b058a248436a94191d1e16c44ee40138f0e0f448e492f3002601545828b43154202545934055a5e61e1c1e880132392008c02c80550046022c04a879b00fd004e028878723920f441dc8023002602dc05c80b303ea027427b909b08160bdc03a80a700de021a03ac0230d560a54402885700b201dc228879b00ea135405040b980aa008a05bd2f301171e6c04540b38f0e47241dc81f5013a1b44911409d8d56228c45288570f5e03f402c40778976167c251406f8f36008a02cc79b010d01563cd809c80a3000c011404f8afa03ca011cb1d00a2013c2db800d1656008cac58b388047013c2db800d00ee1e1c01183d1154a01545ab872f0bbe472458583d3143a167cab18451035622140dc82e113ca50645304055809e16dc979800c8047013c03b85b7001a2b0401185f31439014603b804f0ad616dc384820d001a1e1c1dc80511582008c50e83d5154a0ff48ea953b0bba177c4f280cf169e07940374051809e16dc07c800c809f01dc0668b63009e039c0288aa50fa20fc42af812b07220164a4f8ac080a301440668b6300ee1a3c0278b3880a3)) (q (ReplayFast.packedGroup 5 0x142001c001001a002c2e88003009201fc9f640038002003407b800b0ba2008c0038005031a064400a80091776000c07280ad085a041403740158002003400585d100a20054009d36f00fd002e006800b003a174a005c005000e002c261952b0545002e0058013170500460a78d688017069c29740099c7a1b5471b4005800200146729375025a006c2b7932b02ce008a002c007000a003c01c8725001200040a787f105b900266d5818b1c0d0016003800f00020014004872501aa06bc0aa803c80130014003800102a20554213882300310016008800100364dd40028009000e003c00685b70016109c06c88230ade456c08e8019038a00b40a9873f014a115c00b8f811c823e4413d8435018a0084020821b01be007a00bc45701b216dc0c48e7b04f6005c7398021855209c4a2740178e7e005a005c01100020024003800f001a16dc015814f003204cc99580370082018c17c801f0016071200fc00502521cfc10d835d002e209414f8f90803338bc0c48ea68023000400d80050012001c007800d0b6e1c9406a87f106a229ec0d7811d007a00ac5c7814f0d323a9c064821b05161cfc21a8010802f086c09481891d1e10d4068801180b6040c939400980a2000400d9375001a00242e885250a5200bc4b44009800e003c0008011002e33940044017800e003c00080111f2a00240c487f11d21004600d93750ade1c940968584800f0144011800700c2001c0088001266e4cac21693ef29d20c540968133068a005c1ed80831fe1005ea0c838d00b203d44bf4011800e000400d9375002600ec0cf8051004617ac0304007800e01140088007001a014400a803907be005c03684710545005e02185290046174c019805d0b56463407440158002003c096880d033e01fa008c051000e011400080d5035e04ec1a8810b249a023c00b806c800f0004003800f001a01fc008801f0ba5004600080150019001e0088001001a001c00ac5d126de0142003c011000e000406a81af02762924572800f0e4a015c00c8511002a02ac1a7401981a6069c2b38b3e800f0044052800f0002003400a948701fe001c07b941d039e03042d880b4800f0b9c0cf80d3000e14142e94015801a02bc2bd84c32a56036c02640118002003c006803b00aa0bbc010805100220054a43954f003254ac04680a4803301442e88037009649343a983852959005601d80510002015400680ad00d90046010803b00aa009401d805500a200443ee806c8023008401d805500020034003835b00ea006400a804b00220cd2012c00d00a2553c15186bb292d008601d82ef275201540108001003603541a893bd035e) (q (ReplayFast.packedGroup 1 0xaac7518a7b0daa3a6a001c0010016008c0038005031a064400780030072002499593ef02660aa470d81df0021000e0018001001a002c2e893bf0026) (ReplayFast.packedGroup 0 0x1c002818d0326000400d80230006003c392810b0fe203540d7803d029e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31232 : (runProg 6 (evenMask 217) (s31232,get4 s31232 0) p31232).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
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
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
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
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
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
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h32 h64 h77 h78 h79 h96 h104 h106 h111 h120 h123
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31232 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3539,(R (R Z7386 u77 77) u104 104),(R u1 Z5 1)⟩,⟨Z964,Z5192,Z964,Z964⟩,⟨(R Z1760 u106 106),(R Z5833 u120 120),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2608,(R Z6845 u111 111),Z2608,Z2608⟩⟩,⟨⟨(R u65 Z202 65),Z3735,(R Z7621 u104 104),(R u65 Z202 65)⟩,⟨Z1125,Z5396,Z1125,Z1125⟩,⟨Z1959,(R Z6158 u111 111),Z1959,Z1959⟩,⟨Z2753,Z7009,Z2753,Z2753⟩⟩,⟨⟨Z493,Z4162,Z493,Z493⟩,⟨Z1305,(R (R Z5599 u32 32) u96 96),Z1305,Z1305⟩,⟨Z2212,Z6450,Z2212,Z2212⟩,⟨(R u57 Z2948 57),Z7120,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u15 Z712 15),(R (R (R Z4455 u32 32) u96 96) u120 120),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1474,Z5691,Z1474,Z1474⟩,⟨Z2382,Z6731,Z2382,Z2382⟩,⟨Z3237,(R Z7254 u111 111),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3583,(R Z7428 u104 104),(R u65 Z30 65)⟩,⟨(R u68 Z999 68),(R (R Z5245 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1816,Z5862,Z1816,Z1816⟩,⟨Z2667,Z6888,Z2667,Z2667⟩⟩,⟨⟨(R Z280 u78 78),Z3789,(R Z7667 u104 104),(R Z280 u78 78)⟩,⟨Z1160,(R (R Z5436 u32 32) u96 96),Z1160,Z1160⟩,⟨Z2000,(R Z6245 u77 77),Z2000,Z2000⟩,⟨(R u117 Z2789 117),Z7046,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4262 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1338,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1338,Z1338⟩,⟨Z2266,Z6526,Z2266,Z2266⟩,⟨(R u57 Z3001 57),Z7148,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u15 Z730 15),Z4528,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u14 Z1519 14),(R Z5716 u106 106),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u15 Z2411 15),Z6753,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R u64 (R Z3286 u32 32) 64),(R Z7296 u77 77),(R u64 (R Z3286 u32 32) 64),(R u64 (R Z3286 u32 32) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3642,Z7454,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1056 117),(R Z5308 u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1859 68),(R Z6006 u104 104),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2714 u120 120),(R Z6914 u111 111),(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨(R u4 Z339 4),Z3841,Z7749,(R u4 Z339 4)⟩,⟨Z1181,(R (R (R Z5517 u32 32) u96 96) u120 120),Z1181,Z1181⟩,⟨Z2046,Z6294,Z2046,Z2046⟩,⟨(R u117 Z2847 117),Z7070,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u15 (R u14 Z603 14) 15),Z4373,(R u15 (R u14 Z603 14) 15),(R u15 (R u14 Z603 14) 15)⟩,⟨Z1384,(R (R Z5632 u32 32) u96 96),Z1384,Z1384⟩,⟨Z2316,Z6614,Z2316,Z2316⟩,⟨Z3072,(R Z7179 u77 77),Z3072,Z3072⟩⟩,⟨⟨(R u65 Z843 65),(R Z4714 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u15 Z1567 15),(R Z5748 u120 120),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u64 Z2464 64),(R Z6777 u77 77),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3375,(R Z7333 u77 77),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3694,(R Z7483 u111 111),(R u68 Z160 68)⟩,⟨Z1101,(R (R (R Z5348 u32 32) u96 96) u120 120),Z1101,Z1101⟩,⟨(R u117 Z1913 117),(R Z6090 u111 111),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2736 53),Z6942,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z387,Z3885,(R Z7819 u104 104),Z387⟩,⟨(R u57 Z1239 57),(R Z5582 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2131 u106 106),Z6354,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2922 57),Z7091,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u14 Z666 14),(R (R Z4434 u32 32) u96 96),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1424,(R (R (R Z5648 u32 32) u96 96) u120 120),Z1424,Z1424⟩,⟨(R u14 Z2355 14),(R Z6692 u111 111),(R u14 Z2355 14),(R u14 Z2355 14)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7221 u104 104),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z901,(R (R Z5120 u32 32) u96 96),Z901,Z901⟩,⟨(R u1 Z1663 1),(R Z5787 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6815 u111 111),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3458,(R Z7357 u77 77),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3546,(R Z7393 u77 77),(R u1 Z11 1)⟩,⟨Z969,(R (R Z5222 u32 32) u96 96),Z969,Z969⟩,⟨(R Z1764 u106 106),Z5838,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2613,Z6859,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z214 65),Z3741,Z7645,(R u65 Z214 65)⟩,⟨Z1129,Z5407,Z1129,Z1129⟩,⟨(R Z1971 u104 104),Z6194,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u53 Z2757 53),Z7018,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z535,Z4182,Z535,Z535⟩,⟨Z1315,(R (R Z5603 u32 32) u96 96),Z1315,Z1315⟩,⟨Z2224,Z6462,Z2224,Z2224⟩,⟨(R u57 Z2952 57),(R Z7125 u111 111),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z4459 u32 32) u96 96),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R Z1496 u77 77),Z5697,(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R (R Z2397 u78 78) u106 106),Z6736,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R (R Z3263 u111 111) u123 123),(R Z7266 u104 104),(R (R Z3263 u111 111) u123 123),(R (R Z3263 u111 111) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3589,Z7432,(R u65 Z34 65)⟩,⟨(R u68 Z1008 68),Z5261,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1825 4),Z5868,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2672,Z6893,Z2672,Z2672⟩⟩,⟨⟨Z304,Z3801,Z7683,Z304⟩,⟨Z1164,(R (R Z5441 u32 32) u96 96),Z1164,Z1164⟩,⟨Z2022,(R Z6256 u77 77),Z2022,Z2022⟩,⟨(R u53 Z2809 53),(R Z7053 u77 77),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z566 4),Z4286,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1346,(R (R Z5619 u32 32) u96 96),Z1346,Z1346⟩,⟨Z2274,Z6550,Z2274,Z2274⟩,⟨(R u57 Z3011 57),(R Z7158 u104 104),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),Z4596,(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨Z1535,Z5722,Z1535,Z1535⟩,⟨Z2415,Z6760,Z2415,Z2415⟩,⟨Z3331,(R (R Z7301 u77 77) u104 104),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3671,(R Z7458 u111 111),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1064 117),Z5324,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1874 53),Z6022,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2718 u120 120),(R Z6920 u77 77),(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨(R u4 Z346 4),Z3868,(R Z7763 u111 111),(R u4 Z346 4)⟩,⟨(R Z1203 u32 32),Z5534,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2056,Z6312,Z2056,Z2056⟩,⟨(R u64 Z2868 64),Z7074,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨(R u14 Z654 14),Z4398,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R Z1392 u123 123),(R (R Z5636 u32 32) u96 96),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2321,(R Z6630 u104 104),Z2321,Z2321⟩,⟨Z3098,(R (R Z7185 u77 77) u111 111),Z3098,Z3098⟩⟩,⟨⟨Z859,(R (R Z5075 u32 32) u96 96),Z859,Z859⟩,⟨Z1571,(R Z5760 u106 106),Z1571,Z1571⟩,⟨Z2472,Z6784,Z2472,Z2472⟩,⟨Z3412,(R Z7338 u77 77),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3712,(R Z7506 u104 104),(R u68 Z164 68)⟩,⟨Z1108,(R Z5359 u120 120),Z1108,Z1108⟩,⟨Z1928,Z6114,Z1928,Z1928⟩,⟨(R u117 Z2740 117),(R Z6968 u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3890,(R Z7838 u104 104),(R u65 Z422 65)⟩,⟨(R u121 Z1268 121),(R (R Z5587 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2151,Z6374,Z2151,Z2151⟩,⟨(R u57 Z2929 57),(R Z7101 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u14 Z670 14),(R (R Z4442 u32 32) u96 96),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R Z1441 u96 96),(R (R Z5652 u32 32) u96 96),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2359,Z6714,Z2359,Z2359⟩,⟨Z3183,Z7230,Z3183,Z3183⟩⟩,⟨⟨Z913,(R (R Z5125 u32 32) u96 96),Z913,Z913⟩,⟨(R u65 Z1698 65),Z5794,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,Z6821,Z2560,Z2560⟩,⟨Z3467,(R Z7362 u77 77),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3566,Z7407,(R u65 Z20 65)⟩,⟨(R u4 Z978 4),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1788,Z5850,Z1788,Z1788⟩,⟨Z2639,(R (R Z6871 u104 104) u111 111),Z2639,Z2639⟩⟩,⟨⟨(R u14 Z248 14),Z3775,(R Z7649 u111 111),(R u14 Z248 14)⟩,⟨Z1141,Z5416,Z1141,Z1141⟩,⟨Z1975,Z6214,Z1975,Z1975⟩,⟨(R u53 Z2761 53),(R Z7028 u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4214 u106 106),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1328,(R (R Z5607 u32 32) u96 96),Z1328,Z1328⟩,⟨(R (R Z2240 u111 111) u123 123),Z6486,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨(R u57 Z2956 57),(R Z7131 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u15 Z720 15),(R (R Z4465 u32 32) u96 96),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1500,(R Z5703 u120 120),Z1500,Z1500⟩,⟨Z2403,(R Z6742 u104 104),Z2403,Z2403⟩,⟨(R u64 Z3269 64),(R (R Z7280 u104 104) u111 111),(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3595,Z7440,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1015 68),(R Z5275 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1833 4),Z5962,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2680,(R Z6901 u77 77),Z2680,Z2680⟩⟩,⟨⟨Z323,Z3809,Z7693,Z323⟩,⟨Z1172,(R (R Z5509 u32 32) u96 96),Z1172,Z1172⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z6266 u77 77),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u53 Z2819 53),(R Z7059 u77 77),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z581 68),Z4302,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1367,(R (R Z5624 u32 32) u96 96),Z1367,Z1367⟩,⟨Z2285,Z6562,Z2285,Z2285⟩,⟨(R u57 Z3015 57),Z7163,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4638,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5728 u120 120),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u15 Z2419 15),(R Z6767 u77 77),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3341,(R Z7305 u77 77),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3677,(R Z7468 u104 104),(R u4 Z146 4)⟩,⟨Z1076,(R (R Z5340 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u53 Z1885 53),Z6042,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2725 53),(R (R Z6926 u77 77) u104 104),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3876,(R Z7797 u104 104),(R u4 Z353 4)⟩,⟨Z1211,(R Z5550 u106 106),Z1211,Z1211⟩,⟨(R u57 Z2093 57),(R Z6326 u104 104),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u64 Z2877 64),(R Z7079 u111 111),(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u14 Z658 14),(R (R Z4422 u32 32) u96 96),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1397,(R (R Z5640 u32 32) u96 96),Z1397,Z1397⟩,⟨(R (R Z2347 u77 77) u111 111),(R Z6654 u104 104),(R (R Z2347 u77 77) u111 111),(R (R Z2347 u77 77) u111 111)⟩,⟨(R Z3102 u123 123),Z7193,(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩,⟨⟨Z879,Z5101,Z879,Z879⟩,⟨Z1592,(R Z5772 u106 106),Z1592,Z1592⟩,⟨Z2493,Z6789,Z2493,Z2493⟩,⟨Z3422,(R Z7343 u77 77),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3721,(R Z7525 u104 104),(R u68 Z168 68)⟩,⟨Z1116,(R Z5376 u106 106),Z1116,Z1116⟩,⟨Z1942,Z6130,Z1942,Z1942⟩,⟨(R u117 Z2744 117),(R Z6976 u104 104),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z440,Z4126,Z440,Z440⟩,⟨(R u121 Z1276 121),(R (R Z5591 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2160,Z6394,Z2160,Z2160⟩,⟨(R u121 Z2940 121),Z7110,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u14 Z676 14),(R (R Z4446 u32 32) u96 96),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R Z1445 u96 96),(R Z5665 u106 106),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u14 Z2363 14),Z6719,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨(R Z3206 u128 128),Z7234,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z917,Z5164,Z917,Z917⟩,⟨Z1718,(R Z5813 u120 120),Z1718,Z1718⟩,⟨Z2585,Z6827,Z2585,Z2585⟩,⟨Z3495,(R (R Z7367 u77 77) u111 111),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3572,Z7423,(R u65 Z24 65)⟩,⟨(R u4 Z986 4),(R (R Z5241 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1808,(R Z5858 u120 120),Z1808,Z1808⟩,⟨(R Z2661 u123 123),(R Z6878 u111 111),(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R Z275 u78 78),Z3782,(R Z7661 u104 104),(R Z275 u78 78)⟩,⟨Z1153,(R (R Z5432 u32 32) u96 96),Z1153,Z1153⟩,⟨Z1984,(R Z6234 u77 77),Z1984,Z1984⟩,⟨(R u117 Z2785 117),Z7038,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z551 4),Z4242,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1334,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1334,Z1334⟩,⟨Z2245,(R Z6510 u104 104),Z2245,Z2245⟩,⟨(R u121 Z2977 121),Z7135,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u15 Z724 15),Z4490,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1509,(R Z5708 u106 106),Z1509,Z1509⟩,⟨Z2407,Z6746,Z2407,Z2407⟩,⟨(R u64 Z3276 64),(R Z7290 u111 111),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3632,(R Z7447 u104 104),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1027 53),Z5295,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1838 4),Z5986,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2701,Z6907,Z2701,Z2701⟩⟩,⟨⟨(R Z332 u79 79),Z3835,(R Z7724 u111 111),(R Z332 u79 79)⟩,⟨Z1177,(R (R Z5513 u32 32) u96 96),Z1177,Z1177⟩,⟨Z2036,(R Z6280 u77 77),Z2036,Z2036⟩,⟨(R u117 Z2843 117),(R Z7064 u77 77),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4319 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1372,(R (R (R Z5628 u32 32) u96 96) u120 120),Z1372,Z1372⟩,⟨(R Z2291 u106 106),Z6594,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3062,Z7168,Z3062,Z3062⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4662,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1553,Z5737,Z1553,Z1553⟩,⟨(R u64 Z2457 64),(R (R Z6773 u77 77) u104 104),(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3355,(R Z7323 u77 77),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3689,(R (R Z7476 u104 104) u111 111),(R u4 Z155 4)⟩,⟨Z1090,(R (R Z5344 u32 32) u96 96),Z1090,Z1090⟩,⟨(R u117 Z1905 117),Z6070,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2729 53),Z6934,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3880,(R Z7806 u104 104),(R u68 Z371 68)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5562 u120 120),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u121 Z2123 121),(R Z6338 u111 111),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2917 57),Z7085,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u14 Z662 14),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u14 Z662 14),(R u14 Z662 14)⟩,⟨(R Z1417 u32 32),(R (R Z5644 u32 32) u96 96),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2351,Z6674,Z2351,Z2351⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7199 u111 111),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z890,(R (R Z5116 u32 32) u96 96),Z890,Z890⟩,⟨(R Z1601 u96 96),(R (R Z5783 u106 106) u120 120),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),Z6795,(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩,⟨Z3430,(R Z7351 u77 77),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3727,Z7576,(R u68 Z172 68)⟩,⟨Z1121,Z5383,Z1121,Z1121⟩,⟨Z1949,(R Z6146 u104 104),Z1949,Z1949⟩,⟨(R u117 Z2749 117),(R Z6995 u104 104),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4142,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1288,(R (R Z5595 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2196,Z6414,Z2196,Z2196⟩,⟨(R u121 Z2944 121),Z7114,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z4450 u32 32) u96 96),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1470,(R Z5683 u120 120),Z1470,Z1470⟩,⟨(R u14 Z2367 14),(R Z6725 u104 104),(R u14 Z2367 14),(R u14 Z2367 14)⟩,⟨Z3211,Z7248,Z3211,Z3211⟩⟩,⟨⟨Z950,(R Z5179 u120 120),Z950,Z950⟩,⟨Z1735,Z5822,Z1735,Z1735⟩,⟨Z2601,Z6840,Z2601,Z2601⟩,⟨Z3531,(R (R Z7380 u77 77) u111 111),Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3540,(R Z7388 u77 77),(R u1 Z7 1)⟩,⟨Z966,Z5193,Z966,Z966⟩,⟨Z1761,(R Z5834 u120 120),Z1761,Z1761⟩,⟨Z2609,(R Z6850 u104 104),Z2609,Z2609⟩⟩,⟨⟨(R u65 Z207 65),Z3737,Z7633,(R u65 Z207 65)⟩,⟨Z1126,Z5402,Z1126,Z1126⟩,⟨Z1967,Z6162,Z1967,Z1967⟩,⟨(R u53 Z2754 53),(R Z7010 u104 104),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u15 Z512 15),Z4166,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1311,(R (R Z5600 u32 32) u96 96),Z1311,Z1311⟩,⟨Z2215,Z6454,Z2215,Z2215⟩,⟨(R u57 Z2949 57),(R Z7122 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u15 Z713 15),(R (R (R Z4456 u32 32) u96 96) u120 120),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1475,Z5693,Z1475,Z1475⟩,⟨Z2388,(R Z6732 u77 77),Z2388,Z2388⟩,⟨(R (R (R Z3258 u111 111) u123 123) u128 128),(R Z7259 u104 104),(R (R (R Z3258 u111 111) u123 123) u128 128),(R (R (R Z3258 u111 111) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3585,Z7429,(R u65 Z31 65)⟩,⟨(R u68 Z1002 68),(R (R Z5246 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1817,(R Z5864 u120 120),Z1817,Z1817⟩,⟨Z2668,Z6889,Z2668,Z2668⟩⟩,⟨⟨Z281,Z3791,(R Z7670 u111 111),Z281⟩,⟨Z1161,(R (R Z5438 u32 32) u96 96),Z1161,Z1161⟩,⟨Z2001,(R Z6246 u77 77),Z2001,Z2001⟩,⟨Z2806,(R Z7047 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4264 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1339,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1339,Z1339⟩,⟨Z2267,Z6534,Z2267,Z2267⟩,⟨(R u57 Z3002 57),(R Z7149 u111 111),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4562 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u14 Z1520 14),Z5717,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2412,Z6755,Z2412,Z2412⟩,⟨(R u64 (R Z3287 u32 32) 64),(R Z7297 u77 77),(R u64 (R Z3287 u32 32) 64),(R u64 (R Z3287 u32 32) 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3644,(R Z7455 u104 104),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1058 117),(R Z5309 u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1860 68),Z6010,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2715 u120 120),Z6915,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u4 Z340 4),Z3854,(R Z7751 u111 111),(R u4 Z340 4)⟩,⟨Z1182,(R (R Z5518 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2052,Z6302,Z2052,Z2052⟩,⟨(R u117 Z2848 117),Z7071,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u14 Z609 14),Z4374,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R Z1389 u123 123),(R (R Z5633 u32 32) u96 96),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2318,(R Z6618 u111 111),Z2318,Z2318⟩,⟨Z3092,(R Z7181 u77 77),Z3092,Z3092⟩⟩,⟨⟨(R u65 Z845 65),(R Z4719 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1568,Z5750,Z1568,Z1568⟩,⟨(R u64 Z2466 64),Z6781,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3384,(R Z7334 u77 77),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3696,Z7484,(R u68 Z161 68)⟩,⟨Z1102,(R (R Z5349 u32 32) u96 96),Z1102,Z1102⟩,⟨(R u117 Z1914 117),(R Z6092 u111 111),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2737 117),(R Z6943 u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3886,(R Z7833 u104 104),(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),(R Z5583 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2141,Z6358,Z2141,Z2141⟩,⟨(R u57 Z2926 57),(R Z7092 u111 111),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u14 Z667 14),(R (R Z4437 u32 32) u96 96),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1429,(R (R (R Z5649 u32 32) u96 96) u120 120),Z1429,Z1429⟩,⟨Z2356,Z6694,Z2356,Z2356⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7224 u111 111),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z905,(R (R Z5121 u32 32) u96 96),Z905,Z905⟩,⟨(R u65 Z1689 65),(R Z5788 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6818,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3460,(R Z7358 u77 77),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3547,(R (R Z7395 u77 77) u111 111),(R u1 Z16 1)⟩,⟨Z970,(R Z5231 u120 120),Z970,Z970⟩,⟨Z1765,(R Z5839 u120 120),Z1765,Z1765⟩,⟨Z2623,(R Z6860 u111 111),Z2623,Z2623⟩⟩,⟨⟨(R Z225 u77 77),Z3756,(R Z7646 u104 104),(R Z225 u77 77)⟩,⟨Z1134,Z5411,Z1134,Z1134⟩,⟨(R Z1972 u104 104),Z6200,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u53 Z2758 53),(R Z7022 u104 104),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z540 u79 79),Z4190,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1316,(R (R (R Z5604 u32 32) u96 96) u120 120),Z1316,Z1316⟩,⟨(R (R Z2236 u111 111) u123 123),(R Z6470 u104 104),(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨(R u57 Z2953 57),Z7126,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z4461 u32 32) u96 96),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R Z1497 u77 77),(R Z5698 u120 120),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨(R (R Z2399 u78 78) u106 106),Z6737,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R u64 Z3265 64),(R Z7269 u111 111),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3591,Z7434,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1010 68),(R Z5264 u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1827 4),(R Z5869 u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2677,(R Z6895 u104 104),Z2677,Z2677⟩⟩,⟨⟨Z310,Z3803,(R Z7685 u111 111),Z310⟩,⟨Z1165,(R (R Z5442 u32 32) u96 96),Z1165,Z1165⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z6258 u77 77),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u53 Z2810 53),(R Z7056 u77 77),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z574 68),Z4290,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1347,(R (R (R Z5621 u32 32) u96 96) u120 120),Z1347,Z1347⟩,⟨Z2275,Z6554,Z2275,Z2275⟩,⟨(R u57 Z3012 57),(R Z7159 u104 104),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u14 Z771 14),Z4609,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1544,Z5723,Z1544,Z1544⟩,⟨(R u15 Z2416 15),(R Z6761 u111 111),(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3333,(R Z7302 u77 77),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3672,Z7459,(R u4 Z143 4)⟩,⟨(R u117 Z1065 117),(R (R Z5327 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1877 53),Z6030,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2721 53),(R Z6922 u77 77),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3873,Z7764,(R u4 Z347 4)⟩,⟨(R Z1207 u32 32),Z5540,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2083,Z6316,Z2083,Z2083⟩,⟨Z2869,(R Z7076 u104 104),Z2869,Z2869⟩⟩,⟨⟨(R u14 Z655 14),(R Z4405 u120 120),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R Z1393 u123 123),(R (R Z5637 u32 32) u96 96),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R (R Z2344 u77 77) u111 111),Z6634,(R (R Z2344 u77 77) u111 111),(R (R Z2344 u77 77) u111 111)⟩,⟨(R (R Z3099 u123 123) u128 128),Z7190,(R (R Z3099 u123 123) u128 128),(R (R Z3099 u123 123) u128 128)⟩⟩,⟨⟨Z864,(R Z5084 u120 120),Z864,Z864⟩,⟨(R u15 Z1572 15),(R Z5761 u106 106),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u64 Z2473 64),Z6785,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3413,(R Z7339 u77 77),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3713,Z7508,(R u68 Z165 68)⟩,⟨Z1110,Z5362,Z1110,Z1110⟩,⟨Z1935,Z6122,Z1935,Z1935⟩,⟨(R u117 Z2741 117),Z6972,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3891,(R (R Z7840 u104 104) u111 111),(R u65 Z427 65)⟩,⟨(R u121 Z1270 121),(R (R (R Z5588 u32 32) u96 96) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2154,(R Z6378 u104 104),Z2154,Z2154⟩,⟨(R u121 Z2932 121),Z7107,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u14 Z671 14),(R (R Z4443 u32 32) u96 96),(R u14 Z671 14),(R u14 Z671 14)⟩,⟨(R Z1442 u96 96),(R Z5659 u120 120),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨Z2360,(R Z6715 u77 77),Z2360,Z2360⟩,⟨Z3203,Z7231,Z3203,Z3203⟩⟩,⟨⟨Z914,(R (R Z5126 u32 32) u96 96),Z914,Z914⟩,⟨(R u65 Z1700 65),Z5795,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2576,(R Z6823 u104 104),Z2576,Z2576⟩,⟨Z3489,(R (R Z7364 u77 77) u104 104),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3568,(R Z7408 u111 111),(R u65 Z21 65)⟩,⟨(R u4 Z980 4),(R (R Z5238 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1789,Z5852,Z1789,Z1789⟩,⟨Z2649,(R Z6872 u104 104),Z2649,Z2649⟩⟩,⟨⟨Z251,Z3776,Z7650,Z251⟩,⟨Z1146,Z5417,Z1146,Z1146⟩,⟨(R Z1976 u104 104),Z6218,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u53 Z2762 53),(R Z7031 u111 111),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z545 u79 79),Z4222,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1329,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1329,Z1329⟩,⟨(R (R Z2241 u111 111) u123 123),Z6493,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨(R u121 Z2973 121),Z7132,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u15 Z721 15),(R (R Z4466 u32 32) u96 96),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u14 Z1506 14),(R Z5704 u120 120),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2404,Z6743,Z2404,Z2404⟩,⟨(R u64 Z3270 64),(R Z7281 u104 104),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3596,(R Z7441 u111 111),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1016 68),(R Z5281 u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1834 4),(R Z5966 u77 77),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2692,Z6902,Z2692,Z2692⟩⟩,⟨⟨(R Z328 u79 79),Z3823,Z7707,(R Z328 u79 79)⟩,⟨Z1174,(R (R Z5510 u32 32) u96 96),Z1174,Z1174⟩,⟨(R Z2029 u111 111),(R (R Z6270 u77 77) u104 104),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u53 Z2820 53),(R Z7060 u77 77),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z583 68),Z4309,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1368,(R (R Z5625 u32 32) u96 96),Z1368,Z1368⟩,⟨Z2287,Z6570,Z2287,Z2287⟩,⟨Z3052,(R Z7164 u111 111),Z3052,Z3052⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),Z4650,(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5729,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u15 Z2420 15),(R Z6768 u77 77),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3351,(R Z7309 u77 77),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3682,(R Z7471 u111 111),(R u4 Z147 4)⟩,⟨Z1082,(R (R Z5341 u32 32) u96 96),Z1082,Z1082⟩,⟨(R u53 Z1891 53),Z6054,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2726 53),(R Z6928 u77 77),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3877,(R Z7800 u111 111),(R u68 Z361 68)⟩,⟨(R Z1229 u96 96),(R Z5555 u120 120),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u57 Z2095 57),Z6330,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2878,Z7080,Z2878,Z2878⟩⟩,⟨⟨(R u14 Z659 14),(R (R Z4423 u32 32) u96 96),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1398,(R (R Z5641 u32 32) u96 96),Z1398,Z1398⟩,⟨Z2348,(R Z6658 u104 104),Z2348,Z2348⟩,⟨(R (R Z3103 u123 123) u128 128),Z7195,(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨Z882,(R (R Z5102 u32 32) u96 96),Z882,Z882⟩,⟨Z1594,(R Z5773 u106 106),Z1594,Z1594⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),(R Z6790 u111 111),(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩,⟨Z3424,(R (R Z7347 u77 77) u104 104),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3722,(R Z7528 u111 111),(R u68 Z169 68)⟩,⟨Z1117,(R (R Z5378 u106 106) u120 120),Z1117,Z1117⟩,⟨Z1945,Z6133,Z1945,Z1945⟩,⟨(R u117 Z2745 117),(R Z6979 u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u14 Z453 14),(R (R Z4137 u32 32) u96 96),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u121 Z1277 121),(R (R Z5592 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2161,Z6402,Z2161,Z2161⟩,⟨(R u121 Z2941 121),Z7111,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u14 Z677 14),(R (R Z4447 u32 32) u96 96),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R Z1446 u96 96),(R (R Z5668 u106 106) u120 120),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u14 Z2364 14),Z6722,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨(R Z3207 u128 128),(R Z7235 u111 111),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z926,(R Z5168 u120 120),Z926,Z926⟩,⟨Z1723,Z5814,Z1723,Z1723⟩,⟨Z2598,Z6835,Z2598,Z2598⟩,⟨Z3501,(R (R Z7371 u77 77) u104 104),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,Z7424,(R u65 Z25 65)⟩,⟨(R u4 Z987 4),(R (R Z5242 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1813,(R Z5859 u120 120),Z1813,Z1813⟩,⟨(R Z2663 u123 123),Z6884,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R Z276 u78 78),Z3784,Z7662,(R Z276 u78 78)⟩,⟨Z1154,(R (R (R Z5433 u32 32) u96 96) u106 106),Z1154,Z1154⟩,⟨Z1986,(R Z6236 u77 77),Z1986,Z1986⟩,⟨(R u117 Z2786 117),Z7041,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z554 4),Z4250,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1335,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1335,Z1335⟩,⟨Z2248,Z6514,Z2248,Z2248⟩,⟨(R u121 Z2979 121),(R Z7139 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u15 Z725 15),(R Z4498 u120 120),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u14 Z1510 14),(R Z5709 u106 106),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u15 Z2408 15),(R Z6748 u77 77),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R u64 Z3278 64),(R Z7293 u77 77),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3633,Z7449,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1032 53),Z5296,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1848 68),Z5990,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2706,Z6908,Z2706,Z2706⟩⟩,⟨⟨(R Z333 u79 79),Z3837,(R Z7730 u111 111),(R Z333 u79 79)⟩,⟨Z1178,(R (R Z5514 u32 32) u96 96),Z1178,Z1178⟩,⟨Z2038,(R (R Z6282 u77 77) u111 111),Z2038,Z2038⟩,⟨(R u117 Z2844 117),(R (R Z7065 u77 77) u111 111),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4320 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1373,(R (R Z5629 u32 32) u96 96),Z1373,Z1373⟩,⟨(R Z2292 u106 106),Z6602,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u64 Z3069 64),(R Z7173 u77 77),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4679 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1564,(R Z5739 u120 120),Z1564,Z1564⟩,⟨Z2459,(R Z6774 u77 77),Z2459,Z2459⟩,⟨Z3357,(R Z7328 u77 77),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3690,(R Z7477 u104 104),(R u4 Z156 4)⟩,⟨Z1097,(R (R Z5345 u32 32) u96 96),Z1097,Z1097⟩,⟨(R u117 Z1907 117),Z6074,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2731 53),Z6936,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3881,Z7810,(R u68 Z372 68)⟩,⟨(R (R Z1233 u96 96) u120 120),Z5564,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u121 Z2125 121),(R Z6340 u111 111),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2918 57),Z7087,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u14 Z663 14),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R Z1419 u32 32),(R (R Z5645 u32 32) u96 96),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u14 Z2352 14),(R Z6678 u111 111),(R u14 Z2352 14),(R u14 Z2352 14)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7200,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z895,(R (R (R Z5117 u32 32) u96 96) u106 106),Z895,Z895⟩,⟨(R (R Z1602 u79 79) u96 96),(R (R Z5784 u106 106) u120 120),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2507,Z6802,Z2507,Z2507⟩,⟨Z3451,(R Z7353 u77 77),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3729,(R Z7609 u111 111),(R u68 Z173 68)⟩,⟨Z1122,(R Z5386 u120 120),Z1122,Z1122⟩,⟨Z1950,Z6149,Z1950,Z1950⟩,⟨(R u117 Z2750 117),(R Z6998 u111 111),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z490 u106 106),Z4143,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1299,(R (R Z5596 u32 32) u96 96),Z1299,Z1299⟩,⟨Z2198,Z6418,Z2198,Z2198⟩,⟨(R (R u121 Z2945 121) u123 123),(R Z7115 u111 111),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u15 Z709 15),(R (R Z4451 u32 32) u96 96),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1471,Z5684,Z1471,Z1471⟩,⟨(R u14 Z2368 14),Z6726,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨(R u64 Z3216 64),Z7250,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z954,Z5186,Z954,Z954⟩,⟨Z1736,(R Z5824 u120 120),Z1736,Z1736⟩,⟨Z2602,(R Z6842 u104 104),Z2602,Z2602⟩,⟨Z3533,(R (R Z7383 u77 77) u104 104),Z3533,Z3533⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3542,(R (R Z7389 u77 77) u111 111),(R u1 Z8 1)⟩,⟨Z967,(R (R Z5195 u32 32) u96 96),Z967,Z967⟩,⟨(R Z1762 u106 106),Z5836,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2610,Z6852,Z2610,Z2610⟩⟩,⟨⟨(R u65 Z208 65),Z3738,Z7643,(R u65 Z208 65)⟩,⟨Z1127,(R Z5404 u120 120),Z1127,Z1127⟩,⟨Z1968,(R Z6170 u77 77),Z1968,Z1968⟩,⟨(R u53 Z2755 53),(R Z7013 u111 111),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z517,(R Z4175 u120 120),Z517,Z517⟩,⟨Z1313,(R (R Z5601 u32 32) u96 96),Z1313,Z1313⟩,⟨Z2217,Z6456,Z2217,Z2217⟩,⟨(R u57 Z2950 57),Z7123,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u15 Z714 15),(R (R Z4457 u32 32) u96 96),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1478,Z5695,Z1478,Z1478⟩,⟨(R Z2395 u106 106),Z6733,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R (R Z3259 u123 123) u128 128),(R Z7262 u111 111),(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3586,Z7430,(R u65 Z32 65)⟩,⟨(R u68 Z1004 68),(R Z5254 u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1818,Z5866,Z1818,Z1818⟩,⟨Z2669,Z6891,Z2669,Z2669⟩⟩,⟨⟨(R u15 Z290 15),Z3792,(R Z7674 u104 104),(R u15 Z290 15)⟩,⟨Z1162,(R (R (R Z5439 u32 32) u96 96) u120 120),Z1162,Z1162⟩,⟨Z2003,(R Z6250 u77 77),Z2003,Z2003⟩,⟨(R u53 Z2807 53),Z7049,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z563 4),Z4266,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1340,(R (R Z5617 u32 32) u96 96),Z1340,Z1340⟩,⟨Z2268,Z6538,Z2268,Z2268⟩,⟨(R u57 Z3003 57),Z7150,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z758,(R Z4566 u106 106),Z758,Z758⟩,⟨Z1531,Z5718,Z1531,Z1531⟩,⟨Z2413,(R Z6758 u104 104),Z2413,Z2413⟩,⟨(R u64 (R Z3289 u32 32) 64),(R Z7298 u77 77),(R u64 (R Z3289 u32 32) 64),(R u64 (R Z3289 u32 32) 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3647,Z7456,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1059 117),Z5310,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1864 68),Z6014,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2716,(R Z6917 u77 77),Z2716,Z2716⟩⟩,⟨⟨(R u4 Z341 4),Z3861,(R Z7757 u104 104),(R u4 Z341 4)⟩,⟨Z1186,(R (R Z5519 u32 32) u96 96),Z1186,Z1186⟩,⟨Z2053,Z6306,Z2053,Z2053⟩,⟨(R Z2857 u120 120),Z7072,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4382 u106 106),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R Z1390 u123 123),(R (R (R Z5634 u32 32) u96 96) u120 120),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2319,Z6622,Z2319,Z2319⟩,⟨Z3093,(R (R Z7182 u77 77) u104 104),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z849 65),Z4726,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u15 Z1569 15),Z5752,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u64 Z2470 64),Z6782,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3385,(R Z7335 u77 77),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3707,(R Z7486 u111 111),(R u68 Z162 68)⟩,⟨Z1104,(R (R Z5350 u32 32) u96 96),Z1104,Z1104⟩,⟨(R u117 Z1917 117),(R Z6106 u77 77),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2738 117),Z6944,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3888,(R (R Z7834 u104 104) u111 111),(R u65 Z415 65)⟩,⟨(R u57 Z1248 57),Z5585,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2147,Z6362,Z2147,Z2147⟩,⟨(R u57 Z2927 57),Z7093,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u14 Z668 14),(R (R Z4438 u32 32) u96 96),(R u14 Z668 14),(R u14 Z668 14)⟩,⟨Z1430,(R (R Z5650 u32 32) u96 96),Z1430,Z1430⟩,⟨(R u14 Z2357 14),(R Z6702 u111 111),(R u14 Z2357 14),(R u14 Z2357 14)⟩,⟨Z3158,Z7228,Z3158,Z3158⟩⟩,⟨⟨Z908,(R (R (R Z5123 u32 32) u96 96) u120 120),Z908,Z908⟩,⟨(R u65 Z1692 65),Z5789,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6819,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3462,(R (R Z7359 u77 77) u111 111),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3550,Z7399,(R u1 Z17 1)⟩,⟨(R u4 Z973 4),(R (R Z5235 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1782,(R Z5843 u120 120),Z1782,Z1782⟩,⟨Z2634,Z6861,Z2634,Z2634⟩⟩,⟨⟨Z228,Z3760,Z7647,Z228⟩,⟨Z1135,(R Z5413 u120 120),Z1135,Z1135⟩,⟨(R Z1973 u104 104),Z6202,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u53 Z2759 53),(R Z7023 u104 104),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4202 u32 32) u96 96),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1325,(R (R Z5605 u32 32) u96 96),Z1325,Z1325⟩,⟨(R (R Z2238 u111 111) u123 123),Z6474,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨(R u57 Z2954 57),Z7128,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u15 Z718 15),(R (R Z4462 u32 32) u96 96),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R Z1498 u77 77),Z5699,(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6738,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R u64 Z3266 64),(R Z7275 u111 111),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3593,Z7435,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1012 68),(R (R Z5273 u106 106) u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1828 4),(R Z5871 u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2678,Z6897,Z2678,Z2678⟩⟩,⟨⟨Z311,Z3806,Z7688,Z311⟩,⟨Z1167,(R Z5505 u120 120),Z1167,Z1167⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z6260 u77 77),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u53 Z2817 53),(R Z7057 u77 77),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z577 68),Z4294,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1349,(R (R Z5622 u32 32) u96 96),Z1349,Z1349⟩,⟨Z2276,Z6556,Z2276,Z2276⟩,⟨(R u57 Z3013 57),(R (R Z7160 u104 104) u111 111),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u14 Z773 14),(R Z4633 u120 120),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5724,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u15 Z2417 15),(R Z6764 u77 77),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3337,(R Z7303 u77 77),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3674,(R Z7462 u104 104),(R u4 Z144 4)⟩,⟨(R u117 Z1067 117),(R Z5336 u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1879 53),(R Z6038 u77 77),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2722 53),(R Z6923 u77 77),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3874,Z7772,(R u4 Z351 4)⟩,⟨(R Z1208 u32 32),Z5541,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u57 Z2086 57),Z6318,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 Z2874 64),Z7077,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨(R u14 Z656 14),Z4414,(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1394,(R (R Z5638 u32 32) u96 96),Z1394,Z1394⟩,⟨(R (R Z2345 u77 77) u111 111),(R Z6642 u111 111),(R (R Z2345 u77 77) u111 111),(R (R Z2345 u77 77) u111 111)⟩,⟨(R (R Z3100 u123 123) u128 128),Z7191,(R (R Z3100 u123 123) u128 128),(R (R Z3100 u123 123) u128 128)⟩⟩,⟨⟨Z871,Z5087,Z871,Z871⟩,⟨(R u15 Z1573 15),(R (R Z5764 u106 106) u120 120),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u64 Z2474 64),(R Z6787 u104 104),(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3417,(R (R Z7340 u77 77) u111 111),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3718,Z7510,(R u68 Z166 68)⟩,⟨Z1113,(R Z5369 u120 120),Z1113,Z1113⟩,⟨Z1937,Z6125,Z1937,Z1937⟩,⟨(R u117 Z2742 117),Z6973,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3892,Z7844,(R u65 Z428 65)⟩,⟨(R u121 Z1271 121),(R (R Z5589 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2157,Z6382,Z2157,Z2157⟩,⟨(R u121 Z2933 121),Z7108,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u14 Z672 14),(R (R Z4444 u32 32) u96 96),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R Z1443 u96 96),Z5662,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u14 Z2361 14),Z6716,(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨Z3204,(R Z7232 u104 104),Z3204,Z3204⟩⟩,⟨⟨Z915,(R Z5134 u120 120),Z915,Z915⟩,⟨Z1706,Z5801,Z1706,Z1706⟩,⟨Z2581,Z6825,Z2581,Z2581⟩,⟨Z3491,(R Z7365 u77 77),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3569,Z7411,(R u65 Z22 65)⟩,⟨(R u4 Z982 4),(R (R Z5239 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1796,Z5855,Z1796,Z1796⟩,⟨Z2658,Z6874,Z2658,Z2658⟩⟩,⟨⟨Z264,Z3778,(R Z7657 u111 111),Z264⟩,⟨Z1150,(R (R Z5418 u32 32) u96 96),Z1150,Z1150⟩,⟨Z1977,(R Z6222 u111 111),Z1977,Z1977⟩,⟨(R u53 Z2763 53),(R Z7034 u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z546,Z4226,Z546,Z546⟩,⟨Z1330,(R (R (R Z5609 u32 32) u96 96) u106 106),Z1330,Z1330⟩,⟨Z2242,Z6494,Z2242,Z2242⟩,⟨(R u121 Z2974 121),Z7133,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z4468 u32 32) u96 96),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1507,Z5705,Z1507,Z1507⟩,⟨(R u15 Z2405 15),Z6744,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R u64 Z3272 64),(R Z7284 u111 111),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3613,Z7444,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1018,(R Z5288 u120 120),Z1018,Z1018⟩,⟨(R u4 Z1836 4),Z5970,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2694,Z6904,Z2694,Z2694⟩⟩,⟨⟨(R Z329 u79 79),Z3830,Z7708,(R Z329 u79 79)⟩,⟨Z1175,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1175,Z1175⟩,⟨Z2032,(R Z6274 u77 77),Z2032,Z2032⟩,⟨(R u53 Z2821 53),(R (R Z7062 u77 77) u104 104),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z586 68),Z4311,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1369,(R (R Z5626 u32 32) u96 96),Z1369,Z1369⟩,⟨(R Z2289 u106 106),(R Z6578 u104 104),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u64 Z3058 64),Z7165,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),Z4656,(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R Z1551 u78 78),Z5730,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u15 Z2421 15),(R Z6769 u77 77),(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3352,(R Z7316 u77 77),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3684,(R Z7474 u104 104),(R u4 Z152 4)⟩,⟨Z1087,(R (R (R Z5342 u32 32) u96 96) u106 106),Z1087,Z1087⟩,⟨(R u117 Z1900 117),Z6062,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2727 53),(R (R Z6929 u77 77) u111 111),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3878,Z7801,(R u68 Z365 68)⟩,⟨(R (R Z1230 u96 96) u120 120),Z5558,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u57 Z2102 57),Z6334,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u64 Z2879 64),Z7083,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u14 Z660 14),(R (R Z4425 u32 32) u96 96),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1409,(R (R Z5642 u32 32) u96 96),Z1409,Z1409⟩,⟨Z2349,(R (R Z6662 u104 104) u111 111),Z2349,Z2349⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7196 u104 104),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z885,Z5114,Z885,Z885⟩,⟨Z1597,(R (R Z5775 u106 106) u120 120),Z1597,Z1597⟩,⟨(R (R Z2503 u111 111) u128 128),Z6791,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3427,(R Z7349 u77 77),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3725,(R Z7558 u111 111),(R u68 Z170 68)⟩,⟨Z1118,(R Z5379 u106 106),Z1118,Z1118⟩,⟨Z1946,Z6138,Z1946,Z1946⟩,⟨(R u117 Z2747 117),Z6980,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u14 Z459 14),(R (R Z4138 u32 32) u96 96),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R u121 Z1279 121),(R (R Z5593 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2189,Z6406,Z2189,Z2189⟩,⟨(R u121 Z2942 121),(R Z7112 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z4448 u32 32) u96 96),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1447,(R Z5670 u106 106),Z1447,Z1447⟩,⟨Z2365,Z6723,Z2365,Z2365⟩,⟨(R Z3208 u128 128),Z7236,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z935,Z5171,Z935,Z935⟩,⟨Z1729,Z5816,Z1729,Z1729⟩,⟨Z2599,(R Z6836 u111 111),Z2599,Z2599⟩,⟨Z3527,(R Z7373 u77 77),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3577,Z7426,(R u65 Z28 65)⟩,⟨(R u4 Z989 4),(R (R (R Z5243 u32 32) u96 96) u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1814,Z5860,Z1814,Z1814⟩,⟨(R Z2665 u123 123),(R Z6885 u77 77),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z277,Z3786,Z7663,Z277⟩,⟨Z1155,(R (R Z5434 u32 32) u96 96),Z1155,Z1155⟩,⟨Z1995,(R Z6238 u77 77),Z1995,Z1995⟩,⟨(R u117 Z2787 117),Z7042,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4257,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1336,(R (R (R (R Z5613 u32 32) u96 96) u106 106) u120 120),Z1336,Z1336⟩,⟨Z2254,Z6517,Z2254,Z2254⟩,⟨(R u121 Z2981 121),Z7141,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4499 u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u14 Z1517 14),(R (R Z5713 u106 106) u120 120),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2409,Z6749,Z2409,Z2409⟩,⟨(R u64 Z3281 64),(R Z7294 u77 77),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3637,(R Z7450 u111 111),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1038 53),(R Z5299 u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1853 68),Z5998,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2707,(R Z6911 u104 104),Z2707,Z2707⟩⟩,⟨⟨Z334,Z3839,Z7737,Z334⟩,⟨Z1179,(R (R Z5515 u32 32) u96 96),Z1179,Z1179⟩,⟨Z2040,(R (R Z6284 u77 77) u111 111),Z2040,Z2040⟩,⟨(R u117 Z2845 117),(R Z7066 u77 77),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4369 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1375,(R (R Z5630 u32 32) u96 96),Z1375,Z1375⟩,⟨(R Z2294 u106 106),(R Z6606 u104 104),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u64 Z3070 64),(R Z7176 u77 77),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u1 Z817 1),Z4682,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u15 Z1565 15),Z5742,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u64 Z2460 64),(R Z6775 u77 77),(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3359,(R (R Z7329 u77 77) u111 111),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3691,Z7479,(R u4 Z157 4)⟩,⟨Z1098,(R (R Z5346 u32 32) u96 96),Z1098,Z1098⟩,⟨(R u117 Z1909 117),(R Z6078 u104 104),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2732 53),Z6937,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3882,(R Z7812 u111 111),(R u68 Z377 68)⟩,⟨(R (R Z1234 u96 96) u120 120),Z5565,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u121 Z2126 121),Z6342,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2920 57),(R Z7089 u104 104),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u14 Z664 14),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R Z1420 u32 32),(R (R Z5646 u32 32) u96 96),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2353,Z6682,Z2353,Z2353⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7212 u111 111),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z897,(R (R Z5118 u32 32) u96 96),Z897,Z897⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R Z5785 u106 106) u120 120),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6803 u111 111),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3454,(R Z7355 u77 77),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3732,Z7610,(R u68 Z174 68)⟩,⟨Z1123,Z5389,Z1123,Z1123⟩,⟨Z1955,Z6150,Z1955,Z1955⟩,⟨(R u117 Z2751 117),(R Z7003 u104 104),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4150 u106 106),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1300,(R (R Z5597 u32 32) u96 96),Z1300,Z1300⟩,⟨Z2207,Z6422,Z2207,Z2207⟩,⟨Z2946,Z7116,Z2946,Z2946⟩⟩,⟨⟨(R u15 Z710 15),(R (R (R Z4453 u32 32) u96 96) u120 120),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1472,Z5685,Z1472,Z1472⟩,⟨Z2376,Z6727,Z2376,Z2376⟩,⟨(R u64 Z3219 64),(R Z7251 u104 104),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z958,(R Z5189 u120 120),Z958,Z958⟩,⟨Z1738,Z5827,Z1738,Z1738⟩,⟨Z2605,Z6843,Z2605,Z2605⟩,⟨Z3534,(R (R Z7384 u77 77) u104 104),Z3534,Z3534⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3543,(R (R Z7392 u77 77) u111 111),(R u1 Z10 1)⟩,⟨Z968,(R (R Z5209 u32 32) u96 96),Z968,Z968⟩,⟨(R Z1763 u106 106),Z5837,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2611,(R Z6853 u111 111),Z2611,Z2611⟩⟩,⟨⟨(R u65 Z213 65),Z3739,Z7644,(R u65 Z213 65)⟩,⟨Z1128,Z5405,Z1128,Z1128⟩,⟨Z1970,(R Z6172 u77 77),Z1970,Z1970⟩,⟨(R u53 Z2756 53),Z7014,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z523,Z4178,Z523,Z523⟩,⟨Z1314,(R (R Z5602 u32 32) u96 96),Z1314,Z1314⟩,⟨Z2219,Z6458,Z2219,Z2219⟩,⟨(R u57 Z2951 57),Z7124,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u15 Z715 15),(R (R Z4458 u32 32) u96 96),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1495,Z5696,Z1495,Z1495⟩,⟨(R (R Z2396 u78 78) u106 106),Z6734,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R (R (R Z3260 u111 111) u123 123) u128 128),Z7263,(R (R (R Z3260 u111 111) u123 123) u128 128),(R (R (R Z3260 u111 111) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3587,(R Z7431 u111 111),(R u65 Z33 65)⟩,⟨(R u68 Z1006 68),Z5259,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1822 4),Z5867,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2671,Z6892,Z2671,Z2671⟩⟩,⟨⟨(R u15 Z301 15),Z3799,(R (R Z7675 u104 104) u111 111),(R u15 Z301 15)⟩,⟨Z1163,(R (R Z5440 u32 32) u96 96),Z1163,Z1163⟩,⟨Z2016,(R Z6254 u77 77),Z2016,Z2016⟩,⟨(R u53 Z2808 53),(R Z7050 u111 111),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4274 u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1341,(R (R Z5618 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2273,Z6542,Z2273,Z2273⟩,⟨(R u57 Z3010 57),(R Z7152 u104 104),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),(R Z4578 u106 106),(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨Z1533,(R Z5721 u120 120),Z1533,Z1533⟩,⟨(R u15 Z2414 15),Z6759,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3317,(R Z7299 u77 77),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3651,Z7457,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1062 117),(R (R Z5314 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1871,(R Z6018 u111 111),Z1871,Z1871⟩,⟨(R Z2717 u120 120),(R Z6919 u77 77),(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R u4 Z345 4),Z3866,(R Z7760 u111 111),(R u4 Z345 4)⟩,⟨Z1198,(R (R Z5520 u32 32) u96 96),Z1198,Z1198⟩,⟨Z2055,Z6310,Z2055,Z2055⟩,⟨Z2865,Z7073,Z2865,Z2865⟩⟩,⟨⟨(R u14 Z653 14),Z4394,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R Z1391 u123 123),(R (R Z5635 u32 32) u96 96),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2320,Z6623,Z2320,Z2320⟩,⟨Z3094,(R Z7184 u77 77),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5060 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u15 Z1570 15),(R (R Z5757 u106 106) u120 120),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u64 Z2471 64),Z6783,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3388,(R (R Z7337 u77 77) u104 104),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3710,Z7502,(R u68 Z163 68)⟩,⟨Z1105,(R (R Z5351 u32 32) u96 96),Z1105,Z1105⟩,⟨Z1924,Z6110,Z1924,Z1924⟩,⟨(R u117 Z2739 117),(R Z6953 u104 104),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3889,(R (R Z7837 u104 104) u111 111),(R u65 Z421 65)⟩,⟨(R u121 Z1265 121),Z5586,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2149,Z6370,Z2149,Z2149⟩,⟨(R u57 Z2928 57),Z7098,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u14 Z669 14),(R (R Z4441 u32 32) u96 96),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1435,(R (R Z5651 u32 32) u96 96),Z1435,Z1435⟩,⟨(R u14 Z2358 14),Z6713,(R u14 Z2358 14),(R u14 Z2358 14)⟩,⟨(R u64 Z3174 64),Z7229,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z911,(R (R Z5124 u32 32) u96 96),Z911,Z911⟩,⟨(R u65 Z1694 65),(R Z5792 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6820,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3465,(R Z7360 u77 77),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3563,Z7400,(R u1 Z18 1)⟩,⟨(R u4 Z976 4),(R (R Z5236 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1787,(R Z5849 u120 120),Z1787,Z1787⟩,⟨Z2635,(R Z6870 u104 104),Z2635,Z2635⟩⟩,⟨⟨(R u14 Z242 14),Z3763,Z7648,(R u14 Z242 14)⟩,⟨Z1137,(R Z5414 u120 120),Z1137,Z1137⟩,⟨(R Z1974 u104 104),Z6206,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u53 Z2760 53),(R (R Z7024 u104 104) u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z543,Z4206,Z543,Z543⟩,⟨Z1326,(R (R Z5606 u32 32) u96 96),Z1326,Z1326⟩,⟨(R Z2239 u123 123),(R Z6481 u111 111),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u57 Z2955 57),Z7129,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u15 Z719 15),(R (R Z4463 u32 32) u96 96),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R Z1499 u77 77),(R Z5702 u120 120),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨Z2402,Z6739,Z2402,Z2402⟩,⟨(R u64 Z3267 64),(R Z7278 u104 104),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3594,(R Z7438 u104 104),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1013 68),(R Z5274 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1831 4),Z5958,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2679,(R Z6898 u111 111),Z2679,Z2679⟩⟩,⟨⟨Z317,Z3808,(R Z7691 u104 104),Z317⟩,⟨Z1169,Z5508,Z1169,Z1169⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z6262 u77 77),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u53 Z2818 53),(R Z7058 u77 77),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4298 u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1363,(R (R Z5623 u32 32) u96 96),Z1363,Z1363⟩,⟨Z2278,(R Z6560 u111 111),Z2278,Z2278⟩,⟨(R u57 Z3014 57),(R Z7161 u104 104),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4635 u120 120),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R Z1548 u96 96),Z5725,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2418,(R Z6765 u77 77),Z2418,Z2418⟩,⟨Z3339,(R (R Z7304 u77 77) u111 111),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3675,Z7464,(R u4 Z145 4)⟩,⟨(R u117 Z1069 117),Z5339,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1881 53),(R Z6040 u77 77),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2724 53),(R Z6924 u77 77),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3875,(R Z7782 u104 104),(R u4 Z352 4)⟩,⟨Z1209,(R (R Z5547 u106 106) u120 120),Z1209,Z1209⟩,⟨(R u57 Z2089 57),Z6322,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 Z2876 64),Z7078,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z4421 u32 32) u96 96),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1396,(R (R (R Z5639 u32 32) u96 96) u120 120),Z1396,Z1396⟩,⟨(R Z2346 u77 77),Z6646,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨(R (R Z3101 u123 123) u128 128),Z7192,(R (R Z3101 u123 123) u128 128),(R (R Z3101 u123 123) u128 128)⟩⟩,⟨⟨Z873,(R (R Z5089 u32 32) u96 96),Z873,Z873⟩,⟨Z1590,(R Z5766 u106 106),Z1590,Z1590⟩,⟨Z2476,Z6788,Z2476,Z2476⟩,⟨Z3420,(R Z7341 u77 77),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3719,(R Z7516 u104 104),(R u68 Z167 68)⟩,⟨Z1114,Z5372,Z1114,Z1114⟩,⟨Z1939,Z6126,Z1939,Z1939⟩,⟨(R u117 Z2743 117),Z6975,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z436 u77 77),Z4122,(R Z7846 u111 111),(R Z436 u77 77)⟩,⟨(R u121 Z1274 121),(R (R Z5590 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2159,(R Z6390 u111 111),Z2159,Z2159⟩,⟨(R u121 Z2934 121),Z7109,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u14 Z675 14),(R (R Z4445 u32 32) u96 96),(R u14 Z675 14),(R u14 Z675 14)⟩,⟨Z1444,(R Z5664 u106 106),Z1444,Z1444⟩,⟨Z2362,Z6718,Z2362,Z2362⟩,⟨(R Z3205 u128 128),Z7233,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z916,(R (R Z5153 u106 106) u120 120),Z916,Z916⟩,⟨Z1712,(R Z5807 u120 120),Z1712,Z1712⟩,⟨Z2582,(R Z6826 u111 111),Z2582,Z2582⟩,⟨Z3493,(R Z7366 u77 77),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3570,(R Z7420 u111 111),(R u65 Z23 65)⟩,⟨(R u4 Z984 4),(R (R Z5240 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1802,Z5856,Z1802,Z1802⟩,⟨(R Z2660 u123 123),(R Z6875 u111 111),(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z270,Z3780,Z7658,Z270⟩,⟨Z1151,Z5430,Z1151,Z1151⟩,⟨Z1982,(R Z6224 u111 111),Z1982,Z1982⟩,⟨(R u117 Z2784 117),(R Z7037 u77 77),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4238 u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1331,(R (R (R Z5610 u32 32) u96 96) u106 106),Z1331,Z1331⟩,⟨Z2243,Z6502,Z2243,Z2243⟩,⟨(R u121 Z2976 121),(R Z7134 u111 111),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u15 Z723 15),(R Z4474 u106 106),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u14 Z1508 14),Z5707,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2406,(R Z6745 u111 111),Z2406,Z2406⟩,⟨(R u64 Z3275 64),(R Z7287 u111 111),(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3620,Z7445,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1023,Z5289,Z1023,Z1023⟩,⟨(R u4 Z1837 4),Z5974,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2700,Z6905,Z2700,Z2700⟩⟩,⟨⟨Z330,Z3833,Z7723,Z330⟩,⟨Z1176,(R (R Z5512 u32 32) u96 96),Z1176,Z1176⟩,⟨Z2033,(R Z6278 u77 77),Z2033,Z2033⟩,⟨(R u53 Z2822 53),(R Z7063 u77 77),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4318 u32 32) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1370,(R (R Z5627 u32 32) u96 96),Z1370,Z1370⟩,⟨(R Z2290 u106 106),(R Z6592 u111 111),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u64 Z3059 64),(R Z7167 u111 111),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z4658 u120 120),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5731,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2454,(R Z6770 u77 77),Z2454,Z2454⟩,⟨Z3353,(R (R Z7317 u77 77) u111 111),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3686,(R Z7475 u104 104),(R u4 Z154 4)⟩,⟨Z1088,(R (R Z5343 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u117 Z1903 117),Z6068,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2728 53),Z6933,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3879,(R (R Z7805 u104 104) u111 111),(R u68 Z366 68)⟩,⟨(R Z1231 u120 120),Z5559,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u121 Z2121 121),Z6336,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2916 57),Z7084,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u14 Z661 14),(R (R Z4426 u32 32) u96 96),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R Z1415 u32 32),(R (R (R Z5643 u32 32) u96 96) u120 120),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2350,(R Z6666 u104 104),Z2350,Z2350⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7198,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z887,(R (R Z5115 u32 32) u96 96),Z887,Z887⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z5776 u106 106),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R (R (R Z2504 u104 104) u111 111) u128 128),Z6794,(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128)⟩,⟨Z3428,(R (R Z7350 u77 77) u111 111),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3726,Z7568,(R u68 Z171 68)⟩,⟨Z1119,(R Z5381 u106 106),Z1119,Z1119⟩,⟨Z1948,Z6142,Z1948,Z1948⟩,⟨(R u117 Z2748 117),(R Z6989 u111 111),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z464,(R (R Z4139 u32 32) u96 96),Z464,Z464⟩,⟨(R u121 Z1280 121),(R (R (R Z5594 u32 32) u96 96) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2194,Z6410,Z2194,Z2194⟩,⟨(R u121 Z2943 121),Z7113,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z4449 u32 32) u96 96),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1469,Z5680,Z1469,Z1469⟩,⟨(R u14 Z2366 14),Z6724,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨Z3209,(R Z7245 u111 111),Z3209,Z3209⟩⟩,⟨⟨Z938,Z5177,Z938,Z938⟩,⟨Z1734,Z5821,Z1734,Z1734⟩,⟨Z2600,Z6839,Z2600,Z2600⟩,⟨Z3530,(R (R Z7374 u77 77) u111 111),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3582,Z7427,(R u65 Z29 65)⟩,⟨(R u4 Z990 4),(R (R Z5244 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1815,Z5861,Z1815,Z1815⟩,⟨Z2666,Z6886,Z2666,Z2666⟩⟩,⟨⟨(R Z279 u78 78),Z3787,Z7665,(R Z279 u78 78)⟩,⟨Z1158,(R (R Z5435 u32 32) u96 96),Z1158,Z1158⟩,⟨Z1998,(R Z6242 u77 77),Z1998,Z1998⟩,⟨(R u117 Z2788 117),Z7044,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4261 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1337,(R (R (R Z5614 u32 32) u96 96) u106 106),Z1337,Z1337⟩,⟨Z2264,Z6519,Z2264,Z2264⟩,⟨(R u57 Z3000 57),(R Z7142 u111 111),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u15 Z729 15),Z4502,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1518,(R Z5715 u106 106),Z1518,Z1518⟩,⟨(R u15 Z2410 15),Z6752,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨(R u64 Z3285 64),(R Z7295 u77 77),(R u64 Z3285 64),(R u64 Z3285 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3641,Z7451,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1053 117),(R Z5307 u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1854 68),Z6002,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2713 u120 120),Z6913,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u4 Z335 4),Z3840,(R Z7738 u111 111),(R u4 Z335 4)⟩,⟨Z1180,(R (R Z5516 u32 32) u96 96),Z1180,Z1180⟩,⟨Z2044,(R Z6286 u77 77),Z2044,Z2044⟩,⟨(R u117 Z2846 117),Z7068,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),(R (R Z4370 u32 32) u96 96),(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨Z1379,(R (R Z5631 u32 32) u96 96),Z1379,Z1379⟩,⟨Z2295,Z6610,Z2295,Z2295⟩,⟨(R u64 Z3071 64),(R Z7178 u77 77),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4694 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1566,(R Z5747 u120 120),Z1566,Z1566⟩,⟨(R u64 Z2462 64),(R (R Z6776 u77 77) u111 111),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3373,(R Z7332 u77 77),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3692,(R Z7480 u111 111),(R u4 Z158 4)⟩,⟨Z1100,(R (R Z5347 u32 32) u96 96),Z1100,Z1100⟩,⟨(R u117 Z1911 117),Z6086,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2735 53),(R Z6940 u104 104),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z384 u104 104),Z3883,Z7813,(R Z384 u104 104)⟩,⟨Z1235,Z5574,Z1235,Z1235⟩,⟨(R u121 Z2128 121),Z6350,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2921 57),Z7090,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u14 Z665 14),(R (R Z4433 u32 32) u96 96),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1423,(R (R (R Z5647 u32 32) u96 96) u120 120),Z1423,Z1423⟩,⟨Z2354,(R Z6690 u111 111),Z2354,Z2354⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7215,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z899,(R (R Z5119 u32 32) u96 96),Z899,Z899⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z5786 u106 106),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6809,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3456,(R (R Z7356 u77 77) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3733,(R Z7612 u104 104),(R u1 Z176 1)⟩,⟨Z1124,(R Z5393 u120 120),Z1124,Z1124⟩,⟨Z1957,Z6154,Z1957,Z1957⟩,⟨(R u117 Z2752 117),(R Z7006 u111 111),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4158,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1302,(R (R (R Z5598 u32 32) u96 96) u106 106),Z1302,Z1302⟩,⟨Z2210,Z6442,Z2210,Z2210⟩,⟨(R u57 Z2947 57),Z7118,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u15 Z711 15),(R (R (R Z4454 u32 32) u96 96) u120 120),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1473,Z5686,Z1473,Z1473⟩,⟨Z2377,(R Z6728 u111 111),Z2377,Z2377⟩,⟨(R u64 Z3221 64),Z7252,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z961,Z5191,Z961,Z961⟩,⟨Z1744,Z5829,Z1744,Z1744⟩,⟨Z2607,Z6844,Z2607,Z2607⟩,⟨Z3538,(R (R (R Z7385 u77 77) u104 104) u111 111),Z3538,Z3538⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31232 ok31232)
